module

public import Collatz.Log23CF

import Collatz.RealInterpDet
import Collatz.ZeroEstimate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Effective Linear Forms in `Real.log 2` and `Real.log 3` and Collatz Cycle Theorems

This file assembles **Route C** (the real-variable Schneider–Rolle–Resultant proof) by combining:
- `Collatz.ZeroEstimate` (Step 1: bivariate resultant + Shift-Non-Associate zero estimate yielding
  an injective grid selection with integer determinant `1 ≤ |Δ|`),
- `Collatz.RealInterpDet` (Step 2: Hadamard + Chebyshev–Vandermonde + Newton–Rolle + Leibniz +
  column-telescoping perturbation bound `|Δ| ≤ U₀ + U_pert * Λ`),
- `Collatz.Log23CF` (Step 3: 50-digit certified `Real.log 2`, `Real.log 3` brackets and the
  continued-fraction push to `3.47 × 10^24` with `gcd` reduction).

From these three pillars, we prove **completely unconditionally** (standard Lean foundations only,
zero `RhinLogBoundNat` or extra hypotheses):

1. **Effective Baker-Type Linear Form Lower Bounds**:
   - `linear_form_log2_log3_effective`: for all coprime `(S, k)` with `2 ^ 43 ≤ k` and `3 ^ k < 2 ^ S`,
     `Real.exp (-43500 * (Nat.log2 k + 1) ^ 4) ≤ S * Real.log 2 - k * Real.log 3`.
   - `linear_form_log2_log3_unconditional`: for all `971 ≤ k` and `3 ^ k < 2 ^ S`,
     `(2 : ℝ) ^ (-(k : ℝ) / 30) ≤ S * Real.log 2 - k * Real.log 3`.
   - `linear_form_log2_log3_baker_unconditional`: for ALL `1 ≤ k` and `3 ^ k < 2 ^ S`,
     `Real.exp (-60000 * (Nat.log2 k + 1) ^ 4) ≤ S * Real.log 2 - k * Real.log 3`.
   - `subexpLogBoundNat_proved : SubexpLogBoundNat 971` and `subexp_nat_div29_unconditional`.
2. **Unconditional Landmark Collatz Cycle Elimination Theorems**:
   - `steiner_theorem_unconditional` (Steiner 1977: the unique Steiner 1-cycle is `(1, 1, 1)`).
   - `no_mSpaced_sturmian_cycle_unconditional` (no positive `m`-spaced Sturmian cycle for any `m ≥ 1`).
   - `no_nontrivial_twoCycle_unconditional`, `no_nontrivial_threeCycle_unconditional`,
     `no_nontrivial_fourCycle_unconditional`, `no_nontrivial_fiveCycle_unconditional`,
     `no_nontrivial_sixCycle_unconditional`, and `no_nontrivial_mCycle_le_six_unconditional`
     (Simons–de Weger 2005 for all `2 ≤ m ≤ 6`).
-/

@[expose] public section

open scoped BigOperators

section NumericAndElementaryHelpers

private theorem log2_gt_69314 : (69314 : ℝ) / 100000 < Real.log 2 := by
  have h := log2_gt_lo
  unfold log2NumLo at h
  linarith

private theorem log2_lt_69315 : Real.log 2 < (69315 : ℝ) / 100000 := by
  have h := log2_lt_hi
  unfold log2NumHi at h
  linarith

private theorem log3_lt_109862 : Real.log 3 < (109862 : ℝ) / 100000 := by
  have h := log3_lt_hi
  unfold log3NumHi at h
  linarith

private theorem exp_one_gt_27182 : (27182 : ℝ) / 10000 < Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  linarith

private theorem exp_one_lt_27183 : Real.exp 1 < (27183 : ℝ) / 10000 := by
  have h := Real.exp_one_lt_d9
  linarith

private theorem exp_neg_one_lt_half : Real.exp (-1 : ℝ) < 1 / 2 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  rw [Real.exp_neg]
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [inv_eq_one_div, div_lt_div_iff₀ he_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem real_prod_le_prod_fin {M : ℕ} {f g : Fin M → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    ∏ i : Fin M, f i ≤ ∏ i : Fin M, g i := by
  suffices h : ∀ s : Finset (Fin M), ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i _ => hf i)
    exact mul_le_mul (hfg a) ih hprod_nn (le_trans (hf a) (hfg a))

/-- Elementary single-term Taylor bound: `A ^ m / m! ≤ Real.exp A` for `0 ≤ A`. -/
private theorem pow_div_factorial_le_exp {A : ℝ} (hA : 0 ≤ A) (m : ℕ) :
    A ^ m / (m.factorial : ℝ) ≤ Real.exp A := by
  have hsum := Real.sum_le_exp_of_nonneg hA (m + 1)
  have hsingle : A ^ m / (m.factorial : ℝ) ≤
      ∑ j ∈ Finset.range (m + 1), A ^ j / (j.factorial : ℝ) :=
    Finset.single_le_sum (f := fun j => A ^ j / (j.factorial : ℝ))
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  exact le_trans hsingle hsum

/-- Elementary 2-line Stirling-type bound (zero integrals):
for `0 ≤ A` and `1 ≤ m`, `A ^ m / m! ≤ (Real.exp 1 * A / m) ^ m`. -/
private theorem pow_div_factorial_le_stirling {A : ℝ} (hA : 0 ≤ A) {m : ℕ} (hm : 1 ≤ m) :
    A ^ m / (m.factorial : ℝ) ≤ (Real.exp 1 * A / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hself : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
    pow_div_factorial_le_exp (le_of_lt hm_pos) m
  have hexp_m : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_m] at hself
  have hmul := mul_le_mul_of_nonneg_left hself (by positivity : 0 ≤ (A / (m : ℝ)) ^ m)
  have hlhs : (A / (m : ℝ)) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) =
      A ^ m / (m.factorial : ℝ) := by
    rw [div_pow]
    have hmp : (m : ℝ) ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hm_pos)
    field_simp [hmp]
  have hrhs : (A / (m : ℝ)) ^ m * (Real.exp 1) ^ m = (Real.exp 1 * A / (m : ℝ)) ^ m := by
    rw [← mul_pow]
    congr 1
    ring
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- Pure-`ℕ` growth domination: `30 * 100000 * 43500 * K ^ 4 ≤ 69314 * 2 ^ (K - 1)` for all `K ≥ 44`. -/
private theorem poly4_le_two_pow_sub_one :
    ∀ K : ℕ, 44 ≤ K → 30 * 100000 * 43500 * K ^ 4 ≤ 69314 * 2 ^ (K - 1) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hpow : (n + 1) ^ 4 ≤ 2 * n ^ 4 := by
      have hn3 : 44 * n ^ 2 ≤ n ^ 3 := by nlinarith
      nlinarith
    have h2 : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
      have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [hsub, pow_succ']
    calc
      30 * 100000 * 43500 * (n + 1) ^ 4
          ≤ 30 * 100000 * 43500 * (2 * n ^ 4) := Nat.mul_le_mul_left _ hpow
      _ = 2 * (30 * 100000 * 43500 * n ^ 4) := by ring
      _ ≤ 2 * (69314 * 2 ^ (n - 1)) := Nat.mul_le_mul_left _ ih
      _ = 69314 * 2 ^ (n + 1 - 1) := by rw [h2]; ring

/-- Elementary exponential upper bound: `51 * K ≤ Real.exp ((176 / 1000) * K)` for all `K ≥ 44`. -/
private theorem bound_51K_le_exp :
    ∀ K : ℕ, 44 ≤ K → (51 : ℝ) * (K : ℝ) ≤ Real.exp ((176 / 1000 : ℝ) * (K : ℝ)) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    have hsplit : (176 / 1000 : ℝ) * (44 : ℕ) = (7 : ℕ) + (744 / 1000 : ℝ) := by norm_num
    rw [hsplit, Real.exp_add, ← mul_one ((7 : ℕ) : ℝ), Real.exp_nat_mul]
    have h7 : ((27182 / 10000 : ℝ) ^ 7) ≤ (Real.exp 1) ^ 7 :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt exp_one_gt_27182) 7
    have hrem : ∑ j ∈ Finset.range 4, (744 / 1000 : ℝ) ^ j / (j.factorial : ℝ) ≤
        Real.exp (744 / 1000 : ℝ) :=
      Real.sum_le_exp_of_nonneg (by norm_num) 4
    have hrem_val : (2089 : ℝ) / 1000 ≤
        ∑ j ∈ Finset.range 4, (744 / 1000 : ℝ) ^ j / (j.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [Nat.factorial]
    have hmul : (27182 / 10000 : ℝ) ^ 7 * (2089 / 1000 : ℝ) ≤
        (Real.exp 1) ^ 7 * Real.exp (744 / 1000 : ℝ) :=
      mul_le_mul h7 (le_trans hrem_val hrem) (by norm_num) (by positivity)
    have hnum : (51 : ℝ) * (44 : ℕ) ≤ (27182 / 10000 : ℝ) ^ 7 * (2089 / 1000 : ℝ) := by
      norm_num
    linarith
  | succ n hn ih =>
    have hstep : (1 + 176 / 1000 : ℝ) ≤ Real.exp (176 / 1000 : ℝ) := by
      linarith [Real.add_one_le_exp (176 / 1000 : ℝ)]
    have hmul := mul_le_mul ih hstep (by norm_num) (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add] at hmul
    have hexp_eq : (176 / 1000 : ℝ) * (n : ℝ) + (176 / 1000 : ℝ) =
        (176 / 1000 : ℝ) * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp_eq] at hmul
    have hnR : (44 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hlin : (51 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ (51 : ℝ) * (n : ℝ) * (1 + 176 / 1000 : ℝ) := by
      push_cast; nlinarith
    exact le_trans hlin hmul

/-- Elementary exponential upper bound: `68 * K ≤ Real.exp ((182 / 1000) * K)` for all `K ≥ 44`. -/
private theorem bound_68K_le_exp :
    ∀ K : ℕ, 44 ≤ K → (68 : ℝ) * (K : ℝ) ≤ Real.exp ((182 / 1000 : ℝ) * (K : ℝ)) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    have hsplit : (182 / 1000 : ℝ) * (44 : ℕ) = (8 : ℕ) + (8 / 1000 : ℝ) := by norm_num
    rw [hsplit, Real.exp_add, ← mul_one ((8 : ℕ) : ℝ), Real.exp_nat_mul]
    have h8 : ((27182 / 10000 : ℝ) ^ 8) ≤ (Real.exp 1) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt exp_one_gt_27182) 8
    have hrem : (1 + 8 / 1000 : ℝ) ≤ Real.exp (8 / 1000 : ℝ) := by
      linarith [Real.add_one_le_exp (8 / 1000 : ℝ)]
    have hmul := mul_le_mul h8 hrem (by norm_num) (by positivity)
    have hnum : (68 : ℝ) * (44 : ℕ) ≤ (27182 / 10000 : ℝ) ^ 8 * (1 + 8 / 1000 : ℝ) := by
      norm_num
    linarith
  | succ n hn ih =>
    have hstep : (1 + 182 / 1000 : ℝ) ≤ Real.exp (182 / 1000 : ℝ) := by
      linarith [Real.add_one_le_exp (182 / 1000 : ℝ)]
    have hmul := mul_le_mul ih hstep (by norm_num) (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add] at hmul
    have hexp_eq : (182 / 1000 : ℝ) * (n : ℝ) + (182 / 1000 : ℝ) =
        (182 / 1000 : ℝ) * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp_eq] at hmul
    have hnR : (44 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hlin : (68 : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ (68 : ℝ) * (n : ℝ) * (1 + 182 / 1000 : ℝ) := by
      push_cast; nlinarith
    exact le_trans hlin hmul

/-- Elementary exponential upper bound: `288 * K ^ 2 ≤ Real.exp ((31 / 100) * K)` for all `K ≥ 44`. -/
private theorem bound_288K2_le_exp :
    ∀ K : ℕ, 44 ≤ K → (288 : ℝ) * (K : ℝ) ^ 2 ≤ Real.exp ((31 / 100 : ℝ) * (K : ℝ)) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    have hsplit : (31 / 100 : ℝ) * (44 : ℕ) = (13 : ℕ) + (64 / 100 : ℝ) := by norm_num
    rw [hsplit, Real.exp_add, ← mul_one ((13 : ℕ) : ℝ), Real.exp_nat_mul]
    have h13 : ((27182 / 10000 : ℝ) ^ 13) ≤ (Real.exp 1) ^ 13 :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt exp_one_gt_27182) 13
    have hrem : (1 + 64 / 100 : ℝ) ≤ Real.exp (64 / 100 : ℝ) := by
      linarith [Real.add_one_le_exp (64 / 100 : ℝ)]
    have hmul := mul_le_mul h13 hrem (by norm_num) (by positivity)
    have hnum : (288 : ℝ) * ((44 : ℕ) : ℝ) ^ 2 ≤
        (27182 / 10000 : ℝ) ^ 13 * (1 + 64 / 100 : ℝ) := by
      norm_num
    linarith
  | succ n hn ih =>
    have hstep : (1 + 31 / 100 : ℝ) ≤ Real.exp (31 / 100 : ℝ) := by
      linarith [Real.add_one_le_exp (31 / 100 : ℝ)]
    have hmul := mul_le_mul ih hstep (by norm_num) (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add] at hmul
    have hexp_eq : (31 / 100 : ℝ) * (n : ℝ) + (31 / 100 : ℝ) =
        (31 / 100 : ℝ) * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp_eq] at hmul
    have hnR : (44 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hlin : (288 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 ≤
        (288 : ℝ) * (n : ℝ) ^ 2 * (1 + 31 / 100 : ℝ) := by
      push_cast; nlinarith
    exact le_trans hlin hmul

/-- Cut contraction constant: `Real.exp 1 * (59 / 5) / 140 ≤ Real.exp (-147 / 100)`. -/
private theorem cut_factor_le_exp :
    Real.exp 1 * (59 / 5 : ℝ) / 140 ≤ Real.exp (-(147 / 100 : ℝ)) := by
  have he_half : Real.exp (1 / 2 : ℝ) ≤ 16488 / 10000 := by
    by_contra hlt
    push Not at hlt
    have hsq : (16488 / 10000 : ℝ) ^ 2 < (Real.exp (1 / 2 : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    rw [h2] at hsq
    have hlt_e := exp_one_lt_27183
    norm_num at hsq
    linarith
  have he_neg : Real.exp (-(3 / 100 : ℝ)) ≤ 100 / 103 := by
    rw [Real.exp_neg]
    have h1 : (103 / 100 : ℝ) ≤ Real.exp (3 / 100 : ℝ) := by
      linarith [Real.add_one_le_exp (3 / 100 : ℝ)]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 103 / 100) h1
    norm_num at hinv ⊢
    exact hinv
  have h247 : Real.exp (247 / 100 : ℝ) ≤ 700 / 59 := by
    have hsplit : (247 / 100 : ℝ) = (1 + 1) + (1 / 2) + (-(3 / 100)) := by norm_num
    rw [hsplit, Real.exp_add, Real.exp_add, Real.exp_add]
    have he1 : Real.exp 1 ≤ 27183 / 10000 := le_of_lt exp_one_lt_27183
    have h12 : Real.exp 1 * Real.exp 1 ≤ (27183 / 10000 : ℝ) * (27183 / 10000 : ℝ) :=
      mul_le_mul he1 he1 (le_of_lt (Real.exp_pos _)) (by norm_num)
    have h123 : Real.exp 1 * Real.exp 1 * Real.exp (1 / 2 : ℝ) ≤
        (27183 / 10000 : ℝ) * (27183 / 10000 : ℝ) * (16488 / 10000 : ℝ) :=
      mul_le_mul h12 he_half (le_of_lt (Real.exp_pos _)) (by norm_num)
    have h1234 : Real.exp 1 * Real.exp 1 * Real.exp (1 / 2 : ℝ) * Real.exp (-(3 / 100 : ℝ)) ≤
        (27183 / 10000 : ℝ) * (27183 / 10000 : ℝ) * (16488 / 10000 : ℝ) * (100 / 103 : ℝ) :=
      mul_le_mul h123 he_neg (le_of_lt (Real.exp_pos _)) (by norm_num)
    have hnum : (27183 / 10000 : ℝ) * (27183 / 10000 : ℝ) * (16488 / 10000 : ℝ) *
        (100 / 103 : ℝ) ≤ 700 / 59 := by
      norm_num
    exact le_trans h1234 hnum
  have hmul := mul_le_mul_of_nonneg_left h247 (by norm_num : (0 : ℝ) ≤ 59 / 700)
  have hcancel : (59 / 700 : ℝ) * (700 / 59 : ℝ) = 1 := by norm_num
  rw [hcancel] at hmul
  have hpos : (0 : ℝ) < Real.exp (147 / 100 : ℝ) := Real.exp_pos _
  have hrew : Real.exp (-(147 / 100 : ℝ)) = (Real.exp (147 / 100 : ℝ))⁻¹ := Real.exp_neg _
  rw [hrew]
  have hmul2 : Real.exp 1 * (59 / 5 : ℝ) / 140 * Real.exp (147 / 100 : ℝ) ≤ 1 := by
    have heq : Real.exp 1 * (59 / 5 : ℝ) / 140 * Real.exp (147 / 100 : ℝ) =
        (59 / 700 : ℝ) * Real.exp (247 / 100 : ℝ) := by
      have hsum : (1 : ℝ) + 147 / 100 = 247 / 100 := by norm_num
      calc
        Real.exp 1 * (59 / 5 : ℝ) / 140 * Real.exp (147 / 100 : ℝ)
            = (59 / 700 : ℝ) * (Real.exp 1 * Real.exp (147 / 100 : ℝ)) := by ring
        _ = (59 / 700 : ℝ) * Real.exp (1 + 147 / 100) := by rw [← Real.exp_add]
        _ = (59 / 700 : ℝ) * Real.exp (247 / 100 : ℝ) := by rw [hsum]
    rw [heq]
    exact hmul
  have hinv_pos : (0 : ℝ) < (Real.exp (147 / 100 : ℝ))⁻¹ := inv_pos.mpr hpos
  have hstep := mul_le_mul_of_nonneg_right hmul2 (le_of_lt hinv_pos)
  rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), mul_one, one_mul] at hstep
  exact hstep

/-- Exact closed form for `2 * ∑ d ∈ Ico N₁ N₂, d`. -/
private theorem two_mul_sum_Ico_id {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) :
    2 * ∑ d ∈ Finset.Ico N₁ N₂, d = N₂ * (N₂ - 1) - N₁ * (N₁ - 1) := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun d : ℕ => d) hle
  have h1 := Finset.sum_range_id_mul_two N₁
  have h2 := Finset.sum_range_id_mul_two N₂
  omega

/-- Zero-integral single-cutoff exponential upper bound on `∏ i : Fin (K * L), rowMax a L i.1`
for Family 1 (`L = 288 * K`, `X = 68 * K`, `K ≥ 44`). -/
private theorem prod_rowMax_family1_le {K : ℕ} (hK : 44 ≤ K) :
    let L := 288 * K
    let M := K * L
    let X : ℝ := ((68 * K : ℕ) : ℝ)
    let a := ((K - 1 : ℕ) : ℝ) * X * Real.log 2 / 4
    ∏ i : Fin M, rowMax a L i.1 ≤
      Real.exp (
        ((33 * (K : ℝ) ^ 2 + 288 * (K : ℝ)) * ((59 / 5 : ℝ) * (K : ℝ) ^ 2)) -
        (147 / 100 : ℝ) *
          (((288 * (K : ℝ) ^ 2 - 288 * (K : ℝ)) ^ 2 - (140 * (K : ℝ) ^ 2) ^ 2) / 2)) := by
  intro L M X a
  have hM_eq : M = 288 * K ^ 2 := by dsimp only [M, L]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha_nn : 0 ≤ a := by dsimp only [a, X]; positivity
  let A : ℝ := (59 / 5 : ℝ) * (K : ℝ) ^ 2
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  have ha_le_A : a ≤ A := by
    dsimp only [a, A, X]
    have hK1 : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
    have hX_eq : ((68 * K : ℕ) : ℝ) = 68 * (K : ℝ) := by push_cast; rfl
    rw [hX_eq]
    have h1 : ((K - 1 : ℕ) : ℝ) * (68 * (K : ℝ)) ≤ (K : ℝ) * (68 * (K : ℝ)) :=
      mul_le_mul_of_nonneg_right hK1 (by positivity)
    have h2 : ((K - 1 : ℕ) : ℝ) * (68 * (K : ℝ)) * Real.log 2 ≤
        (K : ℝ) * (68 * (K : ℝ)) * (69315 / 100000 : ℝ) :=
      mul_le_mul h1 (le_of_lt log2_lt_69315) (le_of_lt hlog2_pos) (by positivity)
    nlinarith
  have heA_le_33 : Real.exp 1 * A ≤ 33 * (K : ℝ) ^ 2 := by
    dsimp only [A]
    have he := exp_one_lt_27183
    nlinarith [sq_nonneg (K : ℝ)]
  -- Cutoffs in `[0, M)`.
  let c1 : ℕ := L - 1 + 33 * K ^ 2
  let c2 : ℕ := L - 1 + 140 * K ^ 2
  have hK2 : 44 * K ≤ K ^ 2 := by nlinarith
  have hc1_le_c2 : c1 ≤ c2 := by dsimp only [c1, c2]; omega
  have hc2_le_M : c2 ≤ M := by
    dsimp only [c2, L]
    rw [hM_eq]
    omega
  let gNat : ℕ → ℝ := fun n =>
    if n < c1 then A
    else if n < c2 then 0
    else -(147 / 100 : ℝ) * ((n - (L - 1) : ℕ) : ℝ)
  -- Pointwise bound: `rowMax a L i.1 ≤ Real.exp (gNat i.1)` for every `i : Fin M`.
  have hpoint : ∀ i : Fin M, rowMax a L i.1 ≤ Real.exp (gNat i.1) := by
    intro i
    unfold rowMax
    apply Finset.sup'_le
    intro m hm
    have hm_lo : i.1 - (L - 1) ≤ m := (Finset.mem_Icc.mp hm).1
    have hpow_mono : a ^ m / (m.factorial : ℝ) ≤ A ^ m / (m.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ ha_nn ha_le_A m) (by positivity)
    dsimp only [gNat]
    by_cases h1 : i.1 < c1
    · simp only [h1, ite_true]
      exact le_trans hpow_mono (pow_div_factorial_le_exp hA_nn m)
    · simp only [h1, ite_false]
      by_cases h2 : i.1 < c2
      · simp only [h2, ite_true, Real.exp_zero]
        have hm_ge : 33 * K ^ 2 ≤ m := by dsimp only [c1] at h1; omega
        have hm1 : 1 ≤ m := by nlinarith
        have hstir := pow_div_factorial_le_stirling hA_nn hm1
        have hfrac_le1 : Real.exp 1 * A / (m : ℝ) ≤ 1 := by
          rw [div_le_one (Nat.cast_pos.mpr (by omega))]
          have hmR : 33 * (K : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hm_ge
          linarith
        have hpow_le1 : (Real.exp 1 * A / (m : ℝ)) ^ m ≤ 1 :=
          pow_le_one₀ (by positivity) hfrac_le1
        exact le_trans hpow_mono (le_trans hstir hpow_le1)
      · simp only [h2, ite_false]
        set d : ℕ := i.1 - (L - 1)
        have hd_ge : 140 * K ^ 2 ≤ d := by dsimp only [c2] at h2; omega
        have hm_ge : d ≤ m := hm_lo
        have hm1 : 1 ≤ m := by nlinarith
        have hstir := pow_div_factorial_le_stirling hA_nn hm1
        have hK2_pos : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
        have hbase_le : Real.exp 1 * A / (m : ℝ) ≤ Real.exp (-(147 / 100 : ℝ)) := by
          have hmR : 140 * (K : ℝ) ^ 2 ≤ (m : ℝ) := by
            have : 140 * K ^ 2 ≤ m := le_trans hd_ge hm_ge
            exact_mod_cast this
          have hstep1 : Real.exp 1 * A / (m : ℝ) ≤ Real.exp 1 * A / (140 * (K : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hmR
          have hstep2 : Real.exp 1 * A / (140 * (K : ℝ) ^ 2) = Real.exp 1 * (59 / 5 : ℝ) / 140 := by
            dsimp only [A]
            field_simp [ne_of_gt hK2_pos]
          rw [hstep2] at hstep1
          exact le_trans hstep1 cut_factor_le_exp
        have hpow1 : (Real.exp 1 * A / (m : ℝ)) ^ m ≤ (Real.exp (-(147 / 100 : ℝ))) ^ m :=
          pow_le_pow_left₀ (by positivity) hbase_le m
        have hexp_le1 : Real.exp (-(147 / 100 : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by norm_num)
        have hpow2 : (Real.exp (-(147 / 100 : ℝ))) ^ m ≤ (Real.exp (-(147 / 100 : ℝ))) ^ d :=
          pow_le_pow_of_le_one (le_of_lt (Real.exp_pos _)) hexp_le1 hm_ge
        have hpow_eq : (Real.exp (-(147 / 100 : ℝ))) ^ d =
            Real.exp (-(147 / 100 : ℝ) * (d : ℝ)) := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [hpow_eq] at hpow2
        exact le_trans hpow_mono (le_trans hstir (le_trans hpow1 hpow2))
  -- Multiply pointwise bounds and reduce to `∑ n ∈ range M, gNat n`.
  have hprod_le : ∏ i : Fin M, rowMax a L i.1 ≤ Real.exp (∑ n ∈ Finset.range M, gNat n) := by
    calc
      ∏ i : Fin M, rowMax a L i.1
          ≤ ∏ i : Fin M, Real.exp (gNat i.1) :=
            real_prod_le_prod_fin (fun i => rowMax_nonneg ha_nn L i.1) hpoint
      _ = Real.exp (∑ i : Fin M, gNat i.1) := (Real.exp_sum _ _).symm
      _ = Real.exp (∑ n ∈ Finset.range M, gNat n) := by
            rw [Fin.sum_univ_eq_sum_range]
  apply le_trans hprod_le
  apply Real.exp_le_exp.mpr
  -- Split `range M = range c1 ⊔ Ico c1 c2 ⊔ Ico c2 M`.
  have hsplit1 := (Finset.sum_range_add_sum_Ico gNat hc2_le_M).symm
  have hsplit2 := (Finset.sum_range_add_sum_Ico gNat hc1_le_c2).symm
  rw [hsplit1, hsplit2]
  have hsum1 : ∑ n ∈ Finset.range c1, gNat n = (c1 : ℝ) * A := by
    have hcongr : ∑ n ∈ Finset.range c1, gNat n = ∑ _n ∈ Finset.range c1, A := by
      apply Finset.sum_congr rfl
      intro n hn
      have hlt : n < c1 := Finset.mem_range.mp hn
      simp only [gNat, hlt, ite_true]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum2 : ∑ n ∈ Finset.Ico c1 c2, gNat n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hge : c1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hlt : n < c2 := (Finset.mem_Ico.mp hn).2
    simp only [gNat, not_lt.mpr hge, hlt, ite_false, ite_true]
  -- Reindex `Ico c2 M` by `d = n - (L - 1) ∈ Ico (140 * K^2) (M - (L - 1))`.
  let N₁ : ℕ := 140 * K ^ 2
  let N₂ : ℕ := M - (L - 1)
  have hL1_le_M : L - 1 ≤ M := by
    dsimp only [L]; rw [hM_eq]; omega
  have hN1_le_N2 : N₁ ≤ N₂ := by
    dsimp only [N₁, N₂, L]; rw [hM_eq]; omega
  have hsum3 : ∑ n ∈ Finset.Ico c2 M, gNat n =
      -(147 / 100 : ℝ) * ((∑ d ∈ Finset.Ico N₁ N₂, d : ℕ) : ℝ) := by
    have hc2_eq : c2 = N₁ + (L - 1) := by dsimp only [c2, N₁]; omega
    have hM_add : M = N₂ + (L - 1) := (Nat.sub_add_cancel hL1_le_M).symm
    have hcongr : ∑ n ∈ Finset.Ico c2 M, gNat n =
        ∑ n ∈ Finset.Ico (N₁ + (L - 1)) (N₂ + (L - 1)),
          -(147 / 100 : ℝ) * ((n - (L - 1) : ℕ) : ℝ) := by
      rw [← hc2_eq, ← hM_add]
      apply Finset.sum_congr rfl
      intro n hn
      have hge2 : c2 ≤ n := (Finset.mem_Ico.mp hn).1
      have hge1 : c1 ≤ n := le_trans hc1_le_c2 hge2
      simp only [gNat, not_lt.mpr hge1, not_lt.mpr hge2, ite_false]
    rw [hcongr, ← Finset.sum_Ico_add' (fun n => -(147 / 100 : ℝ) * ((n - (L - 1) : ℕ) : ℝ)) N₁ N₂ (L - 1)]
    have hsub_id : ∀ d ∈ Finset.Ico N₁ N₂,
        -(147 / 100 : ℝ) * (((d + (L - 1)) - (L - 1) : ℕ) : ℝ) = -(147 / 100 : ℝ) * (d : ℝ) := by
      intro d _
      rw [Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl hsub_id, ← Finset.mul_sum, Nat.cast_sum]
  rw [hsum1, hsum2, add_zero, hsum3]
  -- Bound `(c1 : ℝ) ≤ 33 * K^2 + 288 * K` and lower-bound `∑ d ∈ Ico N₁ N₂, d`.
  have hc1_le : (c1 : ℝ) ≤ 33 * (K : ℝ) ^ 2 + 288 * (K : ℝ) := by
    have hc1_nat : c1 ≤ 33 * K ^ 2 + 288 * K := by dsimp only [c1, L]; omega
    exact_mod_cast hc1_nat
  have hpart1 : (c1 : ℝ) * A ≤ (33 * (K : ℝ) ^ 2 + 288 * (K : ℝ)) * A :=
    mul_le_mul_of_nonneg_right hc1_le hA_nn
  have hsum_id_ge :
      ((288 * (K : ℝ) ^ 2 - 288 * (K : ℝ)) ^ 2 - (140 * (K : ℝ) ^ 2) ^ 2) / 2 ≤
        ((∑ d ∈ Finset.Ico N₁ N₂, d : ℕ) : ℝ) := by
    have h2sum := two_mul_sum_Ico_id hN1_le_N2
    have hL_pos : 1 ≤ L := by dsimp only [L]; omega
    have hN2_sub1 : N₂ - 1 = 288 * K ^ 2 - 288 * K := by
      dsimp only [N₂, L]; rw [hM_eq]; omega
    have hN2_eq : N₂ = (288 * K ^ 2 - 288 * K) + 1 := by
      dsimp only [N₂, L]; rw [hM_eq]; omega
    have hsq_le_N2 : (288 * K ^ 2 - 288 * K) ^ 2 ≤ N₂ * (N₂ - 1) := by
      rw [hN2_sub1, hN2_eq]; nlinarith
    have hN1_le_sq : N₁ * (N₁ - 1) ≤ (140 * K ^ 2) ^ 2 := by
      dsimp only [N₁]; nlinarith [Nat.sub_le (140 * K ^ 2) 1]
    have hnat_le : (288 * K ^ 2 - 288 * K) ^ 2 - (140 * K ^ 2) ^ 2 ≤
        2 * ∑ d ∈ Finset.Ico N₁ N₂, d := by
      omega
    have hcast_le : (((288 * K ^ 2 - 288 * K) ^ 2 - (140 * K ^ 2) ^ 2 : ℕ) : ℝ) ≤
        ((2 * ∑ d ∈ Finset.Ico N₁ N₂, d : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_le
    have hsub1 : 288 * K ≤ 288 * K ^ 2 := by omega
    have hsub2 : (140 * K ^ 2) ^ 2 ≤ (288 * K ^ 2 - 288 * K) ^ 2 := by
      apply Nat.pow_le_pow_left
      omega
    rw [Nat.cast_sub hsub2, Nat.cast_pow, Nat.cast_sub hsub1] at hcast_le
    push_cast at hcast_le
    rw [← Nat.cast_sum] at hcast_le
    linarith
  dsimp only [A] at hpart1 ⊢
  nlinarith

end NumericAndElementaryHelpers

/-!
## 1. Effective Real-Variable Linear Form Lower Bound (`k ≥ 2 ^ 43`)
-/

section EffectiveLinearForm

private theorem family1_chooseL_le (K : ℕ) :
    ((K * (288 * K * (288 * K - 1) / 2) : ℕ) : ℝ) ≤ 41472 * (K : ℝ) ^ 3 := by
  have hdiv : 288 * K * (288 * K - 1) / 2 ≤ 41472 * K ^ 2 := by
    apply Nat.div_le_of_le_mul
    have hle : 288 * K * (288 * K - 1) ≤ 288 * K * (288 * K) :=
      Nat.mul_le_mul_left (288 * K) (Nat.sub_le (288 * K) 1)
    have heq : 288 * K * (288 * K) = 2 * (41472 * K ^ 2) := by ring
    omega
  have hnat : K * (288 * K * (288 * K - 1) / 2) ≤ 41472 * K ^ 3 := by
    calc
      K * (288 * K * (288 * K - 1) / 2) ≤ K * (41472 * K ^ 2) := Nat.mul_le_mul_left K hdiv
      _ = 41472 * K ^ 3 := by ring
  exact_mod_cast hnat

private theorem family1_chooseK_le (K : ℕ) :
    ((288 * K * (K * (K - 1) / 2) : ℕ) : ℝ) ≤ 144 * (K : ℝ) ^ 3 := by
  have hdiv : 2 * (K * (K - 1) / 2) ≤ K ^ 2 := by
    have h1 := Nat.mul_div_le (K * (K - 1)) 2
    have h2 : K * (K - 1) ≤ K * K := Nat.mul_le_mul_left K (Nat.sub_le K 1)
    have h3 : K * K = K ^ 2 := (sq K).symm
    omega
  have hnat : 288 * K * (K * (K - 1) / 2) ≤ 144 * K ^ 3 := by
    calc
      288 * K * (K * (K - 1) / 2) = 144 * K * (2 * (K * (K - 1) / 2)) := by ring
      _ ≤ 144 * K * K ^ 2 := Nat.mul_le_mul_left _ hdiv
      _ = 144 * K ^ 3 := by ring
  exact_mod_cast hnat

private theorem family1_exp_copy_le (K : ℕ) :
    Real.exp (((68 * K : ℕ) : ℝ) * Real.log 2 * ((288 * K * (K * (K - 1) / 2) : ℕ) : ℝ)) ≤
      Real.exp (68 * 144 * (69315 / 100000 : ℝ) * (K : ℝ) ^ 4) := by
  apply Real.exp_le_exp.mpr
  have hX : ((68 * K : ℕ) : ℝ) = 68 * (K : ℝ) := by push_cast; rfl
  rw [hX]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 68 * (K : ℝ) * Real.log 2 ≤ 68 * (K : ℝ) * (69315 / 100000 : ℝ) := by
    nlinarith [log2_lt_69315]
  have h2 := mul_le_mul h1 (family1_chooseK_le K) (by positivity) (by positivity)
  linarith

/-- Unperturbed Family 1 determinant bound: `U₀ < 1 / 2` for all `K ≥ 44`, `k < 2 ^ K`. -/
private theorem family1_u0_lt_half {K k : ℕ} (hK44 : 44 ≤ K) (hk_lt : k < 2 ^ K) :
    let L := 288 * K
    let M := K * L
    let X : ℝ := ((68 * K : ℕ) : ℝ)
    (2 : ℝ) ^ (M - 1) * (M : ℝ) ^ M *
      (3 * (k : ℝ) * X / 4) ^ (K * (L * (L - 1) / 2)) *
      Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
      (∏ i : Fin M, rowMax (((K - 1 : ℕ) : ℝ) * X * Real.log 2 / 4) L i.1) < 1 / 2 := by
  intro L M X
  have hKR : (44 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK44
  have hM_eq_R : (M : ℝ) = 288 * (K : ℝ) ^ 2 := by dsimp only [M, L]; push_cast; ring
  have hX_eq_R : X = 68 * (K : ℝ) := by dsimp only [X]; push_cast; rfl
  have hk_le_exp : (k : ℝ) ≤ Real.exp ((69315 / 100000 : ℝ) * (K : ℝ)) := by
    have hk_le_2K : (k : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast le_of_lt hk_lt
    have h2K : (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2K] at hk_le_2K
    exact le_trans hk_le_2K (Real.exp_le_exp.mpr (by nlinarith [log2_lt_69315]))
  have hM_le_exp : (M : ℝ) ≤ Real.exp ((31 / 100 : ℝ) * (K : ℝ)) := by
    rw [hM_eq_R]; exact bound_288K2_le_exp K hK44
  have hF1 : (2 : ℝ) ^ (M - 1) ≤ Real.exp (288 * (69315 / 100000 : ℝ) * (K : ℝ) ^ 2) := by
    have hpow_le : (2 : ℝ) ^ (M - 1) ≤ (2 : ℝ) ^ M :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le M 1)
    have h2M : (2 : ℝ) ^ M = Real.exp ((M : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2M] at hpow_le
    refine le_trans hpow_le (Real.exp_le_exp.mpr ?_)
    rw [hM_eq_R]
    nlinarith [log2_lt_69315, sq_nonneg (K : ℝ)]
  have hF2 : (M : ℝ) ^ M ≤ Real.exp (288 * (31 / 100 : ℝ) * (K : ℝ) ^ 3) := by
    have h1 : (M : ℝ) ^ M ≤ (Real.exp ((31 / 100 : ℝ) * (K : ℝ))) ^ M :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le_exp M
    rw [← Real.exp_nat_mul] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    rw [hM_eq_R]; ring_nf; exact le_rfl
  have hF3 : (3 * (k : ℝ) * X / 4) ^ (K * (L * (L - 1) / 2)) ≤
      Real.exp (41472 * (86915 / 100000 : ℝ) * (K : ℝ) ^ 4) := by
    have hbase : 3 * (k : ℝ) * X / 4 ≤ Real.exp ((86915 / 100000 : ℝ) * (K : ℝ)) := by
      have hrew : 3 * (k : ℝ) * X / 4 = (k : ℝ) * ((51 : ℝ) * (K : ℝ)) := by
        rw [hX_eq_R]; ring
      rw [hrew]
      have hmul := mul_le_mul hk_le_exp (bound_51K_le_exp K hK44)
        (by positivity) (le_of_lt (Real.exp_pos _))
      rw [← Real.exp_add] at hmul
      exact le_trans hmul (Real.exp_le_exp.mpr (by ring_nf; exact le_rfl))
    have h1 := pow_le_pow_left₀ (by positivity) hbase (K * (L * (L - 1) / 2))
    rw [← Real.exp_nat_mul] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have h2 := mul_le_mul_of_nonneg_right (family1_chooseL_le K)
      (by positivity : 0 ≤ (86915 / 100000 : ℝ) * (K : ℝ))
    linarith
  have hF4 := family1_exp_copy_le K
  have hF5 := prod_rowMax_family1_le hK44
  have h12 := mul_le_mul hF1 hF2 (by positivity) (le_of_lt (Real.exp_pos _))
  have h123 := mul_le_mul h12 hF3 (by positivity) (by positivity)
  have h1234 := mul_le_mul h123 hF4 (by positivity) (by positivity)
  have ha_nn : 0 ≤ ((K - 1 : ℕ) : ℝ) * X * Real.log 2 / 4 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [X]; positivity
  have hrow_nn : 0 ≤ ∏ i : Fin M, rowMax (((K - 1 : ℕ) : ℝ) * X * Real.log 2 / 4) L i.1 :=
    Finset.prod_nonneg (fun i _ => rowMax_nonneg ha_nn L i.1)
  have h12345 := mul_le_mul h1234 hF5 hrow_nn (by positivity)
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at h12345
  have hexp_neg1 :
      288 * (69315 / 100000 : ℝ) * (K : ℝ) ^ 2 +
      288 * (31 / 100 : ℝ) * (K : ℝ) ^ 3 +
      41472 * (86915 / 100000 : ℝ) * (K : ℝ) ^ 4 +
      68 * 144 * (69315 / 100000 : ℝ) * (K : ℝ) ^ 4 +
      ((33 * (K : ℝ) ^ 2 + 288 * (K : ℝ)) * ((59 / 5 : ℝ) * (K : ℝ) ^ 2) -
        (147 / 100 : ℝ) *
          (((288 * (K : ℝ) ^ 2 - 288 * (K : ℝ)) ^ 2 - (140 * (K : ℝ) ^ 2) ^ 2) / 2)) ≤ -1 := by
    have hpoly :
        288 * (69315 / 100000 : ℝ) * (K : ℝ) ^ 2 +
        288 * (31 / 100 : ℝ) * (K : ℝ) ^ 3 +
        41472 * (86915 / 100000 : ℝ) * (K : ℝ) ^ 4 +
        68 * 144 * (69315 / 100000 : ℝ) * (K : ℝ) ^ 4 +
        ((33 * (K : ℝ) ^ 2 + 288 * (K : ℝ)) * ((59 / 5 : ℝ) * (K : ℝ) ^ 2) -
          (147 / 100 : ℝ) *
            (((288 * (K : ℝ) ^ 2 - 288 * (K : ℝ)) ^ 2 - (140 * (K : ℝ) ^ 2) ^ 2) / 2)) =
        (K : ℝ) ^ 3 * (-(33357264 / 10000 : ℝ) * (K : ℝ) + (12541536 / 100 : ℝ)) -
          (607642128 / 10000 : ℝ) * (K : ℝ) ^ 2 := by
      ring
    rw [hpoly]
    have hK3 : (44 : ℝ) ^ 3 ≤ (K : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hKR 3
    have hlin : -(33357264 / 10000 : ℝ) * (K : ℝ) + (12541536 / 100 : ℝ) ≤ -1 := by linarith
    nlinarith [sq_nonneg (K : ℝ)]
  exact lt_of_le_of_lt (le_trans h12345 (Real.exp_le_exp.mpr hexp_neg1)) exp_neg_one_lt_half

/-- Perturbation Family 1 determinant bound: `U_pert * Λ < 1 / 2` whenever `0 < Λ < exp(-43500 * K^4)`. -/
private theorem family1_upert_lt_half {K k : ℕ} {Λ : ℝ}
    (hK44 : 44 ≤ K) (h2_le_k : 2 ^ (K - 1) ≤ k) (hk_lt : k < 2 ^ K)
    (hΛ_pos : 0 < Λ) (hΛ_lt : Λ < Real.exp (-(43500 : ℝ) * (K : ℝ) ^ 4)) :
    let L := 288 * K
    let M := K * L
    let S₀ := 20 * K
    let X : ℝ := ((68 * K : ℕ) : ℝ)
    (M : ℝ) * Real.sqrt (M : ℝ) ^ M *
      ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
      Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
      (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) * Λ) < 1 / 2 := by
  intro L M S₀ X
  have hk_pos : 0 < k := lt_of_lt_of_le (Nat.two_pow_pos _) h2_le_k
  have hKR : (44 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK44
  have hM_eq_R : (M : ℝ) = 288 * (K : ℝ) ^ 2 := by dsimp only [M, L]; push_cast; ring
  have hX_eq_R : X = 68 * (K : ℝ) := by dsimp only [X]; push_cast; rfl
  have hk_le_exp : (k : ℝ) ≤ Real.exp ((69315 / 100000 : ℝ) * (K : ℝ)) := by
    have hk_le_2K : (k : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast le_of_lt hk_lt
    have h2K : (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2K] at hk_le_2K
    exact le_trans hk_le_2K (Real.exp_le_exp.mpr (by nlinarith [log2_lt_69315]))
  have hM_le_exp : (M : ℝ) ≤ Real.exp ((31 / 100 : ℝ) * (K : ℝ)) := by
    rw [hM_eq_R]; exact bound_288K2_le_exp K hK44
  have hMKS_le_1 : (M : ℝ) * (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ)) ≤ 1 := by
    have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hrew : (M : ℝ) * (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ)) =
        ((M * (K - 1) * S₀ : ℕ) : ℝ) / (k : ℝ) := by push_cast; ring
    rw [hrew, div_le_one hkR_pos]
    have hpoly4 := poly4_le_two_pow_sub_one K hK44
    have hnat : M * (K - 1) * S₀ ≤ k := by
      have h1 : M * (K - 1) * S₀ ≤ 5760 * K ^ 4 := by
        dsimp only [M, L, S₀]
        have hsub : K * (288 * K) * (K - 1) ≤ K * (288 * K) * K :=
          Nat.mul_le_mul_left _ (Nat.sub_le K 1)
        have hmul := Nat.mul_le_mul_right (20 * K) hsub
        have heq : K * (288 * K) * K * (20 * K) = 5760 * K ^ 4 := by ring
        omega
      have h2 : 5760 * K ^ 4 ≤ 2 ^ (K - 1) := by omega
      exact le_trans h1 (le_trans h2 h2_le_k)
    exact_mod_cast hnat
  have hsqrt_le : Real.sqrt (M : ℝ) ^ M ≤ Real.exp (288 * (31 / 100 : ℝ) * (K : ℝ) ^ 3) := by
    have h1M : (1 : ℝ) ≤ (M : ℝ) := by
      have : 1 ≤ M := by dsimp only [M, L]; nlinarith
      exact_mod_cast this
    have hsq : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
      calc
        Real.sqrt (M : ℝ) ≤ Real.sqrt ((M : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (M : ℝ) := Real.sqrt_sq (by linarith)
    have h1 : Real.sqrt (M : ℝ) ^ M ≤ (Real.exp ((31 / 100 : ℝ) * (K : ℝ))) ^ M :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_trans hsq hM_le_exp) M
    rw [← Real.exp_nat_mul] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    rw [hM_eq_R]; ring_nf; exact le_rfl
  have hkX2_le : ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) ≤
      Real.exp (41472 * (87515 / 100000 : ℝ) * (K : ℝ) ^ 4) := by
    have hbase : (k : ℝ) * X / 2 ≤ Real.exp ((87515 / 100000 : ℝ) * (K : ℝ)) := by
      have hhalf : (k : ℝ) * X / 2 ≤ (k : ℝ) * ((68 : ℝ) * (K : ℝ)) := by
        rw [hX_eq_R]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hmul := mul_le_mul hk_le_exp (bound_68K_le_exp K hK44)
        (by positivity) (le_of_lt (Real.exp_pos _))
      rw [← Real.exp_add] at hmul
      exact le_trans hhalf (le_trans hmul (Real.exp_le_exp.mpr (by ring_nf; exact le_rfl)))
    have h1 := pow_le_pow_left₀ (by positivity) hbase (K * (L * (L - 1) / 2))
    rw [← Real.exp_nat_mul] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have h2 := mul_le_mul_of_nonneg_right (family1_chooseL_le K)
      (by positivity : 0 ≤ (87515 / 100000 : ℝ) * (K : ℝ))
    linarith
  have hrearr :
      (M : ℝ) * Real.sqrt (M : ℝ) ^ M *
        ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) *
        (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ) * Λ) =
      ((M : ℝ) * (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ))) *
        (Real.sqrt (M : ℝ) ^ M *
          ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
          Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) * Λ) := by
    ring
  rw [hrearr]
  have hcore_nn :
      0 ≤ Real.sqrt (M : ℝ) ^ M *
        ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) * Λ := by
    have h1 : 0 ≤ Real.sqrt (M : ℝ) ^ M := pow_nonneg (Real.sqrt_nonneg _) _
    have h2 : 0 ≤ ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) := by
      apply pow_nonneg; dsimp only [X]; positivity
    have h3 : 0 ≤ Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) :=
      le_of_lt (Real.exp_pos _)
    exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) (le_of_lt hΛ_pos)
  have hdrop :
      ((M : ℝ) * (((K - 1 : ℕ) : ℝ) * (S₀ : ℝ) / (k : ℝ))) *
        (Real.sqrt (M : ℝ) ^ M *
          ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
          Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) * Λ) ≤
      Real.sqrt (M : ℝ) ^ M *
        ((k : ℝ) * X / 2) ^ (K * (L * (L - 1) / 2)) *
        Real.exp (X * Real.log 2 * (L * (K * (K - 1) / 2) : ℕ)) * Λ := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hMKS_le_1 hcore_nn
  have h12 := mul_le_mul hsqrt_le hkX2_le
    (pow_nonneg (by dsimp only [X]; positivity) _) (le_of_lt (Real.exp_pos _))
  have h123 := mul_le_mul h12 (family1_exp_copy_le K)
    (le_of_lt (Real.exp_pos _)) (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
  have h1234 := mul_le_mul h123 (le_of_lt hΛ_lt) (le_of_lt hΛ_pos)
    (mul_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
      (le_of_lt (Real.exp_pos _)))
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add] at h1234
  have hexp_neg1 :
      288 * (31 / 100 : ℝ) * (K : ℝ) ^ 3 +
      41472 * (87515 / 100000 : ℝ) * (K : ℝ) ^ 4 +
      68 * 144 * (69315 / 100000 : ℝ) * (K : ℝ) ^ 4 +
      -(43500 : ℝ) * (K : ℝ) ^ 4 ≤ -1 := by
    have hpoly :
        288 * (31 / 100 : ℝ) * (K : ℝ) ^ 3 +
        41472 * (87515 / 100000 : ℝ) * (K : ℝ) ^ 4 +
        68 * 144 * (69315 / 100000 : ℝ) * (K : ℝ) ^ 4 +
        -(43500 : ℝ) * (K : ℝ) ^ 4 =
        (K : ℝ) ^ 3 * (-(4184544 / 10000 : ℝ) * (K : ℝ) + (8928 / 100 : ℝ)) := by
      ring
    rw [hpoly]
    have hK3 : (44 : ℝ) ^ 3 ≤ (K : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hKR 3
    have hlin : -(4184544 / 10000 : ℝ) * (K : ℝ) + (8928 / 100 : ℝ) ≤ -1 := by linarith
    nlinarith
  exact lt_of_le_of_lt (le_trans hdrop (le_trans h1234 (Real.exp_le_exp.mpr hexp_neg1)))
    exp_neg_one_lt_half

/-- **Effective Real-Variable Schneider–Rolle–Resultant Lower Bound (`k ≥ 2 ^ 43`, coprime)**:
for all `k ≥ 2 ^ 43` and `S` with `3 ^ k < 2 ^ S` and `Nat.Coprime S k`,
`Real.exp (-43500 * (Nat.log2 k + 1) ^ 4) ≤ S * Real.log 2 - k * Real.log 3`. -/
theorem linear_form_log2_log3_effective {k S : ℕ}
    (hk : 2 ^ 43 ≤ k) (hpow : 3 ^ k < 2 ^ S) (hcop : Nat.Coprime S k) :
    Real.exp (-(43500 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) ≤
      (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
  by_contra hlt
  push Not at hlt
  set K : ℕ := Nat.log2 k + 1
  set L : ℕ := 288 * K
  set R : ℕ := 36 * K
  set S₀ : ℕ := 20 * K
  set R₁ : ℕ := 32 * K
  set R₂ : ℕ := 4 * K + 1
  set S₁ : ℕ := 18 * K
  set S₂ : ℕ := 2 * K + 1
  set M : ℕ := K * L
  set X : ℝ := ((68 * K : ℕ) : ℝ)
  set Λ : ℝ := (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3
  -- Basic dyadic properties of `K = Nat.log2 k + 1`.
  have hk_pos : 0 < k := by positivity
  have hk_ge2 : 2 ≤ k := by omega
  have h2_le_k : 2 ^ (K - 1) ≤ k := by
    have h := Nat.log2_self_le (by omega : k ≠ 0)
    simpa [K] using h
  have hk_lt_2K : k < 2 ^ K := Nat.lt_log2_self
  have hK44 : 44 ≤ K := by
    have hlt2 : 2 ^ 43 < 2 ^ K := lt_of_le_of_lt hk hk_lt_2K
    have h43_lt : 43 < K := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2
    omega
  have hpoly4 := poly4_le_two_pow_sub_one K hK44
  have hS_pos : 1 ≤ S := by
    by_contra hS0
    have : S = 0 := by omega
    subst this
    have : 3 ^ 1 ≤ 3 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hS₀_le_k : S₀ ≤ k := by
    have hK2 : K ≤ K ^ 2 := by nlinarith
    have hK4 : K ^ 2 ≤ K ^ 4 := by nlinarith
    have h1 : 69314 * S₀ ≤ 69314 * 2 ^ (K - 1) := by
      dsimp only [S₀]; nlinarith
    have h2 : S₀ ≤ 2 ^ (K - 1) := by omega
    exact le_trans h2 h2_le_k
  have hS₁_le_k : S₁ ≤ k := by omega
  have hS₂_le_k : S₂ ≤ k := by omega
  -- Step 1 (ZeroEstimate): obtain injective grid selection `sel` with `1 ≤ |det A|`.
  obtain ⟨sel, hsel_inj, hdet_ge1⟩ :=
    schneider_exists_real_det_ge_one (k := k) (S := S) (K := K) (L := L)
      (R := R) (S₀ := S₀) (R₁ := R₁) (R₂ := R₂) (S₁ := S₁) (S₂ := S₂)
      hk_ge2 hS_pos hcop (by omega) (by dsimp only [L]; omega)
      (by dsimp only [R₁, R₂, R]; omega)
      (by dsimp only [S₁, S₂, S₀]; omega)
      (by dsimp only [L, R₁, S₁]; nlinarith)
      (by
        dsimp only [L, R₂, S₂]
        rw [max_eq_left (by omega)]
        nlinarith)
      hS₁_le_k hS₂_le_k
  -- Identify the cast integer determinant with `schneiderRealMatrix`.
  let pts : Fin M → ℕ × ℕ := fun i => ((sel i).1.1, (sel i).2.1)
  have hdet_match :
      ((Matrix.det (fun i j : Fin (K * L) =>
        schneiderMatrix k S K L R S₀ (sel i) j) : ℤ) : ℝ) =
      (schneiderRealMatrix k S K L pts).det := by
    have hmap := RingHom.map_det (Int.castRingHom ℝ)
      (fun i j : Fin (K * L) => schneiderMatrix k S K L R S₀ (sel i) j)
    change (Int.castRingHom ℝ) _ = _
    rw [hmap]
    congr 1
    ext i j
    change ((schneiderMatrix k S K L R S₀ (sel i) j : ℤ) : ℝ) =
      schneiderRealMatrix k S K L pts i j
    simp only [schneiderMatrix, gridX, gridY, schneiderRealMatrix, Matrix.of_apply, pts]
    have hp1 : (finProdFinEquiv.symm j).1.1 = j.1 / L := rfl
    have hp2 : (finProdFinEquiv.symm j).2.1 = j.1 % L := rfl
    rw [hp1, hp2]
    push_cast
    rfl
  rw [hdet_match] at hdet_ge1
  -- Step 2: verify hypotheses of `schneider_det_abs_le`.
  have hΛ_pos : 0 < Λ := real_log_sub_pos_of_pow_lt hpow
  have hΛ_lt1 : Λ < 1 := by
    have hK4_pos : (0 : ℝ) < (K : ℝ) ^ 4 := by
      have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hexp_lt1 : Real.exp (-(43500 : ℝ) * (K : ℝ) ^ 4) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    exact lt_trans hlt hexp_lt1
  have hSk_le : (S : ℝ) / (k : ℝ) ≤ 8 / 5 := by
    have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hkR_ge : (1000 : ℝ) ≤ (k : ℝ) := by
      have : 1000 ≤ k := by omega
      exact_mod_cast this
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_le_iff₀ hkR_pos]
    have h1 : (S : ℝ) * Real.log 2 < (k : ℝ) * Real.log 3 + 1 := by linarith
    have h2 : (k : ℝ) * Real.log 3 + 1 < (k : ℝ) * (109862 / 100000 : ℝ) + (k : ℝ) / 1000 := by
      nlinarith [log3_lt_109862]
    have h3 : (8 / 5 : ℝ) * (k : ℝ) * (69314 / 100000 : ℝ) < (8 / 5 : ℝ) * (k : ℝ) * Real.log 2 := by
      nlinarith [log2_gt_69314]
    have h4 : (k : ℝ) * (109862 / 100000 : ℝ) + (k : ℝ) / 1000 ≤
        (8 / 5 : ℝ) * (k : ℝ) * (69314 / 100000 : ℝ) := by nlinarith
    have h5 : (S : ℝ) * Real.log 2 < (8 / 5 : ℝ) * (k : ℝ) * Real.log 2 := by linarith
    nlinarith
  have hS₀_pts : ∀ i : Fin (K * L), (pts i).2 ≤ S₀ := fun i => le_of_lt (sel i).2.2
  have ht_inj : Function.Injective (fun i : Fin (K * L) =>
      ((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) - X / 2) := by
    intro i₁ i₂ heq
    have hkR_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_R : ((pts i₁).1 : ℝ) * (k : ℝ) + ((pts i₁).2 : ℝ) * (S : ℝ) =
        ((pts i₂).1 : ℝ) * (k : ℝ) + ((pts i₂).2 : ℝ) * (S : ℝ) := by
      have h1 : ((pts i₁).1 : ℝ) + ((pts i₁).2 : ℝ) * (S : ℝ) / (k : ℝ) =
          ((pts i₂).1 : ℝ) + ((pts i₂).2 : ℝ) * (S : ℝ) / (k : ℝ) := by linarith
      have h2 := congrArg (fun z => z * (k : ℝ)) h1
      field_simp [hkR_ne] at h2
      linarith
    have hgrid_eq : gridX k S (sel i₁) = gridX k S (sel i₂) := by
      have hcast : ((gridX k S (sel i₁) : ℤ) : ℝ) = ((gridX k S (sel i₂) : ℤ) : ℝ) := by
        simp only [gridX, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        exact hsum_R
      exact Int.cast_injective hcast
    exact hsel_inj (gridX_injective hk_ge2 hcop hS₀_le_k (congrArg (Int.cast : ℤ → ℚ) hgrid_eq))
  have ht_bnd : ∀ i : Fin (K * L),
      |((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) - X / 2| ≤ X / 2 := by
    intro i
    have hr_nn : (0 : ℝ) ≤ ((pts i).1 : ℝ) := Nat.cast_nonneg _
    have hs_nn : (0 : ℝ) ≤ ((pts i).2 : ℝ) := Nat.cast_nonneg _
    have hr_le : ((pts i).1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_of_lt (sel i).1.2
    have hs_le : ((pts i).2 : ℝ) ≤ (S₀ : ℝ) := by exact_mod_cast le_of_lt (sel i).2.2
    have hsum_nn : 0 ≤ ((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) := by positivity
    have hsum_le_X : ((pts i).1 : ℝ) + ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) ≤ X := by
      have hprod : ((pts i).2 : ℝ) * ((S : ℝ) / (k : ℝ)) ≤ (S₀ : ℝ) * (8 / 5 : ℝ) :=
        mul_le_mul hs_le hSk_le (by positivity) (by positivity)
      have hX_eq : X = (R : ℝ) + (S₀ : ℝ) * (8 / 5 : ℝ) := by
        dsimp only [X, R, S₀]; push_cast; ring
      have hrew : ((pts i).2 : ℝ) * (S : ℝ) / (k : ℝ) = ((pts i).2 : ℝ) * ((S : ℝ) / (k : ℝ)) := by
        ring
      linarith
    rw [abs_le]
    constructor <;> linarith
  have hX_pos : 0 < X := by dsimp only [X]; positivity
  have hmain := schneider_det_abs_le hk_pos (by omega : 1 ≤ K) (by dsimp only [L]; omega : 1 ≤ L)
    hX_pos (le_of_lt hΛ_pos) pts hS₀_pts ht_inj ht_bnd
  have hU0_lt_half := family1_u0_lt_half hK44 hk_lt_2K
  have hUpert_lt_half := family1_upert_lt_half hK44 h2_le_k hk_lt_2K hΛ_pos hlt
  -- Contradiction: `1 ≤ |det A| ≤ U₀ + U_pert * Λ < 1 / 2 + 1 / 2 = 1`!
  linarith

/-- **Coprime Tail Bound (`2 ^ (-(k : ℝ) / 30) ≤ S * Real.log 2 - k * Real.log 3` for `k ≥ 2 ^ 43`)**:
direct consequence of `linear_form_log2_log3_effective` and `poly4_le_two_pow_sub_one`. -/
theorem linear_form_log2_log3_coprime_tail {k S : ℕ}
    (hk : 2 ^ 43 ≤ k) (hpow : 3 ^ k < 2 ^ S) (hcop : Nat.Coprime S k) :
    (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
  have heff := linear_form_log2_log3_effective hk hpow hcop
  set K : ℕ := Nat.log2 k + 1
  have h2_le_k : 2 ^ (K - 1) ≤ k := by
    simpa [K] using Nat.log2_self_le (by omega : k ≠ 0)
  have hk_lt_2K : k < 2 ^ K := Nat.lt_log2_self
  have hK44 : 44 ≤ K := by
    have hlt2 : 2 ^ 43 < 2 ^ K := lt_of_le_of_lt hk hk_lt_2K
    have h43_lt : 43 < K := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2
    omega
  have hpoly4 := poly4_le_two_pow_sub_one K hK44
  have hcomp : (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ Real.exp (-(43500 : ℝ) * (K : ℝ) ^ 4) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hnat_R : ((30 * 100000 * 43500 * K ^ 4 : ℕ) : ℝ) ≤ ((69314 * 2 ^ (K - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hpoly4
    push_cast at hnat_R
    have h2k_R : ((2 : ℝ) ^ (K - 1)) ≤ (k : ℝ) := by exact_mod_cast h2_le_k
    have hlog2 := log2_gt_69314
    nlinarith
  exact le_trans hcomp heff

end EffectiveLinearForm

/-!
## 2. Unconditional All-`k` Linear Form Lower Bounds
-/

section UnconditionalLinearForms

/-- **Unconditional Linear Form Lower Bound (`k ≥ 971`, no coprimality)**:
for every `971 ≤ k` and `S` with `3 ^ k < 2 ^ S`,
`(2 : ℝ) ^ (-(k : ℝ) / 30) ≤ S * Real.log 2 - k * Real.log 3`. -/
theorem linear_form_log2_log3_unconditional {k S : ℕ}
    (hk : 971 ≤ k) (hpow : 3 ^ k < 2 ^ S) :
    (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 :=
  real_rpow_div30_of_coprime_tail (k₀ := 2 ^ 43) (by decide)
    (fun _ _ hk' hpow' hcop' => linear_form_log2_log3_coprime_tail hk' hpow' hcop')
    k S hk hpow

private theorem nat_log2_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    Nat.log2 a ≤ Nat.log2 b := by
  have h1 : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le (by omega)
  have h2 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
  have hlt : 2 ^ Nat.log2 a < 2 ^ (Nat.log2 b + 1) := lt_of_le_of_lt (le_trans h1 hab) h2
  have hlt_exp : Nat.log2 a < Nat.log2 b + 1 :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
  omega

/-- Pure-`ℕ` finite-range domination: for all `1 ≤ t ≤ 43`,
`69315 * 2 ^ t ≤ 30 * 100000 * 60000 * t ^ 4`. -/
private theorem exp_le_baker_small_t :
    ∀ t : ℕ, 1 ≤ t → t ≤ 43 → 69315 * 2 ^ t ≤ 30 * 100000 * 60000 * t ^ 4 := by
  intro t ht1 ht43
  have ht_cases : t ≤ 6 ∨ 7 ≤ t := by omega
  rcases ht_cases with hsmall | hlarge
  · interval_cases t <;> norm_num
  · -- For `7 ≤ t ≤ 43`, `2 ^ t / t ^ 4` is increasing (`(t+1)^4 ≤ 2 * t^4`), so compare to `t = 43`!
    suffices hstep : ∀ d : ℕ, 7 ≤ 43 - d →
        69315 * 2 ^ (43 - d) ≤ 30 * 100000 * 60000 * (43 - d) ^ 4 by
      have := hstep (43 - t) (by omega)
      rwa [Nat.sub_sub_self ht43] at this
    intro d
    induction d with
    | zero => intro _; norm_num
    | succ d ih =>
      intro h7
      have hm : 7 ≤ 43 - d := by omega
      have ih' := ih hm
      set m := 43 - (d + 1)
      have hm_eq : 43 - d = m + 1 := by omega
      rw [hm_eq] at ih'
      have hpow4 : (m + 1) ^ 4 ≤ 2 * m ^ 4 := by
        have hm7 : 7 ≤ m := h7
        have hm2 : 7 * m ≤ m ^ 2 := by nlinarith
        have hm3 : 7 * m ^ 2 ≤ m ^ 3 := by nlinarith
        nlinarith
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
      rw [h2] at ih'
      have hmul : 2 * (69315 * 2 ^ m) ≤ 2 * (30 * 100000 * 60000 * m ^ 4) := by
        calc
          2 * (69315 * 2 ^ m) = 69315 * (2 * 2 ^ m) := by ring
          _ ≤ 30 * 100000 * 60000 * (m + 1) ^ 4 := ih'
          _ ≤ 30 * 100000 * 60000 * (2 * m ^ 4) := Nat.mul_le_mul_left _ hpow4
          _ = 2 * (30 * 100000 * 60000 * m ^ 4) := by ring
      omega

/-- **Unconditional All-`k ≥ 1` Baker-Type Linear Form Lower Bound (Zero Threshold, No Coprimality)**:
for EVERY `1 ≤ k` and `S` with `3 ^ k < 2 ^ S`,
`Real.exp (-60000 * (Nat.log2 k + 1) ^ 4) ≤ S * Real.log 2 - k * Real.log 3`. -/
theorem linear_form_log2_log3_baker_unconditional {k S : ℕ}
    (hk : 1 ≤ k) (hpow : 3 ^ k < 2 ^ S) :
    Real.exp (-(60000 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) ≤
      (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
  set d := Nat.gcd S k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right S (by omega)
  set S' := S / d
  set k' := k / d
  have hS_eq : S = d * S' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left S k)).symm
  have hk_eq : k = d * k' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right S k)).symm
  have hcop : Nat.Coprime S' k' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hk'_pos : 0 < k' := Nat.pos_of_mul_pos_left (hk_eq ▸ (by omega : 0 < k))
  have hk'_le : k' ≤ k := by rw [hk_eq]; exact Nat.le_mul_of_pos_left k' hd_pos
  have hpow' : 3 ^ k' < 2 ^ S' := by
    by_contra hle
    push Not at hle
    have hd_le : (2 ^ S') ^ d ≤ (3 ^ k') ^ d := Nat.pow_le_pow_left hle d
    rw [← pow_mul, ← pow_mul, mul_comm S' d, mul_comm k' d, ← hS_eq, ← hk_eq] at hd_le
    omega
  have hscale : (S' : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3 ≤
      (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    have hpos' := real_log_sub_pos_of_pow_lt hpow'
    have hfactor : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 =
        (d : ℝ) * ((S' : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3) := by
      have hSR : (S : ℝ) = (d : ℝ) * (S' : ℝ) := by exact_mod_cast hS_eq
      have hkR : (k : ℝ) = (d : ℝ) * (k' : ℝ) := by exact_mod_cast hk_eq
      rw [hSR, hkR]; ring
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    rw [hfactor]; nlinarith
  have hlog_mono : ((Nat.log2 k' + 1 : ℕ) : ℝ) ≤ ((Nat.log2 k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (nat_log2_mono hk'_pos hk'_le) 1
  have hmono_exp :
      Real.exp (-(60000 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) ≤
        Real.exp (-(60000 : ℝ) * ((Nat.log2 k' + 1 : ℕ) : ℝ) ^ 4) := by
    apply Real.exp_le_exp.mpr
    have hpow4 : ((Nat.log2 k' + 1 : ℕ) : ℝ) ^ 4 ≤ ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hlog_mono 4
    linarith
  refine le_trans hmono_exp (le_trans ?_ hscale)
  by_cases h16266 : k' < 16266
  · have hgap := cf_gap_gt_inv_two_pow_30_of_lt_16266 hk'_pos h16266 hpow'
    have hexp_le : Real.exp (-(60000 : ℝ) * ((Nat.log2 k' + 1 : ℕ) : ℝ) ^ 4) ≤
        1 / (2 : ℝ) ^ 30 := by
      have h1_le : (1 : ℝ) ≤ ((Nat.log2 k' + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos (Nat.log2 k')
      have h1_pow4 : (1 : ℝ) ≤ ((Nat.log2 k' + 1 : ℕ) : ℝ) ^ 4 :=
        one_le_pow₀ h1_le
      have h2_30 : (1 : ℝ) / (2 : ℝ) ^ 30 = Real.exp (-(30 : ℝ) * Real.log 2) := by
        rw [neg_mul, Real.exp_neg, ← one_div]
        congr 1
        have h30 : (30 : ℝ) = ((30 : ℕ) : ℝ) := by norm_num
        rw [h30, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h2_30]
      apply Real.exp_le_exp.mpr
      have hlog2 := log2_lt_69315
      nlinarith
    exact le_trans hexp_le (le_of_lt hgap)
  · by_cases h43 : k' < 2 ^ 43
    · have hge' := linear_form_log2_log3_unconditional (by omega : 971 ≤ k') hpow'
      set t : ℕ := Nat.log2 k' + 1
      have ht1 : 1 ≤ t := Nat.succ_pos _
      have ht43 : t ≤ 43 := by
        have h1 : 2 ^ Nat.log2 k' ≤ k' := Nat.log2_self_le (by omega)
        have hlt : 2 ^ Nat.log2 k' < 2 ^ 43 := lt_of_le_of_lt h1 h43
        have : Nat.log2 k' < 43 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
        omega
      have hdom := exp_le_baker_small_t t ht1 ht43
      have hcomp : Real.exp (-(60000 : ℝ) * (t : ℝ) ^ 4) ≤ (2 : ℝ) ^ (-(k' : ℝ) / 30) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        apply Real.exp_le_exp.mpr
        have hk'_lt : (k' : ℝ) ≤ (2 : ℝ) ^ t := by
          exact_mod_cast le_of_lt (Nat.lt_log2_self (n := k'))
        have hdom_R : ((69315 * 2 ^ t : ℕ) : ℝ) ≤ ((30 * 100000 * 60000 * t ^ 4 : ℕ) : ℝ) :=
          Nat.cast_le.mpr hdom
        push_cast at hdom_R
        have hlog2 := log2_lt_69315
        nlinarith [Nat.cast_nonneg (α := ℝ) k']
      exact le_trans hcomp hge'
    · have heff := linear_form_log2_log3_effective (by omega : 2 ^ 43 ≤ k') hpow' hcop
      refine le_trans ?_ heff
      apply Real.exp_le_exp.mpr
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.log2 k' + 1)) 4]

/-- **Proved `SubexpLogBoundNat 971` (Zero Hypotheses)**:
for every `971 ≤ k` and `S` with `3 ^ k < 2 ^ S`, `3 ^ k < 2 ^ (k / 2) * (2 ^ S - 3 ^ k)`. -/
theorem subexpLogBoundNat_proved : SubexpLogBoundNat 971 :=
  subexp_nat_div2_of_tail (k₀ := 971) (by decide)
    (fun _ _ hk hpow => linear_form_log2_log3_unconditional hk hpow)

/-- **Unconditional Pure-`ℕ` Sub-Exponential Bound (`k / 29`, `k ≥ 971`)**:
for every `971 ≤ k` and `S` with `3 ^ k < 2 ^ S`, `3 ^ k < 2 ^ (k / 29) * (2 ^ S - 3 ^ k)`. -/
theorem subexp_nat_div29_unconditional {k S : ℕ}
    (hk : 971 ≤ k) (hpow : 3 ^ k < 2 ^ S) :
    3 ^ k < 2 ^ (k / 29) * (2 ^ S - 3 ^ k) :=
  subexp_nat_div29_of_tail (k₀ := 971) (by decide)
    (fun _ _ hk' hpow' => linear_form_log2_log3_unconditional hk' hpow')
    k S hk hpow

end UnconditionalLinearForms

/-!
## 3. Unconditional Landmark Collatz Cycle Theorems
-/

section UnconditionalCycleTheorems

/-- **Steiner's Theorem (1977) — 100% Unconditional**:
the unique positive Steiner 1-cycle (circuit) of the `3n + 1` map is the trivial cycle
`(n₀, m, ℓ) = (1, 1, 1)` (`1 → 4 → 2 → 1`). -/
theorem steiner_theorem_unconditional {n₀ m ℓ : ℕ}
    (hcyc : IsSteinerOneCycle n₀ m ℓ) : n₀ = 1 ∧ m = 1 ∧ ℓ = 1 :=
  steiner_theorem_of_real_tail (k₀ := 971) (by decide)
    (fun _ _ hk hpow => linear_form_log2_log3_unconditional hk hpow) hcyc

/-- **All `m`-Spaced Sturmian Syracuse Cycles (All `m ≥ 1`) — 100% Unconditional**:
no positive `m`-spaced Sturmian Syracuse cycle exists for any spacing `m ≥ 1`. -/
theorem no_mSpaced_sturmian_cycle_unconditional {n₀ k b m t d : ℕ}
    (hcyc : IsMSpacedSturmianCycle n₀ k b m t d) : False :=
  no_mSpaced_cycle_of_real_tail (k₀ := 971) (by decide)
    (fun _ _ hk hpow => linear_form_log2_log3_unconditional hk hpow) hcyc

/-- **Simons (2005) No-2-Cycles Theorem — 100% Unconditional**:
no nontrivial Collatz 2-cycle (`1 < C.x 0`) exists. -/
theorem no_nontrivial_twoCycle_unconditional (C : MCycle 2) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_nontrivial_twoCycle_of_real_tail (k₀ := 971) (by decide)
    (fun _ _ hk hpow => linear_form_log2_log3_unconditional hk hpow) C hnt

/-- **Simons–de Weger (2005) No-3-Cycles Theorem — 100% Unconditional**:
no nontrivial Collatz 3-cycle (`1 < C.x 0`) exists. -/
theorem no_nontrivial_threeCycle_unconditional (C : MCycle 3) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_nontrivial_threeCycle_of_real_tail (k₀ := 971) (by decide)
    (fun _ _ hk hpow => linear_form_log2_log3_unconditional hk hpow) C hnt

/-- **Simons–de Weger (2005) No-4-Cycles Theorem — 100% Unconditional**:
no nontrivial Collatz 4-cycle (`1 < C.x 0`) exists. -/
theorem no_nontrivial_fourCycle_unconditional (C : MCycle 4) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_nontrivial_fourCycle_of_real_tail (k₀ := 971) (by decide)
    (fun _ _ hk hpow => linear_form_log2_log3_unconditional hk hpow) C hnt

/-- **Simons–de Weger (2005) No-5-Cycles Theorem — 100% Unconditional**:
no nontrivial Collatz 5-cycle (`1 < C.x 0`) exists. -/
theorem no_nontrivial_fiveCycle_unconditional (C : MCycle 5) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_nontrivial_fiveCycle_of_real_tail (k₀ := 971) (by decide)
    (fun _ _ hk hpow => linear_form_log2_log3_unconditional hk hpow) C hnt

/-- **Simons–de Weger (2005) No-6-Cycles Theorem — 100% Unconditional**:
no nontrivial Collatz 6-cycle (`1 < C.x 0`) exists. -/
theorem no_nontrivial_sixCycle_unconditional (C : MCycle 6) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  no_nontrivial_sixCycle_of_real_tail (k₀ := 971) (by decide)
    (fun _ _ hk hpow => linear_form_log2_log3_unconditional hk hpow) C hnt

/-- **Unified Simons–de Weger (`2 ≤ m ≤ 6`) Theorem — 100% Unconditional**:
no nontrivial Collatz `m`-cycle (`1 < C.x 0`) exists for any `2 ≤ m ≤ 6`. -/
theorem no_nontrivial_mCycle_le_six_unconditional {m : ℕ}
    (hm2 : 2 ≤ m) (hm6 : m ≤ 6) (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) : False := by
  have hm_cases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl
  · exact no_nontrivial_twoCycle_unconditional C hnt
  · exact no_nontrivial_threeCycle_unconditional C hnt
  · exact no_nontrivial_fourCycle_unconditional C hnt
  · exact no_nontrivial_fiveCycle_unconditional C hnt
  · exact no_nontrivial_sixCycle_unconditional C hnt

end UnconditionalCycleTheorems

end
