module

public import Collatz.StoppingTimeEquality
public import Collatz.RhinLog23
public import Collatz.Terras
public import Collatz.LogDensity
public import Collatz.Log23CF

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Stopping-Time Equality, Power-Saving Exceptional Sets (`X^{19/20}`),
# Exact Terras Limiting Distribution of Real `σ(n)`, and Sharp `σ_c(n) ≤ 1538`

This module upgrades the stopping-time theory of `Collatz/StoppingTimeEquality.lean` along four
unconditional axes using strictly standard Lean foundations (`propext`, `Classical.choice`,
`Quot.sound`) and default compiler limits:

1. **Sharp Minimal-Stopping `compConst` Bound & Polynomial Criterion (from `RhinLog23`)**:
   - `three_mul_compConst_le_of_coeffStoppingTime`: at the first coefficient-stopping time
     `k = coeffStoppingTime n` (`m = compOddCount k n`), minimality `2^j ≤ 3^{m_j}` for all
     `j < k` eliminates the exponential `2^k` factor completely, yielding the exact linear-in-`m`
     bound `3 * compConst k n ≤ m * 3^m`.
   - `stoppingTime_eq_of_compOddCount_poly_le` / `stoppingTime_eq_of_coeffStoppingTime_poly_le` /
     `exists_poly_criterion_stoppingTime_eq`: combining `3 * compConst k n ≤ m * 3^m` with
     `RhinLog23.two_pow_sub_three_pow_poly_lower` proves `σ(n) = σ_c(n)` whenever
     `σ_c(n) ≤ (1 / 8) * n^(10 / 143)` (upgrading the exponential Baker–Schneider threshold to a
     polynomial threshold).
   - `stoppingTime_eq_iff_coeffStoppingTime_eq_of_ge`: for every fixed `k ≥ 1` and every
     `n ≥ max 2 ((8 * k)^15)`, `(HasFiniteStoppingTime n ∧ stoppingTime n = k) ↔
     (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k)`.

2. **Garner–Lagarias Power-Saving Exceptional-Set Bounds (`X^{19/20}`)**:
   - Using Terras's exact mod-`2^T` bijection (`Collatz/Terras.lean`) and `LogDensity.card_non_coeff_stopping_exp_bound`
     at `s = 1/2` (`(1 + √3)/√2 < 2^(19/20)`, within `0.000044` of the exact Shannon entropy
     `H_2(log 2 / log 3) ≈ 0.949956`):
     * `card_not_hasFiniteCoeffStoppingTime_le`: `≤ 2 * X^(19/20)` for all `X ≥ 2`.
     * `card_stoppingTime_ne_coeffStoppingTime_hybrid_le`: `≤ (8 * Nat.log 2 X)^15 + 2 * X^(19/20)`.
     * `card_stoppingTime_ne_coeffStoppingTime_le`, `card_stoppingTime_ne_or_infinite_le`,
       and `card_not_hasFiniteStoppingTime_le`: `∃ C > 0, ∀ X ≥ 2, ... ≤ C * X^(19/20)`.
     * `hasNatDensityOne_stoppingTime_eq_coeffStoppingTime`,
       `hasNatDensityOne_hasFiniteStoppingTime`, `hasNatDensityOne_stoppingTime_eq_and_finite`.

3. **Exact Terras Limiting Distribution of the Real Stopping Time `σ(n)`**:
   - Defines `terrasStopClasses k`, `terrasDensity k`, and `terrasCumDensity K`.
   - `real_stoppingTime_density_error_le` & `tendsto_real_stoppingTime_density`:
     for EVERY `k : ℕ`, `#{n ∈ Icc 2 X | HasFiniteStoppingTime n ∧ stoppingTime n = k} / X → terrasDensity k`
     with exact `O_k(1 / X)` error rate!
   - `real_stoppingTime_cum_density_error_le` & `tendsto_real_stoppingTime_cum_density`:
     exact `O_K(1 / X)` rate and limit `∑ j ∈ Icc 1 K, terrasDensity j` for `σ(n) ≤ K`.
   - `one_sub_terrasCumDensity_le` & `tendsto_terrasCumDensity_one`:
     `0 ≤ 1 - terrasCumDensity K ≤ rhoHalf ^ K → 0`, proving `terrasCumDensity K → 1`.

4. **Massive Unconditional Finite-`k` Jump (`σ_c(n) ≤ 16` → `σ_c(n) ≤ 1538` for ALL `n ≥ 2`)**:
   - Using the Farey neighbor pair `(485/306, 1054/665)` (`485 * 665 - 1054 * 306 = 1`),
     `Log23CF`, `three_mul_compConst_le_of_coeffStoppingTime`, and
     `stoppingTime_eq_coeffStoppingTime_le_100000`:
     * `stoppingTime_eq_of_compOddCount_le_970`: `σ(n) = σ_c(n)` for ALL `n ≥ 2` with
       `compOddCount (coeffStoppingTime n) n ≤ 970`.
     * `stoppingTime_eq_of_coeffStoppingTime_le_1538`: `σ(n) = σ_c(n)` for ALL `n ≥ 2` with
       `coeffStoppingTime n ≤ 1538` (nearly `100×` stronger than `≤ 16`, hitting the exact sharp
       threshold before the `1539 / 971` convergent, with zero new finite orbit checks!).
-/

@[expose] public section

/-!
## 1. Sharp Minimal-Stopping `compConst` Bound and Polynomial Criterion (`RhinLog23`)
-/

section PolyStoppingCriterion

open scoped Classical

private theorem compOddCount_succ_right_stps (k n : ℕ) :
    compOddCount (k + 1) n = compOddCount k n + if compIter k n % 2 = 0 then 0 else 1 := by
  induction k generalizing n with
  | zero =>
    simp [compOddCount, compIter_zero]
    rfl
  | succ k ih =>
    conv_lhs => rw [compOddCount]
    conv_rhs => rw [compOddCount]
    rw [ih (compStep n), compIter_succ]
    omega

private theorem compConst_succ_right_stps (k n : ℕ) :
    compConst (k + 1) n =
      if compIter k n % 2 = 0 then compConst k n else 3 * compConst k n + 2 ^ k := by
  have haff0 : 2 ^ k * compIter k n = 3 ^ compOddCount k n * n + compConst k n := comp_affine k n
  have haff1 : 2 ^ (k + 1) * compIter (k + 1) n =
      3 ^ compOddCount (k + 1) n * n + compConst (k + 1) n := comp_affine (k + 1) n
  rw [compIter_succ', compOddCount_succ_right_stps] at haff1
  by_cases heven : compIter k n % 2 = 0
  · simp only [heven, ↓reduceIte, add_zero] at haff1 ⊢
    have hstep : 2 * compStep (compIter k n) = compIter k n := by
      rw [compStep_even heven]; omega
    have hmul : 2 ^ (k + 1) * compStep (compIter k n) = 2 ^ k * compIter k n := by
      rw [pow_succ, mul_assoc, hstep]
    omega
  · have hodd : compIter k n % 2 = 1 := by omega
    simp only [heven, ↓reduceIte] at haff1 ⊢
    have hstep : 2 * compStep (compIter k n) = 3 * compIter k n + 1 := by
      rw [compStep_odd hodd]; omega
    have hmul : 2 ^ (k + 1) * compStep (compIter k n) = 3 * (2 ^ k * compIter k n) + 2 ^ k := by
      calc
        2 ^ (k + 1) * compStep (compIter k n)
            = 2 ^ k * (2 * compStep (compIter k n)) := by rw [pow_succ]; ring
        _ = 2 ^ k * (3 * compIter k n + 1) := by rw [hstep]
        _ = 3 * (2 ^ k * compIter k n) + 2 ^ k := by ring
    have h3 : 3 ^ (compOddCount k n + 1) * n = 3 * (3 ^ compOddCount k n * n) := by
      rw [pow_succ]; ring
    omega

private theorem three_mul_compConst_le_of_pre_minimal {k n : ℕ}
    (hpre : ∀ j, 1 ≤ j → j < k → 2 ^ j ≤ 3 ^ compOddCount j n) :
    ∀ j ≤ k, 3 * compConst j n ≤ compOddCount j n * 3 ^ compOddCount j n := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [compConst, compOddCount]
  | succ j ih =>
    intro hjk
    have hj_lt : j < k := by omega
    have hih := ih (by omega)
    rw [compConst_succ_right_stps, compOddCount_succ_right_stps]
    by_cases heven : compIter j n % 2 = 0
    · simp only [heven, ↓reduceIte, add_zero]
      exact hih
    · simp only [heven, ↓reduceIte]
      have h2j_le : 2 ^ j ≤ 3 ^ compOddCount j n := by
        cases j with
        | zero => simp [compOddCount]
        | succ j' => exact hpre (j' + 1) (by omega) hj_lt
      calc
        3 * (3 * compConst j n + 2 ^ j)
            = 3 * (3 * compConst j n) + 3 * 2 ^ j := by ring
        _ ≤ 3 * (compOddCount j n * 3 ^ compOddCount j n) + 3 * 3 ^ compOddCount j n := by
            have h1 := Nat.mul_le_mul_left 3 hih
            have h2 := Nat.mul_le_mul_left 3 h2j_le
            omega
        _ = (compOddCount j n + 1) * (3 * 3 ^ compOddCount j n) := by ring
        _ = (compOddCount j n + 1) * 3 ^ (compOddCount j n + 1) := by rw [pow_succ']

/-- **Sharp Minimal-Stopping `compConst` Bound**:
at the first coefficient-stopping time `k = coeffStoppingTime n` (`m = compOddCount k n`),
minimality `2^j ≤ 3^{m_j}` for all `1 ≤ j < k` yields the exact linear-in-`m` bound
`3 * compConst k n ≤ m * 3^m` (completely eliminating the exponential `2^k` factor!). -/
theorem three_mul_compConst_le_of_coeffStoppingTime {n : ℕ} (hc : HasFiniteCoeffStoppingTime n) :
    3 * compConst (coeffStoppingTime n) n ≤
      compOddCount (coeffStoppingTime n) n * 3 ^ compOddCount (coeffStoppingTime n) n :=
  three_mul_compConst_le_of_pre_minimal
    (fun _ hj1 hjk => pow_two_le_pow_three_of_lt_coeffStoppingTime hc hj1 hjk)
    (coeffStoppingTime n) le_rfl

private theorem inv_eight_rpow_143_10_le :
    ((1 / 8 : ℝ) ^ ((143 : ℝ) / 10)) ≤ 3 * (10 : ℝ) ^ (-13 : ℤ) := by
  have h10 : ((1 / 8 : ℝ) ^ ((143 : ℝ) / 10)) ^ (10 : ℕ) ≤ (3 * (10 : ℝ) ^ (-13 : ℤ)) ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast ((1 / 8 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
    have hexp : ((143 : ℝ) / 10) * (10 : ℕ) = (143 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    have hlhs : (1 / 8 : ℝ) ^ (143 : ℕ) = 1 / ((8 : ℝ) ^ (143 : ℕ)) := by
      rw [div_pow, one_pow]
    have hz10 : ((10 : ℝ) ^ (-13 : ℤ)) ^ (10 : ℕ) = ((10 : ℝ) ^ (130 : ℕ))⁻¹ := by
      rw [← zpow_natCast ((10 : ℝ) ^ (-13 : ℤ)) 10, ← zpow_mul]
      norm_num
    have hrhs : (3 * (10 : ℝ) ^ (-13 : ℤ)) ^ (10 : ℕ) = (3 : ℝ) ^ (10 : ℕ) / ((10 : ℝ) ^ (130 : ℕ)) := by
      rw [mul_pow, hz10, div_eq_mul_inv]
    rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
    have hnat : (10 : ℕ) ^ 130 ≤ 3 ^ 10 * 8 ^ 143 := by norm_num
    have hR : ((10 ^ 130 : ℕ) : ℝ) ≤ ((3 ^ 10 * 8 ^ 143 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hR
    linarith
  have hroot := Real.rpow_le_rpow (by positivity) h10 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 10)
  rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul (by positivity),
      show ((10 : ℕ) : ℝ) * ((1 : ℝ) / 10) = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_natCast _ 10, ← Real.rpow_mul (by positivity),
      show ((10 : ℕ) : ℝ) * ((1 : ℝ) / 10) = 1 by norm_num, Real.rpow_one] at hroot
  exact hroot

/-- **Unconditional Polynomial Stopping-Time Equality Criterion (Odd-Count Form, from `RhinLog23`)**:
for EVERY `n ≥ 2` with `hc : HasFiniteCoeffStoppingTime n`, if
`compOddCount (coeffStoppingTime n) n ≤ (1 / 8) * n^(10 / 143)`, then
`HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`. -/
theorem stoppingTime_eq_of_compOddCount_poly_le {n : ℕ} (hn : 2 ≤ n)
    (hc : HasFiniteCoeffStoppingTime n)
    (hpoly : (compOddCount (coeffStoppingTime n) n : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ ((10 : ℝ) / 143)) :
    HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n := by
  by_cases heven : n % 2 = 0
  · rcases stoppingTime_eq_one_of_even hn heven with ⟨hfin, _, hst, hcst⟩
    exact ⟨hfin, by rw [hst, hcst]⟩
  · have hodd : n % 2 = 1 := by omega
    rw [stoppingTime_eq_coeffStoppingTime_iff hc]
    set k := coeffStoppingTime n
    set m := compOddCount k n
    have hk1 : 1 ≤ k := coeffStoppingTime_pos hc
    have hm1 : 1 ≤ m := compOddCount_pos_of_odd hk1 hodd
    have hpow : 3 ^ m < 2 ^ k := pow_three_lt_pow_two_coeffStoppingTime hc
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    have hrhin := two_pow_sub_three_pow_poly_lower m k hm1 hpow
    have hpow143 : (m : ℝ) ^ ((143 : ℝ) / 10) ≤ 3 * (10 : ℝ) ^ (-13 : ℤ) * (n : ℝ) := by
      have h1 := Real.rpow_le_rpow hm_pos.le hpoly (by norm_num : (0 : ℝ) ≤ (143 : ℝ) / 10)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 8) (by positivity),
          ← Real.rpow_mul hn_pos.le,
          show ((10 : ℝ) / 143) * ((143 : ℝ) / 10) = 1 by norm_num, Real.rpow_one] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right inv_eight_rpow_143_10_le hn_pos.le)
    have hm_split : (m : ℝ) = (m : ℝ) ^ ((143 : ℝ) / 10) * (m : ℝ) ^ (-(133 / 10 : ℝ)) := by
      rw [← Real.rpow_add hm_pos, show (143 : ℝ) / 10 + -(133 / 10 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hconst_le : (compConst k n : ℝ) ≤ ((m : ℝ) / 3) * (3 : ℝ) ^ m := by
      have hnat := three_mul_compConst_le_of_coeffStoppingTime hc
      have hR : (3 : ℝ) * (compConst k n : ℝ) ≤ (m : ℝ) * (3 : ℝ) ^ m := by exact_mod_cast hnat
      linarith
    have hmid : ((m : ℝ) / 3) * (3 : ℝ) ^ m ≤
        (n : ℝ) * ((10 : ℝ) ^ (-13 : ℤ) * (3 : ℝ) ^ m * (m : ℝ) ^ (-(133 / 10 : ℝ))) := by
      have h1 : (m : ℝ) / 3 ≤ (n : ℝ) * ((10 : ℝ) ^ (-13 : ℤ) * (m : ℝ) ^ (-(133 / 10 : ℝ))) := by
        have h2 := mul_le_mul_of_nonneg_right hpow143 (Real.rpow_nonneg hm_pos.le (-(133 / 10 : ℝ)))
        rw [← hm_split] at h2
        linarith
      have h3 := mul_le_mul_of_nonneg_right h1 h3m_pos.le
      linarith
    have hstrict : (compConst k n : ℝ) < (n : ℝ) * ((2 : ℝ) ^ k - (3 : ℝ) ^ m) :=
      lt_of_le_of_lt (le_trans hconst_le hmid) (mul_lt_mul_of_pos_left hrhin hn_pos)
    have hcast : ((n * (2 ^ k - 3 ^ m) : ℕ) : ℝ) = (n : ℝ) * ((2 : ℝ) ^ k - (3 : ℝ) ^ m) := by
      rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hpow)]
      push_cast; rfl
    rw [← hcast] at hstrict
    exact Nat.cast_lt.mp hstrict

/-- **Unconditional Polynomial Stopping-Time Equality Criterion (`σ_c(n) ≤ (1/8) * n^(10/143)`)**:
for EVERY `n ≥ 2` with `hc : HasFiniteCoeffStoppingTime n`, if
`(coeffStoppingTime n : ℝ) ≤ (1 / 8) * (n : ℝ) ^ (10 / 143)`, then
`HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`. -/
theorem stoppingTime_eq_of_coeffStoppingTime_poly_le {n : ℕ} (hn : 2 ≤ n)
    (hc : HasFiniteCoeffStoppingTime n)
    (hpoly : (coeffStoppingTime n : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ ((10 : ℝ) / 143)) :
    HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n := by
  refine stoppingTime_eq_of_compOddCount_poly_le hn hc ?_
  have hmk : (compOddCount (coeffStoppingTime n) n : ℝ) ≤ (coeffStoppingTime n : ℝ) :=
    Nat.cast_le.mpr (compOddCount_le (coeffStoppingTime n) n)
  exact le_trans hmk hpoly

/-- **Existential Polynomial Stopping-Time Equality Criterion**:
there exists `c₀ > 0` (`c₀ = 1/8`) such that for EVERY `n ≥ 2` and `k : ℕ`,
`HasFiniteCoeffStoppingTime n → coeffStoppingTime n = k → k ≤ c₀ * n^(10/143) →
HasFiniteStoppingTime n ∧ stoppingTime n = k`. -/
theorem exists_poly_criterion_stoppingTime_eq :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ,
      HasFiniteCoeffStoppingTime n → coeffStoppingTime n = k →
      (k : ℝ) ≤ c₀ * (n : ℝ) ^ ((10 : ℝ) / 143) →
      HasFiniteStoppingTime n ∧ stoppingTime n = k := by
  refine ⟨(1 : ℝ) / 8, by norm_num, fun n hn k hc hck hpoly => ?_⟩
  have h := stoppingTime_eq_of_coeffStoppingTime_poly_le hn hc (hck.symm ▸ hpoly)
  exact ⟨h.1, h.2.trans hck⟩

private theorem le_inv_eight_rpow_of_pow15_le {k n : ℕ} (hk : 1 ≤ k) (hn : (8 * k) ^ 15 ≤ n) :
    (k : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ ((10 : ℝ) / 143) := by
  have h8k1 : (1 : ℝ) ≤ (8 * k : ℝ) := by exact_mod_cast (by omega : 1 ≤ 8 * k)
  have hn_ge : ((8 * k : ℝ) ^ (15 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow : (8 * k : ℝ) ≤ (n : ℝ) ^ ((10 : ℝ) / 143) := by
    calc
      (8 * k : ℝ) = (8 * k : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (8 * k : ℝ) ^ ((150 : ℝ) / 143) :=
          Real.rpow_le_rpow_of_exponent_le h8k1 (by norm_num)
      _ = ((8 * k : ℝ) ^ (15 : ℕ)) ^ ((10 : ℝ) / 143) := by
          rw [← Real.rpow_natCast (8 * k : ℝ) 15, ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ (n : ℝ) ^ ((10 : ℝ) / 143) :=
          Real.rpow_le_rpow (by positivity) hn_ge (by norm_num)
  linarith

/-- **Exact Two-Way Stopping-Time Bijection Above `(8 * k)^15`**:
for EVERY `k ≥ 1` and EVERY `n ≥ max 2 ((8 * k)^15)`,
`(HasFiniteStoppingTime n ∧ stoppingTime n = k) ↔ (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k)`. -/
theorem stoppingTime_eq_iff_coeffStoppingTime_eq_of_ge (k : ℕ) (hk : 1 ≤ k) :
    ∀ n : ℕ, max 2 ((8 * k) ^ 15) ≤ n →
      ((HasFiniteStoppingTime n ∧ stoppingTime n = k) ↔
       (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k)) := by
  intro n hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn15 : (8 * k) ^ 15 ≤ n := le_trans (le_max_right _ _) hn
  have hpoly_k : (k : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ ((10 : ℝ) / 143) :=
    le_inv_eight_rpow_of_pow15_le hk hn15
  constructor
  · rintro ⟨hfin, hst⟩
    rcases coeffStoppingTime_le_stoppingTime hfin with ⟨hc, hle⟩
    have hpoly_c : (coeffStoppingTime n : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ ((10 : ℝ) / 143) :=
      le_trans (Nat.cast_le.mpr (hst ▸ hle)) hpoly_k
    have heq := (stoppingTime_eq_of_coeffStoppingTime_poly_le hn2 hc hpoly_c).2
    exact ⟨hc, heq.symm.trans hst⟩
  · rintro ⟨hc, hcst⟩
    have heq := stoppingTime_eq_of_coeffStoppingTime_poly_le hn2 hc (hcst.symm ▸ hpoly_k)
    exact ⟨heq.1, heq.2.trans hcst⟩

end PolyStoppingCriterion

/-!
## 2. Garner–Lagarias Power-Saving Exceptional-Set Bounds (`X^{19/20}`)
-/

section PowerSavingExceptionalSets

open scoped Classical

private theorem two_mul_rhoHalf_lt_rpow_19_20 :
    2 * rhoHalf < (2 : ℝ) ^ ((19 : ℝ) / 20) := by
  have hrew : 2 * rhoHalf = (1 + Real.sqrt 3) / Real.sqrt 2 := by
    unfold rhoHalf; ring
  rw [hrew]
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hbase_sq : (1 + Real.sqrt 3) ^ 2 = 4 + 2 * Real.sqrt 3 := by nlinarith [hsq3_sq]
  have hexp10 : (4 + 2 * Real.sqrt 3) ^ 10 = 268377088 + 154947584 * Real.sqrt 3 := by
    have h2 : (4 + 2 * Real.sqrt 3) ^ 2 = 28 + 16 * Real.sqrt 3 := by nlinarith [hsq3_sq]
    have h4 : (4 + 2 * Real.sqrt 3) ^ 4 = 1552 + 896 * Real.sqrt 3 := by
      have : (4 + 2 * Real.sqrt 3) ^ 4 = ((4 + 2 * Real.sqrt 3) ^ 2) ^ 2 := by ring
      rw [this, h2]; nlinarith [hsq3_sq]
    have h8 : (4 + 2 * Real.sqrt 3) ^ 8 = 4817152 + 2781184 * Real.sqrt 3 := by
      have : (4 + 2 * Real.sqrt 3) ^ 8 = ((4 + 2 * Real.sqrt 3) ^ 4) ^ 2 := by ring
      rw [this, h4]; nlinarith [hsq3_sq]
    have h10 : (4 + 2 * Real.sqrt 3) ^ 10 = (4 + 2 * Real.sqrt 3) ^ 8 * (4 + 2 * Real.sqrt 3) ^ 2 := by ring
    rw [h10, h8, h2]; nlinarith [hsq3_sq]
  have h10_lt : (4 + 2 * Real.sqrt 3) ^ 10 < (2 : ℝ) ^ 29 := by
    rw [hexp10]
    have hsq_lt : (154947584 * Real.sqrt 3) ^ 2 < (268493824 : ℝ) ^ 2 := by
      have hrew2 : (154947584 * Real.sqrt 3) ^ 2 = 154947584 ^ 2 * (Real.sqrt 3) ^ 2 := by ring
      rw [hrew2, hsq3_sq]; norm_num
    have hlin : 154947584 * Real.sqrt 3 < 268493824 := by nlinarith [Real.sqrt_nonneg 3]
    norm_num at hlin ⊢; linarith
  have hpow20 : ((1 + Real.sqrt 3) / Real.sqrt 2) ^ 20 < ((2 : ℝ) ^ ((19 : ℝ) / 20)) ^ 20 := by
    have hlhs : ((1 + Real.sqrt 3) / Real.sqrt 2) ^ 20 = (4 + 2 * Real.sqrt 3) ^ 10 / (2 : ℝ) ^ 10 := by
      rw [div_pow, show (1 + Real.sqrt 3) ^ 20 = ((1 + Real.sqrt 3) ^ 2) ^ 10 by ring, hbase_sq,
        show (Real.sqrt 2) ^ 20 = ((Real.sqrt 2) ^ 2) ^ 10 by ring, hsq2_sq]
    have hrhs : ((2 : ℝ) ^ ((19 : ℝ) / 20)) ^ 20 = (2 : ℝ) ^ 19 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hlhs, hrhs, div_lt_iff₀ (by positivity)]
    have : (2 : ℝ) ^ 19 * (2 : ℝ) ^ 10 = (2 : ℝ) ^ 29 := by ring
    linarith
  have hlt := Real.rpow_lt_rpow (by positivity) hpow20 (by norm_num : (0 : ℝ) < (1 : ℝ) / 20)
  rw [← Real.rpow_natCast _ 20, ← Real.rpow_mul (by positivity),
    show ((20 : ℕ) : ℝ) * ((1 : ℝ) / 20) = 1 by norm_num, Real.rpow_one,
    ← Real.rpow_natCast ((2 : ℝ) ^ _) 20, ← Real.rpow_mul (by positivity),
    show ((20 : ℕ) : ℝ) * ((1 : ℝ) / 20) = 1 by norm_num, Real.rpow_one] at hlt
  exact hlt

/-- **Sharp `2^(19/20)` Count Bound on Non-Stopping Residue Classes mod `2^k`**:
at every horizon `k`, the number of residue classes `r < 2^k` with `2^k ≤ 3^(compOddCount k r)`
is at most `(2^k)^(19/20)`. -/
theorem card_non_coeff_stopping_rpow_19_20 (k : ℕ) :
    (((Finset.univ : Finset (Fin (2 ^ k))).filter
      (fun r => 2 ^ k ≤ 3 ^ compOddCount k r.1)).card : ℝ) ≤
      ((2 : ℝ) ^ k) ^ ((19 : ℝ) / 20) := by
  have hexp := card_non_coeff_stopping_exp_bound k
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmul : (((Finset.univ : Finset (Fin (2 ^ k))).filter
      (fun r => 2 ^ k ≤ 3 ^ compOddCount k r.1)).card : ℝ) ≤ (2 * rhoHalf) ^ k := by
    rw [mul_pow]
    exact (div_le_iff₀ h2k_pos).mp hexp |>.trans (by rw [mul_comm])
  have hpow : (2 * rhoHalf) ^ k ≤ ((2 : ℝ) ^ ((19 : ℝ) / 20)) ^ k :=
    pow_le_pow_left₀ (by have := rhoHalf_pos; positivity) (le_of_lt two_mul_rhoHalf_lt_rpow_19_20) k
  have hrhs : ((2 : ℝ) ^ ((19 : ℝ) / 20)) ^ k = ((2 : ℝ) ^ k) ^ ((19 : ℝ) / 20) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
        mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact le_trans hmul (hrhs ▸ hpow)

private theorem card_ge_pow_three_at_log2_le (X : ℕ) (hX : 2 ≤ X) :
    let T := Nat.log 2 X
    (((Finset.Icc 2 X).filter (fun n => 2 ^ T ≤ 3 ^ compOddCount T n)).card : ℝ) ≤
      2 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
  intro T
  have h2T_le : 2 ^ T ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hX_lt : X < 2 ^ (T + 1) := Nat.lt_pow_succ_log_self (by decide) X
  let badRes : Finset (Fin (2 ^ T)) :=
    Finset.univ.filter (fun r : Fin (2 ^ T) => 2 ^ T ≤ 3 ^ compOddCount T r.1)
  have hcard_le : ((Finset.Icc 2 X).filter (fun n => 2 ^ T ≤ 3 ^ compOddCount T n)).card ≤
      2 * badRes.card := by
    have hinj : ((Finset.Icc 2 X).filter (fun n => 2 ^ T ≤ 3 ^ compOddCount T n)).card ≤
        (badRes ×ˢ Finset.range 2).card := by
      refine Finset.card_le_card_of_injOn
        (fun n => ((⟨n % 2 ^ T, Nat.mod_lt n (Nat.two_pow_pos T)⟩ : Fin (2 ^ T)), n / 2 ^ T))
        ?_ ?_
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, badRes,
          Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · rw [compOddCount_mod T n]; exact hn.2
        · apply Nat.div_lt_of_lt_mul
          have : 2 ^ (T + 1) = 2 ^ T * 2 := by rw [pow_succ]
          omega
      · intro a _ b _ hab
        have hmod : a % 2 ^ T = b % 2 ^ T := congrArg (fun p => p.1.val) hab
        have hdiv : a / 2 ^ T = b / 2 ^ T := congrArg Prod.snd hab
        have ha := Nat.div_add_mod a (2 ^ T)
        have hb := Nat.div_add_mod b (2 ^ T)
        rw [← ha, ← hb, hdiv, hmod]
    rw [Finset.card_product, Finset.card_range] at hinj
    omega
  have hbad_le := card_non_coeff_stopping_rpow_19_20 T
  have h2T_R : (2 : ℝ) ^ T ≤ (X : ℝ) := by exact_mod_cast h2T_le
  have hXrpow : ((2 : ℝ) ^ T) ^ ((19 : ℝ) / 20) ≤ (X : ℝ) ^ ((19 : ℝ) / 20) :=
    Real.rpow_le_rpow (by positivity) h2T_R (by norm_num)
  have hcardR : (((Finset.Icc 2 X).filter (fun n => 2 ^ T ≤ 3 ^ compOddCount T n)).card : ℝ) ≤
      2 * (badRes.card : ℝ) := by exact_mod_cast hcard_le
  calc
    (((Finset.Icc 2 X).filter (fun n => 2 ^ T ≤ 3 ^ compOddCount T n)).card : ℝ)
        ≤ 2 * (badRes.card : ℝ) := hcardR
    _ ≤ 2 * ((2 : ℝ) ^ T) ^ ((19 : ℝ) / 20) := by linarith
    _ ≤ 2 * (X : ℝ) ^ ((19 : ℝ) / 20) := by linarith

/-- **Sharp Power-Saving Bound for Infinite Coefficient Stopping Time (`≤ 2 * X^(19/20)`)**:
for EVERY `X ≥ 2`, at most `2 * X^(19/20)` integers in `[2, X]` fail `HasFiniteCoeffStoppingTime`. -/
theorem card_not_hasFiniteCoeffStoppingTime_le (X : ℕ) (hX : 2 ≤ X) :
    (((Finset.Icc 2 X).filter (fun n => ¬ HasFiniteCoeffStoppingTime n)).card : ℝ) ≤
      2 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
  set T := Nat.log 2 X
  have hT1 : 1 ≤ T := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ X)
  have hsub : (Finset.Icc 2 X).filter (fun n => ¬ HasFiniteCoeffStoppingTime n) ⊆
      (Finset.Icc 2 X).filter (fun n => 2 ^ T ≤ 3 ^ compOddCount T n) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    by_contra hlt
    push Not at hlt
    exact hn.2 ⟨T, hT1, hlt⟩
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (card_ge_pow_three_at_log2_le X hX)

/-- **Sharp Hybrid Bound for Stopping-Time Equality Failure**:
for EVERY `X ≥ 2`, the count of `n ∈ [2, X]` failing
`HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`
is at most `(8 * Nat.log 2 X)^15 + 2 * X^(19/20)`. -/
theorem card_stoppingTime_ne_coeffStoppingTime_hybrid_le (X : ℕ) (hX : 2 ≤ X) :
    (((Finset.Icc 2 X).filter
        (fun n => ¬ (HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
          stoppingTime n = coeffStoppingTime n))).card : ℝ) ≤
      ((8 * Nat.log 2 X) ^ 15 : ℝ) + 2 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
  set T := Nat.log 2 X
  have hT1 : 1 ≤ T := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ X)
  let B : ℕ := (8 * T) ^ 15
  have hsub :
      (Finset.Icc 2 X).filter
        (fun n => ¬ (HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
          stoppingTime n = coeffStoppingTime n)) ⊆
      Finset.Icc 1 B ∪ (Finset.Icc 2 X).filter (fun n => 2 ^ T ≤ 3 ^ compOddCount T n) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_filter]
    by_cases hle : n ≤ B
    · left; exact ⟨by omega, hle⟩
    · right
      refine ⟨hn.1, ?_⟩
      by_contra hlt
      push Not at hlt
      have hc : HasFiniteCoeffStoppingTime n := ⟨T, hT1, hlt⟩
      have hcle : coeffStoppingTime n ≤ T := coeffStoppingTime_le hT1 hlt
      have hpoly_T : (T : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ ((10 : ℝ) / 143) :=
        le_inv_eight_rpow_of_pow15_le hT1 (by omega : (8 * T) ^ 15 ≤ n)
      have hpoly_c : (coeffStoppingTime n : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ ((10 : ℝ) / 143) :=
        le_trans (Nat.cast_le.mpr hcle) hpoly_T
      have hst := stoppingTime_eq_of_coeffStoppingTime_poly_le hn.1.1 hc hpoly_c
      exact hn.2 ⟨hst.1, hc, hst.2⟩
  have hcard_nat :
      ((Finset.Icc 2 X).filter
        (fun n => ¬ (HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
          stoppingTime n = coeffStoppingTime n))).card ≤
      B + ((Finset.Icc 2 X).filter (fun n => 2 ^ T ≤ 3 ^ compOddCount T n)).card := by
    calc
      _ ≤ (Finset.Icc 1 B ∪ (Finset.Icc 2 X).filter (fun n => 2 ^ T ≤ 3 ^ compOddCount T n)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 B).card +
            ((Finset.Icc 2 X).filter (fun n => 2 ^ T ≤ 3 ^ compOddCount T n)).card :=
          Finset.card_union_le _ _
      _ = B + ((Finset.Icc 2 X).filter (fun n => 2 ^ T ≤ 3 ^ compOddCount T n)).card := by
          simp
  have hcard_R :
      (((Finset.Icc 2 X).filter
        (fun n => ¬ (HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
          stoppingTime n = coeffStoppingTime n))).card : ℝ) ≤
      (B : ℝ) + (((Finset.Icc 2 X).filter (fun n => 2 ^ T ≤ 3 ^ compOddCount T n)).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hB_cast : (B : ℝ) = ((8 * T) ^ 15 : ℝ) := by dsimp only [B]; push_cast; rfl
  have htail := card_ge_pow_three_at_log2_le X hX
  linarith

private theorem log_le_rpow_div_alpha {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

private theorem eight_mul_log2_pow15_le (X : ℕ) (hX : 2 ≤ X) :
    ((8 * Nat.log 2 X) ^ 15 : ℝ) ≤ (200 : ℝ) ^ 15 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
  set T := Nat.log 2 X
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2T_le : (2 : ℝ) ^ T ≤ (X : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hT_log : (T : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
    have h := Real.log_le_log (by positivity) h2T_le
    rwa [Real.log_pow] at h
  have hlog_X : Real.log (X : ℝ) ≤ (X : ℝ) ^ ((19 : ℝ) / 300) / ((19 : ℝ) / 300) :=
    log_le_rpow_div_alpha hX_pos (by norm_num)
  have hlog2_lb : (69 / 100 : ℝ) < Real.log 2 := by
    have hlo := log2_gt_lo
    have hcmp : (69 / 100 : ℝ) ≤ (log2NumLo : ℝ) / ((10 : ℝ) ^ 50) := by
      unfold log2NumLo; norm_num
    linarith
  have h8T_le : (8 * (T : ℝ)) ≤ 200 * (X : ℝ) ^ ((19 : ℝ) / 300) := by
    have hT_le : (T : ℝ) ≤ Real.log (X : ℝ) / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr hT_log
    have h1 : (T : ℝ) ≤ (X : ℝ) ^ ((19 : ℝ) / 300) / ((19 : ℝ) / 300) / Real.log 2 :=
      le_trans hT_le (div_le_div_of_nonneg_right hlog_X hlog2_pos.le)
    have h2 : (T : ℝ) ≤ (300 / 19 : ℝ) * (X : ℝ) ^ ((19 : ℝ) / 300) / (69 / 100 : ℝ) := by
      have hrew : (X : ℝ) ^ ((19 : ℝ) / 300) / ((19 : ℝ) / 300) / Real.log 2 =
          (300 / 19 : ℝ) * (X : ℝ) ^ ((19 : ℝ) / 300) / Real.log 2 := by ring
      rw [hrew] at h1
      exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) (by norm_num) hlog2_lb.le)
    have hXpow_nn : 0 ≤ (X : ℝ) ^ ((19 : ℝ) / 300) := by positivity
    nlinarith
  have hpow15 : (8 * (T : ℝ)) ^ 15 ≤ (200 * (X : ℝ) ^ ((19 : ℝ) / 300)) ^ 15 :=
    pow_le_pow_left₀ (by positivity) h8T_le 15
  have hrhs : (200 * (X : ℝ) ^ ((19 : ℝ) / 300)) ^ 15 = (200 : ℝ) ^ 15 * (X : ℝ) ^ ((19 : ℝ) / 20) := by
    rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ _) 15, ← Real.rpow_mul hX_pos.le]
    norm_num
  have hlhs : ((8 * T) ^ 15 : ℝ) = (8 * (T : ℝ)) ^ 15 := rfl
  rw [hlhs, ← hrhs]
  exact hpow15

/-- **Garner–Lagarias Power-Saving Bound (`X^{19/20}`) for Full Stopping-Time Equality & Finiteness**:
there exists `C > 0` (`C = 200^15 + 2`) such that for ALL `X ≥ 2`, the number of `n ∈ [2, X]`
failing `HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`
is at most `C * X^(19/20)`. -/
theorem card_stoppingTime_ne_or_infinite_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter
        (fun n => ¬ (HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
          stoppingTime n = coeffStoppingTime n))).card : ℝ) ≤
        C * (X : ℝ) ^ ((19 : ℝ) / 20) := by
  refine ⟨(200 : ℝ) ^ 15 + 2, by positivity, fun X hX => ?_⟩
  have hhyb := card_stoppingTime_ne_coeffStoppingTime_hybrid_le X hX
  have hpoly := eight_mul_log2_pow15_le X hX
  linarith

/-- **Garner–Lagarias Power-Saving Exceptional-Set Bound for `σ(n) ≠ σ_c(n)` (`X^{19/20}`)**:
there exists `C > 0` such that for ALL `X ≥ 2`,
`(#{n ∈ Icc 2 X | stoppingTime n ≠ coeffStoppingTime n} : ℝ) ≤ C * X^(19/20)`. -/
theorem card_stoppingTime_ne_coeffStoppingTime_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n => stoppingTime n ≠ coeffStoppingTime n)).card : ℝ) ≤
        C * (X : ℝ) ^ ((19 : ℝ) / 20) := by
  rcases card_stoppingTime_ne_or_infinite_le with ⟨C, hC, hbd⟩
  refine ⟨C, hC, fun X hX => ?_⟩
  have hsub :
      (Finset.Icc 2 X).filter (fun n => stoppingTime n ≠ coeffStoppingTime n) ⊆
      (Finset.Icc 2 X).filter
        (fun n => ¬ (HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
          stoppingTime n = coeffStoppingTime n)) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun h => hn.2 h.2.2⟩
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (hbd X hX)

/-- **Garner–Lagarias Power-Saving Exceptional-Set Bound for `¬ HasFiniteStoppingTime` (`X^{19/20}`)**:
there exists `C > 0` such that for ALL `X ≥ 2`,
`(#{n ∈ Icc 2 X | ¬ HasFiniteStoppingTime n} : ℝ) ≤ C * X^(19/20)`. -/
theorem card_not_hasFiniteStoppingTime_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n => ¬ HasFiniteStoppingTime n)).card : ℝ) ≤
        C * (X : ℝ) ^ ((19 : ℝ) / 20) := by
  rcases card_stoppingTime_ne_or_infinite_le with ⟨C, hC, hbd⟩
  refine ⟨C, hC, fun X hX => ?_⟩
  have hsub :
      (Finset.Icc 2 X).filter (fun n => ¬ HasFiniteStoppingTime n) ⊆
      (Finset.Icc 2 X).filter
        (fun n => ¬ (HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
          stoppingTime n = coeffStoppingTime n)) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun h => hn.2 h.1⟩
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) (hbd X hX)

private theorem hasNatDensityOne_of_rpow_19_20 {P : ℕ → Prop} {C : ℝ}
    (hbd : ∀ X : ℕ, 2 ≤ X → (((Finset.Icc 2 X).filter (fun n => ¬ P n)).card : ℝ) ≤
      C * (X : ℝ) ^ ((19 : ℝ) / 20)) :
    HasNatDensityOne P := by
  intro M hM
  obtain ⟨K, hK⟩ := exists_nat_gt ((M : ℝ) * (C + 1))
  let N₀ : ℕ := max 2 (K ^ 20)
  refine ⟨N₀, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNK : K ^ 20 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : (Finset.Icc 1 N).filter (fun n => ¬ P n) ⊆
      {1} ∪ (Finset.Icc 2 N).filter (fun n => ¬ P n) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_Icc]
    by_cases h1 : n = 1
    · left; exact h1
    · right; exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
  have hcard_le : ((Finset.Icc 1 N).filter (fun n => ¬ P n)).card ≤
      1 + ((Finset.Icc 2 N).filter (fun n => ¬ P n)).card := by
    calc
      _ ≤ ({1} ∪ (Finset.Icc 2 N).filter (fun n => ¬ P n)).card := Finset.card_le_card hsub
      _ ≤ ({1} : Finset ℕ).card + ((Finset.Icc 2 N).filter (fun n => ¬ P n)).card :=
          Finset.card_union_le _ _
      _ = 1 + ((Finset.Icc 2 N).filter (fun n => ¬ P n)).card := by simp
  have hcard_R : (((Finset.Icc 1 N).filter (fun n => ¬ P n)).card : ℝ) ≤
      (C + 1) * (N : ℝ) ^ ((19 : ℝ) / 20) := by
    have h1 : (((Finset.Icc 1 N).filter (fun n => ¬ P n)).card : ℝ) ≤
        1 + (((Finset.Icc 2 N).filter (fun n => ¬ P n)).card : ℝ) := by exact_mod_cast hcard_le
    have h2 := hbd N hN2
    have hN19 : (1 : ℝ) ≤ (N : ℝ) ^ ((19 : ℝ) / 20) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    linarith
  have hK_le : (K : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := by
    have hKN : ((K : ℝ) ^ (20 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hNK
    have h := Real.rpow_le_rpow (by positivity) hKN (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [← Real.rpow_natCast (K : ℝ) 20, ← Real.rpow_mul (Nat.cast_nonneg K),
        show ((20 : ℕ) : ℝ) * ((1 : ℝ) / 20) = 1 by norm_num, Real.rpow_one] at h
    exact h
  have hsplit : (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((19 : ℝ) / 20) := by
    rw [← Real.rpow_add hN_pos]; norm_num
  have hmulR : (M : ℝ) * (((Finset.Icc 1 N).filter (fun n => ¬ P n)).card : ℝ) ≤ (N : ℝ) := by
    calc
      (M : ℝ) * (((Finset.Icc 1 N).filter (fun n => ¬ P n)).card : ℝ)
          ≤ (M : ℝ) * ((C + 1) * (N : ℝ) ^ ((19 : ℝ) / 20)) :=
            mul_le_mul_of_nonneg_left hcard_R (Nat.cast_nonneg M)
      _ = ((M : ℝ) * (C + 1)) * (N : ℝ) ^ ((19 : ℝ) / 20) := by ring
      _ ≤ (K : ℝ) * (N : ℝ) ^ ((19 : ℝ) / 20) :=
            mul_le_mul_of_nonneg_right hK.le (by positivity)
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((19 : ℝ) / 20) :=
            mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = (N : ℝ) := hsplit.symm
  have hcast : ((M * ((Finset.Icc 1 N).filter (fun n => ¬ P n)).card : ℕ) : ℝ) ≤ (N : ℝ) := by
    push_cast; exact hmulR
  exact Nat.cast_le.mp hcast

/-- **Natural Density `1` of Full Stopping-Time Equality & Finiteness**:
almost all positive integers (in natural density) have finite stopping time equal to their
coefficient stopping time. -/
theorem hasNatDensityOne_stoppingTime_eq_and_finite :
    HasNatDensityOne (fun n =>
      HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
        stoppingTime n = coeffStoppingTime n) := by
  rcases card_stoppingTime_ne_or_infinite_le with ⟨C, _, hbd⟩
  refine hasNatDensityOne_of_rpow_19_20 (C := C) fun X hX => ?_
  convert hbd X hX using 2
  congr 1
  ext n
  simp only [Finset.mem_filter]

/-- **Natural Density `1` of `stoppingTime n = coeffStoppingTime n`**. -/
theorem hasNatDensityOne_stoppingTime_eq_coeffStoppingTime :
    HasNatDensityOne (fun n => stoppingTime n = coeffStoppingTime n) :=
  hasNatDensityOne_mono hasNatDensityOne_stoppingTime_eq_and_finite ⟨0, fun _ _ h => h.2.2⟩

/-- **Natural Density `1` of `HasFiniteStoppingTime`**. -/
theorem hasNatDensityOne_hasFiniteStoppingTime :
    HasNatDensityOne HasFiniteStoppingTime :=
  hasNatDensityOne_mono hasNatDensityOne_stoppingTime_eq_and_finite ⟨0, fun _ _ h => h.1⟩

end PowerSavingExceptionalSets

/-!
## 3. Exact Terras Limiting Distribution of the Real Stopping Time `σ(n)`
-/

section RealStoppingTimeDistribution

open scoped Classical

/-- The finite set of residue classes `r ∈ Fin (2^k)` whose exact Terras coefficient stopping time
equals `k` (empty for `k = 0`). -/
noncomputable def terrasStopClasses (k : ℕ) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun r : Fin (2 ^ k) =>
    1 ≤ k ∧ 3 ^ compOddCount k r.1 < 2 ^ k ∧
      ∀ j, 1 ≤ j → j < k → 2 ^ j ≤ 3 ^ compOddCount j r.1

/-- Exact Terras (1976) asymptotic density of integers with stopping time `k`:
`terrasDensity k = |terrasStopClasses k| / 2^k`. -/
noncomputable def terrasDensity (k : ℕ) : ℝ :=
  ((terrasStopClasses k).card : ℝ) / (2 : ℝ) ^ k

/-- Cumulative Terras stopping-time distribution `∑_{j=1}^K terrasDensity j`. -/
noncomputable def terrasCumDensity (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 K, terrasDensity j

private theorem compOddCount_eq_mod_stps {j k n : ℕ} (hjk : j ≤ k) :
    compOddCount j (n % 2 ^ k) = compOddCount j n := by
  have hdvd : 2 ^ j ∣ 2 ^ k := Nat.pow_dvd_pow 2 hjk
  rw [← compOddCount_mod j (n % 2 ^ k), Nat.mod_mod_of_dvd n hdvd, compOddCount_mod j n]

/-- Exact mod-`2^k` characterization of `coeffStoppingTime n = k` for all `k ≥ 1`. -/
theorem coeffStoppingTime_eq_iff_mem_terrasStopClasses {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k) ↔
      (⟨n % 2 ^ k, Nat.mod_lt n (Nat.two_pow_pos k)⟩ : Fin (2 ^ k)) ∈ terrasStopClasses k := by
  rw [coeffStoppingTime_eq_iff hk, terrasStopClasses, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, hk, true_and]
  constructor
  · rintro ⟨hpow, hmin⟩
    exact ⟨by rw [compOddCount_eq_mod_stps le_rfl]; exact hpow,
      fun j hj1 hjk => by rw [compOddCount_eq_mod_stps (le_of_lt hjk)]; exact hmin j hj1 hjk⟩
  · rintro ⟨hpow, hmin⟩
    exact ⟨by rwa [compOddCount_eq_mod_stps le_rfl] at hpow,
      fun j hj1 hjk => by have := hmin j hj1 hjk; rwa [compOddCount_eq_mod_stps (le_of_lt hjk)] at this⟩

theorem terrasDensity_nonneg (k : ℕ) : 0 ≤ terrasDensity k := by
  unfold terrasDensity; positivity

theorem terrasDensity_zero : terrasDensity 0 = 0 := by
  unfold terrasDensity terrasStopClasses
  simp

theorem terrasDensity_one : terrasDensity 1 = 1 / 2 := by
  unfold terrasDensity
  have hcard : (terrasStopClasses 1).card = 1 := by
    have heq : terrasStopClasses 1 = {⟨0, by decide⟩} := by
      ext ⟨r, hr⟩
      simp only [terrasStopClasses, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff]
      have hr_cases : r = 0 ∨ r = 1 := by omega
      rcases hr_cases with rfl | rfl
      · simp [compOddCount]; omega
      · simp [compOddCount]
    rw [heq]; simp
  rw [hcard]; norm_num

theorem terrasDensity_two : terrasDensity 2 = 1 / 4 := by
  unfold terrasDensity
  have hcard : (terrasStopClasses 2).card = 1 := by
    have heq : terrasStopClasses 2 = {⟨1, by decide⟩} := by
      ext ⟨r, hr⟩
      simp only [terrasStopClasses, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff]
      have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hr_cases with rfl | rfl | rfl | rfl
      · constructor
        · intro h; exfalso; have := h.2.2 1 le_rfl (by decide); norm_num [compOddCount] at this
        · intro h; omega
      · constructor
        · intro _; rfl
        · intro _; refine ⟨by decide, by decide, fun j hj1 hj2 => ?_⟩
          have hj : j = 1 := by omega
          subst hj; decide
      · constructor
        · intro h; exfalso; have := h.2.2 1 le_rfl (by decide); norm_num [compOddCount] at this
        · intro h; omega
      · constructor
        · intro h; exfalso; have := h.2.1; norm_num [compOddCount, compStep] at this
        · intro h; omega
    rw [heq]; simp
  rw [hcard]; norm_num

theorem terrasDensity_three : terrasDensity 3 = 0 := by
  unfold terrasDensity
  have hcard : (terrasStopClasses 3).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨r, hr⟩ hmem
    simp only [terrasStopClasses, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hpow := hmem.2.1
    have h1 := hmem.2.2 1 (by decide) (by decide)
    have h2 := hmem.2.2 2 (by decide) (by decide)
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num [compOddCount, compStep] at h1
    · norm_num [compOddCount, compStep] at h2
    · norm_num [compOddCount, compStep] at h1
    · norm_num [compOddCount, compStep] at hpow
    · norm_num [compOddCount, compStep] at h1
    · norm_num [compOddCount, compStep] at h2
    · norm_num [compOddCount, compStep] at h1
    · norm_num [compOddCount, compStep] at hpow
  rw [hcard]; norm_num

private theorem card_Icc_mod_bounds {M r : ℕ} (hM : 0 < M) (hr : r < M) (X : ℕ) :
    X / M ≤ ((Finset.Icc 1 X).filter (fun n => n % M = r)).card ∧
    ((Finset.Icc 1 X).filter (fun n => n % M = r)).card ≤ X / M + 1 := by
  set q := X / M
  have hdm : M * q + X % M = X := Nat.div_add_mod X M
  have hxm : X % M < M := Nat.mod_lt X hM
  constructor
  · by_cases hr0 : r = 0
    · subst hr0
      have hinj : (Finset.Icc 1 q).card ≤ ((Finset.Icc 1 X).filter (fun n => n % M = 0)).card := by
        refine Finset.card_le_card_of_injOn (fun j => M * j) ?_ ?_
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_filter] at hj ⊢
          refine ⟨⟨Nat.mul_pos hM hj.1, ?_⟩, Nat.mul_mod_right M j⟩
          have : M * j ≤ M * q := Nat.mul_le_mul_left M hj.2
          omega
        · intro j₁ _ j₂ _ h; exact Nat.eq_of_mul_eq_mul_left hM h
      simpa using hinj
    · have hinj : (Finset.range q).card ≤ ((Finset.Icc 1 X).filter (fun n => n % M = r)).card := by
        refine Finset.card_le_card_of_injOn (fun j => M * j + r) ?_ ?_
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
          refine ⟨⟨by omega, ?_⟩, ?_⟩
          · have h1 : M * (j + 1) ≤ M * q := Nat.mul_le_mul_left M hj
            rw [Nat.mul_succ] at h1; omega
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        · intro j₁ _ j₂ _ h
          dsimp only at h
          have : M * j₁ = M * j₂ := by omega
          exact Nat.eq_of_mul_eq_mul_left hM this
      simpa using hinj
  · have hinj : ((Finset.Icc 1 X).filter (fun n => n % M = r)).card ≤ (Finset.range (q + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun n => n / M) ?_ ?_
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
        have hle : n / M ≤ q := Nat.div_le_div_right hn.1.2
        omega
      · intro n₁ hn₁ n₂ hn₂ hdiv
        dsimp only at hdiv
        simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
        have h1 := Nat.div_add_mod n₁ M
        have h2 := Nat.div_add_mod n₂ M
        rw [hn₁.2] at h1; rw [hn₂.2] at h2
        rw [← h1, ← h2, hdiv]
    simpa using hinj

private theorem card_Icc_mod_abs_diff_le {M r : ℕ} (hM : 0 < M) (hr : r < M) (X : ℕ) :
    |(((Finset.Icc 1 X).filter (fun n => n % M = r)).card : ℝ) - (X : ℝ) / (M : ℝ)| ≤ 1 := by
  rcases card_Icc_mod_bounds hM hr X with ⟨hlo, hhi⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdm : M * (X / M) + X % M = X := Nat.div_add_mod X M
  have hxm : X % M < M := Nat.mod_lt X hM
  have hq_le : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos]
    have : M * (X / M) ≤ X := by omega
    have hR : ((M * (X / M) : ℕ) : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr this
    push_cast at hR; linarith
  have hdiv_lt : (X : ℝ) / (M : ℝ) < ((X / M : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hM_pos]
    have : X < M * (X / M + 1) := by rw [Nat.mul_succ]; omega
    have hR : (X : ℝ) < ((M * (X / M + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr this
    push_cast at hR; linarith
  have hloR : ((X / M : ℕ) : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => n % M = r)).card : ℝ) :=
    Nat.cast_le.mpr hlo
  have hhiR : (((Finset.Icc 1 X).filter (fun n => n % M = r)).card : ℝ) ≤ ((X / M : ℕ) : ℝ) + 1 := by
    exact_mod_cast hhi
  rw [abs_le]
  constructor <;> linarith

/-- Exact `O_k(1 / X)` counting error for the coefficient stopping time `σ_c(n) = k`. -/
theorem coeffStoppingTime_density_error_le (k X : ℕ) (hX : 1 ≤ X) :
    |(((Finset.Icc 2 X).filter
        (fun n => HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k)).card : ℝ) / (X : ℝ) -
      terrasDensity k| ≤ ((2 ^ k + 1 : ℕ) : ℝ) / (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hk0 : k = 0
  · subst hk0
    have hempty : (Finset.Icc 2 X).filter
        (fun n => HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n _ ⟨hc, h0⟩
      have := coeffStoppingTime_pos hc
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div, terrasDensity_zero, sub_zero, abs_zero]
    positivity
  · have hk1 : 1 ≤ k := by omega
    have hM_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    let A1 := (Finset.Icc 1 X).filter (fun n => HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k)
    let A2 := (Finset.Icc 2 X).filter (fun n => HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k)
    have hA1_eq : A1.card =
        ∑ r ∈ terrasStopClasses k, ((Finset.Icc 1 X).filter (fun n => n % 2 ^ k = r.1)).card := by
      have hbi : A1 = (terrasStopClasses k).biUnion
          (fun r => (Finset.Icc 1 X).filter (fun n => n % 2 ^ k = r.1)) := by
        ext n
        simp only [A1, Finset.mem_filter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hIcc, hcoeff⟩
          exact ⟨⟨n % 2 ^ k, Nat.mod_lt n hM_pos⟩,
            (coeffStoppingTime_eq_iff_mem_terrasStopClasses hk1 n).mp hcoeff, hIcc, rfl⟩
        · rintro ⟨r, hr, hIcc, hmod⟩
          refine ⟨hIcc, (coeffStoppingTime_eq_iff_mem_terrasStopClasses hk1 n).mpr ?_⟩
          have hfin : (⟨n % 2 ^ k, Nat.mod_lt n hM_pos⟩ : Fin (2 ^ k)) = r := Fin.ext hmod
          rwa [hfin]
      rw [hbi, Finset.card_biUnion]
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n h1 h2
      have hm1 := (Finset.mem_filter.mp h1).2
      have hm2 := (Finset.mem_filter.mp h2).2
      exact hne (Fin.ext (hm1.symm.trans hm2))
    have hA1_diff : |(A1.card : ℝ) - terrasDensity k * (X : ℝ)| ≤ ((terrasStopClasses k).card : ℝ) := by
      have hsum_cast : (A1.card : ℝ) =
          ∑ r ∈ terrasStopClasses k, (((Finset.Icc 1 X).filter (fun n => n % 2 ^ k = r.1)).card : ℝ) := by
        rw [hA1_eq, Nat.cast_sum]
      have hdens_mul : terrasDensity k * (X : ℝ) =
          ∑ _r ∈ terrasStopClasses k, (X : ℝ) / (2 : ℝ) ^ k := by
        unfold terrasDensity
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hsum_cast, hdens_mul, ← Finset.sum_sub_distrib]
      calc
        |∑ r ∈ terrasStopClasses k,
            ((((Finset.Icc 1 X).filter (fun n => n % 2 ^ k = r.1)).card : ℝ) - (X : ℝ) / (2 : ℝ) ^ k)|
            ≤ ∑ r ∈ terrasStopClasses k,
                |(((Finset.Icc 1 X).filter (fun n => n % 2 ^ k = r.1)).card : ℝ) - (X : ℝ) / (2 : ℝ) ^ k| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ terrasStopClasses k, (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro r _
              have h := card_Icc_mod_abs_diff_le hM_pos r.isLt X
              simpa using h
        _ = ((terrasStopClasses k).card : ℝ) := by simp
    have hA12 : |(A2.card : ℝ) - (A1.card : ℝ)| ≤ 1 := by
      have hle1 : A2.card ≤ A1.card := Finset.card_le_card fun n hn => by
        simp only [A2, A1, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
      have hle2 : A1.card ≤ A2.card + 1 := by
        have hsub : A1 ⊆ {1} ∪ A2 := by
          intro n hn
          simp only [A1, A2, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union,
            Finset.mem_singleton] at hn ⊢
          by_cases h1 : n = 1
          · left; exact h1
          · right; exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
        calc A1.card ≤ ({1} ∪ A2).card := Finset.card_le_card hsub
          _ ≤ ({1} : Finset ℕ).card + A2.card := Finset.card_union_le _ _
          _ = A2.card + 1 := by simp [add_comm]
      have hR1 : (A2.card : ℝ) ≤ (A1.card : ℝ) := Nat.cast_le.mpr hle1
      have hR2 : (A1.card : ℝ) ≤ (A2.card : ℝ) + 1 := by exact_mod_cast hle2
      rw [abs_le]; constructor <;> linarith
    have hcard_le_2k : ((terrasStopClasses k).card : ℝ) ≤ (2 : ℝ) ^ k := by
      have : (terrasStopClasses k).card ≤ (Finset.univ : Finset (Fin (2 ^ k))).card :=
        Finset.card_filter_le _ _
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have hnum : |(A2.card : ℝ) - terrasDensity k * (X : ℝ)| ≤ ((2 ^ k + 1 : ℕ) : ℝ) := by
      have htri : |(A2.card : ℝ) - terrasDensity k * (X : ℝ)| ≤
          |(A2.card : ℝ) - (A1.card : ℝ)| + |(A1.card : ℝ) - terrasDensity k * (X : ℝ)| := by
        have hrew : (A2.card : ℝ) - terrasDensity k * (X : ℝ) =
            ((A2.card : ℝ) - (A1.card : ℝ)) + ((A1.card : ℝ) - terrasDensity k * (X : ℝ)) := by ring
        rw [hrew]; exact abs_add_le _ _
      have hcast : ((2 ^ k + 1 : ℕ) : ℝ) = (2 : ℝ) ^ k + 1 := by push_cast; rfl
      linarith
    have hdiv_rew : (A2.card : ℝ) / (X : ℝ) - terrasDensity k =
        ((A2.card : ℝ) - terrasDensity k * (X : ℝ)) / (X : ℝ) := by
      field_simp [ne_of_gt hX_pos]
    rw [hdiv_rew, abs_div, abs_of_pos hX_pos]
    exact div_le_div_of_nonneg_right hnum hX_pos.le

/-- **Exact `O_k(1 / X)` Limiting-Density Error Rate for the *REAL* Stopping Time `σ(n) = k`**:
for EVERY `k : ℕ`, there exists `C ≥ 0` such that for ALL `X ≥ 1`,
`|#{n ∈ Icc 2 X | HasFiniteStoppingTime n ∧ stoppingTime n = k} / X - terrasDensity k| ≤ C / X`. -/
theorem real_stoppingTime_density_error_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      |(((Finset.Icc 2 X).filter
          (fun n => HasFiniteStoppingTime n ∧ stoppingTime n = k)).card : ℝ) / (X : ℝ) -
        terrasDensity k| ≤ C / (X : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨0, le_rfl, fun X hX => ?_⟩
    have hempty : (Finset.Icc 2 X).filter
        (fun n => HasFiniteStoppingTime n ∧ stoppingTime n = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n _ ⟨hfin, h0⟩
      have := stoppingTime_pos hfin
      omega
    simp only [hempty, Finset.card_empty, Nat.cast_zero, zero_div, terrasDensity_zero, sub_zero,
      abs_zero, le_refl]
  · have hk1 : 1 ≤ k := by omega
    let N₀ : ℕ := max 2 ((8 * k) ^ 15)
    refine ⟨((N₀ + 2 ^ k + 1 : ℕ) : ℝ), by positivity, fun X hX => ?_⟩
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    let Sreal := (Finset.Icc 2 X).filter (fun n => HasFiniteStoppingTime n ∧ stoppingTime n = k)
    let Scoeff := (Finset.Icc 2 X).filter (fun n => HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k)
    have hdiff_le1 : Sreal.card ≤ Scoeff.card + N₀ := by
      have hsub : Sreal ⊆ Scoeff ∪ Finset.Icc 1 N₀ := by
        intro n hn
        simp only [Sreal, Scoeff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hn ⊢
        by_cases hge : N₀ ≤ n
        · left
          exact ⟨hn.1, (stoppingTime_eq_iff_coeffStoppingTime_eq_of_ge k hk1 n hge).mp hn.2⟩
        · right
          exact ⟨by omega, by omega⟩
      calc Sreal.card ≤ (Scoeff ∪ Finset.Icc 1 N₀).card := Finset.card_le_card hsub
        _ ≤ Scoeff.card + (Finset.Icc 1 N₀).card := Finset.card_union_le _ _
        _ = Scoeff.card + N₀ := by simp
    have hdiff_le2 : Scoeff.card ≤ Sreal.card + N₀ := by
      have hsub : Scoeff ⊆ Sreal ∪ Finset.Icc 1 N₀ := by
        intro n hn
        simp only [Sreal, Scoeff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hn ⊢
        by_cases hge : N₀ ≤ n
        · left
          exact ⟨hn.1, (stoppingTime_eq_iff_coeffStoppingTime_eq_of_ge k hk1 n hge).mpr hn.2⟩
        · right
          exact ⟨by omega, by omega⟩
      calc Scoeff.card ≤ (Sreal ∪ Finset.Icc 1 N₀).card := Finset.card_le_card hsub
        _ ≤ Sreal.card + (Finset.Icc 1 N₀).card := Finset.card_union_le _ _
        _ = Sreal.card + N₀ := by simp
    have hcard_diff : |(Sreal.card : ℝ) - (Scoeff.card : ℝ)| ≤ (N₀ : ℝ) := by
      have h1 : (Sreal.card : ℝ) ≤ (Scoeff.card : ℝ) + (N₀ : ℝ) := by exact_mod_cast hdiff_le1
      have h2 : (Scoeff.card : ℝ) ≤ (Sreal.card : ℝ) + (N₀ : ℝ) := by exact_mod_cast hdiff_le2
      rw [abs_le]; constructor <;> linarith
    have hdiv_diff : |(Sreal.card : ℝ) / (X : ℝ) - (Scoeff.card : ℝ) / (X : ℝ)| ≤ (N₀ : ℝ) / (X : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos hX_pos]
      exact div_le_div_of_nonneg_right hcard_diff hX_pos.le
    have hcoeff_err := coeffStoppingTime_density_error_le k X hX
    have htri : |(Sreal.card : ℝ) / (X : ℝ) - terrasDensity k| ≤
        |(Sreal.card : ℝ) / (X : ℝ) - (Scoeff.card : ℝ) / (X : ℝ)| +
        |(Scoeff.card : ℝ) / (X : ℝ) - terrasDensity k| := by
      have hrew : (Sreal.card : ℝ) / (X : ℝ) - terrasDensity k =
          ((Sreal.card : ℝ) / (X : ℝ) - (Scoeff.card : ℝ) / (X : ℝ)) +
          ((Scoeff.card : ℝ) / (X : ℝ) - terrasDensity k) := by ring
      rw [hrew]; exact abs_add_le _ _
    have hsum_cast : (N₀ : ℝ) / (X : ℝ) + ((2 ^ k + 1 : ℕ) : ℝ) / (X : ℝ) =
        ((N₀ + 2 ^ k + 1 : ℕ) : ℝ) / (X : ℝ) := by
      rw [← add_div]; push_cast; ring
    linarith

private theorem tendsto_of_abs_sub_le_const_div {f : ℕ → ℝ} {L C : ℝ}
    (h : ∀ X : ℕ, 1 ≤ X → |f X - L| ≤ C / (X : ℝ)) :
    Filter.Tendsto f Filter.atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / ε)
  refine ⟨max N₀ 1, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN₀_le : (N₀ : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hX)
  rw [Real.dist_eq]
  have h1 := h X hX1
  have h2 : C / (X : ℝ) < ε := by
    rw [div_lt_iff₀ hX_pos]
    have h3 : C < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
    have h4 : (N₀ : ℝ) * ε ≤ (X : ℝ) * ε := mul_le_mul_of_nonneg_right hN₀_le hε.le
    linarith
  exact lt_of_le_of_lt h1 h2

/-- **Exact Terras Limiting Distribution of the *REAL* Stopping Time `σ(n)`**:
for EVERY `k : ℕ`, the asymptotic natural density of integers `n ≥ 2` with exact stopping time
`σ(n) = k` exists and equals `terrasDensity k`. -/
theorem tendsto_real_stoppingTime_density (k : ℕ) :
    Filter.Tendsto
      (fun X : ℕ =>
        (((Finset.Icc 2 X).filter
          (fun n => HasFiniteStoppingTime n ∧ stoppingTime n = k)).card : ℝ) / (X : ℝ))
      Filter.atTop (nhds (terrasDensity k)) := by
  rcases real_stoppingTime_density_error_le k with ⟨_, _, herr⟩
  exact tendsto_of_abs_sub_le_const_div herr

/-- **Exact `O_K(1 / X)` Cumulative Distribution Error for `σ(n) ≤ K`**:
for EVERY `K : ℕ`, there exists `C ≥ 0` such that for ALL `X ≥ 1`,
`|#{n ∈ Icc 2 X | HasFiniteStoppingTime n ∧ stoppingTime n ≤ K} / X - ∑ j ∈ Icc 1 K, terrasDensity j| ≤ C / X`. -/
theorem real_stoppingTime_cum_density_error_le (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      |(((Finset.Icc 2 X).filter
          (fun n => HasFiniteStoppingTime n ∧ stoppingTime n ≤ K)).card : ℝ) / (X : ℝ) -
        terrasCumDensity K| ≤ C / (X : ℝ) := by
  have hchoose : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      |(((Finset.Icc 2 X).filter
          (fun n => HasFiniteStoppingTime n ∧ stoppingTime n = j)).card : ℝ) / (X : ℝ) -
        terrasDensity j| ≤ C / (X : ℝ) := real_stoppingTime_density_error_le
  let Cfn : ℕ → ℝ := fun j => Classical.choose (hchoose j)
  have hCfn_nn : ∀ j, 0 ≤ Cfn j := fun j => (Classical.choose_spec (hchoose j)).1
  have hCfn_err : ∀ j X, 1 ≤ X →
      |(((Finset.Icc 2 X).filter
          (fun n => HasFiniteStoppingTime n ∧ stoppingTime n = j)).card : ℝ) / (X : ℝ) -
        terrasDensity j| ≤ Cfn j / (X : ℝ) := fun j => (Classical.choose_spec (hchoose j)).2
  refine ⟨∑ j ∈ Finset.Icc 1 K, Cfn j, Finset.sum_nonneg (fun j _ => hCfn_nn j), fun X hX => ?_⟩
  have hpart :
      ((Finset.Icc 2 X).filter (fun n => HasFiniteStoppingTime n ∧ stoppingTime n ≤ K)).card =
      ∑ j ∈ Finset.Icc 1 K,
        ((Finset.Icc 2 X).filter (fun n => HasFiniteStoppingTime n ∧ stoppingTime n = j)).card := by
    have hbi :
        (Finset.Icc 2 X).filter (fun n => HasFiniteStoppingTime n ∧ stoppingTime n ≤ K) =
        (Finset.Icc 1 K).biUnion (fun j =>
          (Finset.Icc 2 X).filter (fun n => HasFiniteStoppingTime n ∧ stoppingTime n = j)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨hIcc, hfin, hle⟩
        exact ⟨stoppingTime n, ⟨stoppingTime_pos hfin, hle⟩, hIcc, hfin, rfl⟩
      · rintro ⟨j, ⟨_, hjK⟩, hIcc, hfin, heq⟩
        exact ⟨hIcc, hfin, heq.symm ▸ hjK⟩
    rw [hbi, Finset.card_biUnion]
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
  have hrew :
      (((Finset.Icc 2 X).filter
        (fun n => HasFiniteStoppingTime n ∧ stoppingTime n ≤ K)).card : ℝ) / (X : ℝ) -
      terrasCumDensity K =
      ∑ j ∈ Finset.Icc 1 K,
        ((((Finset.Icc 2 X).filter
          (fun n => HasFiniteStoppingTime n ∧ stoppingTime n = j)).card : ℝ) / (X : ℝ) -
          terrasDensity j) := by
    unfold terrasCumDensity
    rw [hpart, Nat.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  rw [hrew, Finset.sum_div]
  calc
    |∑ j ∈ Finset.Icc 1 K,
        ((((Finset.Icc 2 X).filter
          (fun n => HasFiniteStoppingTime n ∧ stoppingTime n = j)).card : ℝ) / (X : ℝ) -
          terrasDensity j)|
        ≤ ∑ j ∈ Finset.Icc 1 K,
            |(((Finset.Icc 2 X).filter
              (fun n => HasFiniteStoppingTime n ∧ stoppingTime n = j)).card : ℝ) / (X : ℝ) -
              terrasDensity j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 K, Cfn j / (X : ℝ) :=
          Finset.sum_le_sum fun j _ => hCfn_err j X hX

/-- **Exact Terras Cumulative Distribution Limit for the *REAL* Stopping Time `σ(n) ≤ K`**:
for EVERY `K : ℕ`,
`#{n ∈ Icc 2 X | HasFiniteStoppingTime n ∧ stoppingTime n ≤ K} / X → ∑ j ∈ Icc 1 K, terrasDensity j`. -/
theorem tendsto_real_stoppingTime_cum_density (K : ℕ) :
    Filter.Tendsto
      (fun X : ℕ =>
        (((Finset.Icc 2 X).filter
          (fun n => HasFiniteStoppingTime n ∧ stoppingTime n ≤ K)).card : ℝ) / (X : ℝ))
      Filter.atTop (nhds (terrasCumDensity K)) := by
  rcases real_stoppingTime_cum_density_error_le K with ⟨_, _, herr⟩
  exact tendsto_of_abs_sub_le_const_div herr

private theorem card_lifts_mod_pow_two {j K : ℕ} (hjK : j ≤ K) (u : Fin (2 ^ j)) :
    ((Finset.univ : Finset (Fin (2 ^ K))).filter (fun r => r.1 % 2 ^ j = u.1)).card = 2 ^ (K - j) := by
  have hpow : 2 ^ j * 2 ^ (K - j) = 2 ^ K := by rw [← pow_add, Nat.add_sub_of_le hjK]
  let f : Fin (2 ^ (K - j)) → Fin (2 ^ K) := fun q =>
    ⟨u.1 + 2 ^ j * q.1, by
      have h1 : 2 ^ j * (q.1 + 1) ≤ 2 ^ j * 2 ^ (K - j) := Nat.mul_le_mul_left _ q.isLt
      rw [Nat.mul_succ, hpow] at h1
      have := u.isLt; omega⟩
  have hbij :
      (Finset.univ : Finset (Fin (2 ^ K))).filter (fun r => r.1 % 2 ^ j = u.1) =
      Finset.univ.image f := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hmod
      have hq_lt : r.1 / 2 ^ j < 2 ^ (K - j) := by
        apply Nat.div_lt_of_lt_mul
        rw [hpow]; exact r.isLt
      refine ⟨⟨r.1 / 2 ^ j, hq_lt⟩, Fin.ext ?_⟩
      dsimp only [f]
      have hdm := Nat.mod_add_div r.1 (2 ^ j)
      rw [hmod] at hdm; exact hdm
    · rintro ⟨q, rfl⟩
      dsimp only [f]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro q₁ q₂ h
    have hval : u.1 + 2 ^ j * q₁.1 = u.1 + 2 ^ j * q₂.1 := congrArg Fin.val h
    have hmul : 2 ^ j * q₁.1 = 2 ^ j * q₂.1 := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) hmul)

/-- **Exact Exponential Tail Decay of Terras's Cumulative Distribution**:
for EVERY `K : ℕ`, `0 ≤ 1 - terrasCumDensity K ≤ rhoHalf ^ K`. -/
theorem one_sub_terrasCumDensity_le (K : ℕ) :
    0 ≤ 1 - terrasCumDensity K ∧ 1 - terrasCumDensity K ≤ rhoHalf ^ K := by
  by_cases hK0 : K = 0
  · subst hK0
    simp [terrasCumDensity]
  · have hK1 : 1 ≤ K := by omega
    let surv : Finset (Fin (2 ^ K)) :=
      Finset.univ.filter fun r => ∀ j, 1 ≤ j → j ≤ K → 2 ^ j ≤ 3 ^ compOddCount j r.1
    let stopJ : ℕ → Finset (Fin (2 ^ K)) := fun j =>
      Finset.univ.filter fun r => HasFiniteCoeffStoppingTime r.1 ∧ coeffStoppingTime r.1 = j
    have hpart_univ :
        (Finset.univ : Finset (Fin (2 ^ K))) = surv ∪ (Finset.Icc 1 K).biUnion stopJ := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc,
        surv, stopJ, Finset.mem_filter, true_and, true_iff]
      by_cases hall : ∀ j, 1 ≤ j → j ≤ K → 2 ^ j ≤ 3 ^ compOddCount j r.1
      · left; exact hall
      · right
        push Not at hall
        rcases hall with ⟨j₀, hj₀1, hj₀K, hlt⟩
        have hc : HasFiniteCoeffStoppingTime r.1 := ⟨j₀, hj₀1, hlt⟩
        exact ⟨coeffStoppingTime r.1, ⟨coeffStoppingTime_pos hc, le_trans (coeffStoppingTime_le hj₀1 hlt) hj₀K⟩,
          hc, rfl⟩
    have hdisj_surv : Disjoint surv ((Finset.Icc 1 K).biUnion stopJ) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [surv, Finset.mem_filter, Finset.mem_univ, true_and] at hr1
      simp only [Finset.mem_biUnion, Finset.mem_Icc, stopJ, Finset.mem_filter, Finset.mem_univ, true_and] at hr2
      rcases hr2 with ⟨j, ⟨hj1, hjK⟩, hc, hcj⟩
      have hpow := pow_three_lt_pow_two_coeffStoppingTime hc
      rw [hcj] at hpow
      have hge := hr1 j hj1 hjK
      omega
    have hdisj_J : Set.PairwiseDisjoint (↑(Finset.Icc 1 K) : Set ℕ) stopJ := by
      intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [stopJ, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hstopJ_card : ∀ j ∈ Finset.Icc 1 K, (stopJ j).card = 2 ^ (K - j) * (terrasStopClasses j).card := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
      have hbi : stopJ j = (terrasStopClasses j).biUnion
          (fun u => (Finset.univ : Finset (Fin (2 ^ K))).filter (fun r => r.1 % 2 ^ j = u.1)) := by
        ext r
        simp only [stopJ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro h
          exact ⟨⟨r.1 % 2 ^ j, Nat.mod_lt r.1 (Nat.two_pow_pos j)⟩,
            (coeffStoppingTime_eq_iff_mem_terrasStopClasses hj1 r.1).mp h, rfl⟩
        · rintro ⟨u, hu, hmod⟩
          refine (coeffStoppingTime_eq_iff_mem_terrasStopClasses hj1 r.1).mpr ?_
          have hfin : (⟨r.1 % 2 ^ j, Nat.mod_lt r.1 (Nat.two_pow_pos j)⟩ : Fin (2 ^ j)) = u := Fin.ext hmod
          rwa [hfin]
      rw [hbi, Finset.card_biUnion]
      · calc
          ∑ u ∈ terrasStopClasses j,
              ((Finset.univ : Finset (Fin (2 ^ K))).filter (fun r => r.1 % 2 ^ j = u.1)).card
              = ∑ _u ∈ terrasStopClasses j, 2 ^ (K - j) :=
                Finset.sum_congr rfl fun u _ => card_lifts_mod_pow_two hjK u
          _ = (terrasStopClasses j).card * 2 ^ (K - j) := by simp
          _ = 2 ^ (K - j) * (terrasStopClasses j).card := mul_comm _ _
      · intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro r h1 h2
        have hm1 := (Finset.mem_filter.mp h1).2
        have hm2 := (Finset.mem_filter.mp h2).2
        exact hne (Fin.ext (hm1.symm.trans hm2))
    have htot : 2 ^ K = surv.card + ∑ j ∈ Finset.Icc 1 K, 2 ^ (K - j) * (terrasStopClasses j).card := by
      have h1 := congrArg Finset.card hpart_univ
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj_surv,
          Finset.card_biUnion hdisj_J] at h1
      exact h1.trans (by congr 1; exact Finset.sum_congr rfl hstopJ_card)
    have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    have hsum_eq : (surv.card : ℝ) / (2 : ℝ) ^ K + terrasCumDensity K = 1 := by
      have hR : (2 : ℝ) ^ K = (surv.card : ℝ) +
          ∑ j ∈ Finset.Icc 1 K, (2 : ℝ) ^ (K - j) * ((terrasStopClasses j).card : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) htot
        push_cast at this; exact this
      have hdiv : (surv.card : ℝ) / (2 : ℝ) ^ K +
          (∑ j ∈ Finset.Icc 1 K, (2 : ℝ) ^ (K - j) * ((terrasStopClasses j).card : ℝ)) / (2 : ℝ) ^ K = 1 := by
        rw [← add_div, ← hR, div_self (ne_of_gt h2K_pos)]
      have hcum_eq : (∑ j ∈ Finset.Icc 1 K, (2 : ℝ) ^ (K - j) * ((terrasStopClasses j).card : ℝ)) / (2 : ℝ) ^ K =
          terrasCumDensity K := by
        unfold terrasCumDensity terrasDensity
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j hj
        have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
        have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - j) * (2 : ℝ) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjK]
        rw [hpow, mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ (K - j) ≠ 0)]
      linarith
    have hdiff_eq : 1 - terrasCumDensity K = (surv.card : ℝ) / (2 : ℝ) ^ K := by linarith
    rw [hdiff_eq]
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), ?_⟩
    have hsub : surv ⊆
        (Finset.univ : Finset (Fin (2 ^ K))).filter (fun r => 2 ^ K ≤ 3 ^ compOddCount K r.1) := by
      intro r hr
      simp only [surv, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hr K hK1 le_rfl
    have hle : (surv.card : ℝ) / (2 : ℝ) ^ K ≤
        (((Finset.univ : Finset (Fin (2 ^ K))).filter
          (fun r => 2 ^ K ≤ 3 ^ compOddCount K r.1)).card : ℝ) / (2 : ℝ) ^ K :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)
    exact le_trans hle (card_non_coeff_stopping_exp_bound K)

/-- **Completeness of Terras's Limiting Distribution**:
`∑ j ∈ Finset.Icc 1 K, terrasDensity j → 1` as `K → ∞`. -/
theorem tendsto_terrasCumDensity_one :
    Filter.Tendsto terrasCumDensity Filter.atTop (nhds 1) := by
  have hzero : Filter.Tendsto (fun K : ℕ => rhoHalf ^ K) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one rhoHalf_pos.le rhoHalf_lt_one
  have h1 : Filter.Tendsto (fun K : ℕ => 1 - rhoHalf ^ K) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hzero
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds ?_ ?_
  · intro K
    have := (one_sub_terrasCumDensity_le K).2
    linarith
  · intro K
    have := (one_sub_terrasCumDensity_le K).1
    linarith

end RealStoppingTimeDistribution

/-!
## 4. Massive Unconditional Finite-`k` Jump (`σ_c(n) ≤ 16` → `σ_c(n) ≤ 1538` for ALL `n ≥ 2`)
-/

section SharpFiniteCutoff1538

private theorem log2_1054_lt_log3_665 :
    (1054 : ℝ) * Real.log 2 < (665 : ℝ) * Real.log 3 :=
  mul_log2_lt_mul_log3_of_nat (by decide) (Nat.le_of_ble_eq_true rfl)

private theorem log2_1538_lt_log3_971 :
    (1538 : ℝ) * Real.log 2 < (971 : ℝ) * Real.log 3 :=
  mul_log2_lt_mul_log3_of_nat (by decide) (Nat.le_of_ble_eq_true rfl)

private theorem log2_485_sub_log3_306_gt :
    (102 : ℝ) / 100000 < (485 : ℝ) * Real.log 2 - (306 : ℝ) * Real.log 3 := by
  have h := mul_log2_sub_mul_log3_gt_of_nat
    (p := 485) (q := 306) (c := 102000000000000000000000000000000000000000000000)
    (by decide) (Nat.le_of_ble_eq_true rfl)
  have hrew : ((102000000000000000000000000000000000000000000000 : ℕ) : ℝ) / ((10 : ℝ) ^ 50) =
      (102 : ℝ) / 100000 := by norm_num
  rwa [hrew] at h

/-- **Exact Farey-Neighbor Gap Bound for ALL `1 ≤ m ≤ 970`**:
using the adjacent convergents `485/306 > log₂ 3 > 1054/665` (`485 * 665 - 1054 * 306 = 1`),
every pair `(m, k)` with `1 ≤ m ≤ 970` and `3^m < 2^k` satisfies
`m < 300003 * (k * log 2 - m * log 3)`. -/
theorem farey_gap_le_970 {m k : ℕ} (hm1 : 1 ≤ m) (hm970 : m ≤ 970) (hpow : 3 ^ m < 2 ^ k) :
    (m : ℝ) < 300003 * ((k : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) := by
  have hlog_pos : 0 < (k : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 :=
    real_log_sub_pos_of_pow_lt hpow
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlower : 1054 * m < 665 * k := by
    have h1 : (1054 : ℝ) * (m : ℝ) * Real.log 2 < (665 : ℝ) * (k : ℝ) * Real.log 2 := by
      have hA : (m : ℝ) * ((1054 : ℝ) * Real.log 2) < (m : ℝ) * ((665 : ℝ) * Real.log 3) :=
        mul_lt_mul_of_pos_left log2_1054_lt_log3_665 hm_pos
      have hB : (665 : ℝ) * ((m : ℝ) * Real.log 3) < (665 : ℝ) * ((k : ℝ) * Real.log 2) := by
        linarith
      linarith
    have h2 : (1054 : ℝ) * (m : ℝ) < (665 : ℝ) * (k : ℝ) := by nlinarith
    have h3 : ((1054 * m : ℕ) : ℝ) < ((665 * k : ℕ) : ℝ) := by push_cast; exact h2
    exact Nat.cast_lt.mp h3
  have hupper : 485 * m ≤ 306 * k := by
    by_contra hlt
    push Not at hlt
    -- Farey determinant identity: `m = 665 * (485*m - 306*k) + 306 * (665*k - 1054*m) ≥ 971`.
    omega
  have hupperR : (485 : ℝ) * (m : ℝ) ≤ (306 : ℝ) * (k : ℝ) := by exact_mod_cast hupper
  have h306 : (m : ℝ) * ((485 : ℝ) * Real.log 2 - (306 : ℝ) * Real.log 3) ≤
      (306 : ℝ) * ((k : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) := by
    nlinarith [hupperR, hlog2_pos]
  have hgt : (m : ℝ) * ((102 : ℝ) / 100000) <
      (m : ℝ) * ((485 : ℝ) * Real.log 2 - (306 : ℝ) * Real.log 3) :=
    mul_lt_mul_of_pos_left log2_485_sub_log3_306_gt hm_pos
  linarith

/-- Whenever `k ≤ 1538` and `3^m < 2^k`, we automatically have `m ≤ 970`. -/
theorem compOddCount_le_970_of_pow_lt_1538 {m k : ℕ} (hk : k ≤ 1538) (hpow : 3 ^ m < 2 ^ k) :
    m ≤ 970 := by
  by_contra hge
  push Not at hge
  have hlog : (m : ℝ) * Real.log 3 < (k : ℝ) * Real.log 2 := by
    have := real_log_sub_pos_of_pow_lt hpow
    linarith
  have hm971 : (971 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 971 ≤ m)
  have hk1538 : (k : ℝ) ≤ (1538 : ℝ) := by exact_mod_cast hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h971 : (971 : ℝ) * Real.log 3 ≤ (m : ℝ) * Real.log 3 :=
    mul_le_mul_of_nonneg_right hm971 hlog3_pos.le
  have h1538 : (k : ℝ) * Real.log 2 ≤ (1538 : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hk1538 hlog2_pos.le
  linarith [log2_1538_lt_log3_971]

/-- **Massive Unconditional Infinite-Family Stopping-Time Equality (`m ≤ 970`)**:
for EVERY `n ≥ 2` with `hc : HasFiniteCoeffStoppingTime n`, if
`compOddCount (coeffStoppingTime n) n ≤ 970`, then
`HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`. -/
theorem stoppingTime_eq_of_compOddCount_le_970 {n : ℕ} (hn : 2 ≤ n)
    (hc : HasFiniteCoeffStoppingTime n)
    (hm : compOddCount (coeffStoppingTime n) n ≤ 970) :
    HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n := by
  by_cases hle100k : n ≤ 100000
  · rcases stoppingTime_eq_coeffStoppingTime_le_100000 n hn hle100k with ⟨hfin, _, heq⟩
    exact ⟨hfin, heq⟩
  · have hn_ge : 100001 ≤ n := by omega
    by_cases heven : n % 2 = 0
    · rcases stoppingTime_eq_one_of_even hn heven with ⟨hfin, _, hst, hcst⟩
      exact ⟨hfin, by rw [hst, hcst]⟩
    · have hodd : n % 2 = 1 := by omega
      rw [stoppingTime_eq_coeffStoppingTime_iff hc]
      set k := coeffStoppingTime n
      set m := compOddCount k n
      have hk1 : 1 ≤ k := coeffStoppingTime_pos hc
      have hm1 : 1 ≤ m := compOddCount_pos_of_odd hk1 hodd
      have hpow : 3 ^ m < 2 ^ k := pow_three_lt_pow_two_coeffStoppingTime hc
      have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
      have hgap := farey_gap_le_970 hm1 hm hpow
      have hlog_div := real_log_sub_le_div_of_pow_lt hpow
      have hdiff_lb : (3 : ℝ) ^ m * ((k : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) ≤
          ((2 ^ k - 3 ^ m : ℕ) : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlog_div h3m_pos.le
        rw [mul_div_cancel₀ _ (ne_of_gt h3m_pos)] at hmul
        exact hmul
      have hconst_le : (3 : ℝ) * (compConst k n : ℝ) ≤ (m : ℝ) * (3 : ℝ) ^ m := by
        exact_mod_cast three_mul_compConst_le_of_coeffStoppingTime hc
      have hn_R : (100001 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      have hgap_pos : 0 < (k : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 :=
        real_log_sub_pos_of_pow_lt hpow
      have hstrict : (compConst k n : ℝ) < (n : ℝ) * ((2 ^ k - 3 ^ m : ℕ) : ℝ) := by
        have h1 : (m : ℝ) < 3 * (n : ℝ) * ((k : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3) := by
          nlinarith
        have h2 : (m : ℝ) * (3 : ℝ) ^ m <
            3 * (n : ℝ) * ((3 : ℝ) ^ m * ((k : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)) := by
          have := mul_lt_mul_of_pos_right h1 h3m_pos
          linarith
        have h3 : 3 * (n : ℝ) * ((3 : ℝ) ^ m * ((k : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)) ≤
            3 * (n : ℝ) * ((2 ^ k - 3 ^ m : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hdiff_lb (by positivity)
        linarith
      have hcast : ((n * (2 ^ k - 3 ^ m) : ℕ) : ℝ) = (n : ℝ) * ((2 ^ k - 3 ^ m : ℕ) : ℝ) := by
        push_cast; rfl
      rw [← hcast] at hstrict
      exact Nat.cast_lt.mp hstrict

/-- **Massive Unconditional Infinite-Family Stopping-Time Equality (`σ_c(n) ≤ 1538`)**:
upgrading `stoppingTime_eq_of_coeffStoppingTime_le_16` by nearly `100×` to the exact sharp
threshold before the `1539 / 971` convergent: for EVERY integer `n ≥ 2` (without upper bound!)
whose coefficient stopping time satisfies `coeffStoppingTime n ≤ 1538`,
`HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`! -/
theorem stoppingTime_eq_of_coeffStoppingTime_le_1538 {n : ℕ} (hn : 2 ≤ n)
    (hc : HasFiniteCoeffStoppingTime n) (hle : coeffStoppingTime n ≤ 1538) :
    HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n :=
  stoppingTime_eq_of_compOddCount_le_970 hn hc
    (compOddCount_le_970_of_pow_lt_1538 hle (pow_three_lt_pow_two_coeffStoppingTime hc))

end SharpFiniteCutoff1538

end
