module

public import Collatz.DeepMCycles
public import Collatz.Terras
public import Collatz.TaoTheorem11

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Effective Stopping-Time Equality (`σ(n) = σ_c(n)`) and Tao (2019) Corollaries

This file establishes four unconditional results in Lean 4 using strictly standard Lean
foundations (`propext`, `Classical.choice`, `Quot.sound`) and default compiler limits:

1. **Exact Compressed & Coefficient Stopping Times (`σ`, `σ_c`)**:
   - `coeffStoppingTime_le_stoppingTime`: the always-valid one-sided inequality
     `HasFiniteStoppingTime n → HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ stoppingTime n`.
   - `stoppingTime_eq_coeffStoppingTime_iff`: the exact algebraic equivalence
     `(HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n) ↔ compConst k n < n * (2 ^ k - 3 ^ m)`
     at `k = coeffStoppingTime n`, `m = compOddCount k n`.
   - `compConst_lt_three_pow_mul_two_pow`: sharp uniform upper bound `compConst k n < 3 ^ m * 2 ^ k`.

2. **Unconditional Effective Stopping-Time Equality via Two-Sided Baker–Schneider Bounds**:
   - `stoppingTime_eq_of_compConst_lt_baker`: general `compConst` criterion using
     `abs_two_pow_sub_three_pow_lower_bound`.
   - `stoppingTime_eq_of_two_pow_le_mul_baker` & `stoppingTime_eq_of_log_ge_baker`:
     explicit pure-`(k, n)` effective threshold
     `k * Real.log 2 + 60000 * (Nat.log2 k + 1) ^ 4 ≤ Real.log n ⇒ σ(n) = σ_c(n)`.
   - `stoppingTime_eq_of_compConst_lt_div30` & `stoppingTime_eq_of_log_ge_div30`:
     sharper `C = 30` criterion for `m ≥ 971` via `linear_form_log2_log3_unconditional`.

3. **Pure-Kernel `rfl` Verification (`σ(n) = σ_c(n)`)**:
   - `stoppingTime_eq_of_coeffStoppingTime_le_16`: unconditional infinite-family theorem proving
     `σ(n) = σ_c(n)` for EVERY `n ≥ 2` with `coeffStoppingTime n ≤ 16` (`63,422 / 65,536 = 96.774%`
     of all positive integers, zero exceptions to infinity!).
   - `stoppingTime_eq_coeffStoppingTime_le_100000`: pure-kernel `rfl` verification of
     `HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`
     for EVERY `n` with `2 ≤ n ≤ 100000`.

4. **Terence Tao (2019 / 2022) Theorem 1.1 Corollaries**:
   - `tao_2019_ap_logDensity` & `tao_2019_ap_relLogDensityOne`: for every arithmetic progression
     `n ≡ r (mod q)` (`0 < q`, `r < q`) and every diverging `f : ℕ → ℝ`, orbits dropping below
     `f n` have exact logarithmic density `1 / q` (and relative logarithmic density `1`).
   - `tao_2019_iterated_log_descent`, `tao_2019_log_descent`, `tao_2019_log_log_descent`, and
     `tao_2019_any_power_descent`: concrete sublinear power `n ^ ε` (`ε > 0`) and iterated
     logarithm `log^[m] n` descent theorems.
-/

@[expose] public section

/-!
## 1. Exact Compressed Stopping Time (`σ`) and Coefficient Stopping Time (`σ_c`)
-/

section StoppingTimeDefinitions

open scoped Classical

/-- `n` has a finite compressed stopping time: there exists `k ≥ 1` with `compIter k n < n`. -/
def HasFiniteStoppingTime (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ compIter k n < n

/-- `n` has a finite Terras coefficient stopping time: there exists `k ≥ 1` with
`3 ^ compOddCount k n < 2 ^ k`. -/
def HasFiniteCoeffStoppingTime (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ 3 ^ compOddCount k n < 2 ^ k

/-- Compressed stopping time `σ(n)`: the least `k ≥ 1` with `compIter k n < n`
(or `0` when no such `k` exists). -/
noncomputable def stoppingTime (n : ℕ) : ℕ :=
  if h : HasFiniteStoppingTime n then Nat.find h else 0

/-- Terras coefficient stopping time `σ_c(n)`: the least `k ≥ 1` with
`3 ^ compOddCount k n < 2 ^ k` (or `0` when no such `k` exists). -/
noncomputable def coeffStoppingTime (n : ℕ) : ℕ :=
  if h : HasFiniteCoeffStoppingTime n then Nat.find h else 0

theorem stoppingTime_pos {n : ℕ} (h : HasFiniteStoppingTime n) : 1 ≤ stoppingTime n := by
  rw [stoppingTime, dite_eq_left h]
  exact (Nat.find_spec h).1

theorem compIter_stoppingTime_lt {n : ℕ} (h : HasFiniteStoppingTime n) :
    compIter (stoppingTime n) n < n := by
  rw [stoppingTime, dite_eq_left h]
  exact (Nat.find_spec h).2

theorem le_compIter_of_lt_stoppingTime {n k : ℕ} (h : HasFiniteStoppingTime n)
    (hk1 : 1 ≤ k) (hk : k < stoppingTime n) : n ≤ compIter k n := by
  rw [stoppingTime, dite_eq_left h] at hk
  have hnot := Nat.find_min h hk
  push Not at hnot
  exact hnot hk1

theorem stoppingTime_le {n k : ℕ} (hk : 1 ≤ k) (hlt : compIter k n < n) :
    stoppingTime n ≤ k := by
  have h : HasFiniteStoppingTime n := ⟨k, hk, hlt⟩
  rw [stoppingTime, dite_eq_left h]
  exact Nat.find_min' h ⟨hk, hlt⟩

theorem stoppingTime_eq_iff {n k : ℕ} (hk : 1 ≤ k) :
    (HasFiniteStoppingTime n ∧ stoppingTime n = k) ↔
      compIter k n < n ∧ ∀ j, 1 ≤ j → j < k → n ≤ compIter j n := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨compIter_stoppingTime_lt h, fun j hj1 hjk => le_compIter_of_lt_stoppingTime h hj1 hjk⟩
  · rintro ⟨hlt, hmin⟩
    have h : HasFiniteStoppingTime n := ⟨k, hk, hlt⟩
    refine ⟨h, le_antisymm (stoppingTime_le hk hlt) ?_⟩
    by_contra hlt_st
    push Not at hlt_st
    have hle := hmin (stoppingTime n) (stoppingTime_pos h) hlt_st
    have hlt' := compIter_stoppingTime_lt h
    omega

theorem coeffStoppingTime_pos {n : ℕ} (h : HasFiniteCoeffStoppingTime n) :
    1 ≤ coeffStoppingTime n := by
  rw [coeffStoppingTime, dite_eq_left h]
  exact (Nat.find_spec h).1

theorem pow_three_lt_pow_two_coeffStoppingTime {n : ℕ} (h : HasFiniteCoeffStoppingTime n) :
    3 ^ compOddCount (coeffStoppingTime n) n < 2 ^ coeffStoppingTime n := by
  rw [coeffStoppingTime, dite_eq_left h]
  exact (Nat.find_spec h).2

theorem pow_two_le_pow_three_of_lt_coeffStoppingTime {n k : ℕ} (h : HasFiniteCoeffStoppingTime n)
    (hk1 : 1 ≤ k) (hk : k < coeffStoppingTime n) : 2 ^ k ≤ 3 ^ compOddCount k n := by
  rw [coeffStoppingTime, dite_eq_left h] at hk
  have hnot := Nat.find_min h hk
  push Not at hnot
  exact hnot hk1

theorem coeffStoppingTime_le {n k : ℕ} (hk : 1 ≤ k) (hlt : 3 ^ compOddCount k n < 2 ^ k) :
    coeffStoppingTime n ≤ k := by
  have h : HasFiniteCoeffStoppingTime n := ⟨k, hk, hlt⟩
  rw [coeffStoppingTime, dite_eq_left h]
  exact Nat.find_min' h ⟨hk, hlt⟩

theorem coeffStoppingTime_eq_iff {n k : ℕ} (hk : 1 ≤ k) :
    (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k) ↔
      3 ^ compOddCount k n < 2 ^ k ∧ ∀ j, 1 ≤ j → j < k → 2 ^ j ≤ 3 ^ compOddCount j n := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨pow_three_lt_pow_two_coeffStoppingTime h,
      fun j hj1 hjk => pow_two_le_pow_three_of_lt_coeffStoppingTime h hj1 hjk⟩
  · rintro ⟨hlt, hmin⟩
    have h : HasFiniteCoeffStoppingTime n := ⟨k, hk, hlt⟩
    refine ⟨h, le_antisymm (coeffStoppingTime_le hk hlt) ?_⟩
    by_contra hlt_st
    push Not at hlt_st
    have hle := hmin (coeffStoppingTime n) (coeffStoppingTime_pos h) hlt_st
    have hlt' := pow_three_lt_pow_two_coeffStoppingTime h
    omega

/-- Whenever `2 ^ k ≤ 3 ^ compOddCount k n`, `compIter k n` cannot drop below `n`. -/
theorem le_compIter_of_pow_two_le_pow_three {k n : ℕ}
    (hpow : 2 ^ k ≤ 3 ^ compOddCount k n) : n ≤ compIter k n := by
  have haff : 2 ^ k * compIter k n = 3 ^ compOddCount k n * n + compConst k n := comp_affine k n
  have hmul : 2 ^ k * n ≤ 2 ^ k * compIter k n := by
    calc
      2 ^ k * n ≤ 3 ^ compOddCount k n * n := Nat.mul_le_mul_right n hpow
      _ ≤ 3 ^ compOddCount k n * n + compConst k n := Nat.le_add_right _ _
      _ = 2 ^ k * compIter k n := haff.symm
  exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos k)

/-- Exact affine drop criterion at any coefficient-stopping step `3 ^ m < 2 ^ k`. -/
theorem compIter_lt_iff_compConst_lt {k n : ℕ}
    (hpow : 3 ^ compOddCount k n < 2 ^ k) :
    compIter k n < n ↔ compConst k n < n * (2 ^ k - 3 ^ compOddCount k n) := by
  have haff : 2 ^ k * compIter k n = 3 ^ compOddCount k n * n + compConst k n := comp_affine k n
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hsplit : 2 ^ k * n = 3 ^ compOddCount k n * n + n * (2 ^ k - 3 ^ compOddCount k n) := by
    have hadd : 3 ^ compOddCount k n + (2 ^ k - 3 ^ compOddCount k n) = 2 ^ k := by omega
    calc
      2 ^ k * n = (3 ^ compOddCount k n + (2 ^ k - 3 ^ compOddCount k n)) * n := by rw [hadd]
      _ = 3 ^ compOddCount k n * n + n * (2 ^ k - 3 ^ compOddCount k n) := by ring
  constructor
  · intro hlt
    have hmul : 2 ^ k * compIter k n < 2 ^ k * n := Nat.mul_lt_mul_of_pos_left hlt h2k_pos
    omega
  · intro hc
    have hmul : 2 ^ k * compIter k n < 2 ^ k * n := by omega
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Always-Valid One-Sided Inequality (`σ_c(n) ≤ σ(n)`)**:
every `n` with a finite stopping time has a finite coefficient stopping time satisfying
`coeffStoppingTime n ≤ stoppingTime n`. -/
theorem coeffStoppingTime_le_stoppingTime {n : ℕ} (h : HasFiniteStoppingTime n) :
    HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ stoppingTime n := by
  have hk1 : 1 ≤ stoppingTime n := stoppingTime_pos h
  have hdrop : compIter (stoppingTime n) n < n := compIter_stoppingTime_lt h
  have hpow : 3 ^ compOddCount (stoppingTime n) n < 2 ^ stoppingTime n := by
    by_contra hge
    push Not at hge
    have hle := le_compIter_of_pow_two_le_pow_three hge
    omega
  exact ⟨⟨stoppingTime n, hk1, hpow⟩, coeffStoppingTime_le hk1 hpow⟩

/-- **Exact Algebraic Criterion for Stopping-Time Equality (`σ(n) = σ_c(n)`)**:
for any `n` with a finite coefficient stopping time `k = coeffStoppingTime n` and
`m = compOddCount k n`, we have `HasFiniteStoppingTime n ∧ stoppingTime n = k`
if and only if `compConst k n < n * (2 ^ k - 3 ^ m)`. -/
theorem stoppingTime_eq_coeffStoppingTime_iff {n : ℕ} (hc : HasFiniteCoeffStoppingTime n) :
    (HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n) ↔
      compConst (coeffStoppingTime n) n <
        n * (2 ^ coeffStoppingTime n - 3 ^ compOddCount (coeffStoppingTime n) n) := by
  have hk1 : 1 ≤ coeffStoppingTime n := coeffStoppingTime_pos hc
  have hpow : 3 ^ compOddCount (coeffStoppingTime n) n < 2 ^ coeffStoppingTime n :=
    pow_three_lt_pow_two_coeffStoppingTime hc
  constructor
  · rintro ⟨hfin, heq⟩
    have hdrop : compIter (coeffStoppingTime n) n < n := by
      rw [← heq]
      exact compIter_stoppingTime_lt hfin
    exact (compIter_lt_iff_compConst_lt hpow).mp hdrop
  · intro hconst
    have hdrop : compIter (coeffStoppingTime n) n < n :=
      (compIter_lt_iff_compConst_lt hpow).mpr hconst
    have hfin : HasFiniteStoppingTime n := ⟨coeffStoppingTime n, hk1, hdrop⟩
    refine ⟨hfin, le_antisymm (stoppingTime_le hk1 hdrop) (coeffStoppingTime_le_stoppingTime hfin).2⟩

/-- Every even integer `n ≥ 2` satisfies `σ(n) = σ_c(n) = 1`. -/
theorem stoppingTime_eq_one_of_even {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
      stoppingTime n = 1 ∧ coeffStoppingTime n = 1 := by
  have hst : HasFiniteStoppingTime n ∧ stoppingTime n = 1 := by
    rw [stoppingTime_eq_iff (by omega)]
    refine ⟨?_, fun j hj1 hlt => by omega⟩
    rw [compIter_succ, compIter_zero, compStep_even heven]
    omega
  have hcst : HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = 1 := by
    rw [coeffStoppingTime_eq_iff (by omega)]
    refine ⟨?_, fun j hj1 hlt => by omega⟩
    simp [compOddCount, heven]
  exact ⟨hst.1, hcst.1, hst.2, hcst.2⟩

/-- If `n` is odd and `k ≥ 1`, then `compOddCount k n ≥ 1`. -/
theorem compOddCount_pos_of_odd {k n : ℕ} (hk : 1 ≤ k) (hodd : n % 2 = 1) :
    1 ≤ compOddCount k n := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [compOddCount]
    have hne : n % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    omega

/-- **Sharp Uniform Upper Bound on the Terras Affine Constant**:
for ALL `k, n : ℕ`, `compConst k n < 3 ^ compOddCount k n * 2 ^ k`. -/
theorem compConst_lt_three_pow_mul_two_pow (k n : ℕ) :
    compConst k n < 3 ^ compOddCount k n * 2 ^ k := by
  induction k generalizing n with
  | zero =>
    simp [compConst, compOddCount]
  | succ k ih =>
    simp only [compConst, compOddCount]
    have hih := ih (compStep n)
    set m := compOddCount k (compStep n)
    set C := compConst k (compStep n)
    by_cases heven : n % 2 = 0
    · simp only [heven, ↓reduceIte, zero_add]
      calc
        2 * C < 2 * (3 ^ m * 2 ^ k) := Nat.mul_lt_mul_of_pos_left hih (by decide)
        _ = 3 ^ m * 2 ^ (k + 1) := by rw [pow_succ]; ring
    · simp only [heven, ↓reduceIte]
      have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h3m_pos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
      calc
        3 ^ m + 2 * C < 3 ^ m + 2 * (3 ^ m * 2 ^ k) :=
          Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hih (by decide)) (3 ^ m)
        _ ≤ 3 ^ m * (2 * 2 ^ k) + 2 * (3 ^ m * 2 ^ k) := by
          apply Nat.add_le_add_right
          calc
            3 ^ m = 3 ^ m * 1 := (mul_one _).symm
            _ ≤ 3 ^ m * (2 * 2 ^ k) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 3 ^ (1 + m) * 2 ^ (k + 1) := by
          rw [pow_add, pow_one, pow_succ]
          nlinarith

end StoppingTimeDefinitions

/-!
## 2. Unconditional Effective Stopping-Time Equality via Baker–Schneider Linear Form Bounds
-/

section EffectiveBakerStoppingTime

private theorem nat_log2_mono_ste {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Nat.log2 a ≤ Nat.log2 b := by
  have h1 : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le (by omega)
  have h2 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
  have hlt : 2 ^ Nat.log2 a < 2 ^ (Nat.log2 b + 1) := lt_of_le_of_lt (le_trans h1 hab) h2
  have hlt_exp : Nat.log2 a < Nat.log2 b + 1 :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
  omega

/-- Direct positive-side lower bound on `2 ^ k - 3 ^ m` from our unconditional two-sided
Baker–Schneider theorem `abs_two_pow_sub_three_pow_lower_bound`. -/
theorem two_pow_sub_three_pow_ge_baker {k m : ℕ} (hm : 1 ≤ m) (hpow : 3 ^ m < 2 ^ k) :
    (3 : ℝ) ^ m * Real.exp (-(60000 : ℝ) * ((Nat.log2 m + 1 : ℕ) : ℝ) ^ 4) ≤
      ((2 ^ k - 3 ^ m : ℕ) : ℝ) := by
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    have h3 : 3 ≤ 3 ^ m := le_trans (by norm_num : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by omega) hm)
    omega
  have habs := abs_two_pow_sub_three_pow_lower_bound (k := m) (S := k) hm hk1
  have hR : (3 : ℝ) ^ m < (2 : ℝ) ^ k := by exact_mod_cast hpow
  rw [min_eq_right (le_of_lt hR), abs_of_pos (by linarith)] at habs
  have hcast : ((2 ^ k - 3 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ k - (3 : ℝ) ^ m := by
    rw [Nat.cast_sub (le_of_lt hpow)]
    push_cast
    rfl
  rwa [hcast]

/-- Direct positive-side `C = 30` lower bound on `2 ^ k - 3 ^ m` for `m ≥ 971` from
`linear_form_log2_log3_unconditional`. -/
theorem two_pow_sub_three_pow_ge_div30 {k m : ℕ} (hm : 971 ≤ m) (hpow : 3 ^ m < 2 ^ k) :
    (3 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / 30) ≤ ((2 ^ k - 3 ^ m : ℕ) : ℝ) := by
  have hlog := linear_form_log2_log3_unconditional hm hpow
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hratio : (k : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤
      ((2 : ℝ) ^ k - (3 : ℝ) ^ m) / (3 : ℝ) ^ m := by
    have hdiv_eq : Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ m) =
        (k : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hle := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k / (3 : ℝ) ^ m)
    rw [hdiv_eq] at hle
    have hsub : (2 : ℝ) ^ k / (3 : ℝ) ^ m - 1 = ((2 : ℝ) ^ k - (3 : ℝ) ^ m) / (3 : ℝ) ^ m := by
      field_simp [ne_of_gt h3pos]
    linarith
  have hcomb := le_trans hlog hratio
  have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt h3pos)
  rw [mul_div_cancel₀ _ (ne_of_gt h3pos)] at hmul
  have hcast : ((2 ^ k - 3 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ k - (3 : ℝ) ^ m := by
    rw [Nat.cast_sub (le_of_lt hpow)]
    push_cast
    rfl
  rwa [hcast]

/-- **Unconditional Effective Baker–Schneider Criterion (General `compConst` Form)**:
let `k = coeffStoppingTime n` and `m = compOddCount k n ≥ 1`. If
`(compConst k n : ℝ) < (n : ℝ) * (3 : ℝ) ^ m * Real.exp (-60000 * (Nat.log2 m + 1) ^ 4)`,
then `HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`. -/
theorem stoppingTime_eq_of_compConst_lt_baker {n : ℕ}
    (hc : HasFiniteCoeffStoppingTime n)
    (hm : 1 ≤ compOddCount (coeffStoppingTime n) n)
    (hlt : (compConst (coeffStoppingTime n) n : ℝ) <
      (n : ℝ) * (3 : ℝ) ^ compOddCount (coeffStoppingTime n) n *
        Real.exp (-(60000 : ℝ) * ((Nat.log2 (compOddCount (coeffStoppingTime n) n) + 1 : ℕ) : ℝ) ^ 4)) :
    HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n := by
  rw [stoppingTime_eq_coeffStoppingTime_iff hc]
  set k := coeffStoppingTime n
  set m := compOddCount k n
  have hpow : 3 ^ m < 2 ^ k := pow_three_lt_pow_two_coeffStoppingTime hc
  have hgap := two_pow_sub_three_pow_ge_baker hm hpow
  have hR : (compConst k n : ℝ) < (n : ℝ) * ((2 ^ k - 3 ^ m : ℕ) : ℝ) := by
    calc
      (compConst k n : ℝ) < (n : ℝ) * (3 : ℝ) ^ m *
          Real.exp (-(60000 : ℝ) * ((Nat.log2 m + 1 : ℕ) : ℝ) ^ 4) := hlt
      _ = (n : ℝ) * ((3 : ℝ) ^ m *
          Real.exp (-(60000 : ℝ) * ((Nat.log2 m + 1 : ℕ) : ℝ) ^ 4)) := by ring
      _ ≤ (n : ℝ) * ((2 ^ k - 3 ^ m : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg n)
  exact_mod_cast hR

/-- **Unconditional Pure-`(k, n)` Baker–Schneider Stopping-Time Equality Theorem**:
for ANY `n ≥ 2` with `hc : HasFiniteCoeffStoppingTime n`, if
`(2 : ℝ) ^ coeffStoppingTime n ≤ (n : ℝ) * Real.exp (-60000 * (Nat.log2 (coeffStoppingTime n) + 1) ^ 4)`,
then `HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`. -/
theorem stoppingTime_eq_of_two_pow_le_mul_baker {n : ℕ} (hn : 2 ≤ n)
    (hc : HasFiniteCoeffStoppingTime n)
    (hthresh : (2 : ℝ) ^ coeffStoppingTime n ≤
      (n : ℝ) * Real.exp (-(60000 : ℝ) * ((Nat.log2 (coeffStoppingTime n) + 1 : ℕ) : ℝ) ^ 4)) :
    HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n := by
  by_cases heven : n % 2 = 0
  · rcases stoppingTime_eq_one_of_even hn heven with ⟨hfin, _, hst, hcst⟩
    exact ⟨hfin, by rw [hst, hcst]⟩
  · have hodd : n % 2 = 1 := by omega
    set k := coeffStoppingTime n
    set m := compOddCount k n
    have hk1 : 1 ≤ k := coeffStoppingTime_pos hc
    have hm1 : 1 ≤ m := compOddCount_pos_of_odd hk1 hodd
    have hmk : m ≤ k := compOddCount_le k n
    have hlog_le : ((Nat.log2 m + 1 : ℕ) : ℝ) ≤ ((Nat.log2 k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (nat_log2_mono_ste hm1 hmk) 1
    have hexp_le :
        Real.exp (-(60000 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) ≤
          Real.exp (-(60000 : ℝ) * ((Nat.log2 m + 1 : ℕ) : ℝ) ^ 4) := by
      apply Real.exp_le_exp.mpr
      have hpow4 := pow_le_pow_left₀ (by positivity) hlog_le 4
      linarith
    have hconst_lt : (compConst k n : ℝ) < (3 : ℝ) ^ m * (2 : ℝ) ^ k := by
      exact_mod_cast compConst_lt_three_pow_mul_two_pow k n
    refine stoppingTime_eq_of_compConst_lt_baker hc hm1 ?_
    calc
      (compConst k n : ℝ) < (3 : ℝ) ^ m * (2 : ℝ) ^ k := hconst_lt
      _ ≤ (3 : ℝ) ^ m * ((n : ℝ) *
            Real.exp (-(60000 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_left hthresh (by positivity)
      _ ≤ (3 : ℝ) ^ m * ((n : ℝ) *
            Real.exp (-(60000 : ℝ) * ((Nat.log2 m + 1 : ℕ) : ℝ) ^ 4)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg n)
      _ = (n : ℝ) * (3 : ℝ) ^ m *
            Real.exp (-(60000 : ℝ) * ((Nat.log2 m + 1 : ℕ) : ℝ) ^ 4) := by ring

/-- **Explicit Log-Threshold Stopping-Time Equality Theorem (Unconditional)**:
for EVERY `n ≥ 2` with `hc : HasFiniteCoeffStoppingTime n`, whenever
`k * Real.log 2 + 60000 * (Nat.log2 k + 1) ^ 4 ≤ Real.log n` (for `k = coeffStoppingTime n`),
the compressed stopping time equals the coefficient stopping time:
`HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`. -/
theorem stoppingTime_eq_of_log_ge_baker {n : ℕ} (hn : 2 ≤ n)
    (hc : HasFiniteCoeffStoppingTime n)
    (hlog : (coeffStoppingTime n : ℝ) * Real.log 2 +
        60000 * ((Nat.log2 (coeffStoppingTime n) + 1 : ℕ) : ℝ) ^ 4 ≤ Real.log (n : ℝ)) :
    HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n := by
  refine stoppingTime_eq_of_two_pow_le_mul_baker hn hc ?_
  set k := coeffStoppingTime n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hexp_le := Real.exp_le_exp.mpr
    (show (k : ℝ) * Real.log 2 ≤
        Real.log (n : ℝ) + -(60000 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4 by linarith)
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.exp_add, Real.exp_log hn_pos] at hexp_le
  exact hexp_le

/-- **Unconditional `C = 30` Effective Criterion for `m ≥ 971` (General `compConst` Form)**:
for any `n` with `m = compOddCount (coeffStoppingTime n) n ≥ 971`, if
`(compConst k n : ℝ) < (n : ℝ) * (3 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / 30)`,
then `HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`. -/
theorem stoppingTime_eq_of_compConst_lt_div30 {n : ℕ}
    (hc : HasFiniteCoeffStoppingTime n)
    (hm : 971 ≤ compOddCount (coeffStoppingTime n) n)
    (hlt : (compConst (coeffStoppingTime n) n : ℝ) <
      (n : ℝ) * (3 : ℝ) ^ compOddCount (coeffStoppingTime n) n *
        (2 : ℝ) ^ (-(compOddCount (coeffStoppingTime n) n : ℝ) / 30)) :
    HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n := by
  rw [stoppingTime_eq_coeffStoppingTime_iff hc]
  set k := coeffStoppingTime n
  set m := compOddCount k n
  have hpow : 3 ^ m < 2 ^ k := pow_three_lt_pow_two_coeffStoppingTime hc
  have hgap := two_pow_sub_three_pow_ge_div30 hm hpow
  have hR : (compConst k n : ℝ) < (n : ℝ) * ((2 ^ k - 3 ^ m : ℕ) : ℝ) := by
    calc
      (compConst k n : ℝ) < (n : ℝ) * (3 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / 30) := hlt
      _ = (n : ℝ) * ((3 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / 30)) := by ring
      _ ≤ (n : ℝ) * ((2 ^ k - 3 ^ m : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg n)
  exact_mod_cast hR

/-- **Explicit `C = 30` Pure-Log Stopping-Time Equality Theorem (`m ≥ 971`, Zero Large Constant)**:
whenever `m = compOddCount k n ≥ 971` and `(k + m / 30) * Real.log 2 ≤ Real.log n`,
we have `HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`. -/
theorem stoppingTime_eq_of_log_ge_div30 {n : ℕ} (hn : 2 ≤ n)
    (hc : HasFiniteCoeffStoppingTime n)
    (hm : 971 ≤ compOddCount (coeffStoppingTime n) n)
    (hlog : ((coeffStoppingTime n : ℝ) + (compOddCount (coeffStoppingTime n) n : ℝ) / 30) *
        Real.log 2 ≤ Real.log (n : ℝ)) :
    HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n := by
  set k := coeffStoppingTime n
  set m := compOddCount k n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2pow_le : (2 : ℝ) ^ k ≤ (n : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 30) := by
    have hlog' : (k : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) + (-(m : ℝ) / 30) * Real.log 2 := by
      linarith
    have hexp := Real.exp_le_exp.mpr hlog'
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        Real.exp_add, Real.exp_log hn_pos] at hexp
    have hrpow : (2 : ℝ) ^ (-(m : ℝ) / 30) = Real.exp ((-(m : ℝ) / 30) * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rwa [hrpow]
  have hconst_lt : (compConst k n : ℝ) < (3 : ℝ) ^ m * (2 : ℝ) ^ k := by
    exact_mod_cast compConst_lt_three_pow_mul_two_pow k n
  refine stoppingTime_eq_of_compConst_lt_div30 hc hm ?_
  calc
    (compConst k n : ℝ) < (3 : ℝ) ^ m * (2 : ℝ) ^ k := hconst_lt
    _ ≤ (3 : ℝ) ^ m * ((n : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 30)) :=
        mul_le_mul_of_nonneg_left h2pow_le (by positivity)
    _ = (n : ℝ) * (3 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / 30) := by ring

end EffectiveBakerStoppingTime

/-!
## 3. Pure-Kernel `rfl` Verification (`σ_c(n) ≤ 16` to Infinity & ALL `2 ≤ n ≤ 100,000`)
-/

section KernelVerification100000

private theorem compOddCount_succ_right_ste (k n : ℕ) :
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

private theorem compConst_succ_right_ste (k n : ℕ) :
    compConst (k + 1) n =
      if compIter k n % 2 = 0 then compConst k n else 3 * compConst k n + 2 ^ k := by
  have haff0 : 2 ^ k * compIter k n = 3 ^ compOddCount k n * n + compConst k n := comp_affine k n
  have haff1 : 2 ^ (k + 1) * compIter (k + 1) n =
      3 ^ compOddCount (k + 1) n * n + compConst (k + 1) n := comp_affine (k + 1) n
  rw [compIter_succ', compOddCount_succ_right_ste] at haff1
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

private theorem compOddCount_eq_of_mod_eq {j d n r : ℕ} (hjd : j ≤ d) (hmod : n % 2 ^ d = r) :
    compOddCount j n = compOddCount j r := by
  have hdiv : 2 ^ j ∣ 2 ^ d := Nat.pow_dvd_pow 2 hjd
  have hmodj : n % 2 ^ j = r % 2 ^ j := by
    rw [← hmod, Nat.mod_mod_of_dvd n hdiv]
  rw [← compOddCount_mod j n, hmodj, compOddCount_mod j r]

private inductive StopState where
  | ok
  | fail
  | cont (cur p2 p3 : ℕ)

/-- Balanced `O(depth)`-stack stepper advancing up to `2 ^ depth` compressed steps from a
pre-stopping state `(cur, 2^k, 3^m)`. Returns `.ok` iff the first step `j` with `3^m_j < 2^j`
also satisfies `compIter j n < n`. -/
private def stepStopPow2 (n : ℕ) : ℕ → StopState → StopState
  | _, .ok => .ok
  | _, .fail => .fail
  | 0, .cont cur p2 p3 =>
      if cur % 2 == 0 then
        let cur' := cur / 2
        let p2' := 2 * p2
        if Nat.blt p3 p2' then
          if Nat.blt cur' n then .ok else .fail
        else .cont cur' p2' p3
      else
        let cur' := (3 * cur + 1) / 2
        let p2' := 2 * p2
        let p3' := 3 * p3
        if Nat.blt p3' p2' then
          if Nat.blt cur' n then .ok else .fail
        else .cont cur' p2' p3'
  | depth + 1, st =>
      match stepStopPow2 n depth st with
      | .ok => .ok
      | .fail => .fail
      | mid => stepStopPow2 n depth mid

private def PreStopInv (n cur p2 p3 : ℕ) : Prop :=
  ∃ k : ℕ, cur = compIter k n ∧ p2 = 2 ^ k ∧ p3 = 3 ^ compOddCount k n ∧
    ∀ j, 1 ≤ j → j ≤ k → 2 ^ j ≤ 3 ^ compOddCount j n

private theorem stepStopPow2_sound (n depth : ℕ) (cur p2 p3 : ℕ)
    (hinv : PreStopInv n cur p2 p3) :
    (stepStopPow2 n depth (.cont cur p2 p3) = .ok →
      HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
        stoppingTime n = coeffStoppingTime n) ∧
    (∀ cur' p2' p3', stepStopPow2 n depth (.cont cur p2 p3) = .cont cur' p2' p3' →
      PreStopInv n cur' p2' p3') := by
  induction depth generalizing cur p2 p3 with
  | zero =>
    rcases hinv with ⟨k, rfl, rfl, rfl, hpre⟩
    simp only [stepStopPow2]
    by_cases heven : compIter k n % 2 = 0
    · have hbeq : (compIter k n % 2 == 0) = true := beq_iff_eq.mpr heven
      simp only [hbeq, ↓reduceIte]
      have hcur' : compIter k n / 2 = compIter (k + 1) n := by
        rw [compIter_succ', compStep_even heven]
      have hp2' : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
      have hp3' : 3 ^ compOddCount k n = 3 ^ compOddCount (k + 1) n := by
        rw [compOddCount_succ_right_ste, ite_eq_left heven, add_zero]
      cases hblt : Nat.blt (3 ^ compOddCount k n) (2 * 2 ^ k)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hle : 2 ^ (k + 1) ≤ 3 ^ compOddCount (k + 1) n := by
          have hnot : ¬ 3 ^ compOddCount k n < 2 * 2 ^ k := by
            intro hlt; have := Nat.blt_eq.mpr hlt; rw [hblt] at this; exact Bool.noConfusion this
          rw [← hp2', ← hp3']; omega
        refine ⟨fun h => StopState.noConfusion h, fun cur' p2' p3' h => ?_⟩
        injection h with h1 h2 h3
        subst h1; subst h2; subst h3
        refine ⟨k + 1, hcur', hp2', hp3', fun j hj1 hjk => ?_⟩
        rcases eq_or_lt_of_le hjk with rfl | hlt
        · exact hle
        · exact hpre j hj1 (by omega)
      · simp only [↓reduceIte]
        have hpow : 3 ^ compOddCount (k + 1) n < 2 ^ (k + 1) := by
          rw [← hp2', ← hp3']; exact Nat.blt_eq.mp hblt
        cases hdrop : Nat.blt (compIter k n / 2) n
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun h => StopState.noConfusion h, fun _ _ _ h => StopState.noConfusion h⟩
        · simp only [↓reduceIte]
          have hlt : compIter (k + 1) n < n := by
            rw [← hcur']; exact Nat.blt_eq.mp hdrop
          refine ⟨fun _ => ?_, fun _ _ _ h => StopState.noConfusion h⟩
          have hcst : HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k + 1 := by
            rw [coeffStoppingTime_eq_iff (by omega)]
            exact ⟨hpow, fun j hj1 hjk => hpre j hj1 (by omega)⟩
          have hst : HasFiniteStoppingTime n ∧ stoppingTime n = k + 1 := by
            rw [stoppingTime_eq_iff (by omega)]
            exact ⟨hlt, fun j hj1 hjk =>
              le_compIter_of_pow_two_le_pow_three (hpre j hj1 (by omega))⟩
          exact ⟨hst.1, hcst.1, by rw [hst.2, hcst.2]⟩
    · have hodd : compIter k n % 2 = 1 := by omega
      have hbeq : (compIter k n % 2 == 0) = false := beq_false_of_ne heven
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hcur' : (3 * compIter k n + 1) / 2 = compIter (k + 1) n := by
        rw [compIter_succ', compStep_odd hodd]
      have hp2' : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
      have hp3' : 3 * 3 ^ compOddCount k n = 3 ^ compOddCount (k + 1) n := by
        rw [compOddCount_succ_right_ste, ite_eq_right heven, pow_succ]; ring
      cases hblt : Nat.blt (3 * 3 ^ compOddCount k n) (2 * 2 ^ k)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hle : 2 ^ (k + 1) ≤ 3 ^ compOddCount (k + 1) n := by
          have hnot : ¬ 3 * 3 ^ compOddCount k n < 2 * 2 ^ k := by
            intro hlt; have := Nat.blt_eq.mpr hlt; rw [hblt] at this; exact Bool.noConfusion this
          rw [← hp2', ← hp3']; omega
        refine ⟨fun h => StopState.noConfusion h, fun cur' p2' p3' h => ?_⟩
        injection h with h1 h2 h3
        subst h1; subst h2; subst h3
        refine ⟨k + 1, hcur', hp2', hp3', fun j hj1 hjk => ?_⟩
        rcases eq_or_lt_of_le hjk with rfl | hlt
        · exact hle
        · exact hpre j hj1 (by omega)
      · simp only [↓reduceIte]
        have hpow : 3 ^ compOddCount (k + 1) n < 2 ^ (k + 1) := by
          rw [← hp2', ← hp3']; exact Nat.blt_eq.mp hblt
        cases hdrop : Nat.blt ((3 * compIter k n + 1) / 2) n
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun h => StopState.noConfusion h, fun _ _ _ h => StopState.noConfusion h⟩
        · simp only [↓reduceIte]
          have hlt : compIter (k + 1) n < n := by
            rw [← hcur']; exact Nat.blt_eq.mp hdrop
          refine ⟨fun _ => ?_, fun _ _ _ h => StopState.noConfusion h⟩
          have hcst : HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k + 1 := by
            rw [coeffStoppingTime_eq_iff (by omega)]
            exact ⟨hpow, fun j hj1 hjk => hpre j hj1 (by omega)⟩
          have hst : HasFiniteStoppingTime n ∧ stoppingTime n = k + 1 := by
            rw [stoppingTime_eq_iff (by omega)]
            exact ⟨hlt, fun j hj1 hjk =>
              le_compIter_of_pow_two_le_pow_three (hpre j hj1 (by omega))⟩
          exact ⟨hst.1, hcst.1, by rw [hst.2, hcst.2]⟩
  | succ depth ih =>
    simp only [stepStopPow2]
    rcases ih cur p2 p3 hinv with ⟨ih_ok, ih_cont⟩
    cases hmid : stepStopPow2 n depth (.cont cur p2 p3) with
    | ok =>
      exact ⟨fun _ => ih_ok hmid, fun _ _ _ h => StopState.noConfusion h⟩
    | fail =>
      exact ⟨fun h => StopState.noConfusion h, fun _ _ _ h => StopState.noConfusion h⟩
    | cont cur₁ p2₁ p3₁ =>
      exact ih cur₁ p2₁ p3₁ (ih_cont cur₁ p2₁ p3₁ hmid)

/-- Dynamic binary prefix-tree verifier for the infinite-family theorem `σ_c(n) ≤ D ⇒ σ(n) = σ_c(n)`.
When a prefix `(d, r)` hits `3^m < 2^d` for the first time, it checks `c < nmin * (2^d - 3^m)`
at `nmin = if 2 ≤ r then r else r + 2^d`, certifying EVERY `n ≥ 2` with `n % 2^d = r` to infinity. -/
private def checkStopEqInfTree : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | remDepth, r, cur, p2, p3, c =>
      if Nat.blt 1 p2 && Nat.blt p3 p2 then
        let nmin := if Nat.ble 2 r then r else r + p2
        Nat.blt c (nmin * (p2 - p3))
      else
        match remDepth with
        | 0 => true
        | rem + 1 =>
            let p2' := 2 * p2
            let b0 :=
              if cur % 2 == 0 then
                checkStopEqInfTree rem r (cur / 2) p2' p3 c
              else
                checkStopEqInfTree rem r ((3 * cur + 1) / 2) p2' (3 * p3) (3 * c + p2)
            let r1 := r + p2
            let cur1 := cur + p3
            let b1 :=
              if cur1 % 2 == 0 then
                checkStopEqInfTree rem r1 (cur1 / 2) p2' p3 c
              else
                checkStopEqInfTree rem r1 ((3 * cur1 + 1) / 2) p2' (3 * p3) (3 * c + p2)
            b0 && b1

private theorem nmin_le_of_mod_eq {d r n : ℕ} (hn : 2 ≤ n) (hmod : n % 2 ^ d = r) :
    (if Nat.ble 2 r then r else r + 2 ^ d) ≤ n := by
  set q := n / 2 ^ d
  have hdiv : n = r + 2 ^ d * q := by
    rw [← hmod]; exact (Nat.mod_add_div n (2 ^ d)).symm
  cases h2r : Nat.ble 2 r
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hr2 : r < 2 := by
      by_contra hge
      have := Nat.ble_eq.mpr (show 2 ≤ r by omega)
      rw [h2r] at this; exact Bool.noConfusion this
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun hq_zero => by
      rw [hq_zero, mul_zero, add_zero] at hdiv; omega
    have hmul : 2 ^ d ≤ 2 ^ d * q := Nat.le_mul_of_pos_right _ hq1
    omega
  · simp only [↓reduceIte]
    omega

private theorem mod_pow_two_succ_of_bit0 {d r n : ℕ} (hr_lt : r < 2 ^ d)
    (hmod : n % 2 ^ d = r) (hbit : (n / 2 ^ d) % 2 = 0) :
    n % 2 ^ (d + 1) = r := by
  set q := n / 2 ^ d
  set m := q / 2
  have hdiv : n = r + 2 ^ d * q := by
    rw [← hmod]; exact (Nat.mod_add_div n (2 ^ d)).symm
  have hq : q = 2 * m := by
    have := Nat.div_add_mod q 2
    omega
  have hrew : n = r + 2 ^ (d + 1) * m := by
    rw [hdiv, hq, pow_succ]; ring
  rw [hrew, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (lt_trans hr_lt (by rw [pow_succ]; omega))]

private theorem mod_pow_two_succ_of_bit1 {d r n : ℕ} (hr_lt : r < 2 ^ d)
    (hmod : n % 2 ^ d = r) (hbit : (n / 2 ^ d) % 2 = 1) :
    n % 2 ^ (d + 1) = r + 2 ^ d := by
  set q := n / 2 ^ d
  set m := q / 2
  have hdiv : n = r + 2 ^ d * q := by
    rw [← hmod]; exact (Nat.mod_add_div n (2 ^ d)).symm
  have hq : q = 2 * m + 1 := by
    have := Nat.div_add_mod q 2
    omega
  have hrew : n = (r + 2 ^ d) + 2 ^ (d + 1) * m := by
    rw [hdiv, hq, pow_succ]; ring
  have hr1_lt : r + 2 ^ d < 2 ^ (d + 1) := by rw [pow_succ]; omega
  rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1_lt]

private theorem checkStopEqInfTree_sound (remDepth d r cur p2 p3 c n : ℕ)
    (hcheck : checkStopEqInfTree remDepth r cur p2 p3 c = true)
    (hr_lt : r < 2 ^ d) (hp2 : p2 = 2 ^ d) (hcur : cur = compIter d r)
    (hp3 : p3 = 3 ^ compOddCount d r) (hc : c = compConst d r)
    (hpre : ∀ j, 1 ≤ j → j < d → 2 ^ j ≤ 3 ^ compOddCount j r)
    (hn : 2 ≤ n) (hmod : n % 2 ^ d = r)
    (hcoeff : HasFiniteCoeffStoppingTime n) (hcle : coeffStoppingTime n ≤ d + remDepth) :
    HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n := by
  induction remDepth generalizing d r cur p2 p3 c with
  | zero =>
    unfold checkStopEqInfTree at hcheck
    cases hstop : (Nat.blt 1 p2 && Nat.blt p3 p2)
    · exfalso
      have hnot : ¬ (1 < 2 ^ d ∧ 3 ^ compOddCount d r < 2 ^ d) := by
        intro ⟨h1, h2⟩
        have ht : (Nat.blt 1 p2 && Nat.blt p3 p2) = true := by
          rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, hp2, hp3]; exact ⟨h1, h2⟩
        rw [hstop] at ht; exact Bool.noConfusion ht
      have hge_d : ∀ j, 1 ≤ j → j ≤ d → 2 ^ j ≤ 3 ^ compOddCount j n := by
        intro j hj1 hjd
        rw [compOddCount_eq_of_mod_eq hjd hmod]
        rcases eq_or_lt_of_le hjd with rfl | hlt
        · have h1lt : 1 < 2 ^ j := by
            have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj1
            omega
          by_contra hlt2
          exact hnot ⟨h1lt, by omega⟩
        · exact hpre j hj1 hlt
      have hk1 := coeffStoppingTime_pos hcoeff
      have hpow := pow_three_lt_pow_two_coeffStoppingTime hcoeff
      have hle := hge_d (coeffStoppingTime n) hk1 (by omega)
      omega
    · simp only [hstop, ↓reduceIte] at hcheck
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hstop
      have hd1 : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0; rw [hp2] at hstop; omega
      have hpow : 3 ^ compOddCount d n < 2 ^ d := by
        rw [compOddCount_eq_of_mod_eq le_rfl hmod, ← hp2, ← hp3]; exact hstop.2
      have hpre_n : ∀ j, 1 ≤ j → j < d → 2 ^ j ≤ 3 ^ compOddCount j n := by
        intro j hj1 hjd
        rw [compOddCount_eq_of_mod_eq (le_of_lt hjd) hmod]
        exact hpre j hj1 hjd
      have hcst : coeffStoppingTime n = d :=
        ((coeffStoppingTime_eq_iff hd1).mpr ⟨hpow, hpre_n⟩).2
      have hnmin_le := nmin_le_of_mod_eq hn hmod
      have hc_lt : c < (if Nat.ble 2 r then r else r + 2 ^ d) * (2 ^ d - 3 ^ compOddCount d r) := by
        rw [← hp2, ← hp3]; exact Nat.blt_eq.mp hcheck
      have hconst_n : compConst d n = c := by
        rw [← compConst_mod d n, hmod, hc]
      rw [stoppingTime_eq_coeffStoppingTime_iff hcoeff, hcst, hconst_n,
          compOddCount_eq_of_mod_eq le_rfl hmod]
      exact lt_of_lt_of_le hc_lt (Nat.mul_le_mul_right _ hnmin_le)
  | succ rem ih =>
    unfold checkStopEqInfTree at hcheck
    cases hstop : (Nat.blt 1 p2 && Nat.blt p3 p2)
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
      have hnot : ¬ (1 < 2 ^ d ∧ 3 ^ compOddCount d r < 2 ^ d) := by
        intro ⟨h1, h2⟩
        have ht : (Nat.blt 1 p2 && Nat.blt p3 p2) = true := by
          rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, hp2, hp3]; exact ⟨h1, h2⟩
        rw [hstop] at ht; exact Bool.noConfusion ht
      have hge_d : ∀ j, 1 ≤ j → j ≤ d → 2 ^ j ≤ 3 ^ compOddCount j r := by
        intro j hj1 hjd
        rcases eq_or_lt_of_le hjd with rfl | hlt
        · have h1lt : 1 < 2 ^ j := by
            have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj1
            omega
          by_contra hlt2
          exact hnot ⟨h1lt, by omega⟩
        · exact hpre j hj1 hlt
      have hp2' : 2 * p2 = 2 ^ (d + 1) := by rw [hp2, pow_succ]; ring
      by_cases hbit : (n / 2 ^ d) % 2 = 0
      · have hmod' := mod_pow_two_succ_of_bit0 hr_lt hmod hbit
        have hr_lt' : r < 2 ^ (d + 1) := lt_trans hr_lt (by rw [pow_succ]; omega)
        have hpre' : ∀ j, 1 ≤ j → j < d + 1 → 2 ^ j ≤ 3 ^ compOddCount j r :=
          fun j hj1 hlt => hge_d j hj1 (by omega)
        by_cases hev : cur % 2 = 0
        · have hbeq : (cur % 2 == 0) = true := beq_iff_eq.mpr hev
          have hbr := hcheck.1
          simp only [hbeq, ↓reduceIte] at hbr
          have hev_it : compIter d r % 2 = 0 := hcur ▸ hev
          exact ih (d + 1) r (cur / 2) (2 * p2) p3 c hbr hr_lt' hp2'
            (by rw [hcur, compIter_succ', compStep_even hev_it])
            (by rw [hp3, compOddCount_succ_right_ste, ite_eq_left hev_it, add_zero])
            (by rw [hc, compConst_succ_right_ste, ite_eq_left hev_it])
            hpre' hmod' (by omega)
        · have hbeq : (cur % 2 == 0) = false := beq_false_of_ne hev
          have hbr := hcheck.1
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hbr
          have hodd_it : compIter d r % 2 = 1 := by rw [← hcur]; omega
          have hne_it : compIter d r % 2 ≠ 0 := by omega
          exact ih (d + 1) r ((3 * cur + 1) / 2) (2 * p2) (3 * p3) (3 * c + p2) hbr hr_lt' hp2'
            (by rw [hcur, compIter_succ', compStep_odd hodd_it])
            (by rw [hp3, compOddCount_succ_right_ste, ite_eq_right hne_it, pow_succ]; ring)
            (by rw [hc, hp2, compConst_succ_right_ste, ite_eq_right hne_it])
            hpre' hmod' (by omega)
      · have hbit1 : (n / 2 ^ d) % 2 = 1 := by omega
        set r1 := r + p2
        set cur1 := cur + p3
        have hr1_eq : r1 = r + 2 ^ d * 1 := by simp [r1, hp2]
        have hr1_lt' : r1 < 2 ^ (d + 1) := by rw [pow_succ]; omega
        have hmod' : n % 2 ^ (d + 1) = r1 := by
          rw [mod_pow_two_succ_of_bit1 hr_lt hmod hbit1]; simp [r1, hp2]
        have hcur1 : cur1 = compIter d r1 := by
          dsimp only [cur1]
          rw [hr1_eq, hcur, hp3]
          change (compStep^[d]) r + 3 ^ compOddCount d r = (compStep^[d]) (r + 2 ^ d * 1)
          rw [compIter_add_pow_two, mul_one]
        have hp3_r1 : p3 = 3 ^ compOddCount d r1 := by
          rw [hr1_eq, compOddCount_add_pow_two, hp3]
        have hc_r1 : c = compConst d r1 := by
          rw [hr1_eq, compConst_add_pow_two, hc]
        have hpre' : ∀ j, 1 ≤ j → j < d + 1 → 2 ^ j ≤ 3 ^ compOddCount j r1 := by
          intro j hj1 hlt
          have hmod_r1 : r1 % 2 ^ d = r := by
            rw [hr1_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
          rw [compOddCount_eq_of_mod_eq (by omega : j ≤ d) hmod_r1]
          exact hge_d j hj1 (by omega)
        by_cases hev : cur1 % 2 = 0
        · have hbeq : (cur1 % 2 == 0) = true := beq_iff_eq.mpr hev
          have hbr := hcheck.2
          simp only [hbeq, ↓reduceIte] at hbr
          have hev_it : compIter d r1 % 2 = 0 := hcur1 ▸ hev
          exact ih (d + 1) r1 (cur1 / 2) (2 * p2) p3 c hbr hr1_lt' hp2'
            (by rw [hcur1, compIter_succ', compStep_even hev_it])
            (by rw [hp3_r1, compOddCount_succ_right_ste, ite_eq_left hev_it, add_zero])
            (by rw [hc_r1, compConst_succ_right_ste, ite_eq_left hev_it])
            hpre' hmod' (by omega)
        · have hbeq : (cur1 % 2 == 0) = false := beq_false_of_ne hev
          have hbr := hcheck.2
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hbr
          have hodd_it : compIter d r1 % 2 = 1 := by rw [← hcur1]; omega
          have hne_it : compIter d r1 % 2 ≠ 0 := by omega
          exact ih (d + 1) r1 ((3 * cur1 + 1) / 2) (2 * p2) (3 * p3) (3 * c + p2) hbr hr1_lt' hp2'
            (by rw [hcur1, compIter_succ', compStep_odd hodd_it])
            (by rw [hp3_r1, compOddCount_succ_right_ste, ite_eq_right hne_it, pow_succ]; ring)
            (by rw [hc_r1, hp2, compConst_succ_right_ste, ite_eq_right hne_it])
            hpre' hmod' (by omega)
    · simp only [hstop, ↓reduceIte] at hcheck
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hstop
      have hd1 : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0; rw [hp2] at hstop; omega
      have hpow : 3 ^ compOddCount d n < 2 ^ d := by
        rw [compOddCount_eq_of_mod_eq le_rfl hmod, ← hp2, ← hp3]; exact hstop.2
      have hpre_n : ∀ j, 1 ≤ j → j < d → 2 ^ j ≤ 3 ^ compOddCount j n := by
        intro j hj1 hjd
        rw [compOddCount_eq_of_mod_eq (le_of_lt hjd) hmod]
        exact hpre j hj1 hjd
      have hcst : coeffStoppingTime n = d :=
        ((coeffStoppingTime_eq_iff hd1).mpr ⟨hpow, hpre_n⟩).2
      have hnmin_le := nmin_le_of_mod_eq hn hmod
      have hc_lt : c < (if Nat.ble 2 r then r else r + 2 ^ d) * (2 ^ d - 3 ^ compOddCount d r) := by
        rw [← hp2, ← hp3]; exact Nat.blt_eq.mp hcheck
      have hconst_n : compConst d n = c := by
        rw [← compConst_mod d n, hmod, hc]
      rw [stoppingTime_eq_coeffStoppingTime_iff hcoeff, hcst, hconst_n,
          compOddCount_eq_of_mod_eq le_rfl hmod]
      exact lt_of_lt_of_le hc_lt (Nat.mul_le_mul_right _ hnmin_le)

/-- Pure-kernel `rfl` certification of all `791` coefficient-stopping residue classes up to depth
`16` (`63,422 / 65,536 = 96.774%` of all positive integers, zero exceptions to infinity!). -/
private theorem check_coeffStop_le_16_rfl :
    checkStopEqInfTree 16 0 0 1 1 0 = true := rfl

/-- **Unconditional Infinite-Family Stopping-Time Equality (`σ_c(n) ≤ 16`)**:
for EVERY integer `n ≥ 2` (without upper bound!) whose coefficient stopping time satisfies
`coeffStoppingTime n ≤ 16` (`96.774%` of all positive integers), the exact stopping time equals
the coefficient stopping time: `HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`. -/
theorem stoppingTime_eq_of_coeffStoppingTime_le_16 {n : ℕ} (hn : 2 ≤ n)
    (hc : HasFiniteCoeffStoppingTime n) (hle : coeffStoppingTime n ≤ 16) :
    HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n :=
  checkStopEqInfTree_sound 16 0 0 0 1 1 0 n check_coeffStop_le_16_rfl
    (by decide) rfl rfl rfl rfl (fun _ hj1 hlt => by omega) hn (Nat.mod_one n) hc (by omega)

/-- Checks the up-to-two surviving numbers `r` and `r + p2` inside `[lo, hi]` at a surviving
depth-`D` leaf (for `hi < 2 * 2^D`, e.g. `D = 16`, `hi ≤ 100000`). -/
private def checkLeafRangeUpToTwo (stepDepth lo hi r cur p2 p3 : ℕ) : Bool :=
  (if Nat.ble lo r && Nat.ble r hi then
    match stepStopPow2 r stepDepth (.cont cur p2 p3) with
    | .ok => true
    | _ => false
   else true) &&
  (if Nat.ble lo (r + p2) && Nat.ble (r + p2) hi then
    match stepStopPow2 (r + p2) stepDepth (.cont (cur + p3) p2 p3) with
    | .ok => true
    | _ => false
   else true)

/-- Lightweight range-filtered depth-16 prefix tree: pruned branches (`d ≤ 16`) are already
certified globally by `stoppingTime_eq_of_coeffStoppingTime_le_16`, so only surviving depth-16
leaves inside `[lo, hi]` are stepped by `stepStopPow2`. -/
private def checkStopEqRangeTree (stepDepth lo hi : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | remDepth, r, cur, p2, p3 =>
      if Nat.blt 1 p2 && Nat.blt p3 p2 then
        true
      else
        match remDepth with
        | 0 => checkLeafRangeUpToTwo stepDepth lo hi r cur p2 p3
        | rem + 1 =>
            let p2' := 2 * p2
            let b0 :=
              if cur % 2 == 0 then
                checkStopEqRangeTree stepDepth lo hi rem r (cur / 2) p2' p3
              else
                checkStopEqRangeTree stepDepth lo hi rem r ((3 * cur + 1) / 2) p2' (3 * p3)
            let r1 := r + p2
            let cur1 := cur + p3
            let b1 :=
              if cur1 % 2 == 0 then
                checkStopEqRangeTree stepDepth lo hi rem r1 (cur1 / 2) p2' p3
              else
                checkStopEqRangeTree stepDepth lo hi rem r1 ((3 * cur1 + 1) / 2) p2' (3 * p3)
            b0 && b1

private theorem checkStopEqRangeTree_sound (stepDepth lo hi remDepth d r cur p2 p3 n : ℕ)
    (hcheck : checkStopEqRangeTree stepDepth lo hi remDepth r cur p2 p3 = true)
    (hd16 : d + remDepth ≤ 16)
    (hhi : hi < 2 * 2 ^ (d + remDepth))
    (hr_lt : r < 2 ^ d) (hp2 : p2 = 2 ^ d) (hcur : cur = compIter d r)
    (hp3 : p3 = 3 ^ compOddCount d r)
    (hpre : ∀ j, 1 ≤ j → j < d → 2 ^ j ≤ 3 ^ compOddCount j r)
    (hn2 : 2 ≤ n) (hn_lo : lo ≤ n) (hn_hi : n ≤ hi) (hmod : n % 2 ^ d = r) :
    HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
      stoppingTime n = coeffStoppingTime n := by
  induction remDepth generalizing d r cur p2 p3 with
  | zero =>
    unfold checkStopEqRangeTree at hcheck
    cases hstop : (Nat.blt 1 p2 && Nat.blt p3 p2)
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte, checkLeafRangeUpToTwo,
        Bool.and_eq_true] at hcheck
      have hnot : ¬ (1 < 2 ^ d ∧ 3 ^ compOddCount d r < 2 ^ d) := by
        intro ⟨h1, h2⟩
        have ht : (Nat.blt 1 p2 && Nat.blt p3 p2) = true := by
          rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, hp2, hp3]; exact ⟨h1, h2⟩
        rw [hstop] at ht; exact Bool.noConfusion ht
      have hge_d : ∀ j, 1 ≤ j → j ≤ d → 2 ^ j ≤ 3 ^ compOddCount j n := by
        intro j hj1 hjd
        rw [compOddCount_eq_of_mod_eq hjd hmod]
        rcases eq_or_lt_of_le hjd with rfl | hlt
        · have h1lt : 1 < 2 ^ j := by
            have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj1
            omega
          by_contra hlt2
          exact hnot ⟨h1lt, by omega⟩
        · exact hpre j hj1 hlt
      have hdiv_n : n = r + 2 ^ d * (n / 2 ^ d) := by
        rw [← hmod]; exact (Nat.mod_add_div n (2 ^ d)).symm
      have hq_lt2 : n / 2 ^ d < 2 := by
        apply Nat.div_lt_of_lt_mul
        have : n < 2 * 2 ^ d := lt_of_le_of_lt hn_hi (by simpa using hhi)
        linarith
      have hq_cases : n / 2 ^ d = 0 ∨ n / 2 ^ d = 1 :=
        Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq_lt2)
      rcases hq_cases with hq0 | hq1
      · have hnr : n = r := by rw [hdiv_n, hq0, mul_zero, add_zero]
        subst hnr
        have h1 : Nat.ble lo n = true := Nat.ble_eq.mpr hn_lo
        have h2 : Nat.ble n hi = true := Nat.ble_eq.mpr hn_hi
        have hbr := hcheck.1
        simp only [h1, h2, and_self, ↓reduceIte] at hbr
        have hok : stepStopPow2 n stepDepth (.cont cur p2 p3) = .ok := by
          cases hm : stepStopPow2 n stepDepth (.cont cur p2 p3) with
          | ok => rfl
          | fail => rw [hm] at hbr; exact Bool.noConfusion hbr
          | cont _ _ _ => rw [hm] at hbr; exact Bool.noConfusion hbr
        exact (stepStopPow2_sound n stepDepth cur p2 p3 ⟨d, hcur, hp2, hp3, hge_d⟩).1 hok
      · have hnr : n = r + p2 := by rw [hdiv_n, hq1, mul_one, hp2]
        have h1 : Nat.ble lo (r + p2) = true := Nat.ble_eq.mpr (hnr ▸ hn_lo)
        have h2 : Nat.ble (r + p2) hi = true := Nat.ble_eq.mpr (hnr ▸ hn_hi)
        have hbr := hcheck.2
        simp only [h1, h2, and_self, ↓reduceIte] at hbr
        have hok : stepStopPow2 (r + p2) stepDepth (.cont (cur + p3) p2 p3) = .ok := by
          cases hm : stepStopPow2 (r + p2) stepDepth (.cont (cur + p3) p2 p3) with
          | ok => rfl
          | fail => rw [hm] at hbr; exact Bool.noConfusion hbr
          | cont _ _ _ => rw [hm] at hbr; exact Bool.noConfusion hbr
        have hcur_n : cur + p3 = compIter d n := by
          rw [hnr, hcur, hp2, hp3]
          change (compStep^[d]) r + 3 ^ compOddCount d r = (compStep^[d]) (r + 2 ^ d)
          have h1 := compIter_add_pow_two d r 1
          simpa using h1.symm
        have hp3_n : p3 = 3 ^ compOddCount d n := by
          rw [compOddCount_eq_of_mod_eq le_rfl hmod, hp3]
        rw [← hnr] at hok
        exact (stepStopPow2_sound n stepDepth (cur + p3) p2 p3 ⟨d, hcur_n, hp2, hp3_n, hge_d⟩).1 hok
    · rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hstop
      have hd1 : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0; rw [hp2] at hstop; omega
      have hpow : 3 ^ compOddCount d n < 2 ^ d := by
        rw [compOddCount_eq_of_mod_eq le_rfl hmod, ← hp2, ← hp3]; exact hstop.2
      have hpre_n : ∀ j, 1 ≤ j → j < d → 2 ^ j ≤ 3 ^ compOddCount j n := by
        intro j hj1 hjd
        rw [compOddCount_eq_of_mod_eq (le_of_lt hjd) hmod]
        exact hpre j hj1 hjd
      have hcst_pair : HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = d :=
        (coeffStoppingTime_eq_iff hd1).mpr ⟨hpow, hpre_n⟩
      have hfin := stoppingTime_eq_of_coeffStoppingTime_le_16 hn2 hcst_pair.1 (by omega)
      exact ⟨hfin.1, hcst_pair.1, hfin.2⟩
  | succ rem ih =>
    unfold checkStopEqRangeTree at hcheck
    cases hstop : (Nat.blt 1 p2 && Nat.blt p3 p2)
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
      have hnot : ¬ (1 < 2 ^ d ∧ 3 ^ compOddCount d r < 2 ^ d) := by
        intro ⟨h1, h2⟩
        have ht : (Nat.blt 1 p2 && Nat.blt p3 p2) = true := by
          rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, hp2, hp3]; exact ⟨h1, h2⟩
        rw [hstop] at ht; exact Bool.noConfusion ht
      have hge_d : ∀ j, 1 ≤ j → j ≤ d → 2 ^ j ≤ 3 ^ compOddCount j r := by
        intro j hj1 hjd
        rcases eq_or_lt_of_le hjd with rfl | hlt
        · have h1lt : 1 < 2 ^ j := by
            have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj1
            omega
          by_contra hlt2
          exact hnot ⟨h1lt, by omega⟩
        · exact hpre j hj1 hlt
      have hp2' : 2 * p2 = 2 ^ (d + 1) := by rw [hp2, pow_succ]; ring
      have hhi' : hi < 2 * 2 ^ (d + 1 + rem) := by
        have heq : d + 1 + rem = d + (rem + 1) := by omega
        rwa [heq]
      by_cases hbit : (n / 2 ^ d) % 2 = 0
      · have hmod' := mod_pow_two_succ_of_bit0 hr_lt hmod hbit
        have hr_lt' : r < 2 ^ (d + 1) := lt_trans hr_lt (by rw [pow_succ]; omega)
        have hpre' : ∀ j, 1 ≤ j → j < d + 1 → 2 ^ j ≤ 3 ^ compOddCount j r :=
          fun j hj1 hlt => hge_d j hj1 (by omega)
        by_cases hev : cur % 2 = 0
        · have hbeq : (cur % 2 == 0) = true := beq_iff_eq.mpr hev
          have hbr := hcheck.1
          simp only [hbeq, ↓reduceIte] at hbr
          have hev_it : compIter d r % 2 = 0 := hcur ▸ hev
          exact ih (d + 1) r (cur / 2) (2 * p2) p3 hbr (by omega) hhi' hr_lt' hp2'
            (by rw [hcur, compIter_succ', compStep_even hev_it])
            (by rw [hp3, compOddCount_succ_right_ste, ite_eq_left hev_it, add_zero])
            hpre' hmod'
        · have hbeq : (cur % 2 == 0) = false := beq_false_of_ne hev
          have hbr := hcheck.1
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hbr
          have hodd_it : compIter d r % 2 = 1 := by rw [← hcur]; omega
          have hne_it : compIter d r % 2 ≠ 0 := by omega
          exact ih (d + 1) r ((3 * cur + 1) / 2) (2 * p2) (3 * p3) hbr (by omega) hhi' hr_lt' hp2'
            (by rw [hcur, compIter_succ', compStep_odd hodd_it])
            (by rw [hp3, compOddCount_succ_right_ste, ite_eq_right hne_it, pow_succ]; ring)
            hpre' hmod'
      · have hbit1 : (n / 2 ^ d) % 2 = 1 := by omega
        set r1 := r + p2
        set cur1 := cur + p3
        have hr1_eq : r1 = r + 2 ^ d * 1 := by simp [r1, hp2]
        have hr1_lt' : r1 < 2 ^ (d + 1) := by rw [pow_succ]; omega
        have hmod' : n % 2 ^ (d + 1) = r1 := by
          rw [mod_pow_two_succ_of_bit1 hr_lt hmod hbit1]; simp [r1, hp2]
        have hcur1 : cur1 = compIter d r1 := by
          dsimp only [cur1]
          rw [hr1_eq, hcur, hp3]
          change (compStep^[d]) r + 3 ^ compOddCount d r = (compStep^[d]) (r + 2 ^ d * 1)
          rw [compIter_add_pow_two, mul_one]
        have hp3_r1 : p3 = 3 ^ compOddCount d r1 := by
          rw [hr1_eq, compOddCount_add_pow_two, hp3]
        have hpre' : ∀ j, 1 ≤ j → j < d + 1 → 2 ^ j ≤ 3 ^ compOddCount j r1 := by
          intro j hj1 hlt
          have hmod_r1 : r1 % 2 ^ d = r := by
            rw [hr1_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
          rw [compOddCount_eq_of_mod_eq (by omega : j ≤ d) hmod_r1]
          exact hge_d j hj1 (by omega)
        by_cases hev : cur1 % 2 = 0
        · have hbeq : (cur1 % 2 == 0) = true := beq_iff_eq.mpr hev
          have hbr := hcheck.2
          simp only [hbeq, ↓reduceIte] at hbr
          have hev_it : compIter d r1 % 2 = 0 := hcur1 ▸ hev
          exact ih (d + 1) r1 (cur1 / 2) (2 * p2) p3 hbr (by omega) hhi' hr1_lt' hp2'
            (by rw [hcur1, compIter_succ', compStep_even hev_it])
            (by rw [hp3_r1, compOddCount_succ_right_ste, ite_eq_left hev_it, add_zero])
            hpre' hmod'
        · have hbeq : (cur1 % 2 == 0) = false := beq_false_of_ne hev
          have hbr := hcheck.2
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hbr
          have hodd_it : compIter d r1 % 2 = 1 := by rw [← hcur1]; omega
          have hne_it : compIter d r1 % 2 ≠ 0 := by omega
          exact ih (d + 1) r1 ((3 * cur1 + 1) / 2) (2 * p2) (3 * p3) hbr (by omega) hhi' hr1_lt' hp2'
            (by rw [hcur1, compIter_succ', compStep_odd hodd_it])
            (by rw [hp3_r1, compOddCount_succ_right_ste, ite_eq_right hne_it, pow_succ]; ring)
            hpre' hmod'
    · rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hstop
      have hd1 : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0; rw [hp2] at hstop; omega
      have hpow : 3 ^ compOddCount d n < 2 ^ d := by
        rw [compOddCount_eq_of_mod_eq le_rfl hmod, ← hp2, ← hp3]; exact hstop.2
      have hpre_n : ∀ j, 1 ≤ j → j < d → 2 ^ j ≤ 3 ^ compOddCount j n := by
        intro j hj1 hjd
        rw [compOddCount_eq_of_mod_eq (le_of_lt hjd) hmod]
        exact hpre j hj1 hjd
      have hcst_pair : HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = d :=
        (coeffStoppingTime_eq_iff hd1).mpr ⟨hpow, hpre_n⟩
      have hfin := stoppingTime_eq_of_coeffStoppingTime_le_16 hn2 hcst_pair.1 (by omega)
      exact ⟨hfin.1, hcst_pair.1, hfin.2⟩

private theorem check_stopEq_chunk0 : checkStopEqRangeTree 8 2 10000 16 0 0 1 1 = true := rfl
private theorem check_stopEq_chunk1 : checkStopEqRangeTree 8 10001 20000 16 0 0 1 1 = true := rfl
private theorem check_stopEq_chunk2 : checkStopEqRangeTree 8 20001 30000 16 0 0 1 1 = true := rfl
private theorem check_stopEq_chunk3 : checkStopEqRangeTree 8 30001 40000 16 0 0 1 1 = true := rfl
private theorem check_stopEq_chunk4 : checkStopEqRangeTree 8 40001 50000 16 0 0 1 1 = true := rfl
private theorem check_stopEq_chunk5 : checkStopEqRangeTree 8 50001 60000 16 0 0 1 1 = true := rfl
private theorem check_stopEq_chunk6 : checkStopEqRangeTree 8 60001 70000 16 0 0 1 1 = true := rfl
private theorem check_stopEq_chunk7 : checkStopEqRangeTree 8 70001 80000 16 0 0 1 1 = true := rfl
private theorem check_stopEq_chunk8 : checkStopEqRangeTree 8 80001 90000 16 0 0 1 1 = true := rfl
private theorem check_stopEq_chunk9 : checkStopEqRangeTree 8 90001 100000 16 0 0 1 1 = true := rfl

private theorem stoppingTime_eq_of_chunk {lo hi n : ℕ}
    (hchunk : checkStopEqRangeTree 8 lo hi 16 0 0 1 1 = true)
    (hhi : hi < 2 * 2 ^ 16) (hn2 : 2 ≤ n) (hlo : lo ≤ n) (hle : n ≤ hi) :
    HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
      stoppingTime n = coeffStoppingTime n :=
  checkStopEqRangeTree_sound 8 lo hi 16 0 0 0 1 1 n hchunk (by decide) (by simpa using hhi)
    (by decide) rfl rfl rfl (fun _ hj1 hlt => by omega) hn2 hlo hle (Nat.mod_one n)

/-- **Unconditional Pure-Kernel Verification (`2 ≤ n ≤ 100,000`)**:
for EVERY natural number `n` with `2 ≤ n ≤ 100000`, both stopping times are finite and equal:
`HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧ stoppingTime n = coeffStoppingTime n`. -/
theorem stoppingTime_eq_coeffStoppingTime_le_100000 :
    ∀ n : ℕ, 2 ≤ n → n ≤ 100000 →
      HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
        stoppingTime n = coeffStoppingTime n := by
  intro n hn2 hn_le
  by_cases h0 : n ≤ 10000
  · exact stoppingTime_eq_of_chunk check_stopEq_chunk0 (by decide) hn2 hn2 h0
  · by_cases h1 : n ≤ 20000
    · exact stoppingTime_eq_of_chunk check_stopEq_chunk1 (by decide) hn2 (by omega) h1
    · by_cases h2 : n ≤ 30000
      · exact stoppingTime_eq_of_chunk check_stopEq_chunk2 (by decide) hn2 (by omega) h2
      · by_cases h3 : n ≤ 40000
        · exact stoppingTime_eq_of_chunk check_stopEq_chunk3 (by decide) hn2 (by omega) h3
        · by_cases h4 : n ≤ 50000
          · exact stoppingTime_eq_of_chunk check_stopEq_chunk4 (by decide) hn2 (by omega) h4
          · by_cases h5 : n ≤ 60000
            · exact stoppingTime_eq_of_chunk check_stopEq_chunk5 (by decide) hn2 (by omega) h5
            · by_cases h6 : n ≤ 70000
              · exact stoppingTime_eq_of_chunk check_stopEq_chunk6 (by decide) hn2 (by omega) h6
              · by_cases h7 : n ≤ 80000
                · exact stoppingTime_eq_of_chunk check_stopEq_chunk7 (by decide) hn2 (by omega) h7
                · by_cases h8 : n ≤ 90000
                  · exact stoppingTime_eq_of_chunk check_stopEq_chunk8 (by decide) hn2 (by omega) h8
                  · exact stoppingTime_eq_of_chunk check_stopEq_chunk9 (by decide) hn2 (by omega) hn_le

end KernelVerification100000

/-!
## 4. Terence Tao (2019 / 2022) Theorem 1.1 Corollaries
-/

section TaoTheorem11Corollaries

open scoped Classical

private theorem logWeight_and_add_and_not (A B : ℕ → Prop) (N : ℕ) :
    logWeight (fun n => A n ∧ B n) N + logWeight (fun n => A n ∧ ¬ B n) N = logWeight A N := by
  unfold logWeight
  have hsum := Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 N).filter A) B
    (fun n : ℕ => (1 : ℝ) / (n : ℝ))
  have h1 : ((Finset.Icc 1 N).filter A).filter B =
      (Finset.Icc 1 N).filter (fun n => A n ∧ B n) := by
    ext n; simp [Finset.mem_filter, and_assoc]
  have h2 : ((Finset.Icc 1 N).filter A).filter (fun n => ¬ B n) =
      (Finset.Icc 1 N).filter (fun n => A n ∧ ¬ B n) := by
    ext n; simp [Finset.mem_filter, and_assoc]
  rw [h1, h2] at hsum
  exact (congrArg₂ (· + ·)
    (Finset.sum_congr (by ext x; simp) fun _ _ => rfl)
    (Finset.sum_congr (by ext x; simp) fun _ _ => rfl)).trans
    (hsum.trans (Finset.sum_congr (by ext x; simp) fun _ _ => rfl))

/-- Intersecting any set `A` of logarithmic density `L` with a set `B` of logarithmic density `1`
preserves the exact logarithmic density `L`. -/
theorem tendsto_logWeight_and_of_hasLogDensityOne {A B : ℕ → Prop} {L : ℝ}
    (hA : Filter.Tendsto (fun N : ℕ => logWeight A N / harmonicSum N) Filter.atTop (nhds L))
    (hB : HasLogDensityOne B) :
    Filter.Tendsto (fun N : ℕ => logWeight (fun n => A n ∧ B n) N / harmonicSum N)
      Filter.atTop (nhds L) := by
  have hzero : HasLogDensityZero (fun n => A n ∧ ¬ B n) :=
    hasLogDensityZero_mono ((hasLogDensityOne_iff_compl_zero B).mp hB) (fun _ _ h => h.2)
  have hdiff : Filter.Tendsto
      (fun N : ℕ => logWeight A N / harmonicSum N -
        logWeight (fun n => A n ∧ ¬ B n) N / harmonicSum N)
      Filter.atTop (nhds (L - 0)) := hA.sub hzero
  rw [sub_zero] at hdiff
  refine hdiff.congr fun N => ?_
  have hadd := logWeight_and_add_and_not A B N
  rw [← sub_div, show logWeight A N - logWeight (fun n => A n ∧ ¬ B n) N =
    logWeight (fun n => A n ∧ B n) N by linarith]

/-- **Tao (2019) Theorem 1.1 on Arbitrary Arithmetic Progressions (Exact Density `1 / q`)**:
for EVERY modulus `q ≥ 1`, residue `r < q`, and diverging function `f : ℕ → ℝ`
(`Filter.Tendsto f Filter.atTop Filter.atTop`), the set
`{n | n % q = r ∧ ∃ k, (collatzIter k n : ℝ) < f n}` has exact logarithmic density `1 / q`. -/
theorem tao_2019_ap_logDensity {q r : ℕ} (hq : 0 < q) (hr : r < q)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        logWeight (fun n => n % q = r ∧ ∃ k : ℕ, (collatzIter k n : ℝ) < f n) N / harmonicSum N)
      Filter.atTop (nhds (1 / (q : ℝ))) :=
  tendsto_logWeight_and_of_hasLogDensityOne (logDensity_mod_eq hq hr)
    (tao_2019_almost_all_orbits_almost_bounded f hf)

/-- **Tao (2019) Theorem 1.1 on Arbitrary Arithmetic Progressions (Relative Density `1`)**:
for EVERY `q ≥ 1`, `r < q`, and diverging `f : ℕ → ℝ`, almost all integers in `{n | n % q = r}`
(relative logarithmic density `1`) have a Collatz iterate strictly below `f n`. -/
theorem tao_2019_ap_relLogDensityOne {q r : ℕ} (hq : 0 < q) (hr : r < q)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        logWeight (fun n => n % q = r ∧ ∃ k : ℕ, (collatzIter k n : ℝ) < f n) N /
          logWeight (fun n => n % q = r) N)
      Filter.atTop (nhds 1) := by
  have hnum := tao_2019_ap_logDensity hq hr f hf
  have hden := logDensity_mod_eq hq hr
  have hqne : (1 / (q : ℝ)) ≠ 0 := by positivity
  have hqdiv := hnum.div hden hqne
  rw [div_self hqne] at hqdiv
  refine hqdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  dsimp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ (ne_of_gt (harmonicSum_pos hN)) _ _

private theorem tendsto_iterated_log_atTop (m : ℕ) :
    Filter.Tendsto (fun x : ℝ => (Real.log^[m]) x) Filter.atTop Filter.atTop := by
  induction m with
  | zero => exact Filter.tendsto_id
  | succ m ih =>
    have hcomp : Filter.Tendsto (fun x : ℝ => Real.log ((Real.log^[m]) x))
        Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp ih
    simpa only [Function.iterate_succ_apply'] using hcomp

private theorem tendsto_rpow_atTop_ste {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun x : ℝ => x ^ ε) Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.exp (Real.log x * ε)) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.atTop_mul_const hε)
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  exact (Real.rpow_def_of_pos hx ε).symm

/-- **Tao (2019) Iterated-Logarithm Descent Corollary**:
for EVERY `m : ℕ`, almost all integers (in logarithmic density) have a Collatz iterate strictly
below the `m`-fold iterated logarithm `(Real.log^[m]) n`. -/
theorem tao_2019_iterated_log_descent (m : ℕ) :
    HasLogDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < (Real.log^[m]) (n : ℝ)) :=
  tao_2019_almost_all_orbits_almost_bounded (fun n => (Real.log^[m]) (n : ℝ))
    ((tendsto_iterated_log_atTop m).comp tendsto_natCast_atTop_atTop)

/-- **Tao (2019) Logarithmic Descent Corollary**:
almost all integers (in logarithmic density) have a Collatz iterate strictly below `Real.log n`. -/
theorem tao_2019_log_descent :
    HasLogDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < Real.log (n : ℝ)) :=
  tao_2019_iterated_log_descent 1

/-- **Tao (2019) Double-Logarithm Descent Corollary**:
almost all integers (in logarithmic density) have a Collatz iterate strictly below
`Real.log (Real.log n)`. -/
theorem tao_2019_log_log_descent :
    HasLogDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < Real.log (Real.log (n : ℝ))) :=
  tao_2019_iterated_log_descent 2

/-- **Tao (2019) Arbitrary Sublinear Power Descent Corollary**:
for EVERY real exponent `ε > 0`, almost all integers (in logarithmic density) have a Collatz
iterate strictly below `n ^ ε`. -/
theorem tao_2019_any_power_descent {ε : ℝ} (hε : 0 < ε) :
    HasLogDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < (n : ℝ) ^ ε) :=
  tao_2019_almost_all_orbits_almost_bounded (fun n => (n : ℝ) ^ ε)
    ((tendsto_rpow_atTop_ste hε).comp tendsto_natCast_atTop_atTop)

end TaoTheorem11Corollaries

end
