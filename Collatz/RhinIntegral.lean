module

public import Collatz.CycleAmplitudeComplexity
public import Collatz.DeepCycleBound
public import Collatz.Log23CF
public import Collatz.Steiner
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Elementary Real-Variable Rhin-Type Linear Independence Measure for `{1, log 2, log 3}`

This file formalizes the complete elementary real-variable simultaneous approximation engine
for `{1, Real.log 2, Real.log 3}` and `|S * Real.log 2 - k * Real.log 3|` with exponent
`κ = 133 / 10 = 13.3` (strictly beating Rhin 1987's `13.3` at `13.2888`), parameterized solely
by the elementary Chebyshev-30 LCM hypothesis
`hLcm : ∀ N : ℕ, 1 ≤ N → ((Finset.Icc 1 N).lcm id : ℝ) ≤ Real.exp ((108 / 100 : ℝ) * N)`
(discharged unconditionally in `Collatz/RhinLog23.lean` via `Collatz/ChebyshevLcm.lean`).

Zero Prime Number Theorem, zero complex contour integrals, zero measure theory, and zero
Padé normality recurrences are used:
1. **Zero-Extra-Denominator Integrality (`lcm_mul_rhinP1_int`, `lcm_mul_rhinP2_int`)**:
   pure polynomial algebra via the three scalings `w = 3t, 2t, 4t` + `Nat.Coprime (2 ^ (2 * M)) (3 ^ M)`.
2. **Strict-Sign Non-Vanishing (`exists_nonzero_hom_odd_b`, `exists_nonzero_inhom`)**:
   4-line odd-`b` opposite-sign argument for homogeneous `|S * log 2 - k * log 3|`, and
   5-line Cauchy Mean Value Theorem (`exists_ratio_hasDerivAt_eq_ratio_slope`) proof of
   strict-sign `3 × 3` determinant non-vanishing for full `{1, log 2, log 3}`.
3. **Analytic Bounds & 7-Step Odd-`b` Family**:
   elementary log-concavity on `(2, 3)` and `(3, 4)` (`f₀ ≤ 1742 / 10^9`), 2-line positive-coefficient
   saddle bound at `t = 29 / 15` (`Q₀ ≤ 3.233 * 10^9`), and pure-`ℤ` kernel evaluation of the
   21 base integrals via `Log23CF`'s 50-digit `Real.log 2` / `Real.log 3` brackets.
4. **Effective Linear-Form Measures & Collatz Consequences**:
   - `rhin_linear_form_log2_log3_of_lcm`: `(10 : ℝ) ^ (-13 : ℤ) * k ^ (-(133/10)) ≤ |S log 2 - k log 3|`
   - `rhin_linear_independence_1_log2_log3_of_lcm`: `(10 : ℝ) ^ (-37 : ℤ) * H ^ (-(133/10)) ≤ |u0 + u1 log 2 + u2 log 3|`
   - `rhinLogBoundNat_of_lcm : RhinLogBoundNat` + `two_pow_sub_three_pow_poly_lower_of_lcm`
   - `no_nontrivial_cycle_amplitude_le_202_of_lcm` (complete `False` for `n_max ≤ 2.02 * n_min`)
   - `syracuse_cycle_period_poly_lower_of_lcm` (`(1/8) * n_min ^ (10/143) < k`)
-/

@[expose] public section

open scoped BigOperators
open Polynomial

/-!
## 1. Polynomial Definitions, LCM Integrality (`ℤ[1/2] ∩ ℤ[1/3] = ℤ`), and Computable Evaluators
-/

section PolyIntegrality

/-- The core integer polynomial `P(w) = (w - 2)^a * (w - 3)^b * (w - 4)^c`. -/
noncomputable def rhinPoly (a b c : ℕ) : ℤ[X] :=
  (X - C 2) ^ a * (X - C 3) ^ b * (X - C 4) ^ c

/-- The common integer coefficient `q = [w^D] P(w)`. -/
noncomputable def rhinQ (a b c D : ℕ) : ℤ :=
  (rhinPoly a b c).coeff D

/-- Exact rational part `P₁` of `∫₂³ P(w) / w^(D+1) dw = q * log(3/2) + P₁`. -/
noncomputable def rhinP1 (a b c D : ℕ) : ℚ :=
  ∑ k ∈ (Finset.range (a + b + c + 1)).erase D,
    ((rhinPoly a b c).coeff k : ℚ) *
      ((3 : ℚ) ^ ((k : ℤ) - (D : ℤ)) - (2 : ℚ) ^ ((k : ℤ) - (D : ℤ))) /
      (((k : ℤ) - (D : ℤ) : ℤ) : ℚ)

/-- Exact rational part `P₂` of `∫₃⁴ P(w) / w^(D+1) dw = q * log(4/3) + P₂`. -/
noncomputable def rhinP2 (a b c D : ℕ) : ℚ :=
  ∑ k ∈ (Finset.range (a + b + c + 1)).erase D,
    ((rhinPoly a b c).coeff k : ℚ) *
      ((4 : ℚ) ^ ((k : ℤ) - (D : ℤ)) - (3 : ℚ) ^ ((k : ℤ) - (D : ℤ))) /
      (((k : ℤ) - (D : ℤ) : ℤ) : ℚ)

/-- Private helper: LCM of `1, 2, ..., M`. -/
private def lcmIcc (M : ℕ) : ℕ :=
  (Finset.Icc 1 M).lcm id

private theorem dvd_lcmIcc {M k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) : k ∣ lcmIcc M :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hk1, hkM⟩)

private theorem lcmIcc_pos (M : ℕ) : 0 < lcmIcc M := by
  unfold lcmIcc
  refine Nat.pos_of_ne_zero ?_
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨x, hx, hx0⟩
  simp only [Finset.mem_Icc, id_eq] at hx hx0
  omega

/-- Degree bound for `rhinPoly a b c`. -/
private theorem rhinPoly_natDegree_le (a b c : ℕ) :
    (rhinPoly a b c).natDegree ≤ a + b + c := by
  unfold rhinPoly
  have h1 : (X - C (2 : ℤ)).natDegree ≤ 1 := natDegree_X_sub_C_le (2 : ℤ)
  have h2 : (X - C (3 : ℤ)).natDegree ≤ 1 := natDegree_X_sub_C_le (3 : ℤ)
  have h3 : (X - C (4 : ℤ)).natDegree ≤ 1 := natDegree_X_sub_C_le (4 : ℤ)
  have hmul1 : ((X - C (2 : ℤ)) ^ a * (X - C (3 : ℤ)) ^ b * (X - C (4 : ℤ)) ^ c).natDegree ≤
      ((X - C (2 : ℤ)) ^ a * (X - C (3 : ℤ)) ^ b).natDegree + ((X - C (4 : ℤ)) ^ c).natDegree :=
    natDegree_mul_le
  have hmul2 : ((X - C (2 : ℤ)) ^ a * (X - C (3 : ℤ)) ^ b).natDegree ≤
      ((X - C (2 : ℤ)) ^ a).natDegree + ((X - C (3 : ℤ)) ^ b).natDegree :=
    natDegree_mul_le
  have hp1 : ((X - C (2 : ℤ)) ^ a).natDegree ≤ a :=
    le_trans natDegree_pow_le (by simpa using Nat.mul_le_mul_left a h1)
  have hp2 : ((X - C (3 : ℤ)) ^ b).natDegree ≤ b :=
    le_trans natDegree_pow_le (by simpa using Nat.mul_le_mul_left b h2)
  have hp3 : ((X - C (4 : ℤ)) ^ c).natDegree ≤ c :=
    le_trans natDegree_pow_le (by simpa using Nat.mul_le_mul_left c h3)
  omega

/-- Coefficient divisibility for scaled polynomials `p(m * X)`: `m ^ k ∣ (p.comp (C m * X)).coeff k`. -/
private theorem coeff_comp_C_mul_X (p : ℤ[X]) (m : ℤ) (k : ℕ) :
    (p.comp (C m * X)).coeff k = m ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [add_comp, coeff_add, hp, hq]
    ring
  | monomial n r =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; simp [coeff_monomial]; ring
    · simp [coeff_monomial, Ne.symm h]

/-- Divisibility of coefficients of `(C s * X - C r)^e` by `s ^ k`. -/
private theorem pow_dvd_coeff_scale_linear (s r : ℤ) (e k : ℕ) :
    s ^ k ∣ ((C s * X - C r) ^ e).coeff k := by
  have hcomp : (C s * X - C r) ^ e = ((X - C r) ^ e).comp (C s * X) := by
    simp [pow_comp, sub_comp]
  rw [hcomp, coeff_comp_C_mul_X]
  exact dvd_mul_right _ _

/-- Coefficient of product `f * g` where `f` has degree `≤ d` and `s ^ j ∣ g.coeff j`:
`s ^ (k - d) ∣ (f * g).coeff k`. -/
private theorem pow_sub_dvd_coeff_mul_of_natDegree_le {f g : ℤ[X]} {s : ℤ} {d : ℕ}
    (hf : f.natDegree ≤ d) (hg : ∀ j, s ^ j ∣ g.coeff j) (k : ℕ) :
    s ^ (k - d) ∣ (f * g).coeff k := by
  rw [coeff_mul]
  refine Finset.dvd_sum fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  by_cases h1 : d < p.1
  · have h0 : f.coeff p.1 = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf h1)
    rw [h0, zero_mul]
    exact dvd_zero _
  · have hle : k - d ≤ p.2 := by omega
    have hdvd1 : s ^ (k - d) ∣ s ^ p.2 := pow_dvd_pow s hle
    have hdvd2 : s ^ (k - d) ∣ g.coeff p.2 := dvd_trans hdvd1 (hg p.2)
    exact dvd_mul_of_dvd_right hdvd2 _

/-- Scaling identity at `w = 3t`:
`3 ^ k * c_k = 3 ^ b * c̃_k` with `3 ^ (k - b) ∣ c̃_k`. -/
private theorem rhinPoly_scale3 (a b c k : ℕ) :
    ∃ ct : ℤ, (3 : ℤ) ^ k * (rhinPoly a b c).coeff k = (3 : ℤ) ^ b * ct ∧
      (3 : ℤ) ^ (k - b) ∣ ct := by
  set f : ℤ[X] := (X - C 1) ^ b
  set g : ℤ[X] := (C 3 * X - C 2) ^ a * (C 3 * X - C 4) ^ c
  refine ⟨(f * g).coeff k, ?_, ?_⟩
  · have hpoly : (rhinPoly a b c).comp (C 3 * X) = C ((3 : ℤ) ^ b) * (f * g) := by
      unfold rhinPoly
      simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp, f, g]
      have h3 : (C (3 : ℤ) * X - C 3) ^ b = C ((3 : ℤ) ^ b) * (X - C 1) ^ b := by
        have : C (3 : ℤ) * X - C 3 = C 3 * (X - C 1) := by simp only [map_one]; ring
        rw [this, mul_pow, ← C_pow]
      rw [h3]
      ring
    have hcoeff := congrArg (fun p : ℤ[X] => p.coeff k) hpoly
    rw [coeff_comp_C_mul_X, coeff_C_mul] at hcoeff
    exact hcoeff
  · have hf : f.natDegree ≤ b :=
      le_trans natDegree_pow_le (by simpa using Nat.mul_le_mul_left b (natDegree_X_sub_C_le (1 : ℤ)))
    have hg : ∀ j, (3 : ℤ) ^ j ∣ g.coeff j := by
      intro j
      have hcomp : g = (((X - C (2 : ℤ)) ^ a * (X - C (4 : ℤ)) ^ c) : ℤ[X]).comp (C 3 * X) := by
        simp [g]
      rw [hcomp, coeff_comp_C_mul_X]
      exact dvd_mul_right _ _
    exact pow_sub_dvd_coeff_mul_of_natDegree_le hf hg k

/-- Scaling identity at `w = 2t`:
`2 ^ k * c_k = 2 ^ (a + c) * ĉ_k` with `2 ^ (k - (a + c)) ∣ ĉ_k`. -/
private theorem rhinPoly_scale2 (a b c k : ℕ) :
    ∃ ch : ℤ, (2 : ℤ) ^ k * (rhinPoly a b c).coeff k = (2 : ℤ) ^ (a + c) * ch ∧
      (2 : ℤ) ^ (k - (a + c)) ∣ ch := by
  set f : ℤ[X] := (X - C 1) ^ a * (X - C 2) ^ c
  set g : ℤ[X] := (C 2 * X - C 3) ^ b
  refine ⟨(f * g).coeff k, ?_, ?_⟩
  · have hpoly : (rhinPoly a b c).comp (C 2 * X) = C ((2 : ℤ) ^ (a + c)) * (f * g) := by
      unfold rhinPoly
      simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp, f, g]
      have h2a : (C (2 : ℤ) * X - C 2) ^ a = C ((2 : ℤ) ^ a) * (X - C 1) ^ a := by
        have : C (2 : ℤ) * X - C 2 = C 2 * (X - C 1) := by simp only [map_one]; ring
        rw [this, mul_pow, ← C_pow]
      have h2c : (C (2 : ℤ) * X - C 4) ^ c = C ((2 : ℤ) ^ c) * (X - C 2) ^ c := by
        have : C (2 : ℤ) * X - C 4 = C 2 * (X - C 2) := by
          rw [show (4 : ℤ) = 2 * 2 by norm_num, C_mul]; ring
        rw [this, mul_pow, ← C_pow]
      rw [h2a, h2c, pow_add, C_mul]
      ring
    have hcoeff := congrArg (fun p : ℤ[X] => p.coeff k) hpoly
    rw [coeff_comp_C_mul_X, coeff_C_mul] at hcoeff
    exact hcoeff
  · have hf : f.natDegree ≤ a + c := by
      have hm : f.natDegree ≤ ((X - C (1 : ℤ)) ^ a).natDegree + ((X - C (2 : ℤ)) ^ c).natDegree :=
        natDegree_mul_le
      have hp1 : ((X - C (1 : ℤ)) ^ a).natDegree ≤ a :=
        le_trans natDegree_pow_le (by simpa using Nat.mul_le_mul_left a (natDegree_X_sub_C_le (1 : ℤ)))
      have hp2 : ((X - C (2 : ℤ)) ^ c).natDegree ≤ c :=
        le_trans natDegree_pow_le (by simpa using Nat.mul_le_mul_left c (natDegree_X_sub_C_le (2 : ℤ)))
      omega
    exact pow_sub_dvd_coeff_mul_of_natDegree_le hf (pow_dvd_coeff_scale_linear 2 3 b) k

/-- Scaling identity at `w = 4t`:
`4 ^ k * c_k = 2 ^ (a + 2*c) * c̄_k` with `2 ^ (2*k - (a + 2*c)) ∣ c̄_k`. -/
private theorem rhinPoly_scale4 (a b c k : ℕ) :
    ∃ cb : ℤ, (4 : ℤ) ^ k * (rhinPoly a b c).coeff k = (2 : ℤ) ^ (a + 2 * c) * cb ∧
      (2 : ℤ) ^ (2 * k - (a + 2 * c)) ∣ cb := by
  set p1 : ℤ[X] := (C 2 * X - C 1) ^ a
  set p2 : ℤ[X] := (C 4 * X - C 3) ^ b
  set p3 : ℤ[X] := (X - C 1) ^ c
  refine ⟨(p1 * p2 * p3).coeff k, ?_, ?_⟩
  · have hpoly : (rhinPoly a b c).comp (C 4 * X) = C ((2 : ℤ) ^ (a + 2 * c)) * (p1 * p2 * p3) := by
      unfold rhinPoly
      simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp, p1, p2, p3]
      have h4a : (C (4 : ℤ) * X - C 2) ^ a = C ((2 : ℤ) ^ a) * (C 2 * X - C 1) ^ a := by
        have : C (4 : ℤ) * X - C 2 = C 2 * (C 2 * X - C 1) := by
          rw [show (4 : ℤ) = 2 * 2 by norm_num, C_mul]; simp only [map_one]; ring
        rw [this, mul_pow, ← C_pow]
      have h4c : (C (4 : ℤ) * X - C 4) ^ c = C ((2 : ℤ) ^ (2 * c)) * (X - C 1) ^ c := by
        have : C (4 : ℤ) * X - C 4 = C 4 * (X - C 1) := by simp only [map_one]; ring
        rw [this, mul_pow, ← C_pow, show (4 : ℤ) ^ c = (2 : ℤ) ^ (2 * c) by
          rw [pow_mul]; norm_num]
      rw [h4a, h4c, pow_add, C_mul]
      ring
    have hcoeff := congrArg (fun p : ℤ[X] => p.coeff k) hpoly
    rw [coeff_comp_C_mul_X, coeff_C_mul] at hcoeff
    exact hcoeff
  · -- Expand `(p1 * p2 * p3).coeff k` via `coeff_mul` twice.
    rw [coeff_mul]
    refine Finset.dvd_sum fun u hu => ?_
    rw [Finset.mem_antidiagonal] at hu
    by_cases hu2 : c < u.2
    · have hp3_deg : p3.natDegree ≤ c :=
        le_trans natDegree_pow_le (by simpa using Nat.mul_le_mul_left c (natDegree_X_sub_C_le (1 : ℤ)))
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp3_deg hu2), mul_zero]
      exact dvd_zero _
    · rw [coeff_mul]
      have hsum : (2 : ℤ) ^ (2 * k - (a + 2 * c)) ∣
          ∑ v ∈ Finset.antidiagonal u.1, p1.coeff v.1 * p2.coeff v.2 := by
        refine Finset.dvd_sum fun v hv => ?_
        rw [Finset.mem_antidiagonal] at hv
        by_cases hv1 : a < v.1
        · have hp1_deg : p1.natDegree ≤ a := by
            have h1 : (C (2 : ℤ) * X - C 1).natDegree ≤ 1 := by
              calc (C (2 : ℤ) * X - C 1).natDegree
                  ≤ max (C (2 : ℤ) * X).natDegree (C (1 : ℤ)).natDegree := natDegree_sub_le _ _
                _ ≤ max (0 + 1) 0 := by
                  refine max_le_max ?_ (by simp)
                  calc (C (2 : ℤ) * X).natDegree ≤ (C (2 : ℤ)).natDegree + X.natDegree :=
                        natDegree_mul_le
                    _ ≤ 0 + 1 := by simp
                _ = 1 := by norm_num
            calc p1.natDegree ≤ a * (C (2 : ℤ) * X - C 1).natDegree := natDegree_pow_le
              _ ≤ a * 1 := Nat.mul_le_mul_left _ h1
              _ = a := Nat.mul_one a
          rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp1_deg hv1), zero_mul]
          exact dvd_zero _
        · have hd1 : (2 : ℤ) ^ v.1 ∣ p1.coeff v.1 := pow_dvd_coeff_scale_linear 2 1 a v.1
          have hd2 : (2 : ℤ) ^ (2 * v.2) ∣ p2.coeff v.2 := by
            have := pow_dvd_coeff_scale_linear 4 3 b v.2
            rwa [show (4 : ℤ) ^ v.2 = (2 : ℤ) ^ (2 * v.2) by rw [pow_mul]; norm_num] at this
          have hmul : (2 : ℤ) ^ (v.1 + 2 * v.2) ∣ p1.coeff v.1 * p2.coeff v.2 := by
            rw [pow_add]; exact mul_dvd_mul hd1 hd2
          have hexp : 2 * k - (a + 2 * c) ≤ v.1 + 2 * v.2 := by omega
          exact dvd_trans (pow_dvd_pow 2 hexp) hmul
      exact dvd_mul_of_dvd_left hsum _

/-- Helper: if `x : ℚ` satisfies `2^r * x ∈ ℤ` and `3^s * x ∈ ℤ`, then `x ∈ ℤ`. -/
private theorem rat_eq_int_of_pow2_pow3 {x : ℚ} {r s : ℕ}
    (h2 : ∃ z : ℤ, (2 : ℚ) ^ r * x = z) (h3 : ∃ w : ℤ, (3 : ℚ) ^ s * x = w) :
    ∃ n : ℤ, x = n := by
  rcases h2 with ⟨z, hz⟩
  rcases h3 with ⟨w, hw⟩
  have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
  have hd2 : x.den ∣ 2 ^ r := by
    have hq : (2 : ℚ) ^ r * (x.num : ℚ) = (z : ℚ) * (x.den : ℚ) := by
      have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      rw [hx] at hz
      field_simp [hden0] at hz
      linarith
    have hnum : (2 : ℤ) ^ r * x.num = z * (x.den : ℤ) := by exact_mod_cast hq
    have hnat : 2 ^ r * x.num.natAbs = z.natAbs * x.den := by
      have := congrArg Int.natAbs hnum
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    exact x.reduced.symm.dvd_of_dvd_mul_right ⟨z.natAbs, by linarith⟩
  have hd3 : x.den ∣ 3 ^ s := by
    have hq : (3 : ℚ) ^ s * (x.num : ℚ) = (w : ℚ) * (x.den : ℚ) := by
      have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      rw [hx] at hw
      field_simp [hden0] at hw
      linarith
    have hnum : (3 : ℤ) ^ s * x.num = w * (x.den : ℤ) := by exact_mod_cast hq
    have hnat : 3 ^ s * x.num.natAbs = w.natAbs * x.den := by
      have := congrArg Int.natAbs hnum
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    exact x.reduced.symm.dvd_of_dvd_mul_right ⟨w.natAbs, by linarith⟩
  have hcop23 : Nat.Coprime (2 ^ r) (3 ^ s) :=
    (by decide : Nat.Coprime 2 3).pow r s
  have hden1 : x.den = 1 := Nat.eq_one_of_dvd_coprimes hcop23 hd2 hd3
  refine ⟨x.num, ?_⟩
  rw [← Rat.num_div_den x, hden1]
  simp

/-- Helper: finite sum of rationals each equal to an integer equals an integer. -/
private theorem sum_eq_int_of_forall {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i = z) : ∃ Z : ℤ, ∑ i ∈ s, f i = Z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rcases hf a (Finset.mem_insert_self a s) with ⟨za, hza⟩
    rcases ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) with ⟨zs, hzs⟩
    refine ⟨za + zs, ?_⟩
    rw [Finset.sum_insert ha, hza, hzs]
    push_cast; rfl

/-- Helper: integer divisibility implies rational quotient is an integer. -/
private theorem rat_div_eq_int_of_dvd {a b : ℤ} (hb : b ≠ 0) (h : b ∣ a) :
    ∃ z : ℤ, (a : ℚ) / (b : ℚ) = z := by
  rcases h with ⟨z, rfl⟩
  refine ⟨z, ?_⟩
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  push_cast
  field_simp [hbQ]

/-- **Theorem A (Part 1)**: Whenever `D ≤ b`, `D ≤ a + c`, `2 * D ≤ a + 2 * c`,
`lcm(1..M) * rhinP1 a b c D ∈ ℤ` where `M = a + b + c - D`. -/
theorem lcm_mul_rhinP1_int {a b c D : ℕ} (hb : D ≤ b) (hac : D ≤ a + c) :
    ∃ z : ℤ, (((Finset.Icc 1 (a + b + c - D)).lcm id : ℕ) : ℚ) * rhinP1 a b c D = z := by
  change ∃ z : ℤ, ((lcmIcc (a + b + c - D) : ℕ) : ℚ) * rhinP1 a b c D = z
  set M := a + b + c - D
  have hDM : D ≤ M := by omega
  apply rat_eq_int_of_pow2_pow3 (r := 2 * M) (s := M)
  · -- Show 2^(2M) * d_M * P1 ∈ ℤ using w = 3t scaling
    unfold rhinP1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_eq_int_of_forall _ _ fun k hk => ?_
    rw [Finset.mem_erase, Finset.mem_range] at hk
    rcases hk with ⟨hkD, hklt⟩
    rcases rhinPoly_scale3 a b c k with ⟨ct, hct_eq, hct_dvd⟩
    have hckQ : ((rhinPoly a b c).coeff k : ℚ) =
        (3 : ℚ) ^ b * (ct : ℚ) / (3 : ℚ) ^ k := by
      have h3k : ((3 : ℚ) ^ k) ≠ 0 := by positivity
      rw [eq_div_iff h3k]
      have hcast : (((3 : ℤ) ^ k * (rhinPoly a b c).coeff k : ℤ) : ℚ) =
          (((3 : ℤ) ^ b * ct : ℤ) : ℚ) := by exact_mod_cast hct_eq
      push_cast at hcast
      linarith
    by_cases hlt : k < D
    · set r := D - k
      have hr1 : 1 ≤ r := by omega
      have hrM : r ≤ M := by omega
      have hrdvd : r ∣ lcmIcc M := dvd_lcmIcc hr1 hrM
      rcases hrdvd with ⟨qL, hqL⟩
      have hkd : ((k : ℤ) - (D : ℤ)) = -(r : ℤ) := by omega
      have h2r : r ≤ 2 * M := by omega
      refine ⟨-(((2 : ℤ) ^ (2 * M - r) * (qL : ℤ) * (3 : ℤ) ^ (b - D) * ct *
          ((2 : ℤ) ^ r - (3 : ℤ) ^ r))), ?_⟩
      rw [hkd, hckQ, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have hrQ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hL : (lcmIcc M : ℚ) = (r : ℚ) * (qL : ℚ) := by exact_mod_cast hqL
      have h2split : (2 : ℚ) ^ (2 * M) = (2 : ℚ) ^ (2 * M - r) * (2 : ℚ) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel h2r]
      have h3split : (3 : ℚ) ^ b = (3 : ℚ) ^ (b - D) * (3 : ℚ) ^ k * (3 : ℚ) ^ r := by
        rw [← pow_add, ← pow_add, show b - D + k + r = b by omega]
      rw [hL, h2split, h3split]
      push_cast
      field_simp [hrQ]
    · set p := k - D
      have hp1 : 1 ≤ p := by omega
      have hpM : p ≤ M := by omega
      have hpdvd : p ∣ lcmIcc M := dvd_lcmIcc hp1 hpM
      rcases hpdvd with ⟨qL, hqL⟩
      have hkd : ((k : ℤ) - (D : ℤ)) = (p : ℤ) := by omega
      -- Since 3^(k - b) ∣ ct and (b - D) + (k - b) ≥ k - D = p, 3^p ∣ 3^(b - D) * ct!
      have h3p_dvd : (3 : ℤ) ^ p ∣ (3 : ℤ) ^ (b - D) * ct := by
        have h1 : (3 : ℤ) ^ ((b - D) + (k - b)) ∣ (3 : ℤ) ^ (b - D) * ct := by
          rw [pow_add]; exact mul_dvd_mul_left _ hct_dvd
        exact dvd_trans (pow_dvd_pow 3 (by omega : p ≤ (b - D) + (k - b))) h1
      rcases h3p_dvd with ⟨u, hu⟩
      refine ⟨(2 : ℤ) ^ (2 * M) * (qL : ℤ) * u * ((3 : ℤ) ^ p - (2 : ℤ) ^ p), ?_⟩
      rw [hkd, hckQ, zpow_natCast, zpow_natCast]
      have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hL : (lcmIcc M : ℚ) = (p : ℚ) * (qL : ℚ) := by exact_mod_cast hqL
      have h3simp : (3 : ℚ) ^ b * (ct : ℚ) / (3 : ℚ) ^ k = (u : ℚ) := by
        have huQ : ((3 : ℚ) ^ (b - D) * (ct : ℚ)) = (3 : ℚ) ^ p * (u : ℚ) := by
          exact_mod_cast hu
        have h3k : (3 : ℚ) ^ k = (3 : ℚ) ^ D * (3 : ℚ) ^ p := by
          rw [← pow_add, show D + p = k by omega]
        have h3b : (3 : ℚ) ^ b = (3 : ℚ) ^ D * (3 : ℚ) ^ (b - D) := by
          rw [← pow_add, Nat.add_sub_of_le hb]
        rw [h3k, h3b, mul_assoc, huQ]
        field_simp
      rw [hL, h3simp]
      push_cast
      field_simp [hpQ]
  · -- Show 3^M * d_M * P1 ∈ ℤ using w = 2t scaling
    unfold rhinP1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_eq_int_of_forall _ _ fun k hk => ?_
    rw [Finset.mem_erase, Finset.mem_range] at hk
    rcases hk with ⟨hkD, hklt⟩
    rcases rhinPoly_scale2 a b c k with ⟨ch, hch_eq, hch_dvd⟩
    have hckQ : ((rhinPoly a b c).coeff k : ℚ) =
        (2 : ℚ) ^ (a + c) * (ch : ℚ) / (2 : ℚ) ^ k := by
      have h2k : ((2 : ℚ) ^ k) ≠ 0 := by positivity
      rw [eq_div_iff h2k]
      have hcast : (((2 : ℤ) ^ k * (rhinPoly a b c).coeff k : ℤ) : ℚ) =
          (((2 : ℤ) ^ (a + c) * ch : ℤ) : ℚ) := by exact_mod_cast hch_eq
      push_cast at hcast
      linarith
    by_cases hlt : k < D
    · set r := D - k
      have hr1 : 1 ≤ r := by omega
      have hrM : r ≤ M := by omega
      rcases dvd_lcmIcc hr1 hrM with ⟨qL, hqL⟩
      have hkd : ((k : ℤ) - (D : ℤ)) = -(r : ℤ) := by omega
      refine ⟨-(((3 : ℤ) ^ (M - r) * (qL : ℤ) * (2 : ℤ) ^ (a + c - D) * ch *
          ((2 : ℤ) ^ r - (3 : ℤ) ^ r))), ?_⟩
      rw [hkd, hckQ, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have hrQ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hL : (lcmIcc M : ℚ) = (r : ℚ) * (qL : ℚ) := by exact_mod_cast hqL
      have h3split : (3 : ℚ) ^ M = (3 : ℚ) ^ (M - r) * (3 : ℚ) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hrM]
      have h2split : (2 : ℚ) ^ (a + c) = (2 : ℚ) ^ (a + c - D) * (2 : ℚ) ^ k * (2 : ℚ) ^ r := by
        rw [← pow_add, ← pow_add, show a + c - D + k + r = a + c by omega]
      rw [hL, h3split, h2split]
      push_cast
      field_simp [hrQ]
    · set p := k - D
      have hp1 : 1 ≤ p := by omega
      have hpM : p ≤ M := by omega
      rcases dvd_lcmIcc hp1 hpM with ⟨qL, hqL⟩
      have hkd : ((k : ℤ) - (D : ℤ)) = (p : ℤ) := by omega
      have h2p_dvd : (2 : ℤ) ^ p ∣ (2 : ℤ) ^ (a + c - D) * ch := by
        have h1 : (2 : ℤ) ^ ((a + c - D) + (k - (a + c))) ∣ (2 : ℤ) ^ (a + c - D) * ch := by
          rw [pow_add]; exact mul_dvd_mul_left _ hch_dvd
        exact dvd_trans (pow_dvd_pow 2 (by omega : p ≤ (a + c - D) + (k - (a + c)))) h1
      rcases h2p_dvd with ⟨u, hu⟩
      refine ⟨(3 : ℤ) ^ M * (qL : ℤ) * u * ((3 : ℤ) ^ p - (2 : ℤ) ^ p), ?_⟩
      rw [hkd, hckQ, zpow_natCast, zpow_natCast]
      have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hL : (lcmIcc M : ℚ) = (p : ℚ) * (qL : ℚ) := by exact_mod_cast hqL
      have h2simp : (2 : ℚ) ^ (a + c) * (ch : ℚ) / (2 : ℚ) ^ k = (u : ℚ) := by
        have huQ : ((2 : ℚ) ^ (a + c - D) * (ch : ℚ)) = (2 : ℚ) ^ p * (u : ℚ) := by
          exact_mod_cast hu
        have h2k : (2 : ℚ) ^ k = (2 : ℚ) ^ D * (2 : ℚ) ^ p := by
          rw [← pow_add, show D + p = k by omega]
        have h2ac : (2 : ℚ) ^ (a + c) = (2 : ℚ) ^ D * (2 : ℚ) ^ (a + c - D) := by
          rw [← pow_add, Nat.add_sub_of_le hac]
        rw [h2k, h2ac, mul_assoc, huQ]
        field_simp
      rw [hL, h2simp]
      push_cast
      field_simp [hpQ]

/-- **Theorem A (Part 2)**: Whenever `D ≤ b`, `D ≤ a + c`, `2 * D ≤ a + 2 * c`,
`lcm(1..M) * rhinP2 a b c D ∈ ℤ` where `M = a + b + c - D`. -/
theorem lcm_mul_rhinP2_int {a b c D : ℕ} (hb : D ≤ b) (hac : D ≤ a + c) (ha2c : 2 * D ≤ a + 2 * c) :
    ∃ z : ℤ, (((Finset.Icc 1 (a + b + c - D)).lcm id : ℕ) : ℚ) * rhinP2 a b c D = z := by
  change ∃ z : ℤ, ((lcmIcc (a + b + c - D) : ℕ) : ℚ) * rhinP2 a b c D = z
  set M := a + b + c - D
  have hDM : D ≤ M := by omega
  apply rat_eq_int_of_pow2_pow3 (r := 2 * M) (s := M)
  · -- Show 2^(2M) * d_M * P2 ∈ ℤ using w = 3t scaling
    unfold rhinP2
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_eq_int_of_forall _ _ fun k hk => ?_
    rw [Finset.mem_erase, Finset.mem_range] at hk
    rcases hk with ⟨hkD, hklt⟩
    rcases rhinPoly_scale3 a b c k with ⟨ct, hct_eq, hct_dvd⟩
    have hckQ : ((rhinPoly a b c).coeff k : ℚ) =
        (3 : ℚ) ^ b * (ct : ℚ) / (3 : ℚ) ^ k := by
      have h3k : ((3 : ℚ) ^ k) ≠ 0 := by positivity
      rw [eq_div_iff h3k]
      have hcast : (((3 : ℤ) ^ k * (rhinPoly a b c).coeff k : ℤ) : ℚ) =
          (((3 : ℤ) ^ b * ct : ℤ) : ℚ) := by exact_mod_cast hct_eq
      push_cast at hcast
      linarith
    by_cases hlt : k < D
    · set r := D - k
      have hr1 : 1 ≤ r := by omega
      have hrM : r ≤ M := by omega
      rcases dvd_lcmIcc hr1 hrM with ⟨qL, hqL⟩
      have hkd : ((k : ℤ) - (D : ℤ)) = -(r : ℤ) := by omega
      have h2r : 2 * r ≤ 2 * M := by omega
      refine ⟨-(((2 : ℤ) ^ (2 * M - 2 * r) * (qL : ℤ) * (3 : ℤ) ^ (b - D) * ct *
          ((3 : ℤ) ^ r - (4 : ℤ) ^ r))), ?_⟩
      rw [hkd, hckQ, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have hrQ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hL : (lcmIcc M : ℚ) = (r : ℚ) * (qL : ℚ) := by exact_mod_cast hqL
      have h2split : (2 : ℚ) ^ (2 * M) = (2 : ℚ) ^ (2 * M - 2 * r) * (4 : ℚ) ^ r := by
        rw [show (4 : ℚ) ^ r = (2 : ℚ) ^ (2 * r) by rw [pow_mul]; norm_num,
            ← pow_add, Nat.sub_add_cancel h2r]
      have h3split : (3 : ℚ) ^ b = (3 : ℚ) ^ (b - D) * (3 : ℚ) ^ k * (3 : ℚ) ^ r := by
        rw [← pow_add, ← pow_add, show b - D + k + r = b by omega]
      rw [hL, h2split, h3split]
      push_cast
      field_simp [hrQ]
    · set p := k - D
      have hp1 : 1 ≤ p := by omega
      have hpM : p ≤ M := by omega
      rcases dvd_lcmIcc hp1 hpM with ⟨qL, hqL⟩
      have hkd : ((k : ℤ) - (D : ℤ)) = (p : ℤ) := by omega
      have h3p_dvd : (3 : ℤ) ^ p ∣ (3 : ℤ) ^ (b - D) * ct := by
        have h1 : (3 : ℤ) ^ ((b - D) + (k - b)) ∣ (3 : ℤ) ^ (b - D) * ct := by
          rw [pow_add]; exact mul_dvd_mul_left _ hct_dvd
        exact dvd_trans (pow_dvd_pow 3 (by omega : p ≤ (b - D) + (k - b))) h1
      rcases h3p_dvd with ⟨u, hu⟩
      refine ⟨(2 : ℤ) ^ (2 * M) * (qL : ℤ) * u * ((4 : ℤ) ^ p - (3 : ℤ) ^ p), ?_⟩
      rw [hkd, hckQ, zpow_natCast, zpow_natCast]
      have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hL : (lcmIcc M : ℚ) = (p : ℚ) * (qL : ℚ) := by exact_mod_cast hqL
      have h3simp : (3 : ℚ) ^ b * (ct : ℚ) / (3 : ℚ) ^ k = (u : ℚ) := by
        have huQ : ((3 : ℚ) ^ (b - D) * (ct : ℚ)) = (3 : ℚ) ^ p * (u : ℚ) := by
          exact_mod_cast hu
        have h3k : (3 : ℚ) ^ k = (3 : ℚ) ^ D * (3 : ℚ) ^ p := by
          rw [← pow_add, show D + p = k by omega]
        have h3b : (3 : ℚ) ^ b = (3 : ℚ) ^ D * (3 : ℚ) ^ (b - D) := by
          rw [← pow_add, Nat.add_sub_of_le hb]
        rw [h3k, h3b, mul_assoc, huQ]
        field_simp
      rw [hL, h3simp]
      push_cast
      field_simp [hpQ]
  · -- Show 3^M * d_M * P2 ∈ ℤ using w = 4t scaling
    unfold rhinP2
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_eq_int_of_forall _ _ fun k hk => ?_
    rw [Finset.mem_erase, Finset.mem_range] at hk
    rcases hk with ⟨hkD, hklt⟩
    rcases rhinPoly_scale4 a b c k with ⟨cb, hcb_eq, hcb_dvd⟩
    have hckQ : ((rhinPoly a b c).coeff k : ℚ) =
        (2 : ℚ) ^ (a + 2 * c) * (cb : ℚ) / (4 : ℚ) ^ k := by
      have h4k : ((4 : ℚ) ^ k) ≠ 0 := by positivity
      rw [eq_div_iff h4k]
      have hcast : (((4 : ℤ) ^ k * (rhinPoly a b c).coeff k : ℤ) : ℚ) =
          (((2 : ℤ) ^ (a + 2 * c) * cb : ℤ) : ℚ) := by exact_mod_cast hcb_eq
      push_cast at hcast
      linarith
    by_cases hlt : k < D
    · set r := D - k
      have hr1 : 1 ≤ r := by omega
      have hrM : r ≤ M := by omega
      rcases dvd_lcmIcc hr1 hrM with ⟨qL, hqL⟩
      have hkd : ((k : ℤ) - (D : ℤ)) = -(r : ℤ) := by omega
      refine ⟨-(((3 : ℤ) ^ (M - r) * (qL : ℤ) * (2 : ℤ) ^ (a + 2 * c - 2 * D) * cb *
          ((3 : ℤ) ^ r - (4 : ℤ) ^ r))), ?_⟩
      rw [hkd, hckQ, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have hrQ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hL : (lcmIcc M : ℚ) = (r : ℚ) * (qL : ℚ) := by exact_mod_cast hqL
      have h3split : (3 : ℚ) ^ M = (3 : ℚ) ^ (M - r) * (3 : ℚ) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hrM]
      have h2split : (2 : ℚ) ^ (a + 2 * c) =
          (2 : ℚ) ^ (a + 2 * c - 2 * D) * (4 : ℚ) ^ k * (4 : ℚ) ^ r := by
        rw [show (4 : ℚ) ^ k = (2 : ℚ) ^ (2 * k) by rw [pow_mul]; norm_num,
            show (4 : ℚ) ^ r = (2 : ℚ) ^ (2 * r) by rw [pow_mul]; norm_num,
            ← pow_add, ← pow_add, show a + 2 * c - 2 * D + 2 * k + 2 * r = a + 2 * c by omega]
      rw [hL, h3split, h2split]
      push_cast
      field_simp [hrQ]
    · set p := k - D
      have hp1 : 1 ≤ p := by omega
      have hpM : p ≤ M := by omega
      rcases dvd_lcmIcc hp1 hpM with ⟨qL, hqL⟩
      have hkd : ((k : ℤ) - (D : ℤ)) = (p : ℤ) := by omega
      have h2p_dvd : (2 : ℤ) ^ (2 * p) ∣ (2 : ℤ) ^ (a + 2 * c - 2 * D) * cb := by
        have h1 : (2 : ℤ) ^ ((a + 2 * c - 2 * D) + (2 * k - (a + 2 * c))) ∣
            (2 : ℤ) ^ (a + 2 * c - 2 * D) * cb := by
          rw [pow_add]; exact mul_dvd_mul_left _ hcb_dvd
        exact dvd_trans (pow_dvd_pow 2 (by omega : 2 * p ≤ (a + 2 * c - 2 * D) + (2 * k - (a + 2 * c)))) h1
      rcases h2p_dvd with ⟨u, hu⟩
      refine ⟨(3 : ℤ) ^ M * (qL : ℤ) * u * ((4 : ℤ) ^ p - (3 : ℤ) ^ p), ?_⟩
      rw [hkd, hckQ, zpow_natCast, zpow_natCast]
      have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hL : (lcmIcc M : ℚ) = (p : ℚ) * (qL : ℚ) := by exact_mod_cast hqL
      have h4simp : (2 : ℚ) ^ (a + 2 * c) * (cb : ℚ) / (4 : ℚ) ^ k = (u : ℚ) := by
        have huQ : ((2 : ℚ) ^ (a + 2 * c - 2 * D) * (cb : ℚ)) = (2 : ℚ) ^ (2 * p) * (u : ℚ) := by
          exact_mod_cast hu
        have h4k : (4 : ℚ) ^ k = (2 : ℚ) ^ (2 * D) * (2 : ℚ) ^ (2 * p) := by
          rw [show (4 : ℚ) ^ k = (2 : ℚ) ^ (2 * k) by rw [pow_mul]; norm_num,
              ← pow_add, show 2 * D + 2 * p = 2 * k by omega]
        have h2ac : (2 : ℚ) ^ (a + 2 * c) = (2 : ℚ) ^ (2 * D) * (2 : ℚ) ^ (a + 2 * c - 2 * D) := by
          rw [← pow_add, Nat.add_sub_of_le ha2c]
        rw [h4k, h2ac, mul_assoc, huQ]
        field_simp
      rw [hL, h4simp]
      push_cast
      field_simp [hpQ]

end PolyIntegrality

/-!
## 2. Elementary Real Antiderivative, Strict Signs, Saddle Bound, and Non-Vanishing (Theorems B1 & B2)
-/

section AntiderivativeAndSigns

/-- Explicit elementary antiderivative of `P(w) / w^(D+1)` on `(0, ∞)`. -/
noncomputable def rhinAntideriv (a b c D : ℕ) (w : ℝ) : ℝ :=
  (rhinQ a b c D : ℝ) * Real.log w +
    ∑ k ∈ (Finset.range (a + b + c + 1)).erase D,
      ((rhinPoly a b c).coeff k : ℝ) * (w ^ ((k : ℤ) - (D : ℤ))) /
        (((k : ℤ) - (D : ℤ) : ℤ) : ℝ)

/-- Exact value `I₁ = rhinAntideriv(3) - rhinAntideriv(2) = q * log(3/2) + P₁`. -/
noncomputable def rhinInt1 (a b c D : ℕ) : ℝ :=
  rhinAntideriv a b c D 3 - rhinAntideriv a b c D 2

/-- Exact value `I₂ = rhinAntideriv(4) - rhinAntideriv(3) = q * log(4/3) + P₂`. -/
noncomputable def rhinInt2 (a b c D : ℕ) : ℝ :=
  rhinAntideriv a b c D 4 - rhinAntideriv a b c D 3

/-- Evaluation of `rhinPoly a b c` at a real number `w`. -/
private theorem rhinPoly_eval_real (a b c : ℕ) (w : ℝ) :
    ∑ k ∈ Finset.range (a + b + c + 1), ((rhinPoly a b c).coeff k : ℝ) * w ^ k =
      (w - 2) ^ a * (w - 3) ^ b * (w - 4) ^ c := by
  have hmap := Polynomial.eval_eq_sum_range' (p := (rhinPoly a b c).map (Int.castRingHom ℝ))
    (n := a + b + c + 1) (x := w) (by
      calc ((rhinPoly a b c).map (Int.castRingHom ℝ)).natDegree
          ≤ (rhinPoly a b c).natDegree := natDegree_map_le
        _ < a + b + c + 1 := Nat.lt_succ_of_le (rhinPoly_natDegree_le a b c))
  have hlhs : ((rhinPoly a b c).map (Int.castRingHom ℝ)).eval w =
      (w - 2) ^ a * (w - 3) ^ b * (w - 4) ^ c := by
    unfold rhinPoly
    simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_sub]
  rw [← hlhs, hmap]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Polynomial.coeff_map]

/-- Exact derivative of `rhinAntideriv` on `(0, ∞)`: `P(w) / w^(D+1)`. -/
theorem hasDerivAt_rhinAntideriv (a b c D : ℕ) (hD : D ≤ a + b + c) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (rhinAntideriv a b c D)
      ((w - 2) ^ a * (w - 3) ^ b * (w - 4) ^ c / w ^ (D + 1)) w := by
  unfold rhinAntideriv
  have hw0 : w ≠ 0 := ne_of_gt hw
  have hlog : HasDerivAt (fun x : ℝ => (rhinQ a b c D : ℝ) * Real.log x)
      ((rhinQ a b c D : ℝ) * w⁻¹) w := (Real.hasDerivAt_log hw0).const_mul _
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ k ∈ (Finset.range (a + b + c + 1)).erase D,
        ((rhinPoly a b c).coeff k : ℝ) * (x ^ ((k : ℤ) - (D : ℤ))) /
          (((k : ℤ) - (D : ℤ) : ℤ) : ℝ))
      (∑ k ∈ (Finset.range (a + b + c + 1)).erase D,
        ((rhinPoly a b c).coeff k : ℝ) * w ^ ((k : ℤ) - (D : ℤ) - 1)) w := by
    refine HasDerivAt.fun_sum fun k hk => ?_
    have hkD : k ≠ D := (Finset.mem_erase.mp hk).1
    have hne : (((k : ℤ) - (D : ℤ) : ℤ) : ℝ) ≠ 0 := by
      intro h0
      apply hkD
      have hZ : (k : ℤ) - (D : ℤ) = 0 := by exact_mod_cast h0
      omega
    have hz := (hasDerivAt_zpow ((k : ℤ) - (D : ℤ)) w (Or.inl hw0)).const_mul
      ((rhinPoly a b c).coeff k : ℝ)
    have hd := hz.div_const (((k : ℤ) - (D : ℤ) : ℤ) : ℝ)
    convert hd using 1
    field_simp [hne]
  convert hlog.add hsum using 1
  have hDmem : D ∈ Finset.range (a + b + c + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hD)
  have hrew : (rhinQ a b c D : ℝ) * w⁻¹ +
      ∑ k ∈ (Finset.range (a + b + c + 1)).erase D,
        ((rhinPoly a b c).coeff k : ℝ) * w ^ ((k : ℤ) - (D : ℤ) - 1) =
      ∑ k ∈ Finset.range (a + b + c + 1),
        ((rhinPoly a b c).coeff k : ℝ) * w ^ ((k : ℤ) - (D : ℤ) - 1) := by
    rw [← Finset.add_sum_erase _ _ hDmem]
    congr 1
    unfold rhinQ
    have : ((D : ℤ) - (D : ℤ) - 1) = (-1 : ℤ) := by ring
    rw [this, zpow_neg_one]
  rw [hrew, ← rhinPoly_eval_real a b c w, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hzp : w ^ ((k : ℤ) - (D : ℤ) - 1) = w ^ k * (w ^ (D + 1))⁻¹ := by
    rw [show (k : ℤ) - (D : ℤ) - 1 = (k : ℤ) - ((D + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_sub₀ hw0, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  rw [hzp, mul_assoc]

/-- Exact linear-form decomposition of `rhinInt1`. -/
theorem rhinInt1_eq (a b c D : ℕ) :
    rhinInt1 a b c D = (rhinQ a b c D : ℝ) * (Real.log 3 - Real.log 2) + (rhinP1 a b c D : ℝ) := by
  unfold rhinInt1 rhinAntideriv rhinP1
  push_cast
  have hsum :
      (∑ k ∈ (Finset.range (a + b + c + 1)).erase D,
        ((rhinPoly a b c).coeff k : ℝ) * (3 : ℝ) ^ ((k : ℤ) - (D : ℤ)) / ((k : ℝ) - (D : ℝ))) -
      (∑ k ∈ (Finset.range (a + b + c + 1)).erase D,
        ((rhinPoly a b c).coeff k : ℝ) * (2 : ℝ) ^ ((k : ℤ) - (D : ℤ)) / ((k : ℝ) - (D : ℝ))) =
      ∑ k ∈ (Finset.range (a + b + c + 1)).erase D,
        ((rhinPoly a b c).coeff k : ℝ) *
          ((3 : ℝ) ^ ((k : ℤ) - (D : ℤ)) - (2 : ℝ) ^ ((k : ℤ) - (D : ℤ))) /
          ((k : ℝ) - (D : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  linarith

/-- Exact linear-form decomposition of `rhinInt2`. -/
theorem rhinInt2_eq (a b c D : ℕ) :
    rhinInt2 a b c D = (rhinQ a b c D : ℝ) * (2 * Real.log 2 - Real.log 3) + (rhinP2 a b c D : ℝ) := by
  unfold rhinInt2 rhinAntideriv rhinP2
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  push_cast
  rw [hlog4]
  have hsum :
      (∑ k ∈ (Finset.range (a + b + c + 1)).erase D,
        ((rhinPoly a b c).coeff k : ℝ) * (4 : ℝ) ^ ((k : ℤ) - (D : ℤ)) / ((k : ℝ) - (D : ℝ))) -
      (∑ k ∈ (Finset.range (a + b + c + 1)).erase D,
        ((rhinPoly a b c).coeff k : ℝ) * (3 : ℝ) ^ ((k : ℤ) - (D : ℤ)) / ((k : ℝ) - (D : ℝ))) =
      ∑ k ∈ (Finset.range (a + b + c + 1)).erase D,
        ((rhinPoly a b c).coeff k : ℝ) *
          ((4 : ℝ) ^ ((k : ℤ) - (D : ℤ)) - (3 : ℝ) ^ ((k : ℤ) - (D : ℤ))) /
          ((k : ℝ) - (D : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  linarith

/-- Strict sign of `rhinInt1`: `0 < (-1)^(b + c) * rhinInt1 a b c D`. -/
theorem rhinInt1_sign (a b c D : ℕ) (hD : D ≤ a + b + c) :
    0 < (-1 : ℝ) ^ (b + c) * rhinInt1 a b c D := by
  set F := fun w => (-1 : ℝ) ^ (b + c) * rhinAntideriv a b c D w
  have hcont : ContinuousOn F (Set.Icc 2 3) := fun w hw =>
    ((hasDerivAt_rhinAntideriv a b c D hD (by linarith [hw.1])).const_mul _).continuousAt.continuousWithinAt
  have hderiv : ∀ w ∈ Set.Ioo (2 : ℝ) 3, HasDerivAt F
      ((-1 : ℝ) ^ (b + c) * ((w - 2) ^ a * (w - 3) ^ b * (w - 4) ^ c / w ^ (D + 1))) w :=
    fun w hw => (hasDerivAt_rhinAntideriv a b c D hD (by linarith [hw.1])).const_mul _
  rcases exists_hasDerivAt_eq_slope F _ (by norm_num : (2 : ℝ) < 3) hcont hderiv with
    ⟨ξ, hξ, hslope⟩
  have hpos : 0 < (-1 : ℝ) ^ (b + c) * ((ξ - 2) ^ a * (ξ - 3) ^ b * (ξ - 4) ^ c / ξ ^ (D + 1)) := by
    have hrew : (-1 : ℝ) ^ (b + c) * ((ξ - 2) ^ a * (ξ - 3) ^ b * (ξ - 4) ^ c / ξ ^ (D + 1)) =
        (ξ - 2) ^ a * (3 - ξ) ^ b * (4 - ξ) ^ c / ξ ^ (D + 1) := by
      have h3 : (-1 : ℝ) ^ b * (ξ - 3) ^ b = (3 - ξ) ^ b := by
        rw [← mul_pow]; congr 1; ring
      have h4 : (-1 : ℝ) ^ c * (ξ - 4) ^ c = (4 - ξ) ^ c := by
        rw [← mul_pow]; congr 1; ring
      rw [pow_add]
      calc (-1 : ℝ) ^ b * (-1 : ℝ) ^ c * ((ξ - 2) ^ a * (ξ - 3) ^ b * (ξ - 4) ^ c / ξ ^ (D + 1))
          = (ξ - 2) ^ a * ((-1 : ℝ) ^ b * (ξ - 3) ^ b) * ((-1 : ℝ) ^ c * (ξ - 4) ^ c) / ξ ^ (D + 1) := by ring
        _ = (ξ - 2) ^ a * (3 - ξ) ^ b * (4 - ξ) ^ c / ξ ^ (D + 1) := by rw [h3, h4]
    rw [hrew]
    have h1 : 0 < ξ - 2 := by linarith [hξ.1]
    have h2 : 0 < 3 - ξ := by linarith [hξ.2]
    have h3 : 0 < 4 - ξ := by linarith [hξ.2]
    have h4 : 0 < ξ := by linarith [hξ.1]
    positivity
  have heq : F 3 - F 2 = (-1 : ℝ) ^ (b + c) * rhinInt1 a b c D := by
    dsimp only [F, rhinInt1]; ring
  rw [← heq]
  have hsub : (F 3 - F 2) / (3 - 2) = F 3 - F 2 := by norm_num
  linarith

/-- Strict sign of `rhinInt2`: `0 < (-1)^c * rhinInt2 a b c D`. -/
theorem rhinInt2_sign (a b c D : ℕ) (hD : D ≤ a + b + c) :
    0 < (-1 : ℝ) ^ c * rhinInt2 a b c D := by
  set F := fun w => (-1 : ℝ) ^ c * rhinAntideriv a b c D w
  have hcont : ContinuousOn F (Set.Icc 3 4) := fun w hw =>
    ((hasDerivAt_rhinAntideriv a b c D hD (by linarith [hw.1])).const_mul _).continuousAt.continuousWithinAt
  have hderiv : ∀ w ∈ Set.Ioo (3 : ℝ) 4, HasDerivAt F
      ((-1 : ℝ) ^ c * ((w - 2) ^ a * (w - 3) ^ b * (w - 4) ^ c / w ^ (D + 1))) w :=
    fun w hw => (hasDerivAt_rhinAntideriv a b c D hD (by linarith [hw.1])).const_mul _
  rcases exists_hasDerivAt_eq_slope F _ (by norm_num : (3 : ℝ) < 4) hcont hderiv with
    ⟨ξ, hξ, hslope⟩
  have hpos : 0 < (-1 : ℝ) ^ c * ((ξ - 2) ^ a * (ξ - 3) ^ b * (ξ - 4) ^ c / ξ ^ (D + 1)) := by
    have hrew : (-1 : ℝ) ^ c * ((ξ - 2) ^ a * (ξ - 3) ^ b * (ξ - 4) ^ c / ξ ^ (D + 1)) =
        (ξ - 2) ^ a * (ξ - 3) ^ b * (4 - ξ) ^ c / ξ ^ (D + 1) := by
      have h4 : (-1 : ℝ) ^ c * (ξ - 4) ^ c = (4 - ξ) ^ c := by
        rw [← mul_pow]; congr 1; ring
      calc (-1 : ℝ) ^ c * ((ξ - 2) ^ a * (ξ - 3) ^ b * (ξ - 4) ^ c / ξ ^ (D + 1))
          = (ξ - 2) ^ a * (ξ - 3) ^ b * ((-1 : ℝ) ^ c * (ξ - 4) ^ c) / ξ ^ (D + 1) := by ring
        _ = (ξ - 2) ^ a * (ξ - 3) ^ b * (4 - ξ) ^ c / ξ ^ (D + 1) := by rw [h4]
    rw [hrew]
    have h1 : 0 < ξ - 2 := by linarith [hξ.1]
    have h2 : 0 < ξ - 3 := by linarith [hξ.1]
    have h3 : 0 < 4 - ξ := by linarith [hξ.2]
    have h4 : 0 < ξ := by linarith [hξ.1]
    positivity
  have heq : F 4 - F 3 = (-1 : ℝ) ^ c * rhinInt2 a b c D := by
    dsimp only [F, rhinInt2]; ring
  rw [← heq]
  have hsub : (F 4 - F 3) / (4 - 3) = F 4 - F 3 := by norm_num
  linarith

/-- Positive-coefficient polynomial `Q^+(t) = (t + 2)^a (t + 3)^b (t + 4)^c`. -/
private noncomputable def rhinPosPoly (a b c : ℕ) : ℤ[X] :=
  (X + C 2) ^ a * (X + C 3) ^ b * (X + C 4) ^ c

private theorem rhinPosPoly_coeff_pos (a b c k : ℕ) (hk : k ≤ a + b + c) :
    0 < (rhinPosPoly a b c).coeff k := by
  have hlin : ∀ (r : ℤ), 0 < r → ∀ (e j : ℕ), j ≤ e → 0 < ((X + C r) ^ e).coeff j := by
    intro r hr e
    induction e with
    | zero =>
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0; simp
    | succ e ih =>
      intro j hj
      rw [pow_succ, mul_add, coeff_add, coeff_mul_C]
      rcases j with _ | j
      · simp only [coeff_mul_X_zero, zero_add]
        exact mul_pos (ih 0 (Nat.zero_le e)) hr
      · rw [coeff_mul_X]
        by_cases hje : j + 1 ≤ e
        · have h1 := ih j (by omega)
          have h2 := ih (j + 1) hje
          nlinarith
        · have hjeq : j = e := by omega
          rw [hjeq]
          have h0 : ((X + C r) ^ e).coeff (e + 1) = 0 := by
            apply coeff_eq_zero_of_natDegree_lt
            calc ((X + C r) ^ e).natDegree ≤ e * (X + C r).natDegree := natDegree_pow_le
              _ ≤ e * 1 := Nat.mul_le_mul_left _ (by
                calc (X + C r).natDegree ≤ max X.natDegree (C r).natDegree := natDegree_add_le _ _
                  _ ≤ 1 := by simp)
              _ < e + 1 := by omega
          rw [h0, zero_mul, add_zero]
          exact ih e (le_refl e)
  have hmul_pos : ∀ {f g : ℤ[X]} {df dg : ℕ},
      (∀ i ≤ df, 0 < f.coeff i) → (∀ i, df < i → f.coeff i = 0) →
      (∀ j ≤ dg, 0 < g.coeff j) → (∀ j, dg < j → g.coeff j = 0) →
      ∀ m ≤ df + dg, 0 < (f * g).coeff m := by
    intro f g df dg hf_pos hf0 hg_pos hg0 m hm
    rw [coeff_mul]
    have hnn : ∀ p ∈ Finset.antidiagonal m, 0 ≤ f.coeff p.1 * g.coeff p.2 := by
      intro p _
      have h1 : 0 ≤ f.coeff p.1 := by
        by_cases h : p.1 ≤ df
        · exact le_of_lt (hf_pos p.1 h)
        · rw [hf0 p.1 (by omega)]
      have h2 : 0 ≤ g.coeff p.2 := by
        by_cases h : p.2 ≤ dg
        · exact le_of_lt (hg_pos p.2 h)
        · rw [hg0 p.2 (by omega)]
      exact mul_nonneg h1 h2
    set i0 := min m df
    set j0 := m - i0
    have hmem : (i0, j0) ∈ Finset.antidiagonal m := by
      rw [Finset.mem_antidiagonal]; omega
    have hpos0 : 0 < f.coeff i0 * g.coeff j0 :=
      mul_pos (hf_pos i0 (min_le_right m df)) (hg_pos j0 (by omega))
    exact Finset.sum_pos' hnn ⟨(i0, j0), hmem, hpos0⟩
  have hdeg_lin : ∀ (r : ℤ) (e j : ℕ), e < j → ((X + C r) ^ e).coeff j = 0 := by
    intro r e j hj
    apply coeff_eq_zero_of_natDegree_lt
    calc ((X + C r) ^ e).natDegree ≤ e * (X + C r).natDegree := natDegree_pow_le
      _ ≤ e * 1 := Nat.mul_le_mul_left _ (by
        calc (X + C r).natDegree ≤ max X.natDegree (C r).natDegree := natDegree_add_le _ _
          _ ≤ 1 := by simp)
      _ < j := by omega
  have h12_pos : ∀ m ≤ a + b, 0 < ((X + C (2 : ℤ)) ^ a * (X + C 3) ^ b).coeff m :=
    hmul_pos (hlin 2 (by norm_num) a) (hdeg_lin 2 a) (hlin 3 (by norm_num) b) (hdeg_lin 3 b)
  have h12_zero : ∀ m, a + b < m → ((X + C (2 : ℤ)) ^ a * (X + C 3) ^ b).coeff m = 0 := by
    intro m hm
    apply coeff_eq_zero_of_natDegree_lt
    have hd : ∀ (r : ℤ) (e : ℕ), ((X + C r) ^ e).natDegree ≤ e := fun r e => by
      calc ((X + C r) ^ e).natDegree ≤ e * (X + C r).natDegree := natDegree_pow_le
        _ ≤ e * 1 := Nat.mul_le_mul_left _ (by
          calc (X + C r).natDegree ≤ max X.natDegree (C r).natDegree := natDegree_add_le _ _
            _ ≤ 1 := by simp)
        _ = e := Nat.mul_one e
    calc ((X + C (2 : ℤ)) ^ a * (X + C 3) ^ b).natDegree
        ≤ ((X + C (2 : ℤ)) ^ a).natDegree + ((X + C (3 : ℤ)) ^ b).natDegree := natDegree_mul_le
      _ ≤ a + b := Nat.add_le_add (hd 2 a) (hd 3 b)
      _ < m := hm
  unfold rhinPosPoly
  exact hmul_pos h12_pos h12_zero (hlin 4 (by norm_num) c) (hdeg_lin 4 c) k hk

/-- Sign identity connecting `rhinPoly` and `rhinPosPoly`:
`(-1)^(a + b + c - k) * c_k = (rhinPosPoly a b c).coeff k > 0`. -/
private theorem rhinPoly_coeff_sign_eq (a b c k : ℕ) (hk : k ≤ a + b + c) :
    (-1 : ℤ) ^ (a + b + c - k) * (rhinPoly a b c).coeff k = (rhinPosPoly a b c).coeff k := by
  have hcomp : (rhinPoly a b c).comp (C (-1 : ℤ) * X) =
      C ((-1 : ℤ) ^ (a + b + c)) * rhinPosPoly a b c := by
    unfold rhinPoly rhinPosPoly
    simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp]
    have h2 : (C (-1 : ℤ) * X - C 2) ^ a = C ((-1 : ℤ) ^ a) * (X + C 2) ^ a := by
      have : C (-1 : ℤ) * X - C 2 = C (-1) * (X + C 2) := by
        simp [mul_add]; ring
      rw [this, mul_pow, ← C_pow]
    have h3 : (C (-1 : ℤ) * X - C 3) ^ b = C ((-1 : ℤ) ^ b) * (X + C 3) ^ b := by
      have : C (-1 : ℤ) * X - C 3 = C (-1) * (X + C 3) := by
        simp [mul_add]; ring
      rw [this, mul_pow, ← C_pow]
    have h4 : (C (-1 : ℤ) * X - C 4) ^ c = C ((-1 : ℤ) ^ c) * (X + C 4) ^ c := by
      have : C (-1 : ℤ) * X - C 4 = C (-1) * (X + C 4) := by
        simp [mul_add]; ring
      rw [this, mul_pow, ← C_pow]
    rw [h2, h3, h4, pow_add, pow_add, C_mul, C_mul]
    ring
  have hcoeff := congrArg (fun p : ℤ[X] => p.coeff k) hcomp
  rw [coeff_comp_C_mul_X, coeff_C_mul] at hcoeff
  have hmul := congrArg (fun z : ℤ => (-1 : ℤ) ^ (a + b + c) * z) hcoeff
  have hsq : (-1 : ℤ) ^ (a + b + c) * (-1 : ℤ) ^ (a + b + c) = 1 := by
    rw [← mul_pow]; norm_num
  have hlhs : (-1 : ℤ) ^ (a + b + c) * ((-1 : ℤ) ^ k * (rhinPoly a b c).coeff k) =
      (-1 : ℤ) ^ (a + b + c - k) * (rhinPoly a b c).coeff k := by
    rw [← mul_assoc, ← pow_add]
    congr 1
    have : a + b + c + k = a + b + c - k + 2 * k := by omega
    rw [this, pow_add, pow_mul]
    norm_num
  rw [hlhs, ← mul_assoc, hsq, one_mul] at hmul
  exact hmul

/-- Strict sign of `rhinQ a b c D`: `0 < (-1)^(a + b + c - D) * rhinQ a b c D`. -/
theorem rhinQ_sign (a b c D : ℕ) (hD : D ≤ a + b + c) :
    0 < (-1 : ℝ) ^ (a + b + c - D) * (rhinQ a b c D : ℝ) := by
  unfold rhinQ
  have h := rhinPoly_coeff_sign_eq a b c D hD
  have hpos := rhinPosPoly_coeff_pos a b c D hD
  have hint : (0 : ℤ) < (-1 : ℤ) ^ (a + b + c - D) * (rhinPoly a b c).coeff D := by linarith
  exact_mod_cast hint

/-- **2-Line Positive-Coefficient Saddle Bound**: for EVERY `t > 0`,
`|rhinQ a b c D| ≤ (t + 2)^a * (t + 3)^b * (t + 4)^c / t^D`. -/
theorem rhinQ_abs_le (a b c D : ℕ) (hD : D ≤ a + b + c) {t : ℝ} (ht : 0 < t) :
    |(rhinQ a b c D : ℝ)| ≤ (t + 2) ^ a * (t + 3) ^ b * (t + 4) ^ c / t ^ D := by
  have heval : ∑ k ∈ Finset.range (a + b + c + 1),
      ((rhinPosPoly a b c).coeff k : ℝ) * t ^ k =
      (t + 2) ^ a * (t + 3) ^ b * (t + 4) ^ c := by
    have hdeg : (rhinPosPoly a b c).natDegree ≤ a + b + c := by
      unfold rhinPosPoly
      have hd : ∀ (r : ℤ) (e : ℕ), ((X + C r) ^ e).natDegree ≤ e := fun r e => by
        calc ((X + C r) ^ e).natDegree ≤ e * (X + C r).natDegree := natDegree_pow_le
          _ ≤ e * 1 := Nat.mul_le_mul_left _ (by
            calc (X + C r).natDegree ≤ max X.natDegree (C r).natDegree := natDegree_add_le _ _
              _ ≤ 1 := by simp)
          _ = e := Nat.mul_one e
      have hm1 : ((X + C (2 : ℤ)) ^ a * (X + C (3 : ℤ)) ^ b * (X + C (4 : ℤ)) ^ c).natDegree ≤
          ((X + C (2 : ℤ)) ^ a * (X + C (3 : ℤ)) ^ b).natDegree + ((X + C (4 : ℤ)) ^ c).natDegree :=
        natDegree_mul_le
      have hm2 : ((X + C (2 : ℤ)) ^ a * (X + C (3 : ℤ)) ^ b).natDegree ≤
          ((X + C (2 : ℤ)) ^ a).natDegree + ((X + C (3 : ℤ)) ^ b).natDegree :=
        natDegree_mul_le
      have h2 := hd 2 a; have h3 := hd 3 b; have h4 := hd 4 c
      omega
    have hmap := Polynomial.eval_eq_sum_range' (p := (rhinPosPoly a b c).map (Int.castRingHom ℝ))
      (n := a + b + c + 1) (x := t) (by
        calc ((rhinPosPoly a b c).map (Int.castRingHom ℝ)).natDegree
            ≤ (rhinPosPoly a b c).natDegree := natDegree_map_le
          _ < a + b + c + 1 := Nat.lt_succ_of_le hdeg)
    have hlhs : ((rhinPosPoly a b c).map (Int.castRingHom ℝ)).eval t =
        (t + 2) ^ a * (t + 3) ^ b * (t + 4) ^ c := by
      unfold rhinPosPoly
      simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_add]
    rw [← hlhs, hmap]
    refine Finset.sum_congr rfl fun k _ => by simp [Polynomial.coeff_map]
  have hsingle : ((rhinPosPoly a b c).coeff D : ℝ) * t ^ D ≤
      ∑ k ∈ Finset.range (a + b + c + 1), ((rhinPosPoly a b c).coeff k : ℝ) * t ^ k :=
    Finset.single_le_sum (fun k hk =>
      have hc : (0 : ℝ) ≤ ((rhinPosPoly a b c).coeff k : ℝ) := by
        exact_mod_cast le_of_lt (rhinPosPoly_coeff_pos a b c k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      mul_nonneg hc (pow_nonneg (le_of_lt ht) k)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hD))
  have habs : |(rhinQ a b c D : ℝ)| = ((rhinPosPoly a b c).coeff D : ℝ) := by
    have hsign := rhinPoly_coeff_sign_eq a b c D hD
    have hpos := rhinPosPoly_coeff_pos a b c D hD
    have hR : (-1 : ℝ) ^ (a + b + c - D) * (rhinQ a b c D : ℝ) = ((rhinPosPoly a b c).coeff D : ℝ) := by
      unfold rhinQ; exact_mod_cast hsign
    have hposR : (0 : ℝ) < ((rhinPosPoly a b c).coeff D : ℝ) := by exact_mod_cast hpos
    calc |(rhinQ a b c D : ℝ)| = |(-1 : ℝ) ^ (a + b + c - D)| * |(rhinQ a b c D : ℝ)| := by simp
      _ = |(-1 : ℝ) ^ (a + b + c - D) * (rhinQ a b c D : ℝ)| := (abs_mul _ _).symm
      _ = |((rhinPosPoly a b c).coeff D : ℝ)| := by rw [hR]
      _ = ((rhinPosPoly a b c).coeff D : ℝ) := abs_of_pos hposR
  rw [le_div_iff₀ (pow_pos ht D), habs]
  linarith

/-- **Theorem B1 (4-Line Odd-`b` Opposite-Sign Homogeneous Non-Vanishing)**:
when `b` is odd and `v₁, v₂ : ℤ` have opposite signs (`v₁ * v₂ < 0`), at least one of
`j ∈ {0, 1}` has `v₁ * P₁^(j) + v₂ * P₂^(j) ≠ 0`! Zero determinants, zero Fubini! -/
theorem exists_nonzero_hom_odd_b {a b c d : ℕ} (hb_odd : Odd b) (hd1 : 1 ≤ d)
    (hd : d ≤ a + b + c) {v1 v2 : ℤ} (hopp : v1 * v2 < 0) :
    ∃ j : Fin 2, (v1 : ℚ) * rhinP1 a b c (d - j.1) + (v2 : ℚ) * rhinP2 a b c (d - j.1) ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0Q := hall ⟨0, by omega⟩
  have h1Q := hall ⟨1, by omega⟩
  simp only [Nat.sub_zero] at h0Q
  set L : ℝ := (v1 : ℝ) * (Real.log 3 - Real.log 2) + (v2 : ℝ) * (2 * Real.log 2 - Real.log 3)
  set q0 : ℝ := (rhinQ a b c d : ℝ)
  set q1 : ℝ := (rhinQ a b c (d - 1) : ℝ)
  set I10 : ℝ := rhinInt1 a b c d
  set I20 : ℝ := rhinInt2 a b c d
  set I11 : ℝ := rhinInt1 a b c (d - 1)
  set I21 : ℝ := rhinInt2 a b c (d - 1)
  have h0R : (v1 : ℝ) * (rhinP1 a b c d : ℝ) + (v2 : ℝ) * (rhinP2 a b c d : ℝ) = 0 := by
    exact_mod_cast h0Q
  have h1R : (v1 : ℝ) * (rhinP1 a b c (d - 1) : ℝ) + (v2 : ℝ) * (rhinP2 a b c (d - 1) : ℝ) = 0 := by
    exact_mod_cast h1Q
  have heq0 : q0 * L = (v1 : ℝ) * I10 + (v2 : ℝ) * I20 := by
    dsimp only [q0, L, I10, I20]
    rw [rhinInt1_eq, rhinInt2_eq]; linarith
  have heq1 : q1 * L = (v1 : ℝ) * I11 + (v2 : ℝ) * I21 := by
    dsimp only [q1, L, I11, I21]
    rw [rhinInt1_eq, rhinInt2_eq]; linarith
  have helim : (v1 : ℝ) * (q1 * I10 - q0 * I11) + (v2 : ℝ) * (q1 * I20 - q0 * I21) = 0 := by
    have : q1 * (q0 * L) - q0 * (q1 * L) = 0 := by ring
    rw [heq0, heq1] at this
    linarith
  -- Strict signs via Lemma 2.1:
  set s0 : ℝ := (-1 : ℝ) ^ (a + b + c - d)
  have hq0_pos : 0 < s0 * q0 := rhinQ_sign a b c d hd
  have hq1_pos : 0 < (-s0) * q1 := by
    have h := rhinQ_sign a b c (d - 1) (by omega)
    have hexp : a + b + c - (d - 1) = (a + b + c - d) + 1 := by omega
    rw [hexp, pow_succ] at h
    dsimp only [s0, q1]; linarith
  have hI10_pos : 0 < (-1 : ℝ) ^ (b + c) * I10 := rhinInt1_sign a b c d hd
  have hI11_pos : 0 < (-1 : ℝ) ^ (b + c) * I11 := rhinInt1_sign a b c (d - 1) (by omega)
  have hI20_pos : 0 < (-1 : ℝ) ^ c * I20 := rhinInt2_sign a b c d hd
  have hI21_pos : 0 < (-1 : ℝ) ^ c * I21 := rhinInt2_sign a b c (d - 1) (by omega)
  have hA1_pos : 0 < (-s0) * (-1 : ℝ) ^ (b + c) * (q1 * I10 - q0 * I11) := by
    have : (-s0) * (-1 : ℝ) ^ (b + c) * (q1 * I10 - q0 * I11) =
        ((-s0) * q1) * ((-1 : ℝ) ^ (b + c) * I10) + (s0 * q0) * ((-1 : ℝ) ^ (b + c) * I11) := by ring
    rw [this]
    positivity
  have hA2_pos : 0 < (-s0) * (-1 : ℝ) ^ c * (q1 * I20 - q0 * I21) := by
    have : (-s0) * (-1 : ℝ) ^ c * (q1 * I20 - q0 * I21) =
        ((-s0) * q1) * ((-1 : ℝ) ^ c * I20) + (s0 * q0) * ((-1 : ℝ) ^ c * I21) := by ring
    rw [this]
    positivity
  -- Since `b` is odd, (-1)^(b + c) = -(-1)^c, so A1 * A2 < 0!
  have hneg1_b : (-1 : ℝ) ^ b = -1 := hb_odd.neg_one_pow
  have hA12_neg : (q1 * I10 - q0 * I11) * (q1 * I20 - q0 * I21) < 0 := by
    have hprod_pos : 0 < ((-s0) * (-1 : ℝ) ^ (b + c) * (q1 * I10 - q0 * I11)) *
        ((-s0) * (-1 : ℝ) ^ c * (q1 * I20 - q0 * I21)) := mul_pos hA1_pos hA2_pos
    have hs0_sq : s0 * s0 = 1 := by dsimp only [s0]; rw [← mul_pow]; norm_num
    have hcsq : (-1 : ℝ) ^ c * (-1 : ℝ) ^ c = 1 := by rw [← mul_pow]; norm_num
    have hrew : ((-s0) * (-1 : ℝ) ^ (b + c) * (q1 * I10 - q0 * I11)) *
        ((-s0) * (-1 : ℝ) ^ c * (q1 * I20 - q0 * I21)) =
        -((q1 * I10 - q0 * I11) * (q1 * I20 - q0 * I21)) := by
      rw [pow_add, hneg1_b]
      calc ((-s0) * (-1 * (-1 : ℝ) ^ c) * (q1 * I10 - q0 * I11)) *
            ((-s0) * (-1 : ℝ) ^ c * (q1 * I20 - q0 * I21))
          = -(s0 * s0) * ((-1 : ℝ) ^ c * (-1 : ℝ) ^ c) *
              ((q1 * I10 - q0 * I11) * (q1 * I20 - q0 * I21)) := by ring
        _ = -((q1 * I10 - q0 * I11) * (q1 * I20 - q0 * I21)) := by rw [hs0_sq, hcsq]; ring
    linarith
  have hoppR : (v1 : ℝ) * (v2 : ℝ) < 0 := by exact_mod_cast hopp
  have hsame : 0 < ((v1 : ℝ) * (q1 * I10 - q0 * I11)) * ((v2 : ℝ) * (q1 * I20 - q0 * I21)) := by
    have : ((v1 : ℝ) * (q1 * I10 - q0 * I11)) * ((v2 : ℝ) * (q1 * I20 - q0 * I21)) =
        ((v1 : ℝ) * (v2 : ℝ)) * ((q1 * I10 - q0 * I11) * (q1 * I20 - q0 * I21)) := by ring
    rw [this]
    exact mul_pos_of_neg_of_neg hoppR hA12_neg
  -- If x + y = 0, then x * y = -x^2 ≤ 0, contradicting 0 < x * y!
  have hxy : (v2 : ℝ) * (q1 * I20 - q0 * I21) = -((v1 : ℝ) * (q1 * I10 - q0 * I11)) := by linarith
  rw [hxy] at hsame
  nlinarith [sq_nonneg ((v1 : ℝ) * (q1 * I10 - q0 * I11))]

/-- **Cauchy-MVT Strict Sign of 2×2 Minors** (3 lines, ZERO Fubini, ZERO MeasureTheory!):
for `0 ≤ r < s ≤ 2`, `0 < (-1)^b * (I₁^(r) I₂^(s) - I₁^(s) I₂^(r))`. -/
private theorem rhinMinor2_sign {a b c d r s : ℕ} (hr : r < s) (hs : s ≤ d)
    (hd : d ≤ a + b + c) :
    0 < (-1 : ℝ) ^ b *
      (rhinInt1 a b c (d - r) * rhinInt2 a b c (d - s) -
       rhinInt1 a b c (d - s) * rhinInt2 a b c (d - r)) := by
  -- Apply Cauchy MVT to `(rhinAntideriv (d-s), rhinAntideriv (d-r))` on `[2, 3]` and `[3, 4]`!
  set Fr := rhinAntideriv a b c (d - r)
  set Fs := rhinAntideriv a b c (d - s)
  have h1 : ∃ ξ ∈ Set.Ioo (2 : ℝ) 3,
      rhinInt1 a b c (d - r) * ((ξ - 2) ^ a * (ξ - 3) ^ b * (ξ - 4) ^ c / ξ ^ (d - s + 1)) =
      rhinInt1 a b c (d - s) * ((ξ - 2) ^ a * (ξ - 3) ^ b * (ξ - 4) ^ c / ξ ^ (d - r + 1)) := by
    have hcr : ContinuousOn Fr (Set.Icc 2 3) := fun w hw =>
      (hasDerivAt_rhinAntideriv a b c (d - r) (by omega) (by linarith [hw.1])).continuousAt.continuousWithinAt
    have hcs : ContinuousOn Fs (Set.Icc 2 3) := fun w hw =>
      (hasDerivAt_rhinAntideriv a b c (d - s) (by omega) (by linarith [hw.1])).continuousAt.continuousWithinAt
    exact exists_ratio_hasDerivAt_eq_ratio_slope Fs _ (by norm_num : (2 : ℝ) < 3) hcs
      (fun w hw => hasDerivAt_rhinAntideriv a b c (d - s) (by omega) (by linarith [hw.1]))
      Fr _ hcr (fun w hw => hasDerivAt_rhinAntideriv a b c (d - r) (by omega) (by linarith [hw.1]))
  have h2 : ∃ η ∈ Set.Ioo (3 : ℝ) 4,
      rhinInt2 a b c (d - r) * ((η - 2) ^ a * (η - 3) ^ b * (η - 4) ^ c / η ^ (d - s + 1)) =
      rhinInt2 a b c (d - s) * ((η - 2) ^ a * (η - 3) ^ b * (η - 4) ^ c / η ^ (d - r + 1)) := by
    have hcr : ContinuousOn Fr (Set.Icc 3 4) := fun w hw =>
      (hasDerivAt_rhinAntideriv a b c (d - r) (by omega) (by linarith [hw.1])).continuousAt.continuousWithinAt
    have hcs : ContinuousOn Fs (Set.Icc 3 4) := fun w hw =>
      (hasDerivAt_rhinAntideriv a b c (d - s) (by omega) (by linarith [hw.1])).continuousAt.continuousWithinAt
    exact exists_ratio_hasDerivAt_eq_ratio_slope Fs _ (by norm_num : (3 : ℝ) < 4) hcs
      (fun w hw => hasDerivAt_rhinAntideriv a b c (d - s) (by omega) (by linarith [hw.1]))
      Fr _ hcr (fun w hw => hasDerivAt_rhinAntideriv a b c (d - r) (by omega) (by linarith [hw.1]))
  rcases h1 with ⟨ξ, hξ, hξ_eq⟩
  rcases h2 with ⟨η, hη, hη_eq⟩
  have hξ_Pne : (ξ - 2) ^ a * (ξ - 3) ^ b * (ξ - 4) ^ c ≠ 0 := by
    have h1' : ξ - 2 ≠ 0 := by linarith [hξ.1]
    have h2' : ξ - 3 ≠ 0 := by linarith [hξ.2]
    have h3' : ξ - 4 ≠ 0 := by linarith [hξ.2]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero a h1') (pow_ne_zero b h2')) (pow_ne_zero c h3')
  have hη_Pne : (η - 2) ^ a * (η - 3) ^ b * (η - 4) ^ c ≠ 0 := by
    have h1' : η - 2 ≠ 0 := by linarith [hη.1]
    have h2' : η - 3 ≠ 0 := by linarith [hη.1]
    have h3' : η - 4 ≠ 0 := by linarith [hη.2]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero a h1') (pow_ne_zero b h2')) (pow_ne_zero c h3')
  have hξ_pos : 0 < ξ := by linarith [hξ.1]
  have hη_pos : 0 < η := by linarith [hη.1]
  have hI1s : rhinInt1 a b c (d - s) = rhinInt1 a b c (d - r) * ξ ^ (s - r) := by
    have hpow : ξ ^ (d - r + 1) = ξ ^ (d - s + 1) * ξ ^ (s - r) := by
      rw [← pow_add, show d - s + 1 + (s - r) = d - r + 1 by omega]
    have hne1 : ξ ^ (d - s + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hξ_pos)
    have hne2 : ξ ^ (s - r) ≠ 0 := pow_ne_zero _ (ne_of_gt hξ_pos)
    rw [hpow] at hξ_eq
    field_simp [hne1, hne2] at hξ_eq
    have hcancel := mul_right_cancel₀ hξ_Pne (by linarith :
      (rhinInt1 a b c (d - r) * ξ ^ (s - r)) * ((ξ - 2) ^ a * (ξ - 3) ^ b * (ξ - 4) ^ c) =
      rhinInt1 a b c (d - s) * ((ξ - 2) ^ a * (ξ - 3) ^ b * (ξ - 4) ^ c))
    linarith
  have hI2s : rhinInt2 a b c (d - s) = rhinInt2 a b c (d - r) * η ^ (s - r) := by
    have hpow : η ^ (d - r + 1) = η ^ (d - s + 1) * η ^ (s - r) := by
      rw [← pow_add, show d - s + 1 + (s - r) = d - r + 1 by omega]
    have hne1 : η ^ (d - s + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hη_pos)
    have hne2 : η ^ (s - r) ≠ 0 := pow_ne_zero _ (ne_of_gt hη_pos)
    rw [hpow] at hη_eq
    field_simp [hne1, hne2] at hη_eq
    have hcancel := mul_right_cancel₀ hη_Pne (by linarith :
      (rhinInt2 a b c (d - r) * η ^ (s - r)) * ((η - 2) ^ a * (η - 3) ^ b * (η - 4) ^ c) =
      rhinInt2 a b c (d - s) * ((η - 2) ^ a * (η - 3) ^ b * (η - 4) ^ c))
    linarith
  rw [hI1s, hI2s]
  have hgap : 0 < η ^ (s - r) - ξ ^ (s - r) := by
    have hlt : ξ < η := by linarith [hξ.2, hη.1]
    have hpowlt : ξ ^ (s - r) < η ^ (s - r) :=
      pow_lt_pow_left₀ hlt (le_of_lt hξ_pos) (by omega)
    linarith
  have hI1r := rhinInt1_sign a b c (d - r) (by omega)
  have hI2r := rhinInt2_sign a b c (d - r) (by omega)
  have hcsq : (-1 : ℝ) ^ c * (-1 : ℝ) ^ c = 1 := by rw [← mul_pow]; norm_num
  have hrew : (-1 : ℝ) ^ b *
      (rhinInt1 a b c (d - r) * (rhinInt2 a b c (d - r) * η ^ (s - r)) -
       rhinInt1 a b c (d - r) * ξ ^ (s - r) * rhinInt2 a b c (d - r)) =
      ((-1 : ℝ) ^ (b + c) * rhinInt1 a b c (d - r)) *
      ((-1 : ℝ) ^ c * rhinInt2 a b c (d - r)) * (η ^ (s - r) - ξ ^ (s - r)) := by
    rw [pow_add]
    calc (-1 : ℝ) ^ b *
          (rhinInt1 a b c (d - r) * (rhinInt2 a b c (d - r) * η ^ (s - r)) -
           rhinInt1 a b c (d - r) * ξ ^ (s - r) * rhinInt2 a b c (d - r))
        = ((-1 : ℝ) ^ c * (-1 : ℝ) ^ c) * ((-1 : ℝ) ^ b *
          (rhinInt1 a b c (d - r) * (rhinInt2 a b c (d - r) * η ^ (s - r)) -
           rhinInt1 a b c (d - r) * ξ ^ (s - r) * rhinInt2 a b c (d - r))) := by rw [hcsq, one_mul]
      _ = ((-1 : ℝ) ^ b * (-1 : ℝ) ^ c * rhinInt1 a b c (d - r)) *
          ((-1 : ℝ) ^ c * rhinInt2 a b c (d - r)) * (η ^ (s - r) - ξ ^ (s - r)) := by ring
  rw [hrew]
  positivity

/-- **Theorem B2 (5-Line Strict-Sign `3 × 3` Determinant Non-Vanishing for Full `{1, log 2, log 3}`)**:
for EVERY `(a, b, c, d)` with `2 ≤ d ≤ a + b + c` and EVERY nonzero `(u0, v1, v2) ∈ ℤ³`,
there exists `j ∈ {0, 1, 2}` such that `u0 * q^(j) + v1 * P₁^(j) + v2 * P₂^(j) ≠ 0`. -/
theorem exists_nonzero_inhom {a b c d : ℕ} (hd2 : 2 ≤ d) (hd : d ≤ a + b + c)
    {u0 v1 v2 : ℤ} (hne : u0 ≠ 0 ∨ v1 ≠ 0 ∨ v2 ≠ 0) :
    ∃ j : Fin 3, (u0 : ℚ) * (rhinQ a b c (d - j.1) : ℚ) +
        (v1 : ℚ) * rhinP1 a b c (d - j.1) + (v2 : ℚ) * rhinP2 a b c (d - j.1) ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 : (u0 : ℝ) * (rhinQ a b c d : ℝ) + (v1 : ℝ) * (rhinP1 a b c d : ℝ) +
      (v2 : ℝ) * (rhinP2 a b c d : ℝ) = 0 := by
    have := hall ⟨0, by omega⟩; simp only [Nat.sub_zero] at this; exact_mod_cast this
  have h1 : (u0 : ℝ) * (rhinQ a b c (d - 1) : ℝ) + (v1 : ℝ) * (rhinP1 a b c (d - 1) : ℝ) +
      (v2 : ℝ) * (rhinP2 a b c (d - 1) : ℝ) = 0 := by
    exact_mod_cast hall ⟨1, by omega⟩
  have h2 : (u0 : ℝ) * (rhinQ a b c (d - 2) : ℝ) + (v1 : ℝ) * (rhinP1 a b c (d - 2) : ℝ) +
      (v2 : ℝ) * (rhinP2 a b c (d - 2) : ℝ) = 0 := by
    exact_mod_cast hall ⟨2, by omega⟩
  -- Rewrite in terms of (L, v1, v2) where L = u0 - v1*log(3/2) - v2*log(4/3):
  -- Wait: q*u0 + v1*P1 + v2*P2 = q*(u0 - v1*log(3/2) - v2*log(4/3)) + v1*I1 + v2*I2 = 0!
  set L' : ℝ := (u0 : ℝ) - (v1 : ℝ) * (Real.log 3 - Real.log 2) -
      (v2 : ℝ) * (2 * Real.log 2 - Real.log 3)
  set q0 : ℝ := (rhinQ a b c d : ℝ)
  set q1 : ℝ := (rhinQ a b c (d - 1) : ℝ)
  set q2 : ℝ := (rhinQ a b c (d - 2) : ℝ)
  set I10 := rhinInt1 a b c d
  set I20 := rhinInt2 a b c d
  set I11 := rhinInt1 a b c (d - 1)
  set I21 := rhinInt2 a b c (d - 1)
  set I12 := rhinInt1 a b c (d - 2)
  set I22 := rhinInt2 a b c (d - 2)
  have e0 : L' * q0 + (v1 : ℝ) * I10 + (v2 : ℝ) * I20 = 0 := by
    dsimp only [L', q0, I10, I20]; rw [rhinInt1_eq, rhinInt2_eq]; linarith
  have e1 : L' * q1 + (v1 : ℝ) * I11 + (v2 : ℝ) * I21 = 0 := by
    dsimp only [L', q1, I11, I21]; rw [rhinInt1_eq, rhinInt2_eq]; linarith
  have e2 : L' * q2 + (v1 : ℝ) * I12 + (v2 : ℝ) * I22 = 0 := by
    dsimp only [L', q2, I12, I22]; rw [rhinInt1_eq, rhinInt2_eq]; linarith
  -- Determinant Δ₃ = q0*(I11*I22 - I12*I21) - q1*(I10*I22 - I12*I20) + q2*(I10*I21 - I11*I20) ≠ 0!
  set Δ12 := I11 * I22 - I12 * I21
  set Δ02 := I10 * I22 - I12 * I20
  set Δ01 := I10 * I21 - I11 * I20
  set Δ3 := q0 * Δ12 - q1 * Δ02 + q2 * Δ01
  have hΔ3_ne : Δ3 ≠ 0 := by
    set s0 : ℝ := (-1 : ℝ) ^ (a + b + c - d)
    have hq0 : 0 < s0 * q0 := rhinQ_sign a b c d hd
    have hq1 : 0 < (-s0) * q1 := by
      have h := rhinQ_sign a b c (d - 1) (by omega)
      rw [show a + b + c - (d - 1) = (a + b + c - d) + 1 by omega, pow_succ] at h
      dsimp only [s0, q1]; linarith
    have hq2 : 0 < s0 * q2 := by
      have h := rhinQ_sign a b c (d - 2) (by omega)
      rw [show a + b + c - (d - 2) = (a + b + c - d) + 2 by omega, pow_add] at h
      norm_num at h
      exact h
    have hm12 : 0 < (-1 : ℝ) ^ b * Δ12 := rhinMinor2_sign (r := 1) (s := 2) (by omega) hd2 hd
    have hm02 : 0 < (-1 : ℝ) ^ b * Δ02 := by
      simpa [Δ02, I10, I20, I12, I22] using rhinMinor2_sign (r := 0) (s := 2) (by omega) hd2 hd
    have hm01 : 0 < (-1 : ℝ) ^ b * Δ01 := by
      simpa [Δ01, I10, I20, I11, I21] using rhinMinor2_sign (r := 0) (s := 1) (by omega) (by omega) hd
    have hpos : 0 < s0 * (-1 : ℝ) ^ b * Δ3 := by
      have : s0 * (-1 : ℝ) ^ b * Δ3 =
          (s0 * q0) * ((-1 : ℝ) ^ b * Δ12) +
          ((-s0) * q1) * ((-1 : ℝ) ^ b * Δ02) +
          (s0 * q2) * ((-1 : ℝ) ^ b * Δ01) := by dsimp only [Δ3]; ring
      rw [this]; positivity
    intro h0Δ
    rw [h0Δ, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  -- Cramer's rule gives Δ3 * L' = 0, Δ3 * v1 = 0, Δ3 * v2 = 0!
  have hL' : L' = 0 := by
    have : Δ3 * L' = Δ12 * (L' * q0 + (v1 : ℝ) * I10 + (v2 : ℝ) * I20) -
        Δ02 * (L' * q1 + (v1 : ℝ) * I11 + (v2 : ℝ) * I21) +
        Δ01 * (L' * q2 + (v1 : ℝ) * I12 + (v2 : ℝ) * I22) := by
      dsimp only [Δ3, Δ12, Δ02, Δ01]; ring
    rw [e0, e1, e2] at this
    have hmul : Δ3 * L' = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hΔ3_ne
  have hv1 : (v1 : ℝ) = 0 := by
    have : Δ3 * (v1 : ℝ) = (q2 * I21 - q1 * I22) * (L' * q0 + (v1 : ℝ) * I10 + (v2 : ℝ) * I20) -
        (q2 * I20 - q0 * I22) * (L' * q1 + (v1 : ℝ) * I11 + (v2 : ℝ) * I21) +
        (q1 * I20 - q0 * I21) * (L' * q2 + (v1 : ℝ) * I12 + (v2 : ℝ) * I22) := by
      dsimp only [Δ3, Δ12, Δ02, Δ01]; ring
    rw [e0, e1, e2] at this
    have hmul : Δ3 * (v1 : ℝ) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hΔ3_ne
  have hv2 : (v2 : ℝ) = 0 := by
    have : Δ3 * (v2 : ℝ) = (q1 * I12 - q2 * I11) * (L' * q0 + (v1 : ℝ) * I10 + (v2 : ℝ) * I20) -
        (q0 * I12 - q2 * I10) * (L' * q1 + (v1 : ℝ) * I11 + (v2 : ℝ) * I21) +
        (q0 * I11 - q1 * I10) * (L' * q2 + (v1 : ℝ) * I12 + (v2 : ℝ) * I22) := by
      dsimp only [Δ3, Δ12, Δ02, Δ01]; ring
    rw [e0, e1, e2] at this
    have hmul : Δ3 * (v2 : ℝ) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hΔ3_ne
  have hv1Z : v1 = 0 := by exact_mod_cast hv1
  have hv2Z : v2 = 0 := by exact_mod_cast hv2
  have hu0R : (u0 : ℝ) = 0 := by dsimp only [L'] at hL'; rw [hv1, hv2] at hL'; linarith
  have hu0Z : u0 = 0 := by exact_mod_cast hu0R
  rcases hne with h | h | h <;> contradiction

end AntiderivativeAndSigns

/-!
## 3. Analytic Supremum Bounds on `f₀`, Exact Step Monotonicity, and Computable Base Certification
-/

section AnalyticBounds

/-- Base rational bound `M_rat = 1742 / 10^9` on `f₀(w) = (w-2)^6 |w-3|^7 (4-w)^4 / w^7`. -/
def rhinMRat : ℚ := 1742 / 10 ^ 9

/-- Base rational bound `Q_rat = 3,233,000,000` on `Q₀(29/15)`. -/
def rhinQRat : ℚ := 3233000000

/-- Rational upper bound on `Real.exp (108 / 100)`. -/
def rhinExp108Rat : ℚ := 294468 / 100000

/-- Rational upper bound on `Real.exp (1080 / 100)`. -/
def rhinExp1080Rat : ℚ := 49020802 / 1000

/-- Helper: `Real.exp (108 / 100) < 294468 / 100000`. -/
private theorem exp_108_lt : Real.exp (108 / 100 : ℝ) < (rhinExp108Rat : ℝ) := by
  have he : Real.exp 1 < (27182818286 / 10 ^ 10 : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have hpow : (Real.exp (108 / 100 : ℝ)) ^ 25 < ((rhinExp108Rat : ℝ)) ^ 25 := by
    rw [← Real.exp_nat_mul]
    have h27 : ((25 : ℕ) : ℝ) * (108 / 100 : ℝ) = ((27 : ℕ) : ℝ) * 1 := by norm_num
    rw [h27, Real.exp_nat_mul]
    have h1 : (Real.exp 1) ^ 27 < (27182818286 / 10 ^ 10 : ℝ) ^ 27 :=
      pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have h2 : (27182818286 / 10 ^ 10 : ℝ) ^ 27 < ((rhinExp108Rat : ℝ)) ^ 25 := by
      unfold rhinExp108Rat; push_cast; norm_num
    linarith
  by_contra hle
  push Not at hle
  have hge := pow_le_pow_left₀ (by unfold rhinExp108Rat; push_cast; norm_num) hle 25
  linarith

/-- Helper: `Real.exp (1080 / 100) < 49020802 / 1000`. -/
private theorem exp_1080_lt : Real.exp (1080 / 100 : ℝ) < (rhinExp1080Rat : ℝ) := by
  have he : Real.exp 1 < (27182818286 / 10 ^ 10 : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have hpow : (Real.exp (1080 / 100 : ℝ)) ^ 5 < ((rhinExp1080Rat : ℝ)) ^ 5 := by
    rw [← Real.exp_nat_mul]
    have h54 : ((5 : ℕ) : ℝ) * (1080 / 100 : ℝ) = ((54 : ℕ) : ℝ) * 1 := by norm_num
    rw [h54, Real.exp_nat_mul]
    have h1 : (Real.exp 1) ^ 54 < (27182818286 / 10 ^ 10 : ℝ) ^ 54 :=
      pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have h2 : (27182818286 / 10 ^ 10 : ℝ) ^ 54 < ((rhinExp1080Rat : ℝ)) ^ 5 := by
      unfold rhinExp1080Rat; push_cast; norm_num
    linarith
  by_contra hle
  push Not at hle
  have hge := pow_le_pow_left₀ (by unfold rhinExp1080Rat; push_cast; norm_num) hle 5
  linarith

/-- Supremum bound on `[2, 3]`: `(w - 2)^6 * (3 - w)^7 * (4 - w)^4 / w^7 ≤ 1742 / 10^9`. -/
theorem f0_le_Mrat_I1 {w : ℝ} (hw2 : 2 ≤ w) (hw3 : w ≤ 3) :
    (w - 2) ^ 6 * (3 - w) ^ 7 * (4 - w) ^ 4 / w ^ 7 ≤ (rhinMRat : ℝ) := by
  by_cases hbd : w = 2 ∨ w = 3
  · rcases hbd with rfl | rfl <;> (unfold rhinMRat; push_cast; norm_num)
  have hw2' : 2 < w := lt_of_le_of_ne hw2 (Ne.symm (mt Or.inl hbd))
  have hw3' : w < 3 := lt_of_le_of_ne hw3 (mt Or.inr hbd)
  -- Define L(x) = 6 log(x - 2) + 7 log(3 - x) + 4 log(4 - x) - 7 log x on (2, 3).
  set L : ℝ → ℝ := fun x =>
    6 * Real.log (x - 2) + 7 * Real.log (3 - x) + 4 * Real.log (4 - x) - 7 * Real.log x
  set g : ℝ → ℝ := fun x => 6 / (x - 2) - 7 / (3 - x) - 4 / (4 - x) - 7 / x
  have hL_deriv : ∀ x ∈ Set.Ioo (2 : ℝ) 3, HasDerivAt L (g x) x := by
    intro x hx
    have h1 : HasDerivAt (fun u : ℝ => 6 * Real.log (u - 2)) (6 / (x - 2)) x := by
      have hx1 : (x - 2 : ℝ) ≠ 0 := by linarith [hx.1]
      have hd : HasDerivAt (fun u : ℝ => u - 2) 1 x := (hasDerivAt_id x).sub_const 2
      have := (hd.log hx1).const_mul 6
      convert this using 1; ring
    have h2 : HasDerivAt (fun u : ℝ => 7 * Real.log (3 - u)) (-(7 / (3 - x))) x := by
      have hx2 : (3 - x : ℝ) ≠ 0 := by linarith [hx.2]
      have hd : HasDerivAt (fun u : ℝ => 3 - u) (0 - 1) x := (hasDerivAt_const x (3 : ℝ)).sub (hasDerivAt_id x)
      have := (hd.log hx2).const_mul 7
      convert this using 1; ring
    have h3 : HasDerivAt (fun u : ℝ => 4 * Real.log (4 - u)) (-(4 / (4 - x))) x := by
      have hx3 : (4 - x : ℝ) ≠ 0 := by linarith [hx.2]
      have hd : HasDerivAt (fun u : ℝ => 4 - u) (0 - 1) x := (hasDerivAt_const x (4 : ℝ)).sub (hasDerivAt_id x)
      have := (hd.log hx3).const_mul 4
      convert this using 1; ring
    have h4 : HasDerivAt (fun u : ℝ => 7 * Real.log u) (7 / x) x := by
      have hx0 : x ≠ 0 := by linarith [hx.1]
      have := (Real.hasDerivAt_log hx0).const_mul 7
      convert this using 1; ring
    convert ((h1.add h2).add h3).sub h4 using 1
  have hg_anti : ∀ x y : ℝ, 2 < x → x < y → y < 3 → g y < g x := by
    intro x y hx hxy hy
    have h1 : 6 / (y - 2) < 6 / (x - 2) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    have h2 : 7 / (3 - x) < 7 / (3 - y) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    have h3 : 4 / (4 - x) < 4 / (4 - y) :=
      div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
    -- Wait: -7/y > -7/x! Check g'(u) = -6/(u-2)^2 - 7/(3-u)^2 - 4/(4-u)^2 + 7/u^2 < 0!
    -- Even simpler: compare g(y) - g(x) directly using (y - x) factor!
    have hdiff : g x - g y =
        (y - x) * (6 / ((x - 2) * (y - 2)) + 7 / ((3 - x) * (3 - y)) +
          4 / ((4 - x) * (4 - y)) - 7 / (x * y)) := by
      dsimp only [g]
      have hx2 : x - 2 ≠ 0 := by linarith
      have hy2 : y - 2 ≠ 0 := by linarith
      have hx3 : 3 - x ≠ 0 := by linarith
      have hy3 : 3 - y ≠ 0 := by linarith
      have hx4 : 4 - x ≠ 0 := by linarith
      have hy4 : 4 - y ≠ 0 := by linarith
      have hx0 : x ≠ 0 := by linarith
      have hy0 : y ≠ 0 := by linarith
      field_simp [hx2, hy2, hx3, hy3, hx4, hy4, hx0, hy0]
      ring
    have hA : (6 : ℝ) < 6 / ((x - 2) * (y - 2)) := by
      rw [lt_div_iff₀ (by nlinarith)]
      nlinarith
    have hB : (7 : ℝ) < 7 / ((3 - x) * (3 - y)) := by
      rw [lt_div_iff₀ (by nlinarith)]
      nlinarith
    have hC : 0 < 4 / ((4 - x) * (4 - y)) := by
      have : 0 < 4 - x := by linarith
      have : 0 < 4 - y := by linarith
      positivity
    have hD : 7 / (x * y) < 2 := by
      rw [div_lt_iff₀ (by nlinarith)]
      nlinarith
    have hpos_br : 0 < 6 / ((x - 2) * (y - 2)) + 7 / ((3 - x) * (3 - y)) +
        4 / ((4 - x) * (4 - y)) - 7 / (x * y) := by linarith
    have : 0 < g x - g y := by rw [hdiff]; exact mul_pos (by linarith) hpos_br
    linarith
  set w1 : ℝ := 23651 / 10000
  set w2 : ℝ := 23652 / 10000
  have hg1 : 0 < g w1 := by dsimp only [g, w1]; norm_num
  have hg2 : g w2 < 0 := by dsimp only [g, w2]; norm_num
  -- Helper: exp(L x) = f0 x for x ∈ (2, 3).
  have hexpL : ∀ x ∈ Set.Ioo (2 : ℝ) 3,
      Real.exp (L x) = (x - 2) ^ 6 * (3 - x) ^ 7 * (4 - x) ^ 4 / x ^ 7 := by
    intro x hx
    dsimp only [L]
    rw [Real.exp_sub, Real.exp_add, Real.exp_add,
        show (6 : ℝ) * Real.log (x - 2) = ((6 : ℕ) : ℝ) * Real.log (x - 2) by norm_num,
        show (7 : ℝ) * Real.log (3 - x) = ((7 : ℕ) : ℝ) * Real.log (3 - x) by norm_num,
        show (4 : ℝ) * Real.log (4 - x) = ((4 : ℕ) : ℝ) * Real.log (4 - x) by norm_num,
        show (7 : ℝ) * Real.log x = ((7 : ℕ) : ℝ) * Real.log x by norm_num,
        Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by linarith [hx.1]), Real.exp_log (by linarith [hx.2]),
        Real.exp_log (by linarith [hx.2]), Real.exp_log (by linarith [hx.1])]
  have hmid : ∀ x : ℝ, w1 ≤ x → x ≤ w2 →
      (x - 2) ^ 6 * (3 - x) ^ 7 * (4 - x) ^ 4 / x ^ 7 ≤ (rhinMRat : ℝ) := by
    intro x hx1 hx2
    have h1 : (x - 2) ^ 6 ≤ (w2 - 2) ^ 6 :=
      pow_le_pow_left₀ (by dsimp only [w1] at hx1; linarith) (by linarith) 6
    have h2 : (3 - x) ^ 7 ≤ (3 - w1) ^ 7 :=
      pow_le_pow_left₀ (by dsimp only [w2] at hx2; linarith) (by linarith) 7
    have h3 : (4 - x) ^ 4 ≤ (4 - w1) ^ 4 :=
      pow_le_pow_left₀ (by dsimp only [w2] at hx2; linarith) (by linarith) 4
    have h4 : w1 ^ 7 ≤ x ^ 7 :=
      pow_le_pow_left₀ (by dsimp only [w1]; norm_num) hx1 7
    have hnum : (x - 2) ^ 6 * (3 - x) ^ 7 * (4 - x) ^ 4 ≤
        (w2 - 2) ^ 6 * (3 - w1) ^ 7 * (4 - w1) ^ 4 := by
      have hx2_nn : 0 ≤ x - 2 := by dsimp only [w1] at hx1; linarith
      have h3x_nn : 0 ≤ 3 - x := by dsimp only [w2] at hx2; linarith
      have h4x_nn : 0 ≤ 4 - x := by dsimp only [w2] at hx2; linarith
      have h12 : (x - 2) ^ 6 * (3 - x) ^ 7 ≤ (w2 - 2) ^ 6 * (3 - w1) ^ 7 :=
        mul_le_mul h1 h2 (by positivity) (by dsimp only [w2]; norm_num)
      exact mul_le_mul h12 h3 (by positivity) (by dsimp only [w1, w2]; norm_num)
    have hdiv : (x - 2) ^ 6 * (3 - x) ^ 7 * (4 - x) ^ 4 / x ^ 7 ≤
        (w2 - 2) ^ 6 * (3 - w1) ^ 7 * (4 - w1) ^ 4 / w1 ^ 7 :=
      div_le_div₀ (by dsimp only [w1, w2]; positivity) hnum (by dsimp only [w1]; positivity) h4
    have hrat : (w2 - 2) ^ 6 * (3 - w1) ^ 7 * (4 - w1) ^ 4 / w1 ^ 7 ≤ (rhinMRat : ℝ) := by
      dsimp only [w1, w2, rhinMRat]; push_cast; norm_num
    linarith
  by_cases hlt1 : w < w1
  · have hLw : L w ≤ L w1 := by
      have hcont : ContinuousOn L (Set.Icc w w1) := fun x hx =>
        (hL_deriv x ⟨by linarith [hx.1], by dsimp only [w1] at hx; linarith [hx.2]⟩).continuousAt.continuousWithinAt
      rcases exists_hasDerivAt_eq_slope L g hlt1 hcont
          (fun x hx => hL_deriv x ⟨by linarith [hx.1], by dsimp only [w1] at hx; linarith [hx.2]⟩) with
        ⟨ξ, hξ, hslope⟩
      have hgx : 0 < g ξ := lt_trans hg1 (hg_anti ξ w1 (by linarith [hξ.1]) hξ.2 (by dsimp only [w1]; norm_num))
      have : 0 < (L w1 - L w) / (w1 - w) := by linarith
      rw [div_pos_iff_of_pos_right (by linarith)] at this
      linarith
    rw [← hexpL w ⟨hw2', hw3'⟩]
    exact le_trans (Real.exp_le_exp.mpr hLw)
      (by rw [hexpL w1 ⟨by dsimp only [w1]; norm_num, by dsimp only [w1]; norm_num⟩]
          exact hmid w1 (le_refl _) (by dsimp only [w1, w2]; norm_num))
  · push Not at hlt1
    by_cases hle2 : w ≤ w2
    · exact hmid w hlt1 hle2
    · push Not at hle2
      have hLw : L w ≤ L w2 := by
        have hcont : ContinuousOn L (Set.Icc w2 w) := fun x hx =>
          (hL_deriv x ⟨by dsimp only [w2] at hx; linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt
        rcases exists_hasDerivAt_eq_slope L g hle2 hcont
            (fun x hx => hL_deriv x ⟨by dsimp only [w2] at hx; linarith [hx.1], by linarith [hx.2]⟩) with
          ⟨ξ, hξ, hslope⟩
        have hgx : g ξ < 0 := lt_trans (hg_anti w2 ξ (by dsimp only [w2]; norm_num) hξ.1 (by linarith [hξ.2])) hg2
        have : (L w - L w2) / (w - w2) < 0 := by linarith
        rw [div_neg_iff] at this
        rcases this with ⟨hnum, _⟩ | ⟨_, hden⟩
        · linarith
        · linarith
      rw [← hexpL w ⟨hw2', hw3'⟩]
      exact le_trans (Real.exp_le_exp.mpr hLw)
        (by rw [hexpL w2 ⟨by dsimp only [w2]; norm_num, by dsimp only [w2]; norm_num⟩]
            exact hmid w2 (by dsimp only [w1, w2]; norm_num) (le_refl _))

/-- Supremum bound on `[3, 4]`: `(w - 2)^6 * (w - 3)^7 * (4 - w)^4 / w^7 ≤ 1742 / 10^9`. -/
theorem f0_le_Mrat_I2 {w : ℝ} (hw3 : 3 ≤ w) (hw4 : w ≤ 4) :
    (w - 2) ^ 6 * (w - 3) ^ 7 * (4 - w) ^ 4 / w ^ 7 ≤ (rhinMRat : ℝ) := by
  by_cases hbd : w = 3 ∨ w = 4
  · rcases hbd with rfl | rfl <;> (unfold rhinMRat; push_cast; norm_num)
  have hw3' : 3 < w := lt_of_le_of_ne hw3 (Ne.symm (mt Or.inl hbd))
  have hw4' : w < 4 := lt_of_le_of_ne hw4 (mt Or.inr hbd)
  set L : ℝ → ℝ := fun x =>
    6 * Real.log (x - 2) + 7 * Real.log (x - 3) + 4 * Real.log (4 - x) - 7 * Real.log x
  set g : ℝ → ℝ := fun x => 6 / (x - 2) + 7 / (x - 3) - 4 / (4 - x) - 7 / x
  have hL_deriv : ∀ x ∈ Set.Ioo (3 : ℝ) 4, HasDerivAt L (g x) x := by
    intro x hx
    have h1 : HasDerivAt (fun u : ℝ => 6 * Real.log (u - 2)) (6 / (x - 2)) x := by
      have hx1 : (x - 2 : ℝ) ≠ 0 := by linarith [hx.1]
      have hd : HasDerivAt (fun u : ℝ => u - 2) 1 x := (hasDerivAt_id x).sub_const 2
      have := (hd.log hx1).const_mul 6
      convert this using 1; ring
    have h2 : HasDerivAt (fun u : ℝ => 7 * Real.log (u - 3)) (7 / (x - 3)) x := by
      have hx2 : (x - 3 : ℝ) ≠ 0 := by linarith [hx.1]
      have hd : HasDerivAt (fun u : ℝ => u - 3) 1 x := (hasDerivAt_id x).sub_const 3
      have := (hd.log hx2).const_mul 7
      convert this using 1; ring
    have h3 : HasDerivAt (fun u : ℝ => 4 * Real.log (4 - u)) (-(4 / (4 - x))) x := by
      have hx3 : (4 - x : ℝ) ≠ 0 := by linarith [hx.2]
      have hd : HasDerivAt (fun u : ℝ => 4 - u) (0 - 1) x := (hasDerivAt_const x (4 : ℝ)).sub (hasDerivAt_id x)
      have := (hd.log hx3).const_mul 4
      convert this using 1; ring
    have h4 : HasDerivAt (fun u : ℝ => 7 * Real.log u) (7 / x) x := by
      have hx0 : x ≠ 0 := by linarith [hx.1]
      have := (Real.hasDerivAt_log hx0).const_mul 7
      convert this using 1; ring
    convert ((h1.add h2).add h3).sub h4 using 1
  have hg_anti : ∀ x y : ℝ, 3 < x → x < y → y < 4 → g y < g x := by
    intro x y hx hxy hy
    have hdiff : g x - g y =
        (y - x) * (6 / ((x - 2) * (y - 2)) + 7 / ((x - 3) * (y - 3)) +
          4 / ((4 - x) * (4 - y)) - 7 / (x * y)) := by
      dsimp only [g]
      have hx2 : x - 2 ≠ 0 := by linarith
      have hy2 : y - 2 ≠ 0 := by linarith
      have hx3 : x - 3 ≠ 0 := by linarith
      have hy3 : y - 3 ≠ 0 := by linarith
      have hx4 : 4 - x ≠ 0 := by linarith
      have hy4 : 4 - y ≠ 0 := by linarith
      have hx0 : x ≠ 0 := by linarith
      have hy0 : y ≠ 0 := by linarith
      field_simp [hx2, hy2, hx3, hy3, hx4, hy4, hx0, hy0]
      ring
    have hA : 0 < 6 / ((x - 2) * (y - 2)) := by
      have : 0 < x - 2 := by linarith
      have : 0 < y - 2 := by linarith
      positivity
    have hB : (7 : ℝ) < 7 / ((x - 3) * (y - 3)) := by
      rw [lt_div_iff₀ (by nlinarith)]
      nlinarith
    have hC : (4 : ℝ) < 4 / ((4 - x) * (4 - y)) := by
      rw [lt_div_iff₀ (by nlinarith)]
      nlinarith
    have hD : 7 / (x * y) < 1 := by
      rw [div_lt_iff₀ (by nlinarith)]
      nlinarith
    have : 0 < g x - g y := by
      rw [hdiff]; exact mul_pos (by linarith) (by linarith)
    linarith
  set w1 : ℝ := 36702 / 10000
  set w2 : ℝ := 36703 / 10000
  have hg1 : 0 < g w1 := by dsimp only [g, w1]; norm_num
  have hg2 : g w2 < 0 := by dsimp only [g, w2]; norm_num
  have hexpL : ∀ x ∈ Set.Ioo (3 : ℝ) 4,
      Real.exp (L x) = (x - 2) ^ 6 * (x - 3) ^ 7 * (4 - x) ^ 4 / x ^ 7 := by
    intro x hx
    dsimp only [L]
    rw [Real.exp_sub, Real.exp_add, Real.exp_add,
        show (6 : ℝ) * Real.log (x - 2) = ((6 : ℕ) : ℝ) * Real.log (x - 2) by norm_num,
        show (7 : ℝ) * Real.log (x - 3) = ((7 : ℕ) : ℝ) * Real.log (x - 3) by norm_num,
        show (4 : ℝ) * Real.log (4 - x) = ((4 : ℕ) : ℝ) * Real.log (4 - x) by norm_num,
        show (7 : ℝ) * Real.log x = ((7 : ℕ) : ℝ) * Real.log x by norm_num,
        Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by linarith [hx.1]), Real.exp_log (by linarith [hx.1]),
        Real.exp_log (by linarith [hx.2]), Real.exp_log (by linarith [hx.1])]
  have hmid : ∀ x : ℝ, w1 ≤ x → x ≤ w2 →
      (x - 2) ^ 6 * (x - 3) ^ 7 * (4 - x) ^ 4 / x ^ 7 ≤ (rhinMRat : ℝ) := by
    intro x hx1 hx2
    have h1 : (x - 2) ^ 6 ≤ (w2 - 2) ^ 6 :=
      pow_le_pow_left₀ (by dsimp only [w1] at hx1; linarith) (by linarith) 6
    have h2 : (x - 3) ^ 7 ≤ (w2 - 3) ^ 7 :=
      pow_le_pow_left₀ (by dsimp only [w1] at hx1; linarith) (by linarith) 7
    have h3 : (4 - x) ^ 4 ≤ (4 - w1) ^ 4 :=
      pow_le_pow_left₀ (by dsimp only [w2] at hx2; linarith) (by linarith) 4
    have h4 : w1 ^ 7 ≤ x ^ 7 :=
      pow_le_pow_left₀ (by dsimp only [w1]; norm_num) hx1 7
    have hnum : (x - 2) ^ 6 * (x - 3) ^ 7 * (4 - x) ^ 4 ≤
        (w2 - 2) ^ 6 * (w2 - 3) ^ 7 * (4 - w1) ^ 4 := by
      have hx2_nn : 0 ≤ x - 2 := by dsimp only [w1] at hx1; linarith
      have hx3_nn : 0 ≤ x - 3 := by dsimp only [w1] at hx1; linarith
      have h4x_nn : 0 ≤ 4 - x := by dsimp only [w2] at hx2; linarith
      have h12 : (x - 2) ^ 6 * (x - 3) ^ 7 ≤ (w2 - 2) ^ 6 * (w2 - 3) ^ 7 :=
        mul_le_mul h1 h2 (by positivity) (by dsimp only [w2]; norm_num)
      exact mul_le_mul h12 h3 (by positivity) (by dsimp only [w1, w2]; norm_num)
    have hdiv : (x - 2) ^ 6 * (x - 3) ^ 7 * (4 - x) ^ 4 / x ^ 7 ≤
        (w2 - 2) ^ 6 * (w2 - 3) ^ 7 * (4 - w1) ^ 4 / w1 ^ 7 :=
      div_le_div₀ (by dsimp only [w1, w2]; positivity) hnum (by dsimp only [w1]; positivity) h4
    have hrat : (w2 - 2) ^ 6 * (w2 - 3) ^ 7 * (4 - w1) ^ 4 / w1 ^ 7 ≤ (rhinMRat : ℝ) := by
      dsimp only [w1, w2, rhinMRat]; push_cast; norm_num
    linarith
  by_cases hlt1 : w < w1
  · have hLw : L w ≤ L w1 := by
      have hcont : ContinuousOn L (Set.Icc w w1) := fun x hx =>
        (hL_deriv x ⟨by linarith [hx.1], by dsimp only [w1] at hx; linarith [hx.2]⟩).continuousAt.continuousWithinAt
      rcases exists_hasDerivAt_eq_slope L g hlt1 hcont
          (fun x hx => hL_deriv x ⟨by linarith [hx.1], by dsimp only [w1] at hx; linarith [hx.2]⟩) with
        ⟨ξ, hξ, hslope⟩
      have hgx : 0 < g ξ := lt_trans hg1 (hg_anti ξ w1 (by linarith [hξ.1]) hξ.2 (by dsimp only [w1]; norm_num))
      have : 0 < (L w1 - L w) / (w1 - w) := by linarith
      rw [div_pos_iff_of_pos_right (by linarith)] at this
      linarith
    rw [← hexpL w ⟨hw3', hw4'⟩]
    exact le_trans (Real.exp_le_exp.mpr hLw)
      (by rw [hexpL w1 ⟨by dsimp only [w1]; norm_num, by dsimp only [w1]; norm_num⟩]
          exact hmid w1 (le_refl _) (by dsimp only [w1, w2]; norm_num))
  · push Not at hlt1
    by_cases hle2 : w ≤ w2
    · exact hmid w hlt1 hle2
    · push Not at hle2
      have hLw : L w ≤ L w2 := by
        have hcont : ContinuousOn L (Set.Icc w2 w) := fun x hx =>
          (hL_deriv x ⟨by dsimp only [w2] at hx; linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt
        rcases exists_hasDerivAt_eq_slope L g hle2 hcont
            (fun x hx => hL_deriv x ⟨by dsimp only [w2] at hx; linarith [hx.1], by linarith [hx.2]⟩) with
          ⟨ξ, hξ, hslope⟩
        have hgx : g ξ < 0 := lt_trans (hg_anti w2 ξ (by dsimp only [w2]; norm_num) hξ.1 (by linarith [hξ.2])) hg2
        have : (L w - L w2) / (w - w2) < 0 := by linarith
        rw [div_neg_iff] at this
        rcases this with ⟨hnum, _⟩ | ⟨_, hden⟩
        · linarith
        · linarith
      rw [← hexpL w ⟨hw3', hw4'⟩]
      exact le_trans (Real.exp_le_exp.mpr hLw)
        (by rw [hexpL w2 ⟨by dsimp only [w2]; norm_num, by dsimp only [w2]; norm_num⟩]
            exact hmid w2 (by dsimp only [w1, w2]; norm_num) (le_refl _))

/-- **Step-Reduction Monotonicity for `rhinInt1`**:
`|I₁(12N + a, 14N + b, 8N + c; 14N + D)| ≤ M_rat^(2N) * |I₁(a, b, c; D)|`. -/
theorem rhinInt1_step_le (N a b c D : ℕ) (hD : D ≤ a + b + c) :
    |rhinInt1 (12 * N + a) (14 * N + b) (8 * N + c) (14 * N + D)| ≤
      (rhinMRat : ℝ) ^ (2 * N) * |rhinInt1 a b c D| := by
  have hsignN := rhinInt1_sign (12 * N + a) (14 * N + b) (8 * N + c) (14 * N + D) (by omega)
  have hsign0 := rhinInt1_sign a b c D hD
  have habsN : |rhinInt1 (12 * N + a) (14 * N + b) (8 * N + c) (14 * N + D)| =
      (-1 : ℝ) ^ (b + c) * rhinInt1 (12 * N + a) (14 * N + b) (8 * N + c) (14 * N + D) := by
    have hev : (-1 : ℝ) ^ (14 * N + b + (8 * N + c)) = (-1 : ℝ) ^ (b + c) := by
      rw [show 14 * N + b + (8 * N + c) = 2 * (11 * N) + (b + c) by omega, pow_add, pow_mul]
      norm_num
    rw [hev] at hsignN
    calc |rhinInt1 _ _ _ _| = |(-1 : ℝ) ^ (b + c)| * |rhinInt1 _ _ _ _| := by simp
      _ = |(-1 : ℝ) ^ (b + c) * rhinInt1 _ _ _ _| := (abs_mul _ _).symm
      _ = (-1 : ℝ) ^ (b + c) * rhinInt1 _ _ _ _ := abs_of_pos hsignN
  have habs0 : |rhinInt1 a b c D| = (-1 : ℝ) ^ (b + c) * rhinInt1 a b c D := by
    calc |rhinInt1 a b c D| = |(-1 : ℝ) ^ (b + c)| * |rhinInt1 a b c D| := by simp
      _ = |(-1 : ℝ) ^ (b + c) * rhinInt1 a b c D| := (abs_mul _ _).symm
      _ = (-1 : ℝ) ^ (b + c) * rhinInt1 a b c D := abs_of_pos hsign0
  rw [habsN, habs0]
  set H : ℝ → ℝ := fun w =>
    (rhinMRat : ℝ) ^ (2 * N) * ((-1 : ℝ) ^ (b + c) * rhinAntideriv a b c D w) -
      (-1 : ℝ) ^ (b + c) * rhinAntideriv (12 * N + a) (14 * N + b) (8 * N + c) (14 * N + D) w
  have hderiv : ∀ w ∈ Set.Icc (2 : ℝ) 3, HasDerivAt H
      (((rhinMRat : ℝ) ^ (2 * N) - ((w - 2) ^ 6 * (3 - w) ^ 7 * (4 - w) ^ 4 / w ^ 7) ^ (2 * N)) *
        ((w - 2) ^ a * (3 - w) ^ b * (4 - w) ^ c / w ^ (D + 1))) w := by
    intro w hw
    have hw0 : 0 < w := by linarith [hw.1]
    have hd1 := ((hasDerivAt_rhinAntideriv a b c D hD hw0).const_mul ((-1 : ℝ) ^ (b + c))).const_mul
      ((rhinMRat : ℝ) ^ (2 * N))
    have hd2 := (hasDerivAt_rhinAntideriv (12 * N + a) (14 * N + b) (8 * N + c) (14 * N + D)
      (by omega) hw0).const_mul ((-1 : ℝ) ^ (b + c))
    convert hd1.sub hd2 using 1
    have hneg_bc : ∀ u v : ℝ, (-1 : ℝ) ^ (b + c) * (u ^ b * v ^ c) = (-u) ^ b * (-v) ^ c := by
      intro u v
      rw [pow_add, neg_eq_neg_one_mul u, neg_eq_neg_one_mul v, mul_pow, mul_pow]; ring
    have h1 : (-1 : ℝ) ^ (b + c) * ((w - 2) ^ a * (w - 3) ^ b * (w - 4) ^ c / w ^ (D + 1)) =
        (w - 2) ^ a * (3 - w) ^ b * (4 - w) ^ c / w ^ (D + 1) := by
      have h := hneg_bc (w - 3) (w - 4)
      rw [show -(w - 3) = 3 - w by ring, show -(w - 4) = 4 - w by ring] at h
      calc (-1 : ℝ) ^ (b + c) * ((w - 2) ^ a * (w - 3) ^ b * (w - 4) ^ c / w ^ (D + 1))
          = (w - 2) ^ a * ((-1 : ℝ) ^ (b + c) * ((w - 3) ^ b * (w - 4) ^ c)) / w ^ (D + 1) := by ring
        _ = (w - 2) ^ a * ((3 - w) ^ b * (4 - w) ^ c) / w ^ (D + 1) := by rw [h]
        _ = (w - 2) ^ a * (3 - w) ^ b * (4 - w) ^ c / w ^ (D + 1) := by ring
    have h2 : (-1 : ℝ) ^ (b + c) *
        ((w - 2) ^ (12 * N + a) * (w - 3) ^ (14 * N + b) * (w - 4) ^ (8 * N + c) /
          w ^ (14 * N + D + 1)) =
        ((w - 2) ^ 6 * (3 - w) ^ 7 * (4 - w) ^ 4 / w ^ 7) ^ (2 * N) *
          ((w - 2) ^ a * (3 - w) ^ b * (4 - w) ^ c / w ^ (D + 1)) := by
      have hev1 : (w - 3) ^ (14 * N) = (3 - w) ^ (14 * N) := by
        rw [show w - 3 = -(3 - w) by ring, neg_pow,
            show 14 * N = 2 * (7 * N) by omega, pow_mul]; norm_num
      have hev2 : (w - 4) ^ (8 * N) = (4 - w) ^ (8 * N) := by
        rw [show w - 4 = -(4 - w) by ring, neg_pow,
            show 8 * N = 2 * (4 * N) by omega, pow_mul]; norm_num
      rw [pow_add (w - 2), pow_add (w - 3), pow_add (w - 4), hev1, hev2,
          show 14 * N + D + 1 = 14 * N + (D + 1) by omega, pow_add w,
          div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      have h6 : 6 * (2 * N) = 12 * N := by omega
      have h7 : 7 * (2 * N) = 14 * N := by omega
      have h4 : 4 * (2 * N) = 8 * N := by omega
      rw [h6, h7, h4]
      calc (-1 : ℝ) ^ (b + c) *
            ((w - 2) ^ (12 * N) * (w - 2) ^ a * ((3 - w) ^ (14 * N) * (w - 3) ^ b) *
              ((4 - w) ^ (8 * N) * (w - 4) ^ c) / (w ^ (14 * N) * w ^ (D + 1)))
          = ((w - 2) ^ (12 * N) * (3 - w) ^ (14 * N) * (4 - w) ^ (8 * N) / w ^ (14 * N)) *
            ((-1 : ℝ) ^ (b + c) * ((w - 2) ^ a * (w - 3) ^ b * (w - 4) ^ c / w ^ (D + 1))) := by ring
        _ = ((w - 2) ^ (12 * N) * (3 - w) ^ (14 * N) * (4 - w) ^ (8 * N) / w ^ (14 * N)) *
            ((w - 2) ^ a * (3 - w) ^ b * (4 - w) ^ c / w ^ (D + 1)) := by rw [h1]
    rw [h1, h2]; ring
  have hcont : ContinuousOn H (Set.Icc 2 3) := fun w hw =>
    (hderiv w hw).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope H _ (by norm_num : (2 : ℝ) < 3) hcont
      (fun w hw => hderiv w ⟨le_of_lt hw.1, le_of_lt hw.2⟩) with ⟨ξ, hξ, hslope⟩
  have hnn : 0 ≤ ((rhinMRat : ℝ) ^ (2 * N) -
      ((ξ - 2) ^ 6 * (3 - ξ) ^ 7 * (4 - ξ) ^ 4 / ξ ^ 7) ^ (2 * N)) *
      ((ξ - 2) ^ a * (3 - ξ) ^ b * (4 - ξ) ^ c / ξ ^ (D + 1)) := by
    have hf0 := f0_le_Mrat_I1 (le_of_lt hξ.1) (le_of_lt hξ.2)
    have hf0_nn : 0 ≤ (ξ - 2) ^ 6 * (3 - ξ) ^ 7 * (4 - ξ) ^ 4 / ξ ^ 7 := by
      have : 0 ≤ ξ - 2 := by linarith [hξ.1]
      have : 0 ≤ 3 - ξ := by linarith [hξ.2]
      have : 0 ≤ 4 - ξ := by linarith [hξ.2]
      have : 0 < ξ := by linarith [hξ.1]
      positivity
    have hpow : ((ξ - 2) ^ 6 * (3 - ξ) ^ 7 * (4 - ξ) ^ 4 / ξ ^ 7) ^ (2 * N) ≤
        (rhinMRat : ℝ) ^ (2 * N) := pow_le_pow_left₀ hf0_nn hf0 (2 * N)
    have hfac : 0 ≤ (ξ - 2) ^ a * (3 - ξ) ^ b * (4 - ξ) ^ c / ξ ^ (D + 1) := by
      have : 0 ≤ ξ - 2 := by linarith [hξ.1]
      have : 0 ≤ 3 - ξ := by linarith [hξ.2]
      have : 0 ≤ 4 - ξ := by linarith [hξ.2]
      have : 0 < ξ := by linarith [hξ.1]
      positivity
    exact mul_nonneg (sub_nonneg.mpr hpow) hfac
  have hH : 0 ≤ H 3 - H 2 := by
    have : (H 3 - H 2) / (3 - 2) = H 3 - H 2 := by norm_num
    linarith
  dsimp only [H, rhinInt1] at hH ⊢
  linarith

/-- **Step-Reduction Monotonicity for `rhinInt2`**:
`|I₂(12N + a, 14N + b, 8N + c; 14N + D)| ≤ M_rat^(2N) * |I₂(a, b, c; D)|`. -/
theorem rhinInt2_step_le (N a b c D : ℕ) (hD : D ≤ a + b + c) :
    |rhinInt2 (12 * N + a) (14 * N + b) (8 * N + c) (14 * N + D)| ≤
      (rhinMRat : ℝ) ^ (2 * N) * |rhinInt2 a b c D| := by
  have hsignN := rhinInt2_sign (12 * N + a) (14 * N + b) (8 * N + c) (14 * N + D) (by omega)
  have hsign0 := rhinInt2_sign a b c D hD
  have habsN : |rhinInt2 (12 * N + a) (14 * N + b) (8 * N + c) (14 * N + D)| =
      (-1 : ℝ) ^ c * rhinInt2 (12 * N + a) (14 * N + b) (8 * N + c) (14 * N + D) := by
    have hev : (-1 : ℝ) ^ (8 * N + c) = (-1 : ℝ) ^ c := by
      rw [show 8 * N + c = 2 * (4 * N) + c by omega, pow_add, pow_mul]; norm_num
    rw [hev] at hsignN
    calc |rhinInt2 _ _ _ _| = |(-1 : ℝ) ^ c| * |rhinInt2 _ _ _ _| := by simp
      _ = |(-1 : ℝ) ^ c * rhinInt2 _ _ _ _| := (abs_mul _ _).symm
      _ = (-1 : ℝ) ^ c * rhinInt2 _ _ _ _ := abs_of_pos hsignN
  have habs0 : |rhinInt2 a b c D| = (-1 : ℝ) ^ c * rhinInt2 a b c D := by
    calc |rhinInt2 a b c D| = |(-1 : ℝ) ^ c| * |rhinInt2 a b c D| := by simp
      _ = |(-1 : ℝ) ^ c * rhinInt2 a b c D| := (abs_mul _ _).symm
      _ = (-1 : ℝ) ^ c * rhinInt2 a b c D := abs_of_pos hsign0
  rw [habsN, habs0]
  set H : ℝ → ℝ := fun w =>
    (rhinMRat : ℝ) ^ (2 * N) * ((-1 : ℝ) ^ c * rhinAntideriv a b c D w) -
      (-1 : ℝ) ^ c * rhinAntideriv (12 * N + a) (14 * N + b) (8 * N + c) (14 * N + D) w
  have hderiv : ∀ w ∈ Set.Icc (3 : ℝ) 4, HasDerivAt H
      (((rhinMRat : ℝ) ^ (2 * N) - ((w - 2) ^ 6 * (w - 3) ^ 7 * (4 - w) ^ 4 / w ^ 7) ^ (2 * N)) *
        ((w - 2) ^ a * (w - 3) ^ b * (4 - w) ^ c / w ^ (D + 1))) w := by
    intro w hw
    have hw0 : 0 < w := by linarith [hw.1]
    have hd1 := ((hasDerivAt_rhinAntideriv a b c D hD hw0).const_mul ((-1 : ℝ) ^ c)).const_mul
      ((rhinMRat : ℝ) ^ (2 * N))
    have hd2 := (hasDerivAt_rhinAntideriv (12 * N + a) (14 * N + b) (8 * N + c) (14 * N + D)
      (by omega) hw0).const_mul ((-1 : ℝ) ^ c)
    convert hd1.sub hd2 using 1
    have h1 : (-1 : ℝ) ^ c * ((w - 2) ^ a * (w - 3) ^ b * (w - 4) ^ c / w ^ (D + 1)) =
        (w - 2) ^ a * (w - 3) ^ b * (4 - w) ^ c / w ^ (D + 1) := by
      have h4 : (-1 : ℝ) ^ c * (w - 4) ^ c = (4 - w) ^ c := by
        rw [← mul_pow]; congr 1; ring
      calc (-1 : ℝ) ^ c * ((w - 2) ^ a * (w - 3) ^ b * (w - 4) ^ c / w ^ (D + 1))
          = (w - 2) ^ a * (w - 3) ^ b * ((-1 : ℝ) ^ c * (w - 4) ^ c) / w ^ (D + 1) := by ring
        _ = (w - 2) ^ a * (w - 3) ^ b * (4 - w) ^ c / w ^ (D + 1) := by rw [h4]
    have h2 : (-1 : ℝ) ^ c *
        ((w - 2) ^ (12 * N + a) * (w - 3) ^ (14 * N + b) * (w - 4) ^ (8 * N + c) /
          w ^ (14 * N + D + 1)) =
        ((w - 2) ^ 6 * (w - 3) ^ 7 * (4 - w) ^ 4 / w ^ 7) ^ (2 * N) *
          ((w - 2) ^ a * (w - 3) ^ b * (4 - w) ^ c / w ^ (D + 1)) := by
      have hev2 : (w - 4) ^ (8 * N) = (4 - w) ^ (8 * N) := by
        rw [show w - 4 = -(4 - w) by ring, neg_pow,
            show 8 * N = 2 * (4 * N) by omega, pow_mul]; norm_num
      rw [pow_add (w - 2), pow_add (w - 3), pow_add (w - 4), hev2,
          show 14 * N + D + 1 = 14 * N + (D + 1) by omega, pow_add w,
          div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      have h6 : 6 * (2 * N) = 12 * N := by omega
      have h7 : 7 * (2 * N) = 14 * N := by omega
      have h4 : 4 * (2 * N) = 8 * N := by omega
      rw [h6, h7, h4]
      calc (-1 : ℝ) ^ c *
            ((w - 2) ^ (12 * N) * (w - 2) ^ a * ((w - 3) ^ (14 * N) * (w - 3) ^ b) *
              ((4 - w) ^ (8 * N) * (w - 4) ^ c) / (w ^ (14 * N) * w ^ (D + 1)))
          = ((w - 2) ^ (12 * N) * (w - 3) ^ (14 * N) * (4 - w) ^ (8 * N) / w ^ (14 * N)) *
            ((-1 : ℝ) ^ c * ((w - 2) ^ a * (w - 3) ^ b * (w - 4) ^ c / w ^ (D + 1))) := by ring
        _ = ((w - 2) ^ (12 * N) * (w - 3) ^ (14 * N) * (4 - w) ^ (8 * N) / w ^ (14 * N)) *
            ((w - 2) ^ a * (w - 3) ^ b * (4 - w) ^ c / w ^ (D + 1)) := by rw [h1]
    rw [h1, h2]; ring
  have hcont : ContinuousOn H (Set.Icc 3 4) := fun w hw =>
    (hderiv w hw).continuousAt.continuousWithinAt
  rcases exists_hasDerivAt_eq_slope H _ (by norm_num : (3 : ℝ) < 4) hcont
      (fun w hw => hderiv w ⟨le_of_lt hw.1, le_of_lt hw.2⟩) with ⟨ξ, hξ, hslope⟩
  have hnn : 0 ≤ ((rhinMRat : ℝ) ^ (2 * N) -
      ((ξ - 2) ^ 6 * (ξ - 3) ^ 7 * (4 - ξ) ^ 4 / ξ ^ 7) ^ (2 * N)) *
      ((ξ - 2) ^ a * (ξ - 3) ^ b * (4 - ξ) ^ c / ξ ^ (D + 1)) := by
    have hf0 := f0_le_Mrat_I2 (le_of_lt hξ.1) (le_of_lt hξ.2)
    have hf0_nn : 0 ≤ (ξ - 2) ^ 6 * (ξ - 3) ^ 7 * (4 - ξ) ^ 4 / ξ ^ 7 := by
      have : 0 ≤ ξ - 2 := by linarith [hξ.1]
      have : 0 ≤ ξ - 3 := by linarith [hξ.1]
      have : 0 ≤ 4 - ξ := by linarith [hξ.2]
      have : 0 < ξ := by linarith [hξ.1]
      positivity
    have hpow : ((ξ - 2) ^ 6 * (ξ - 3) ^ 7 * (4 - ξ) ^ 4 / ξ ^ 7) ^ (2 * N) ≤
        (rhinMRat : ℝ) ^ (2 * N) := pow_le_pow_left₀ hf0_nn hf0 (2 * N)
    have hfac : 0 ≤ (ξ - 2) ^ a * (ξ - 3) ^ b * (4 - ξ) ^ c / ξ ^ (D + 1) := by
      have : 0 ≤ ξ - 2 := by linarith [hξ.1]
      have : 0 ≤ ξ - 3 := by linarith [hξ.1]
      have : 0 ≤ 4 - ξ := by linarith [hξ.2]
      have : 0 < ξ := by linarith [hξ.1]
      positivity
    exact mul_nonneg (sub_nonneg.mpr hpow) hfac
  have hH : 0 ≤ H 4 - H 3 := by
    have : (H 4 - H 3) / (4 - 3) = H 4 - H 3 := by norm_num
    linarith
  dsimp only [H, rhinInt2] at hH ⊢
  linarith

/-!
### Computable Kernel Evaluator for the 21 Base Integrals (`s = 0..6, j = 0..2`)
-/

private noncomputable def listToPoly (l : List ℤ) : ℤ[X] :=
  match l with
  | [] => 0
  | a :: t => C a + X * listToPoly t

private theorem listToPoly_coeff (l : List ℤ) (k : ℕ) :
    (listToPoly l).coeff k = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp [listToPoly]
  | cons a t ih =>
    cases k with
    | zero => simp [listToPoly]
    | succ k =>
      rw [listToPoly, coeff_add, coeff_C, ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero k)),
          zero_add, coeff_X_mul, ih, List.getD_cons_succ]

private def listAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: listAdd xs ys

private theorem listAdd_toPoly (p q : List ℤ) :
    listToPoly (listAdd p q) = listToPoly p + listToPoly q := by
  induction p generalizing q with
  | nil => simp [listAdd, listToPoly]
  | cons x xs ih =>
    cases q with
    | nil => simp [listAdd, listToPoly]
    | cons y ys =>
      simp only [listAdd, listToPoly, ih, map_add]
      ring

private def listScale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (c * x) :: listScale c xs

private theorem listScale_toPoly (c : ℤ) (q : List ℤ) :
    listToPoly (listScale c q) = C c * listToPoly q := by
  induction q with
  | nil => simp [listScale, listToPoly]
  | cons x xs ih =>
    simp only [listScale, listToPoly, ih, map_mul]
    ring

private def listMulPoly : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: t, q => listAdd (listScale a q) (0 :: listMulPoly t q)

private theorem listMulPoly_toPoly (p q : List ℤ) :
    listToPoly (listMulPoly p q) = listToPoly p * listToPoly q := by
  induction p with
  | nil => simp [listMulPoly, listToPoly]
  | cons a t ih =>
    simp only [listMulPoly, listAdd_toPoly, listScale_toPoly, listToPoly, ih, map_zero, zero_add]
    ring

/-- Explicit universal common multiple `lcm(1..29) = 2329089562800` for kernel evaluation
(zero `Nat.gcd` / well-founded recursion, pure GMP arithmetic!). -/
private def baseLcm29 : ℕ := 2329089562800

private theorem dvd_baseLcm29 {k : ℕ} (hk1 : 1 ≤ k) (hk29 : k ≤ 29) : k ∣ baseLcm29 := by
  unfold baseLcm29
  interval_cases k <;> decide

private theorem baseLcm29_pos : 0 < baseLcm29 := by
  unfold baseLcm29; omega

/-- Indexed sum over a list `cs : List ℤ` (direct recursion, depth `≤ 47`, zero thunks!). -/
private def listSumIdx (f : ℕ → ℤ → ℤ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | k, ck :: rest => f k ck + listSumIdx f (k + 1) rest

private theorem listSumIdx_eq_finset (f : ℕ → ℤ → ℤ) (k : ℕ) (l : List ℤ) :
    listSumIdx f k l = ∑ i ∈ Finset.range l.length, f (k + i) (l.getD i 0) := by
  induction l generalizing k with
  | nil => simp [listSumIdx]
  | cons a t ih =>
    simp only [listSumIdx, List.length_cons, Finset.sum_range_succ', add_zero, List.getD_cons_zero,
      List.getD_cons_succ, ih (k + 1)]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show k + 1 + i = k + (i + 1) by omega]

/-- Computable integer numerator of `K * rhinP1 a b c D` given an explicit coefficient list `cs`. -/
private def rhinNum1List (cs : List ℤ) (D : ℕ) : ℤ :=
  let K := baseLcm29 * 12 ^ D
  listSumIdx (fun k ck =>
    if k = D then 0
    else if k < D then
      let r := D - k
      ck * ((K / (r * 6 ^ r) : ℕ) : ℤ) * (((3 ^ r : ℕ) : ℤ) - ((2 ^ r : ℕ) : ℤ))
    else
      let p := k - D
      ck * ((K / p : ℕ) : ℤ) * (((3 ^ p : ℕ) : ℤ) - ((2 ^ p : ℕ) : ℤ))) 0 cs

/-- Computable integer numerator of `K * rhinP2 a b c D` given an explicit coefficient list `cs`. -/
private def rhinNum2List (cs : List ℤ) (D : ℕ) : ℤ :=
  let K := baseLcm29 * 12 ^ D
  listSumIdx (fun k ck =>
    if k = D then 0
    else if k < D then
      let r := D - k
      ck * ((K / (r * 12 ^ r) : ℕ) : ℤ) * (((4 ^ r : ℕ) : ℤ) - ((3 ^ r : ℕ) : ℤ))
    else
      let p := k - D
      ck * ((K / p : ℕ) : ℤ) * (((4 ^ p : ℕ) : ℤ) - ((3 ^ p : ℕ) : ℤ))) 0 cs

private theorem rhinNum1List_eq {cs : List ℤ} {a b c D : ℕ}
    (hpoly : listToPoly cs = rhinPoly a b c) (hlen : cs.length = a + b + c + 1)
    (hDM : D ≤ a + b + c - D) (hM29 : a + b + c - D ≤ 29) :
    (rhinNum1List cs D : ℝ) = ((baseLcm29 * 12 ^ D : ℕ) : ℝ) * (rhinP1 a b c D : ℝ) := by
  set K := baseLcm29 * 12 ^ D
  have hcoeff : ∀ k, cs.getD k 0 = (rhinPoly a b c).coeff k := fun k => by
    rw [← listToPoly_coeff, hpoly]
  unfold rhinNum1List
  rw [listSumIdx_eq_finset, hlen]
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
    have hdvd : r * 6 ^ r ∣ K := mul_dvd_mul (dvd_baseLcm29 hr1 hr29) h6r
    have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h6eq : ((K / (r * 6 ^ r) : ℕ) : ℝ) = (K : ℝ) / ((r : ℝ) * (2 : ℝ) ^ r * (3 : ℝ) ^ r) := by
      have hmul : ((K / (r * 6 ^ r) : ℕ) : ℝ) * ((r : ℝ) * (6 : ℝ) ^ r) = (K : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have h6pow : (6 : ℝ) ^ r = (2 : ℝ) ^ r * (3 : ℝ) ^ r := by rw [← mul_pow]; norm_num
      rw [eq_div_iff (by positivity : (r : ℝ) * (2 : ℝ) ^ r * (3 : ℝ) ^ r ≠ 0)]
      rw [h6pow] at hmul
      linarith
    have hkd : ((k : ℤ) - (D : ℤ)) = -(r : ℤ) := by omega
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, h6eq]
    rw [hkd, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_zpow, Rat.cast_zpow,
        Rat.cast_intCast, Rat.cast_intCast, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    push_cast
    field_simp [hrR]
    ring
  · simp only [hlt, ↓reduceIte]
    set p := k - D
    have hp1 : 1 ≤ p := by omega
    have hp29 : p ≤ 29 := by omega
    have hdvd : p ∣ K := dvd_trans (dvd_baseLcm29 hp1 hp29) (dvd_mul_right _ _)
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpeq : ((K / p : ℕ) : ℝ) = (K : ℝ) / (p : ℝ) := by
      have hmul : ((K / p : ℕ) : ℝ) * (p : ℝ) = (K : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [eq_div_iff hpR]; linarith
    have hkd : ((k : ℤ) - (D : ℤ)) = (p : ℤ) := by omega
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, hpeq]
    rw [hkd, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_zpow, Rat.cast_zpow,
        Rat.cast_intCast, Rat.cast_intCast, zpow_natCast, zpow_natCast]
    push_cast
    field_simp [hpR]

private theorem rhinNum2List_eq {cs : List ℤ} {a b c D : ℕ}
    (hpoly : listToPoly cs = rhinPoly a b c) (hlen : cs.length = a + b + c + 1)
    (hDM : D ≤ a + b + c - D) (hM29 : a + b + c - D ≤ 29) :
    (rhinNum2List cs D : ℝ) = ((baseLcm29 * 12 ^ D : ℕ) : ℝ) * (rhinP2 a b c D : ℝ) := by
  set K := baseLcm29 * 12 ^ D
  have hcoeff : ∀ k, cs.getD k 0 = (rhinPoly a b c).coeff k := fun k => by
    rw [← listToPoly_coeff, hpoly]
  unfold rhinNum2List
  rw [listSumIdx_eq_finset, hlen]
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
    have hdvd : r * 12 ^ r ∣ K := mul_dvd_mul (dvd_baseLcm29 hr1 hr29) (pow_dvd_pow 12 (by omega : r ≤ D))
    have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h12eq : ((K / (r * 12 ^ r) : ℕ) : ℝ) = (K : ℝ) / ((r : ℝ) * (3 : ℝ) ^ r * (4 : ℝ) ^ r) := by
      have hmul : ((K / (r * 12 ^ r) : ℕ) : ℝ) * ((r : ℝ) * (12 : ℝ) ^ r) = (K : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have h12pow : (12 : ℝ) ^ r = (3 : ℝ) ^ r * (4 : ℝ) ^ r := by rw [← mul_pow]; norm_num
      rw [eq_div_iff (by positivity : (r : ℝ) * (3 : ℝ) ^ r * (4 : ℝ) ^ r ≠ 0)]
      rw [h12pow] at hmul
      linarith
    have hkd : ((k : ℤ) - (D : ℤ)) = -(r : ℤ) := by omega
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, h12eq]
    rw [hkd, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_zpow, Rat.cast_zpow,
        Rat.cast_intCast, Rat.cast_intCast, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    push_cast
    field_simp [hrR]
    ring
  · simp only [hlt, ↓reduceIte]
    set p := k - D
    have hp1 : 1 ≤ p := by omega
    have hp29 : p ≤ 29 := by omega
    have hdvd : p ∣ K := dvd_trans (dvd_baseLcm29 hp1 hp29) (dvd_mul_right _ _)
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpeq : ((K / p : ℕ) : ℝ) = (K : ℝ) / (p : ℝ) := by
      have hmul : ((K / p : ℕ) : ℝ) * (p : ℝ) = (K : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [eq_div_iff hpR]; linarith
    have hkd : ((k : ℤ) - (D : ℤ)) = (p : ℤ) := by omega
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, hpeq]
    rw [hkd, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_zpow, Rat.cast_zpow,
        Rat.cast_intCast, Rat.cast_intCast, zpow_natCast, zpow_natCast]
    push_cast
    field_simp [hpR]

private theorem int_natAbs_cast_eq_abs (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-- Pure-`ℕ` single-`Nat.ble` certificate checker for `|I₁| ≤ num / 10^e10` (triangle-inequality
margin `+ 2 * K * |q|` since `d32Hi - d32Lo = 2`). -/
private def checkBaseInt1List (cs : List ℤ) (D num e10 : ℕ) : Bool :=
  let K_nat := Nat.mul baseLcm29 (Nat.pow 12 D)
  let K : ℤ := Int.ofNat K_nat
  let q : ℤ := cs.getD D 0
  let n1 : ℤ := rhinNum1List cs D
  let s50 : ℤ := Int.ofNat (Nat.pow 10 50)
  let d32Lo : ℤ := Int.sub (Int.ofNat log3NumLo) (Int.ofNat log2NumHi)
  let b1 := Nat.add (Int.add (Int.mul (Int.mul K q) d32Lo) (Int.mul s50 n1)).natAbs
    (Nat.mul 2 (Nat.mul K_nat q.natAbs))
  let rhs : ℕ := Nat.mul (Nat.mul num K_nat) (Nat.pow 10 50)
  Nat.ble (Nat.mul b1 (Nat.pow 10 e10)) rhs

/-- Pure-`ℕ` single-`Nat.ble` certificate checker for `|I₂| ≤ num / 10^e10` (triangle-inequality
margin `+ 3 * K * |q|` since `d43Hi - d43Lo = 3`). -/
private def checkBaseInt2List (cs : List ℤ) (D num e10 : ℕ) : Bool :=
  let K_nat := Nat.mul baseLcm29 (Nat.pow 12 D)
  let K : ℤ := Int.ofNat K_nat
  let q : ℤ := cs.getD D 0
  let n2 : ℤ := rhinNum2List cs D
  let s50 : ℤ := Int.ofNat (Nat.pow 10 50)
  let d43Lo : ℤ := Int.sub (Int.mul 2 (Int.ofNat log2NumLo)) (Int.ofNat log3NumHi)
  let b2 := Nat.add (Int.add (Int.mul (Int.mul K q) d43Lo) (Int.mul s50 n2)).natAbs
    (Nat.mul 3 (Nat.mul K_nat q.natAbs))
  let rhs : ℕ := Nat.mul (Nat.mul num K_nat) (Nat.pow 10 50)
  Nat.ble (Nat.mul b2 (Nat.pow 10 e10)) rhs

private theorem baseIntBoundList_sound {cs : List ℤ} {a b c D num e10 : ℕ}
    (hpoly : listToPoly cs = rhinPoly a b c) (hlen : cs.length = a + b + c + 1)
    (hDM : D ≤ a + b + c - D) (hM29 : a + b + c - D ≤ 29)
    (hchk1 : checkBaseInt1List cs D num e10 = true)
    (hchk2 : checkBaseInt2List cs D num e10 = true) :
    |rhinInt1 a b c D| ≤ (num : ℝ) / (10 : ℝ) ^ e10 ∧
    |rhinInt2 a b c D| ≤ (num : ℝ) / (10 : ℝ) ^ e10 := by
  unfold checkBaseInt1List at hchk1
  unfold checkBaseInt2List at hchk2
  have hb1 := Nat.le_of_ble_eq_true hchk1
  have hb2 := Nat.le_of_ble_eq_true hchk2
  set K_nat := baseLcm29 * 12 ^ D
  have hK_pos : (0 : ℝ) < (K_nat : ℝ) := by
    have : 0 < K_nat := Nat.mul_pos baseLcm29_pos (by positivity)
    exact_mod_cast this
  have h50_pos : (0 : ℝ) < (10 : ℝ) ^ 50 := by positivity
  have hE_pos : (0 : ℝ) < (10 : ℝ) ^ e10 := by positivity
  set q := rhinQ a b c D
  have hq_eq : cs.getD D 0 = q := by rw [← listToPoly_coeff, hpoly]; rfl
  have hd32_lo : ((log3NumLo : ℝ) - (log2NumHi : ℝ)) < (10 : ℝ) ^ 50 * (Real.log 3 - Real.log 2) := by
    have h2 := log2_lt_hi; have h3 := log3_gt_lo
    have hsub : ((log3NumLo : ℝ) - (log2NumHi : ℝ)) / (10 : ℝ) ^ 50 < Real.log 3 - Real.log 2 := by
      rw [sub_div]; linarith
    have := (div_lt_iff₀ h50_pos).mp hsub
    linarith
  have hd32_hi : (10 : ℝ) ^ 50 * (Real.log 3 - Real.log 2) < ((log3NumHi : ℝ) - (log2NumLo : ℝ)) := by
    have h2 := log2_gt_lo; have h3 := log3_lt_hi
    have hsub : Real.log 3 - Real.log 2 < ((log3NumHi : ℝ) - (log2NumLo : ℝ)) / (10 : ℝ) ^ 50 := by
      rw [sub_div]; linarith
    have := (lt_div_iff₀ h50_pos).mp hsub
    linarith
  have hd32_w : ((log3NumHi : ℝ) - (log2NumLo : ℝ)) = ((log3NumLo : ℝ) - (log2NumHi : ℝ)) + 2 := by
    have hw : (log3NumHi : ℤ) - (log2NumLo : ℤ) = ((log3NumLo : ℤ) - (log2NumHi : ℤ)) + 2 := rfl
    exact_mod_cast hw
  have hd43_lo : (2 * (log2NumLo : ℝ) - (log3NumHi : ℝ)) < (10 : ℝ) ^ 50 * (2 * Real.log 2 - Real.log 3) := by
    have h2 := log2_gt_lo; have h3 := log3_lt_hi
    have hsub : (2 * (log2NumLo : ℝ) - (log3NumHi : ℝ)) / (10 : ℝ) ^ 50 < 2 * Real.log 2 - Real.log 3 := by
      rw [sub_div, mul_div_assoc]; linarith
    have := (div_lt_iff₀ h50_pos).mp hsub
    linarith
  have hd43_hi : (10 : ℝ) ^ 50 * (2 * Real.log 2 - Real.log 3) < (2 * (log2NumHi : ℝ) - (log3NumLo : ℝ)) := by
    have h2 := log2_lt_hi; have h3 := log3_gt_lo
    have hsub : 2 * Real.log 2 - Real.log 3 < (2 * (log2NumHi : ℝ) - (log3NumLo : ℝ)) / (10 : ℝ) ^ 50 := by
      rw [sub_div, mul_div_assoc]; linarith
    have := (lt_div_iff₀ h50_pos).mp hsub
    linarith
  have hd43_w : (2 * (log2NumHi : ℝ) - (log3NumLo : ℝ)) = (2 * (log2NumLo : ℝ) - (log3NumHi : ℝ)) + 3 := by
    have hw : 2 * (log2NumHi : ℤ) - (log3NumLo : ℤ) = (2 * (log2NumLo : ℤ) - (log3NumHi : ℤ)) + 3 := rfl
    exact_mod_cast hw
  constructor
  · set zLo : ℤ := (K_nat : ℤ) * q * ((log3NumLo : ℤ) - (log2NumHi : ℤ)) + ((10 ^ 50 : ℕ) : ℤ) * rhinNum1List cs D
    set δ : ℝ := (10 : ℝ) ^ 50 * (Real.log 3 - Real.log 2) - ((log3NumLo : ℝ) - (log2NumHi : ℝ))
    have hδ_abs : |δ| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    have hval : (10 : ℝ) ^ 50 * (K_nat : ℝ) * rhinInt1 a b c D =
        (zLo : ℝ) + (K_nat : ℝ) * (q : ℝ) * δ := by
      dsimp only [zLo, δ]
      push_cast
      rw [rhinInt1_eq, rhinNum1List_eq hpoly hlen hDM hM29]
      dsimp only [K_nat, q]
      push_cast
      ring
    have hbound_R : |(10 : ℝ) ^ 50 * (K_nat : ℝ) * rhinInt1 a b c D| ≤
        ((zLo.natAbs + 2 * (K_nat * q.natAbs) : ℕ) : ℝ) := by
      rw [hval]
      calc |(zLo : ℝ) + (K_nat : ℝ) * (q : ℝ) * δ|
          ≤ |(zLo : ℝ)| + |(K_nat : ℝ) * (q : ℝ) * δ| := abs_add_le _ _
        _ = |(zLo : ℝ)| + (K_nat : ℝ) * |(q : ℝ)| * |δ| := by
            rw [abs_mul, abs_mul, abs_of_pos hK_pos]
        _ ≤ |(zLo : ℝ)| + (K_nat : ℝ) * |(q : ℝ)| * 2 := by
            have hnn : 0 ≤ (K_nat : ℝ) * |(q : ℝ)| := mul_nonneg (le_of_lt hK_pos) (abs_nonneg _)
            linarith [mul_le_mul_of_nonneg_left hδ_abs hnn]
        _ = ((zLo.natAbs + 2 * (K_nat * q.natAbs) : ℕ) : ℝ) := by
            push_cast [int_natAbs_cast_eq_abs]; ring
    rw [abs_mul, abs_mul, abs_of_pos h50_pos, abs_of_pos hK_pos] at hbound_R
    rw [le_div_iff₀ hE_pos]
    have hb1R : ((zLo.natAbs + 2 * (K_nat * q.natAbs) : ℕ) : ℝ) * (10 : ℝ) ^ e10 ≤
        (num : ℝ) * (K_nat : ℝ) * (10 : ℝ) ^ 50 := by
      have hb1' : (zLo.natAbs + 2 * (K_nat * q.natAbs)) * 10 ^ e10 ≤ num * K_nat * 10 ^ 50 := by
        rw [hq_eq] at hb1
        exact hb1
      exact_mod_cast hb1'
    have hmul := mul_le_mul_of_nonneg_right hbound_R (le_of_lt hE_pos)
    have hfin : ((10 : ℝ) ^ 50 * (K_nat : ℝ)) * (|rhinInt1 a b c D| * (10 : ℝ) ^ e10) ≤
        ((10 : ℝ) ^ 50 * (K_nat : ℝ)) * (num : ℝ) := by linarith
    exact le_of_mul_le_mul_left hfin (mul_pos h50_pos hK_pos)
  · set zLo : ℤ := (K_nat : ℤ) * q * (2 * (log2NumLo : ℤ) - (log3NumHi : ℤ)) + ((10 ^ 50 : ℕ) : ℤ) * rhinNum2List cs D
    set δ : ℝ := (10 : ℝ) ^ 50 * (2 * Real.log 2 - Real.log 3) - (2 * (log2NumLo : ℝ) - (log3NumHi : ℝ))
    have hδ_abs : |δ| ≤ 3 := by
      rw [abs_le]; constructor <;> linarith
    have hval : (10 : ℝ) ^ 50 * (K_nat : ℝ) * rhinInt2 a b c D =
        (zLo : ℝ) + (K_nat : ℝ) * (q : ℝ) * δ := by
      dsimp only [zLo, δ]
      push_cast
      rw [rhinInt2_eq, rhinNum2List_eq hpoly hlen hDM hM29]
      dsimp only [K_nat, q]
      push_cast
      ring
    have hbound_R : |(10 : ℝ) ^ 50 * (K_nat : ℝ) * rhinInt2 a b c D| ≤
        ((zLo.natAbs + 3 * (K_nat * q.natAbs) : ℕ) : ℝ) := by
      rw [hval]
      calc |(zLo : ℝ) + (K_nat : ℝ) * (q : ℝ) * δ|
          ≤ |(zLo : ℝ)| + |(K_nat : ℝ) * (q : ℝ) * δ| := abs_add_le _ _
        _ = |(zLo : ℝ)| + (K_nat : ℝ) * |(q : ℝ)| * |δ| := by
            rw [abs_mul, abs_mul, abs_of_pos hK_pos]
        _ ≤ |(zLo : ℝ)| + (K_nat : ℝ) * |(q : ℝ)| * 3 := by
            have hnn : 0 ≤ (K_nat : ℝ) * |(q : ℝ)| := mul_nonneg (le_of_lt hK_pos) (abs_nonneg _)
            linarith [mul_le_mul_of_nonneg_left hδ_abs hnn]
        _ = ((zLo.natAbs + 3 * (K_nat * q.natAbs) : ℕ) : ℝ) := by
            push_cast [int_natAbs_cast_eq_abs]; ring
    rw [abs_mul, abs_mul, abs_of_pos h50_pos, abs_of_pos hK_pos] at hbound_R
    rw [le_div_iff₀ hE_pos]
    have hb2R : ((zLo.natAbs + 3 * (K_nat * q.natAbs) : ℕ) : ℝ) * (10 : ℝ) ^ e10 ≤
        (num : ℝ) * (K_nat : ℝ) * (10 : ℝ) ^ 50 := by
      have hb2' : (zLo.natAbs + 3 * (K_nat * q.natAbs)) * 10 ^ e10 ≤ num * K_nat * 10 ^ 50 := by
        rw [hq_eq] at hb2
        exact hb2
      exact_mod_cast hb2'
    have hmul := mul_le_mul_of_nonneg_right hbound_R (le_of_lt hE_pos)
    have hfin : ((10 : ℝ) ^ 50 * (K_nat : ℝ)) * (|rhinInt2 a b c D| * (10 : ℝ) ^ e10) ≤
        ((10 : ℝ) ^ 50 * (K_nat : ℝ)) * (num : ℝ) := by linarith
    exact le_of_mul_le_mul_left hfin (mul_pos h50_pos hK_pos)

end AnalyticBounds

/-!
## 4. The 7-Step Odd-`b` Sequence and Unconditional-on-`hLcm` Linear-Form Measures
-/

section LinearFormMeasures

/-- The 7 base odd-`b` tuples `(a_s, b_s, c_s, d_s)` for `s ∈ Fin 7`. -/
private def odd7Tuple : Fin 7 → ℕ × ℕ × ℕ × ℕ
  | ⟨0, _⟩ => (6, 7, 4, 7)
  | ⟨1, _⟩ => (8, 9, 5, 9)
  | ⟨2, _⟩ => (10, 11, 6, 11)
  | ⟨3, _⟩ => (10, 13, 8, 13)
  | ⟨4, _⟩ => (12, 15, 9, 15)
  | ⟨5, _⟩ => (14, 17, 10, 17)
  | ⟨6, _⟩ => (16, 19, 11, 19)

/-- Certified `(num, e10)` upper bound on `max(|I₁|, |I₂|)` for step `s` and row `j ∈ Fin 3`. -/
private def odd7IntBoundSpec : Fin 7 → Fin 3 → ℕ × ℕ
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

-- Exact literal coefficient lists for the 7 base polynomials (verified inductively via degree-≤5 convolutions!).
private def coeffsStepA : List ℤ := [-144, 276, -208, 77, -14, 1]
private def coeffsStepB : List ℤ := [144, -168, 73, -14, 1]
private def coeffsP2_6 : List ℤ := [64, -192, 240, -160, 60, -12, 1]
private def coeffsP3_7 : List ℤ := [-2187, 5103, -5103, 2835, -945, 189, -21, 1]
private def coeffsP4_4 : List ℤ := [256, -256, 96, -16, 1]
private def coeffsS0_23 : List ℤ :=
  [-139968, 746496, -1831248, 2735856, -2777220, 2022840, -1087635, 437095,
   -131295, 29115, -4633, 501, -33, 1]
private def coeffsS0 : List ℤ :=
  [-35831808, 226934784, -673339392, 1243081728, -1599231168, 1521504000,
   -1108499664, 631694896, -285063460, 102451080, -29324963, 6647159,
   -1178607, 160043, -16073, 1125, -49, 1]
private def coeffsS1 : List ℤ :=
  [5159780352, -42568187904, 167047888896, -414806925312, 731410062336,
   -974105429760, 1017570117888, -854600087808, 586752985728, -333077770144,
   157473498720, -62262819952, 20615244092, -5708351527, 1316468441,
   -251025020, 39131708, -4904498, 482158, -35804, 1888, -63, 1]
private def coeffsS2 : List ℤ :=
  [-743008370688, 7553918435328, -36876950175744, 115088900751360,
   -257905708646400, 441884001411072, -601837860436992, 668818614214656,
   -617677304590080, 480385626382080, -317674563248256, 179870659158016,
   -87623751378848, 36837777708480, -13384991136620, 4203356783344,
   -1139162612019, 265620038707, -53030303705, 9002327205, -1286957918,
   152898238, -14821854, 1142170, -67295, 2847, -77, 1]
private def coeffsS3 : List ℤ :=
  [-106993205379072, 1212589660962816, -6633578733502464, 23329967500689408,
   -59271872600604672, 115884776231534592, -181376402431868928, 233401941925134336,
   -251685504589335552, 230636690255351808, -181505664034456320, 123655153148828928,
   -73369410128162688, 38083817852060416, -17348583020814304, 6949722838934624,
   -2450660348003356, 760701303198272, -207651387017119, 49747322317181,
   -10426768235014, 1903440453038, -300832063549, 40835853383, -4711103632,
   455498132, -36214153, 2305211, -112942, 3998, -91, 1]
private def coeffsS4 : List ℤ :=
  [15407021574586368, -204143035863269376, 1312164670768939008, -5450840176840409088,
   16448872370015305728, -38426946666189815808, 72321439880501526528, -112670987478564077568,
   148164204291767451648, -166872128310951211008, 162770231024533647360, -138703124342817073152,
   103963219602537047040, -68910834119843416320, 40563329768021341440, -21272525503766488576,
   9962804731539573312, -4173849346867589136, 1565685350539312976, -526046817857796936,
   158256172142193276, -42588961893172311, 10235801714933331, -2191800680212311,
   416809156166211, -70098717307923, 10370291931135, -1340359658643, 150049706103,
   -14387798853, 1164606009, -78040485, 4213449, -176129, 5349, -105, 1]
private def coeffsS5 : List ℤ :=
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
private def coeffsS6 : List ℤ :=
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

private theorem coeffsStepA_toPoly :
    listToPoly coeffsStepA = (X - C (2 : ℤ)) ^ 2 * (X - C 3) ^ 2 * (X - C 4) := by
  simp only [coeffsStepA, listToPoly, map_neg, map_one, map_ofNat, mul_zero, add_zero]
  ring

private theorem coeffsStepB_toPoly :
    listToPoly coeffsStepB = (X - C (3 : ℤ)) ^ 2 * (X - C 4) ^ 2 := by
  simp only [coeffsStepB, listToPoly, map_neg, map_one, map_ofNat, mul_zero, add_zero]
  ring

private theorem coeffsP2_6_toPoly : listToPoly coeffsP2_6 = (X - C (2 : ℤ)) ^ 6 := by
  simp only [coeffsP2_6, listToPoly, map_neg, map_one, map_ofNat, mul_zero, add_zero]; ring

private theorem coeffsP3_7_toPoly : listToPoly coeffsP3_7 = (X - C (3 : ℤ)) ^ 7 := by
  simp only [coeffsP3_7, listToPoly, map_neg, map_one, map_ofNat, mul_zero, add_zero]; ring

private theorem coeffsP4_4_toPoly : listToPoly coeffsP4_4 = (X - C (4 : ℤ)) ^ 4 := by
  simp only [coeffsP4_4, listToPoly, map_neg, map_one, map_ofNat, mul_zero, add_zero]; ring

private theorem coeffsS0_toPoly : listToPoly coeffsS0 = rhinPoly 6 7 4 := by
  have h23 : listMulPoly coeffsP2_6 coeffsP3_7 = coeffsS0_23 := rfl
  have h0 : listMulPoly coeffsP4_4 coeffsS0_23 = coeffsS0 := rfl
  rw [← h0, listMulPoly_toPoly, ← h23, listMulPoly_toPoly,
      coeffsP2_6_toPoly, coeffsP3_7_toPoly, coeffsP4_4_toPoly]
  unfold rhinPoly; ring

private theorem coeffsS1_toPoly : listToPoly coeffsS1 = rhinPoly 8 9 5 := by
  have h : listMulPoly coeffsStepA coeffsS0 = coeffsS1 := rfl
  rw [← h, listMulPoly_toPoly, coeffsStepA_toPoly, coeffsS0_toPoly]; unfold rhinPoly; ring

private theorem coeffsS2_toPoly : listToPoly coeffsS2 = rhinPoly 10 11 6 := by
  have h : listMulPoly coeffsStepA coeffsS1 = coeffsS2 := rfl
  rw [← h, listMulPoly_toPoly, coeffsStepA_toPoly, coeffsS1_toPoly]; unfold rhinPoly; ring

private theorem coeffsS3_toPoly : listToPoly coeffsS3 = rhinPoly 10 13 8 := by
  have h : listMulPoly coeffsStepB coeffsS2 = coeffsS3 := rfl
  rw [← h, listMulPoly_toPoly, coeffsStepB_toPoly, coeffsS2_toPoly]; unfold rhinPoly; ring

private theorem coeffsS4_toPoly : listToPoly coeffsS4 = rhinPoly 12 15 9 := by
  have h : listMulPoly coeffsStepA coeffsS3 = coeffsS4 := rfl
  rw [← h, listMulPoly_toPoly, coeffsStepA_toPoly, coeffsS3_toPoly]; unfold rhinPoly; ring

private theorem coeffsS5_toPoly : listToPoly coeffsS5 = rhinPoly 14 17 10 := by
  have h : listMulPoly coeffsStepA coeffsS4 = coeffsS5 := rfl
  rw [← h, listMulPoly_toPoly, coeffsStepA_toPoly, coeffsS4_toPoly]; unfold rhinPoly; ring

private theorem coeffsS6_toPoly : listToPoly coeffsS6 = rhinPoly 16 19 11 := by
  have h : listMulPoly coeffsStepA coeffsS5 = coeffsS6 := rfl
  rw [← h, listMulPoly_toPoly, coeffsStepA_toPoly, coeffsS5_toPoly]; unfold rhinPoly; ring

-- Verify each of the 21 base integral bounds individually by pure single-`Nat.ble` kernel `rfl`!
private theorem chk1_s0_j0 : checkBaseInt1List coeffsS0 7 2172 10 = true := rfl
private theorem chk2_s0_j0 : checkBaseInt2List coeffsS0 7 2172 10 = true := rfl
private theorem chk1_s0_j1 : checkBaseInt1List coeffsS0 6 5626 10 = true := rfl
private theorem chk2_s0_j1 : checkBaseInt2List coeffsS0 6 5626 10 = true := rfl
private theorem chk1_s0_j2 : checkBaseInt1List coeffsS0 5 2052 9 = true := rfl
private theorem chk2_s0_j2 : checkBaseInt2List coeffsS0 5 2052 9 = true := rfl
private theorem chk1_s1_j0 : checkBaseInt1List coeffsS1 9 4204 12 = true := rfl
private theorem chk2_s1_j0 : checkBaseInt2List coeffsS1 9 4204 12 = true := rfl
private theorem chk1_s1_j1 : checkBaseInt1List coeffsS1 8 1537 11 = true := rfl
private theorem chk2_s1_j1 : checkBaseInt2List coeffsS1 8 1537 11 = true := rfl
private theorem chk1_s1_j2 : checkBaseInt1List coeffsS1 7 5616 11 = true := rfl
private theorem chk2_s1_j2 : checkBaseInt2List coeffsS1 7 5616 11 = true := rfl
private theorem chk1_s2_j0 : checkBaseInt1List coeffsS2 11 1177 13 = true := rfl
private theorem chk2_s2_j0 : checkBaseInt2List coeffsS2 11 1177 13 = true := rfl
private theorem chk1_s2_j1 : checkBaseInt1List coeffsS2 10 4304 13 = true := rfl
private theorem chk2_s2_j1 : checkBaseInt2List coeffsS2 10 4304 13 = true := rfl
private theorem chk1_s2_j2 : checkBaseInt1List coeffsS2 9 1579 12 = true := rfl
private theorem chk2_s2_j2 : checkBaseInt2List coeffsS2 9 1579 12 = true := rfl
private theorem chk1_s3_j0 : checkBaseInt1List coeffsS3 13 8167 15 = true := rfl
private theorem chk2_s3_j0 : checkBaseInt2List coeffsS3 13 8167 15 = true := rfl
private theorem chk1_s3_j1 : checkBaseInt1List coeffsS3 12 1917 14 = true := rfl
private theorem chk2_s3_j1 : checkBaseInt2List coeffsS3 12 1917 14 = true := rfl
private theorem chk1_s3_j2 : checkBaseInt1List coeffsS3 11 4500 14 = true := rfl
private theorem chk2_s3_j2 : checkBaseInt2List coeffsS3 11 4500 14 = true := rfl
private theorem chk1_s4_j0 : checkBaseInt1List coeffsS4 15 1168 16 = true := rfl
private theorem chk2_s4_j0 : checkBaseInt2List coeffsS4 15 1168 16 = true := rfl
private theorem chk1_s4_j1 : checkBaseInt1List coeffsS4 14 2745 16 = true := rfl
private theorem chk2_s4_j1 : checkBaseInt2List coeffsS4 14 2745 16 = true := rfl
private theorem chk1_s4_j2 : checkBaseInt1List coeffsS4 13 6468 16 = true := rfl
private theorem chk2_s4_j2 : checkBaseInt2List coeffsS4 13 6468 16 = true := rfl
private theorem chk1_s5_j0 : checkBaseInt1List coeffsS5 17 1698 18 = true := rfl
private theorem chk2_s5_j0 : checkBaseInt2List coeffsS5 17 1698 18 = true := rfl
private theorem chk1_s5_j1 : checkBaseInt1List coeffsS5 16 4006 18 = true := rfl
private theorem chk2_s5_j1 : checkBaseInt2List coeffsS5 16 4006 18 = true := rfl
private theorem chk1_s5_j2 : checkBaseInt1List coeffsS5 15 9466 18 = true := rfl
private theorem chk2_s5_j2 : checkBaseInt2List coeffsS5 15 9466 18 = true := rfl
private theorem chk1_s6_j0 : checkBaseInt1List coeffsS6 19 2506 20 = true := rfl
private theorem chk2_s6_j0 : checkBaseInt2List coeffsS6 19 2506 20 = true := rfl
private theorem chk1_s6_j1 : checkBaseInt1List coeffsS6 18 5927 20 = true := rfl
private theorem chk2_s6_j1 : checkBaseInt2List coeffsS6 18 5927 20 = true := rfl
private theorem chk1_s6_j2 : checkBaseInt1List coeffsS6 17 1406 19 = true := rfl
private theorem chk2_s6_j2 : checkBaseInt2List coeffsS6 17 1406 19 = true := rfl

private theorem odd7_base_int_bound (s : Fin 7) (j : Fin 3) :
    let t := odd7Tuple s
    let bnd := odd7IntBoundSpec s j
    |rhinInt1 t.1 t.2.1 t.2.2.1 (t.2.2.2 - j.1)| ≤ (bnd.1 : ℝ) / (10 : ℝ) ^ bnd.2 ∧
    |rhinInt2 t.1 t.2.1 t.2.2.1 (t.2.2.2 - j.1)| ≤ (bnd.1 : ℝ) / (10 : ℝ) ^ bnd.2 := by
  fin_cases s <;> fin_cases j <;> dsimp only [odd7Tuple, odd7IntBoundSpec]
  · exact baseIntBoundList_sound coeffsS0_toPoly rfl (by omega) (by omega) chk1_s0_j0 chk2_s0_j0
  · exact baseIntBoundList_sound coeffsS0_toPoly rfl (by omega) (by omega) chk1_s0_j1 chk2_s0_j1
  · exact baseIntBoundList_sound coeffsS0_toPoly rfl (by omega) (by omega) chk1_s0_j2 chk2_s0_j2
  · exact baseIntBoundList_sound coeffsS1_toPoly rfl (by omega) (by omega) chk1_s1_j0 chk2_s1_j0
  · exact baseIntBoundList_sound coeffsS1_toPoly rfl (by omega) (by omega) chk1_s1_j1 chk2_s1_j1
  · exact baseIntBoundList_sound coeffsS1_toPoly rfl (by omega) (by omega) chk1_s1_j2 chk2_s1_j2
  · exact baseIntBoundList_sound coeffsS2_toPoly rfl (by omega) (by omega) chk1_s2_j0 chk2_s2_j0
  · exact baseIntBoundList_sound coeffsS2_toPoly rfl (by omega) (by omega) chk1_s2_j1 chk2_s2_j1
  · exact baseIntBoundList_sound coeffsS2_toPoly rfl (by omega) (by omega) chk1_s2_j2 chk2_s2_j2
  · exact baseIntBoundList_sound coeffsS3_toPoly rfl (by omega) (by omega) chk1_s3_j0 chk2_s3_j0
  · exact baseIntBoundList_sound coeffsS3_toPoly rfl (by omega) (by omega) chk1_s3_j1 chk2_s3_j1
  · exact baseIntBoundList_sound coeffsS3_toPoly rfl (by omega) (by omega) chk1_s3_j2 chk2_s3_j2
  · exact baseIntBoundList_sound coeffsS4_toPoly rfl (by omega) (by omega) chk1_s4_j0 chk2_s4_j0
  · exact baseIntBoundList_sound coeffsS4_toPoly rfl (by omega) (by omega) chk1_s4_j1 chk2_s4_j1
  · exact baseIntBoundList_sound coeffsS4_toPoly rfl (by omega) (by omega) chk1_s4_j2 chk2_s4_j2
  · exact baseIntBoundList_sound coeffsS5_toPoly rfl (by omega) (by omega) chk1_s5_j0 chk2_s5_j0
  · exact baseIntBoundList_sound coeffsS5_toPoly rfl (by omega) (by omega) chk1_s5_j1 chk2_s5_j1
  · exact baseIntBoundList_sound coeffsS5_toPoly rfl (by omega) (by omega) chk1_s5_j2 chk2_s5_j2
  · exact baseIntBoundList_sound coeffsS6_toPoly rfl (by omega) (by omega) chk1_s6_j0 chk2_s6_j0
  · exact baseIntBoundList_sound coeffsS6_toPoly rfl (by omega) (by omega) chk1_s6_j1 chk2_s6_j1
  · exact baseIntBoundList_sound coeffsS6_toPoly rfl (by omega) (by omega) chk1_s6_j2 chk2_s6_j2

private theorem odd7Tuple_props (s : Fin 7) (j : Fin 3) :
    let t := odd7Tuple s
    t.2.1 = t.2.2.2 ∧ 7 ≤ t.2.2.2 ∧ t.2.2.2 - j.1 ≤ t.1 + t.2.1 + t.2.2.1 ∧
      Odd t.2.1 ∧ 2 ≤ t.2.2.2 ∧ t.2.2.2 ≤ t.1 + t.2.2.1 ∧ 2 * t.2.2.2 ≤ t.1 + 2 * t.2.2.1 := by
  fin_cases s <;> fin_cases j <;> dsimp only [odd7Tuple] <;>
    refine ⟨rfl, by omega, by omega, by decide, by omega, by omega, by omega⟩

/-- Base rational `E_base = rhinExp1080Rat * rhinMRat` and `Q_base = rhinExp1080Rat * rhinQRat`. -/
private def EBaseRat : ℚ := rhinExp1080Rat * rhinMRat
private def QBaseRat : ℚ := rhinExp1080Rat * rhinQRat

/-- Key pure-rational exponent inequality: `QBaseRat ^ 10 * EBaseRat ^ 133 < 1` (proves `κ < 133/10`!). -/
private theorem QBase_pow10_mul_EBase_pow133_lt_one :
    QBaseRat ^ 10 * EBaseRat ^ 133 < 1 := by
  have hQ : QBaseRat = (158484252866000 : ℚ) := by
    unfold QBaseRat rhinExp1080Rat rhinQRat; norm_num
  have hE : EBaseRat = (21348559271 : ℚ) / (250000000000 : ℚ) := by
    unfold EBaseRat rhinExp1080Rat rhinMRat; norm_num
  rw [hQ, hE, div_pow, mul_div_assoc', div_lt_one (by positivity)]
  have hnat : 158484252866000 ^ 10 * 21348559271 ^ 133 + 1 ≤ 250000000000 ^ 133 :=
    Nat.le_of_ble_eq_true rfl
  have hlt : 158484252866000 ^ 10 * 21348559271 ^ 133 < 250000000000 ^ 133 := by omega
  exact_mod_cast hlt

private theorem EBaseRat_pos : (0 : ℚ) < EBaseRat := by
  unfold EBaseRat rhinExp1080Rat rhinMRat; norm_num

private theorem EBaseRat_lt_one : EBaseRat < (1 : ℚ) := by
  unfold EBaseRat rhinExp1080Rat rhinMRat; norm_num

private theorem QBaseRat_pos : (0 : ℚ) < QBaseRat := by
  unfold QBaseRat rhinExp1080Rat rhinQRat; norm_num

/-- Clean 4-digit rational upper bound `E0HomRat s` (max over `j ∈ {0, 1}`). -/
private def E0HomRat : Fin 7 → ℚ
  | ⟨0, _⟩ => 8122 / 10 ^ 5
  | ⟨1, _⟩ => 5666 / 10 ^ 5
  | ⟨2, _⟩ => 4051 / 10 ^ 5
  | ⟨3, _⟩ => 1565 / 10 ^ 5
  | ⟨4, _⟩ => 5720 / 10 ^ 6
  | ⟨5, _⟩ => 2132 / 10 ^ 6
  | ⟨6, _⟩ => 8052 / 10 ^ 7

/-- Clean 4-digit rational upper bound `Q0HomRat s` (at `t_* = 29 / 15`, `j ≤ 1`). -/
private def Q0HomRat : Fin 7 → ℚ
  | ⟨0, _⟩ => 9023 * 10 ^ 11
  | ⟨1, _⟩ => 1377 * 10 ^ 16
  | ⟨2, _⟩ => 2102 * 10 ^ 20
  | ⟨3, _⟩ => 4178 * 10 ^ 23
  | ⟨4, _⟩ => 6375 * 10 ^ 27
  | ⟨5, _⟩ => 9730 * 10 ^ 31
  | ⟨6, _⟩ => 1485 * 10 ^ 36

/-- Clean 4-digit rational upper bound `E03tRat s` (max over `j ∈ {0, 1, 2}`). -/
private def E03tRat : Fin 7 → ℚ
  | ⟨0, _⟩ => 8723 / 10 ^ 4
  | ⟨1, _⟩ => 6096 / 10 ^ 4
  | ⟨2, _⟩ => 4376 / 10 ^ 4
  | ⟨3, _⟩ => 1082 / 10 ^ 4
  | ⟨4, _⟩ => 3969 / 10 ^ 5
  | ⟨5, _⟩ => 1484 / 10 ^ 5
  | ⟨6, _⟩ => 5625 / 10 ^ 6

/-- Clean 4-digit rational upper bound `Q03tRat s` (at `t_* = 29 / 15`, `j ≤ 2`). -/
private def Q03tRat : Fin 7 → ℚ
  | ⟨0, _⟩ => 5137 * 10 ^ 12
  | ⟨1, _⟩ => 7840 * 10 ^ 16
  | ⟨2, _⟩ => 1197 * 10 ^ 21
  | ⟨3, _⟩ => 2378 * 10 ^ 24
  | ⟨4, _⟩ => 3630 * 10 ^ 28
  | ⟨5, _⟩ => 5539 * 10 ^ 32
  | ⟨6, _⟩ => 8454 * 10 ^ 36

private theorem E0HomRat_ge_raw (s : Fin 7) (j : Fin 2) :
    let t := odd7Tuple s
    let b := odd7IntBoundSpec s ⟨j.1, by omega⟩
    rhinExp108Rat ^ (t.1 + t.2.2.1 + j.1) * ((b.1 : ℚ) / 10 ^ b.2) ≤ E0HomRat s := by
  fin_cases s <;> fin_cases j <;>
    (simp only [E0HomRat, odd7Tuple, odd7IntBoundSpec, rhinExp108Rat]; norm_num)

private theorem Q0HomRat_ge_raw (s : Fin 7) :
    let t := odd7Tuple s
    let ts : ℚ := 29 / 15
    rhinExp108Rat ^ (t.1 + t.2.2.1 + 1) * ts *
      ((ts + 2) ^ t.1 * (ts + 3) ^ t.2.1 * (ts + 4) ^ t.2.2.1 / ts ^ t.2.2.2) ≤ Q0HomRat s := by
  fin_cases s <;> (simp only [Q0HomRat, odd7Tuple, rhinExp108Rat]; norm_num)

private theorem E03tRat_ge_raw (s : Fin 7) (j : Fin 3) :
    let t := odd7Tuple s
    let b := odd7IntBoundSpec s j
    rhinExp108Rat ^ (t.1 + t.2.2.1 + j.1) * ((b.1 : ℚ) / 10 ^ b.2) ≤ E03tRat s := by
  fin_cases s <;> fin_cases j <;>
    (simp only [E03tRat, odd7Tuple, odd7IntBoundSpec, rhinExp108Rat]; norm_num)

private theorem Q03tRat_ge_raw (s : Fin 7) :
    let t := odd7Tuple s
    let ts : ℚ := 29 / 15
    rhinExp108Rat ^ (t.1 + t.2.2.1 + 2) * ts ^ 2 *
      ((ts + 2) ^ t.1 * (ts + 3) ^ t.2.1 * (ts + 4) ^ t.2.2.1 / ts ^ t.2.2.2) ≤ Q03tRat s := by
  fin_cases s <;> (simp only [Q03tRat, odd7Tuple, rhinExp108Rat]; norm_num)

/-- Linearly indexed `m = 7 * N + s` rational error & height envelopes. -/
private def epsHomRat (m : ℕ) : ℚ :=
  E0HomRat ⟨m % 7, Nat.mod_lt m (by omega)⟩ * EBaseRat ^ (2 * (m / 7))

private def QHomRat (m : ℕ) : ℚ :=
  Q0HomRat ⟨m % 7, Nat.mod_lt m (by omega)⟩ * QBaseRat ^ (2 * (m / 7))

private def eps3tRat (m : ℕ) : ℚ :=
  E03tRat ⟨m % 7, Nat.mod_lt m (by omega)⟩ * EBaseRat ^ (2 * (m / 7))

private def Q3tRat (m : ℕ) : ℚ :=
  Q03tRat ⟨m % 7, Nat.mod_lt m (by omega)⟩ * QBaseRat ^ (2 * (m / 7))

private theorem E0HomRat_pos (s : Fin 7) : (0 : ℚ) < E0HomRat s := by
  fin_cases s <;> (unfold E0HomRat; norm_num)

private theorem Q0HomRat_pos (s : Fin 7) : (0 : ℚ) < Q0HomRat s := by
  fin_cases s <;> (unfold Q0HomRat; norm_num)

private theorem E03tRat_pos (s : Fin 7) : (0 : ℚ) < E03tRat s := by
  fin_cases s <;> (unfold E03tRat; norm_num)

private theorem Q03tRat_pos (s : Fin 7) : (0 : ℚ) < Q03tRat s := by
  fin_cases s <;> (unfold Q03tRat; norm_num)

/-- Helper: pure-ℕ check of `(a * 10^ea)^10 * (b / 10^eb)^133 < (10^t10)^10` with all exponents `≤ 133 ≤ 256`! -/
private theorem pow10_pow133_lt_pow10 {a ea b eb t10 : ℕ}
    (h : a ^ 10 * b ^ 133 * (10 ^ ea) ^ 10 + 1 ≤ (10 ^ 10) ^ t10 * (10 ^ eb) ^ 133) :
    ((a : ℚ) * (10 : ℚ) ^ ea) ^ 10 * ((b : ℚ) / (10 : ℚ) ^ eb) ^ 133 < ((10 : ℚ) ^ t10) ^ 10 := by
  have hlt : a ^ 10 * b ^ 133 * (10 ^ ea) ^ 10 < (10 ^ 10) ^ t10 * (10 ^ eb) ^ 133 := by omega
  have hQ : ((a ^ 10 * b ^ 133 * (10 ^ ea) ^ 10 : ℕ) : ℚ) <
      (((10 ^ 10) ^ t10 * (10 ^ eb) ^ 133 : ℕ) : ℚ) := by exact_mod_cast hlt
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hQ
  rw [mul_pow, div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)]
  have hcomm : ((10 : ℚ) ^ t10) ^ 10 = ((10 : ℚ) ^ 10) ^ t10 := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hcomm]
  linarith

/-- Pure-ℕ 10th-power check for all 7 residue classes (homogeneous, target `10^130`). -/
private theorem hom_step_wrap :
    (2 * (Q0HomRat 0 * QBaseRat ^ 2)) ^ 10 *
      (2 * E0HomRat 6) ^ 133 < ((10 : ℚ) ^ 13) ^ 10 := by
  have hQ : 2 * (Q0HomRat 0 * QBaseRat ^ 2) =
      ((2 * 9023 * 158484252866000 ^ 2 : ℕ) : ℚ) * (10 : ℚ) ^ 11 := by
    unfold Q0HomRat QBaseRat rhinExp1080Rat rhinQRat; push_cast; norm_num
  have hE : 2 * E0HomRat 6 = ((16104 : ℕ) : ℚ) / (10 : ℚ) ^ 7 := by
    unfold E0HomRat; push_cast; norm_num
  rw [hQ, hE]
  exact pow10_pow133_lt_pow10 (a := 2 * 9023 * 158484252866000 ^ 2) (ea := 11)
    (b := 16104) (eb := 7) (t10 := 13) (Nat.le_of_ble_eq_true rfl)

private theorem hom_step_direct (s : Fin 7) (hs : s.1 ≠ 0) :
    (2 * Q0HomRat s) ^ 10 * (2 * E0HomRat ⟨s.1 - 1, by omega⟩) ^ 133 < ((10 : ℚ) ^ 13) ^ 10 := by
  fin_cases s <;> dsimp only
  · exact absurd rfl hs
  · have hQ : 2 * Q0HomRat ⟨1, by omega⟩ = ((2754 : ℕ) : ℚ) * 10 ^ 16 := by unfold Q0HomRat; push_cast; norm_num
    have hE : 2 * E0HomRat ⟨0, by omega⟩ = ((16244 : ℕ) : ℚ) / 10 ^ 5 := by unfold E0HomRat; push_cast; norm_num
    rw [hQ, hE]; exact pow10_pow133_lt_pow10 (Nat.le_of_ble_eq_true rfl)
  · have hQ : 2 * Q0HomRat ⟨2, by omega⟩ = ((4204 : ℕ) : ℚ) * 10 ^ 20 := by unfold Q0HomRat; push_cast; norm_num
    have hE : 2 * E0HomRat ⟨1, by omega⟩ = ((11332 : ℕ) : ℚ) / 10 ^ 5 := by unfold E0HomRat; push_cast; norm_num
    rw [hQ, hE]; exact pow10_pow133_lt_pow10 (Nat.le_of_ble_eq_true rfl)
  · have hQ : 2 * Q0HomRat ⟨3, by omega⟩ = ((8356 : ℕ) : ℚ) * 10 ^ 23 := by unfold Q0HomRat; push_cast; norm_num
    have hE : 2 * E0HomRat ⟨2, by omega⟩ = ((8102 : ℕ) : ℚ) / 10 ^ 5 := by unfold E0HomRat; push_cast; norm_num
    rw [hQ, hE]; exact pow10_pow133_lt_pow10 (Nat.le_of_ble_eq_true rfl)
  · have hQ : 2 * Q0HomRat ⟨4, by omega⟩ = ((12750 : ℕ) : ℚ) * 10 ^ 27 := by unfold Q0HomRat; push_cast; norm_num
    have hE : 2 * E0HomRat ⟨3, by omega⟩ = ((3130 : ℕ) : ℚ) / 10 ^ 5 := by unfold E0HomRat; push_cast; norm_num
    rw [hQ, hE]; exact pow10_pow133_lt_pow10 (Nat.le_of_ble_eq_true rfl)
  · have hQ : 2 * Q0HomRat ⟨5, by omega⟩ = ((19460 : ℕ) : ℚ) * 10 ^ 31 := by unfold Q0HomRat; push_cast; norm_num
    have hE : 2 * E0HomRat ⟨4, by omega⟩ = ((11440 : ℕ) : ℚ) / 10 ^ 6 := by unfold E0HomRat; push_cast; norm_num
    rw [hQ, hE]; exact pow10_pow133_lt_pow10 (Nat.le_of_ble_eq_true rfl)
  · have hQ : 2 * Q0HomRat ⟨6, by omega⟩ = ((2970 : ℕ) : ℚ) * 10 ^ 36 := by unfold Q0HomRat; push_cast; norm_num
    have hE : 2 * E0HomRat ⟨5, by omega⟩ = ((4264 : ℕ) : ℚ) / 10 ^ 6 := by unfold E0HomRat; push_cast; norm_num
    rw [hQ, hE]; exact pow10_pow133_lt_pow10 (Nat.le_of_ble_eq_true rfl)

/-- Pure-ℕ 10th-power check for all 7 residue classes (full 3-term, target `10^370`). -/
private theorem inhom_step_wrap :
    (2 * (Q03tRat 0 * QBaseRat ^ 2)) ^ 10 *
      (10 * E03tRat 6) ^ 133 < ((10 : ℚ) ^ 37) ^ 10 := by
  have hQ : 2 * (Q03tRat 0 * QBaseRat ^ 2) =
      ((2 * 5137 * 158484252866000 ^ 2 : ℕ) : ℚ) * (10 : ℚ) ^ 12 := by
    unfold Q03tRat QBaseRat rhinExp1080Rat rhinQRat; push_cast; norm_num
  have hE : 10 * E03tRat 6 = ((56250 : ℕ) : ℚ) / (10 : ℚ) ^ 6 := by
    unfold E03tRat; push_cast; norm_num
  rw [hQ, hE]
  exact pow10_pow133_lt_pow10 (a := 2 * 5137 * 158484252866000 ^ 2) (ea := 12)
    (b := 56250) (eb := 6) (t10 := 37) (Nat.le_of_ble_eq_true rfl)

private theorem inhom_step_direct (s : Fin 7) (hs : s.1 ≠ 0) :
    (2 * Q03tRat s) ^ 10 * (10 * E03tRat ⟨s.1 - 1, by omega⟩) ^ 133 < ((10 : ℚ) ^ 37) ^ 10 := by
  fin_cases s <;> dsimp only
  · exact absurd rfl hs
  · have hQ : 2 * Q03tRat ⟨1, by omega⟩ = ((15680 : ℕ) : ℚ) * 10 ^ 16 := by unfold Q03tRat; push_cast; norm_num
    have hE : 10 * E03tRat ⟨0, by omega⟩ = ((87230 : ℕ) : ℚ) / 10 ^ 4 := by unfold E03tRat; push_cast; norm_num
    rw [hQ, hE]; exact pow10_pow133_lt_pow10 (Nat.le_of_ble_eq_true rfl)
  · have hQ : 2 * Q03tRat ⟨2, by omega⟩ = ((2394 : ℕ) : ℚ) * 10 ^ 21 := by unfold Q03tRat; push_cast; norm_num
    have hE : 10 * E03tRat ⟨1, by omega⟩ = ((60960 : ℕ) : ℚ) / 10 ^ 4 := by unfold E03tRat; push_cast; norm_num
    rw [hQ, hE]; exact pow10_pow133_lt_pow10 (Nat.le_of_ble_eq_true rfl)
  · have hQ : 2 * Q03tRat ⟨3, by omega⟩ = ((4756 : ℕ) : ℚ) * 10 ^ 24 := by unfold Q03tRat; push_cast; norm_num
    have hE : 10 * E03tRat ⟨2, by omega⟩ = ((43760 : ℕ) : ℚ) / 10 ^ 4 := by unfold E03tRat; push_cast; norm_num
    rw [hQ, hE]; exact pow10_pow133_lt_pow10 (Nat.le_of_ble_eq_true rfl)
  · have hQ : 2 * Q03tRat ⟨4, by omega⟩ = ((7260 : ℕ) : ℚ) * 10 ^ 28 := by unfold Q03tRat; push_cast; norm_num
    have hE : 10 * E03tRat ⟨3, by omega⟩ = ((10820 : ℕ) : ℚ) / 10 ^ 4 := by unfold E03tRat; push_cast; norm_num
    rw [hQ, hE]; exact pow10_pow133_lt_pow10 (Nat.le_of_ble_eq_true rfl)
  · have hQ : 2 * Q03tRat ⟨5, by omega⟩ = ((11078 : ℕ) : ℚ) * 10 ^ 32 := by unfold Q03tRat; push_cast; norm_num
    have hE : 10 * E03tRat ⟨4, by omega⟩ = ((39690 : ℕ) : ℚ) / 10 ^ 5 := by unfold E03tRat; push_cast; norm_num
    rw [hQ, hE]; exact pow10_pow133_lt_pow10 (Nat.le_of_ble_eq_true rfl)
  · have hQ : 2 * Q03tRat ⟨6, by omega⟩ = ((16908 : ℕ) : ℚ) * 10 ^ 36 := by unfold Q03tRat; push_cast; norm_num
    have hE : 10 * E03tRat ⟨5, by omega⟩ = ((14840 : ℕ) : ℚ) / 10 ^ 5 := by unfold E03tRat; push_cast; norm_num
    rw [hQ, hE]; exact pow10_pow133_lt_pow10 (Nat.le_of_ble_eq_true rfl)

/-- Uniform bound: `2 * QHomRat m * (2 * epsHomRat (m - 1))^(133/10) ≤ 10^13` for ALL `m ≥ 1`. -/
private theorem hom_envelope_bound {m : ℕ} (hm : 1 ≤ m) :
    (2 * (QHomRat m : ℝ)) * (2 * (epsHomRat (m - 1) : ℝ)) ^ ((133 : ℝ) / 10) ≤ (10 : ℝ) ^ 13 := by
  set N := m / 7
  set s : Fin 7 := ⟨m % 7, Nat.mod_lt m (by omega)⟩
  have hQ_pos : (0 : ℝ) < (QHomRat m : ℝ) := by
    unfold QHomRat; exact_mod_cast mul_pos (Q0HomRat_pos _) (pow_pos QBaseRat_pos _)
  have hE_pos : (0 : ℝ) < (epsHomRat (m - 1) : ℝ) := by
    unfold epsHomRat; exact_mod_cast mul_pos (E0HomRat_pos _) (pow_pos EBaseRat_pos _)
  suffices h10 : ((2 * (QHomRat m : ℝ)) * (2 * (epsHomRat (m - 1) : ℝ)) ^ ((133 : ℝ) / 10)) ^ 10 ≤
      ((10 : ℝ) ^ 13) ^ 10 by
    by_contra hlt
    push Not at hlt
    have hgt := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 10 ≠ 0)
    linarith
  rw [mul_pow, ← Real.rpow_natCast (_ ^ ((133 : ℝ) / 10)) 10, ← Real.rpow_mul (by positivity),
      show ((133 : ℝ) / 10) * (10 : ℕ) = ((133 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  suffices hQrat : (2 * QHomRat m) ^ 10 * (2 * epsHomRat (m - 1)) ^ 133 ≤ ((10 : ℚ) ^ 13) ^ 10 by
    exact_mod_cast hQrat
  have hbase_le : (QBaseRat ^ 10 * EBaseRat ^ 133) ≤ 1 := le_of_lt QBase_pow10_mul_EBase_pow133_lt_one
  have hbase_nn : (0 : ℚ) ≤ QBaseRat ^ 10 * EBaseRat ^ 133 :=
    mul_nonneg (pow_nonneg (le_of_lt QBaseRat_pos) _) (pow_nonneg (le_of_lt EBaseRat_pos) _)
  by_cases hs0 : s.1 = 0
  · have hN1 : 1 ≤ N := by dsimp only [N, s] at *; omega
    have hdiv : (m - 1) / 7 = N - 1 := by dsimp only [N, s] at *; omega
    have hmod : (m - 1) % 7 = 6 := by dsimp only [N, s] at *; omega
    have hs_eq : s = 0 := Fin.ext hs0
    have hQm : QHomRat m = (Q0HomRat 0 * QBaseRat ^ 2) * QBaseRat ^ (2 * (N - 1)) := by
      unfold QHomRat
      have : 2 * (m / 7) = 2 + 2 * (N - 1) := by dsimp only [N]; omega
      rw [this, pow_add]; change Q0HomRat s * _ = _; rw [hs_eq]; ring
    have hEm : epsHomRat (m - 1) = E0HomRat 6 * EBaseRat ^ (2 * (N - 1)) := by
      unfold epsHomRat; simp only [hdiv, hmod]; rfl
    have hstep := le_of_lt hom_step_wrap
    rw [hQm, hEm]
    have hfac : (2 * (Q0HomRat 0 * QBaseRat ^ 2 * QBaseRat ^ (2 * (N - 1)))) ^ 10 *
        (2 * (E0HomRat 6 * EBaseRat ^ (2 * (N - 1)))) ^ 133 =
        ((2 * (Q0HomRat 0 * QBaseRat ^ 2)) ^ 10 * (2 * E0HomRat 6) ^ 133) *
        (QBaseRat ^ 10 * EBaseRat ^ 133) ^ (2 * (N - 1)) := by
      simp only [mul_pow, ← pow_mul]; ring
    rw [hfac]
    have hpow1 : (QBaseRat ^ 10 * EBaseRat ^ 133) ^ (2 * (N - 1)) ≤ 1 := pow_le_one₀ hbase_nn hbase_le
    have hleft_nn : (0 : ℚ) ≤ (2 * (Q0HomRat 0 * QBaseRat ^ 2)) ^ 10 *
        (2 * E0HomRat 6) ^ 133 :=
      mul_nonneg (pow_nonneg (by nlinarith [Q0HomRat_pos 0, QBaseRat_pos]) _)
        (pow_nonneg (by nlinarith [E0HomRat_pos 6]) _)
    nlinarith
  · have hdiv : (m - 1) / 7 = N := by dsimp only [N, s] at *; omega
    have hmod : (m - 1) % 7 = s.1 - 1 := by dsimp only [N, s] at *; omega
    have hQm : QHomRat m = Q0HomRat s * QBaseRat ^ (2 * N) := by unfold QHomRat; rfl
    have hEm : epsHomRat (m - 1) = E0HomRat ⟨s.1 - 1, by omega⟩ * EBaseRat ^ (2 * N) := by
      unfold epsHomRat; simp only [hdiv, hmod]
    have hstep0 := le_of_lt (hom_step_direct s hs0)
    rw [hQm, hEm]
    have hfac : (2 * (Q0HomRat s * QBaseRat ^ (2 * N))) ^ 10 *
        (2 * (E0HomRat ⟨s.1 - 1, by omega⟩ * EBaseRat ^ (2 * N))) ^ 133 =
        ((2 * Q0HomRat s) ^ 10 * (2 * E0HomRat ⟨s.1 - 1, by omega⟩) ^ 133) *
        (QBaseRat ^ 10 * EBaseRat ^ 133) ^ (2 * N) := by
      simp only [mul_pow, ← pow_mul]; ring
    rw [hfac]
    have hpow1 : (QBaseRat ^ 10 * EBaseRat ^ 133) ^ (2 * N) ≤ 1 := pow_le_one₀ hbase_nn hbase_le
    have hnn : (0 : ℚ) ≤ (2 * Q0HomRat s) ^ 10 * (2 * E0HomRat ⟨s.1 - 1, by omega⟩) ^ 133 :=
      mul_nonneg (pow_nonneg (by linarith [Q0HomRat_pos s]) _)
        (pow_nonneg (by linarith [E0HomRat_pos ⟨s.1 - 1, by omega⟩]) _)
    nlinarith

/-- Uniform bound: `2 * Q3tRat m * (10 * eps3tRat (m - 1))^(133/10) ≤ 10^37` for ALL `m ≥ 1`. -/
private theorem inhom_envelope_bound {m : ℕ} (hm : 1 ≤ m) :
    (2 * (Q3tRat m : ℝ)) * (10 * (eps3tRat (m - 1) : ℝ)) ^ ((133 : ℝ) / 10) ≤ (10 : ℝ) ^ 37 := by
  set N := m / 7
  set s : Fin 7 := ⟨m % 7, Nat.mod_lt m (by omega)⟩
  have hQ_pos : (0 : ℝ) < (Q3tRat m : ℝ) := by
    unfold Q3tRat; exact_mod_cast mul_pos (Q03tRat_pos _) (pow_pos QBaseRat_pos _)
  have hE_pos : (0 : ℝ) < (eps3tRat (m - 1) : ℝ) := by
    unfold eps3tRat; exact_mod_cast mul_pos (E03tRat_pos _) (pow_pos EBaseRat_pos _)
  suffices h10 : ((2 * (Q3tRat m : ℝ)) * (10 * (eps3tRat (m - 1) : ℝ)) ^ ((133 : ℝ) / 10)) ^ 10 ≤
      ((10 : ℝ) ^ 37) ^ 10 by
    by_contra hlt
    push Not at hlt
    have hgt := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 10 ≠ 0)
    linarith
  rw [mul_pow, ← Real.rpow_natCast (_ ^ ((133 : ℝ) / 10)) 10, ← Real.rpow_mul (by positivity),
      show ((133 : ℝ) / 10) * (10 : ℕ) = ((133 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  suffices hQrat : (2 * Q3tRat m) ^ 10 * (10 * eps3tRat (m - 1)) ^ 133 ≤ ((10 : ℚ) ^ 37) ^ 10 by
    exact_mod_cast hQrat
  have hbase_le : (QBaseRat ^ 10 * EBaseRat ^ 133) ≤ 1 := le_of_lt QBase_pow10_mul_EBase_pow133_lt_one
  have hbase_nn : (0 : ℚ) ≤ QBaseRat ^ 10 * EBaseRat ^ 133 :=
    mul_nonneg (pow_nonneg (le_of_lt QBaseRat_pos) _) (pow_nonneg (le_of_lt EBaseRat_pos) _)
  by_cases hs0 : s.1 = 0
  · have hN1 : 1 ≤ N := by dsimp only [N, s] at *; omega
    have hdiv : (m - 1) / 7 = N - 1 := by dsimp only [N, s] at *; omega
    have hmod : (m - 1) % 7 = 6 := by dsimp only [N, s] at *; omega
    have hs_eq : s = 0 := Fin.ext hs0
    have hQm : Q3tRat m = (Q03tRat 0 * QBaseRat ^ 2) * QBaseRat ^ (2 * (N - 1)) := by
      unfold Q3tRat
      have : 2 * (m / 7) = 2 + 2 * (N - 1) := by dsimp only [N]; omega
      rw [this, pow_add]; change Q03tRat s * _ = _; rw [hs_eq]; ring
    have hEm : eps3tRat (m - 1) = E03tRat 6 * EBaseRat ^ (2 * (N - 1)) := by
      unfold eps3tRat; simp only [hdiv, hmod]; rfl
    have hstep := le_of_lt inhom_step_wrap
    rw [hQm, hEm]
    have hfac : (2 * (Q03tRat 0 * QBaseRat ^ 2 * QBaseRat ^ (2 * (N - 1)))) ^ 10 *
        (10 * (E03tRat 6 * EBaseRat ^ (2 * (N - 1)))) ^ 133 =
        ((2 * (Q03tRat 0 * QBaseRat ^ 2)) ^ 10 * (10 * E03tRat 6) ^ 133) *
        (QBaseRat ^ 10 * EBaseRat ^ 133) ^ (2 * (N - 1)) := by
      simp only [mul_pow, ← pow_mul]; ring
    rw [hfac]
    have hpow1 : (QBaseRat ^ 10 * EBaseRat ^ 133) ^ (2 * (N - 1)) ≤ 1 := pow_le_one₀ hbase_nn hbase_le
    have hnn : (0 : ℚ) ≤ (2 * (Q03tRat 0 * QBaseRat ^ 2)) ^ 10 * (10 * E03tRat 6) ^ 133 :=
      mul_nonneg (pow_nonneg (by nlinarith [Q03tRat_pos 0, QBaseRat_pos]) _)
        (pow_nonneg (by nlinarith [E03tRat_pos 6]) _)
    nlinarith
  · have hdiv : (m - 1) / 7 = N := by dsimp only [N, s] at *; omega
    have hmod : (m - 1) % 7 = s.1 - 1 := by dsimp only [N, s] at *; omega
    have hQm : Q3tRat m = Q03tRat s * QBaseRat ^ (2 * N) := by unfold Q3tRat; rfl
    have hEm : eps3tRat (m - 1) = E03tRat ⟨s.1 - 1, by omega⟩ * EBaseRat ^ (2 * N) := by
      unfold eps3tRat; simp only [hdiv, hmod]
    have hstep0 := le_of_lt (inhom_step_direct s hs0)
    rw [hQm, hEm]
    have hfac : (2 * (Q03tRat s * QBaseRat ^ (2 * N))) ^ 10 *
        (10 * (E03tRat ⟨s.1 - 1, by omega⟩ * EBaseRat ^ (2 * N))) ^ 133 =
        ((2 * Q03tRat s) ^ 10 * (10 * E03tRat ⟨s.1 - 1, by omega⟩) ^ 133) *
        (QBaseRat ^ 10 * EBaseRat ^ 133) ^ (2 * N) := by
      simp only [mul_pow, ← pow_mul]; ring
    rw [hfac]
    have hpow1 : (QBaseRat ^ 10 * EBaseRat ^ 133) ^ (2 * N) ≤ 1 := pow_le_one₀ hbase_nn hbase_le
    have hnn : (0 : ℚ) ≤ (2 * Q03tRat s) ^ 10 * (10 * E03tRat ⟨s.1 - 1, by omega⟩) ^ 133 :=
      mul_nonneg (pow_nonneg (by linarith [Q03tRat_pos s]) _)
        (pow_nonneg (by linarith [E03tRat_pos ⟨s.1 - 1, by omega⟩]) _)
    nlinarith

/-- Linking `lcm * |I_i|` and `lcm * |q|` at step `m = 7 * N + s` to the rational envelopes. -/
private theorem step_envelope_bounds
    (hLcm : ∀ N : ℕ, 1 ≤ N → (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((108 / 100 : ℝ) * N))
    (m : ℕ) (j : Fin 3) :
    let N := m / 7
    let s : Fin 7 := ⟨m % 7, Nat.mod_lt m (by omega)⟩
    let t := odd7Tuple s
    let a := 12 * N + t.1
    let b := 14 * N + t.2.1
    let c := 8 * N + t.2.2.1
    let D := 14 * N + t.2.2.2 - j.1
    let M := a + b + c - D
    (j.1 ≤ 1 →
      ((lcmIcc M : ℝ) * |rhinInt1 a b c D| ≤ (epsHomRat m : ℝ)) ∧
      ((lcmIcc M : ℝ) * |rhinInt2 a b c D| ≤ (epsHomRat m : ℝ)) ∧
      ((lcmIcc M : ℝ) * |(rhinQ a b c D : ℝ)| ≤ (QHomRat m : ℝ))) ∧
    ((lcmIcc M : ℝ) * |rhinInt1 a b c D| ≤ (eps3tRat m : ℝ)) ∧
    ((lcmIcc M : ℝ) * |rhinInt2 a b c D| ≤ (eps3tRat m : ℝ)) ∧
    ((lcmIcc M : ℝ) * |(rhinQ a b c D : ℝ)| ≤ (Q3tRat m : ℝ)) := by
  intro N s t a b c D M
  have hp := odd7Tuple_props s j
  change t.2.1 = t.2.2.2 ∧ 7 ≤ t.2.2.2 ∧ t.2.2.2 - j.1 ≤ t.1 + t.2.1 + t.2.2.1 ∧
    Odd t.2.1 ∧ 2 ≤ t.2.2.2 ∧ t.2.2.2 ≤ t.1 + t.2.2.1 ∧ 2 * t.2.2.2 ≤ t.1 + 2 * t.2.2.1 at hp
  have hbd : t.2.1 = t.2.2.2 := hp.1
  have hd7 : 7 ≤ t.2.2.2 := hp.2.1
  have hD0le : t.2.2.2 - j.1 ≤ t.1 + t.2.1 + t.2.2.1 := hp.2.2.1
  have hd_ac : t.2.2.2 ≤ t.1 + t.2.2.1 := hp.2.2.2.2.2.1
  have hj2 : j.1 ≤ 2 := by have := j.isLt; omega
  have hMeq : M = 20 * N + (t.1 + t.2.2.1 + j.1) := by dsimp only [M, a, b, c, D]; omega
  have hDeq : D = 14 * N + (t.2.2.2 - j.1) := by dsimp only [D]; omega
  have hM1 : 1 ≤ M := by omega
  have hlcm_exp : (lcmIcc M : ℝ) ≤
      (rhinExp1080Rat : ℝ) ^ (2 * N) * (rhinExp108Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) := by
    have h1 := hLcm M hM1
    change (lcmIcc M : ℝ) ≤ Real.exp ((108 / 100 : ℝ) * M) at h1
    have hsplit : (108 / 100 : ℝ) * (M : ℝ) =
        ((2 * N : ℕ) : ℝ) * (1080 / 100 : ℝ) + ((t.1 + t.2.2.1 + j.1 : ℕ) : ℝ) * (108 / 100 : ℝ) := by
      rw [hMeq]; push_cast; ring
    rw [hsplit, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul] at h1
    have he1 : (Real.exp (1080 / 100 : ℝ)) ^ (2 * N) ≤ (rhinExp1080Rat : ℝ) ^ (2 * N) :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) (le_of_lt exp_1080_lt) _
    have he2 : (Real.exp (108 / 100 : ℝ)) ^ (t.1 + t.2.2.1 + j.1) ≤
        (rhinExp108Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) (le_of_lt exp_108_lt) _
    exact le_trans h1 (mul_le_mul he1 he2 (by positivity) (by unfold rhinExp1080Rat; push_cast; positivity))
  -- Integral step bounds
  have hI_base := odd7_base_int_bound s j
  have hI1_le : |rhinInt1 a b c D| ≤
      (rhinMRat : ℝ) ^ (2 * N) * ((odd7IntBoundSpec s j).1 : ℝ) / (10 : ℝ) ^ (odd7IntBoundSpec s j).2 := by
    rw [hDeq, mul_div_assoc]
    exact le_trans (rhinInt1_step_le N t.1 t.2.1 t.2.2.1 (t.2.2.2 - j.1) hD0le)
      (mul_le_mul_of_nonneg_left hI_base.1 (by unfold rhinMRat; push_cast; positivity))
  have hI2_le : |rhinInt2 a b c D| ≤
      (rhinMRat : ℝ) ^ (2 * N) * ((odd7IntBoundSpec s j).1 : ℝ) / (10 : ℝ) ^ (odd7IntBoundSpec s j).2 := by
    rw [hDeq, mul_div_assoc]
    exact le_trans (rhinInt2_step_le N t.1 t.2.1 t.2.2.1 (t.2.2.2 - j.1) hD0le)
      (mul_le_mul_of_nonneg_left hI_base.2 (by unfold rhinMRat; push_cast; positivity))
  -- q saddle bound at t_* = 29 / 15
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
  -- Combine lcm bound with hI1_le, hI2_le, hq_le
  have hlcm_I1 : (lcmIcc M : ℝ) * |rhinInt1 a b c D| ≤
      ((rhinExp108Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) *
        (((odd7IntBoundSpec s j).1 : ℝ) / (10 : ℝ) ^ (odd7IntBoundSpec s j).2)) *
      (EBaseRat : ℝ) ^ (2 * N) := by
    have hmul := mul_le_mul hlcm_exp hI1_le (abs_nonneg _) (by unfold rhinExp1080Rat rhinExp108Rat; push_cast; positivity)
    convert hmul using 1
    unfold EBaseRat; push_cast; rw [mul_pow]; ring
  have hlcm_I2 : (lcmIcc M : ℝ) * |rhinInt2 a b c D| ≤
      ((rhinExp108Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) *
        (((odd7IntBoundSpec s j).1 : ℝ) / (10 : ℝ) ^ (odd7IntBoundSpec s j).2)) *
      (EBaseRat : ℝ) ^ (2 * N) := by
    have hmul := mul_le_mul hlcm_exp hI2_le (abs_nonneg _) (by unfold rhinExp1080Rat rhinExp108Rat; push_cast; positivity)
    convert hmul using 1
    unfold EBaseRat; push_cast; rw [mul_pow]; ring
  have hlcm_q : (lcmIcc M : ℝ) * |(rhinQ a b c D : ℝ)| ≤
      ((rhinExp108Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) * ts ^ j.1 *
        ((ts + 2) ^ t.1 * (ts + 3) ^ t.2.1 * (ts + 4) ^ t.2.2.1 / ts ^ t.2.2.2)) *
      (QBaseRat : ℝ) ^ (2 * N) := by
    have hmul := mul_le_mul hlcm_exp hq_le (abs_nonneg _) (by unfold rhinExp1080Rat rhinExp108Rat; push_cast; positivity)
    convert hmul using 1
    unfold QBaseRat; push_cast; rw [mul_pow]; ring
  have he108_ge1 : (1 : ℝ) ≤ (rhinExp108Rat : ℝ) := by unfold rhinExp108Rat; push_cast; norm_num
  have hts_ge1 : (1 : ℝ) ≤ ts := by dsimp only [ts]; norm_num
  have hEb_nn : (0 : ℝ) ≤ (EBaseRat : ℝ) ^ (2 * N) := by exact_mod_cast pow_nonneg (le_of_lt EBaseRat_pos) _
  have hQb_nn : (0 : ℝ) ≤ (QBaseRat : ℝ) ^ (2 * N) := by exact_mod_cast pow_nonneg (le_of_lt QBaseRat_pos) _
  -- Check j ≤ 1 bounds (E0HomRat, Q0HomRat) and j ≤ 2 bounds (E03tRat, Q03tRat)
  have hj_e3 : ((rhinExp108Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) *
      (((odd7IntBoundSpec s j).1 : ℝ) / (10 : ℝ) ^ (odd7IntBoundSpec s j).2)) ≤ (E03tRat s : ℝ) := by
    have hR : (((rhinExp108Rat ^ (t.1 + t.2.2.1 + j.1) *
        (((odd7IntBoundSpec s j).1 : ℚ) / 10 ^ (odd7IntBoundSpec s j).2)) : ℚ) : ℝ) ≤ (E03tRat s : ℝ) :=
      Rat.cast_le.mpr (E03tRat_ge_raw s j)
    push_cast at hR
    exact hR
  have hj_q3 : ((rhinExp108Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) * ts ^ j.1 *
      ((ts + 2) ^ t.1 * (ts + 3) ^ t.2.1 * (ts + 4) ^ t.2.2.1 / ts ^ t.2.2.2)) ≤ (Q03tRat s : ℝ) := by
    have h1 : (rhinExp108Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) ≤ (rhinExp108Rat : ℝ) ^ (t.1 + t.2.2.1 + 2) :=
      pow_le_pow_right₀ he108_ge1 (by omega)
    have h2 : ts ^ j.1 ≤ ts ^ 2 := pow_le_pow_right₀ hts_ge1 (by omega)
    have h3 : (rhinExp108Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) * ts ^ j.1 ≤
        (rhinExp108Rat : ℝ) ^ (t.1 + t.2.2.1 + 2) * ts ^ 2 :=
      mul_le_mul h1 h2 (by positivity) (by unfold rhinExp108Rat; push_cast; positivity)
    have hraw : (rhinExp108Rat : ℝ) ^ (t.1 + t.2.2.1 + 2) * ts ^ 2 *
        ((ts + 2) ^ t.1 * (ts + 3) ^ t.2.1 * (ts + 4) ^ t.2.2.1 / ts ^ t.2.2.2) ≤ (Q03tRat s : ℝ) := by
      have hR : (((rhinExp108Rat ^ (t.1 + t.2.2.1 + 2) * ((29 / 15 : ℚ)) ^ 2 *
          ((((29 / 15 : ℚ)) + 2) ^ t.1 * (((29 / 15 : ℚ)) + 3) ^ t.2.1 *
            (((29 / 15 : ℚ)) + 4) ^ t.2.2.1 / ((29 / 15 : ℚ)) ^ t.2.2.2)) : ℚ) : ℝ) ≤ (Q03tRat s : ℝ) :=
        Rat.cast_le.mpr (Q03tRat_ge_raw s)
      push_cast at hR
      dsimp only [ts]
      exact hR
    exact le_trans (mul_le_mul_of_nonneg_right h3 (by positivity)) hraw
  refine ⟨fun hj1 => ?_, ?_, ?_, ?_⟩
  · have hj_eh : ((rhinExp108Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) *
        (((odd7IntBoundSpec s j).1 : ℝ) / (10 : ℝ) ^ (odd7IntBoundSpec s j).2)) ≤ (E0HomRat s : ℝ) := by
      have hR : (((rhinExp108Rat ^ (t.1 + t.2.2.1 + j.1) *
          (((odd7IntBoundSpec s j).1 : ℚ) / 10 ^ (odd7IntBoundSpec s j).2)) : ℚ) : ℝ) ≤ (E0HomRat s : ℝ) :=
        Rat.cast_le.mpr (E0HomRat_ge_raw s ⟨j.1, by omega⟩)
      push_cast at hR
      exact hR
    have hj_qh : ((rhinExp108Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) * ts ^ j.1 *
        ((ts + 2) ^ t.1 * (ts + 3) ^ t.2.1 * (ts + 4) ^ t.2.2.1 / ts ^ t.2.2.2)) ≤ (Q0HomRat s : ℝ) := by
      have h1 : (rhinExp108Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) ≤ (rhinExp108Rat : ℝ) ^ (t.1 + t.2.2.1 + 1) :=
        pow_le_pow_right₀ he108_ge1 (by omega)
      have h2 : ts ^ j.1 ≤ ts := by
        have hcase : j.1 = 0 ∨ j.1 = 1 := by omega
        rcases hcase with hj0 | hj1'
        · rw [hj0, pow_zero]; exact hts_ge1
        · rw [hj1', pow_one]
      have h3 : (rhinExp108Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) * ts ^ j.1 ≤
          (rhinExp108Rat : ℝ) ^ (t.1 + t.2.2.1 + 1) * ts :=
        mul_le_mul h1 h2 (by positivity) (by unfold rhinExp108Rat; push_cast; positivity)
      have hraw : (rhinExp108Rat : ℝ) ^ (t.1 + t.2.2.1 + 1) * ts *
          ((ts + 2) ^ t.1 * (ts + 3) ^ t.2.1 * (ts + 4) ^ t.2.2.1 / ts ^ t.2.2.2) ≤ (Q0HomRat s : ℝ) := by
        have hR : (((rhinExp108Rat ^ (t.1 + t.2.2.1 + 1) * ((29 / 15 : ℚ)) *
            ((((29 / 15 : ℚ)) + 2) ^ t.1 * (((29 / 15 : ℚ)) + 3) ^ t.2.1 *
              (((29 / 15 : ℚ)) + 4) ^ t.2.2.1 / ((29 / 15 : ℚ)) ^ t.2.2.2)) : ℚ) : ℝ) ≤ (Q0HomRat s : ℝ) :=
          Rat.cast_le.mpr (Q0HomRat_ge_raw s)
        push_cast at hR
        dsimp only [ts]
        exact hR
      exact le_trans (mul_le_mul_of_nonneg_right h3 (by positivity)) hraw
    refine ⟨?_, ?_, ?_⟩
    · unfold epsHomRat; push_cast; exact le_trans hlcm_I1 (mul_le_mul_of_nonneg_right hj_eh hEb_nn)
    · unfold epsHomRat; push_cast; exact le_trans hlcm_I2 (mul_le_mul_of_nonneg_right hj_eh hEb_nn)
    · unfold QHomRat; push_cast; exact le_trans hlcm_q (mul_le_mul_of_nonneg_right hj_qh hQb_nn)
  · unfold eps3tRat; push_cast; exact le_trans hlcm_I1 (mul_le_mul_of_nonneg_right hj_e3 hEb_nn)
  · unfold eps3tRat; push_cast; exact le_trans hlcm_I2 (mul_le_mul_of_nonneg_right hj_e3 hEb_nn)
  · unfold Q3tRat; push_cast; exact le_trans hlcm_q (mul_le_mul_of_nonneg_right hj_q3 hQb_nn)

/-- Existence of a step `m` with `C * epsHomRat m < 1` (since `EBaseRat < 1`). -/
private theorem exists_epsHom_lt (C : ℝ) (hC : 0 < C) :
    ∃ m : ℕ, C * (epsHomRat m : ℝ) < 1 := by
  have hlt1 : (EBaseRat : ℝ) < 1 := by exact_mod_cast EBaseRat_lt_one
  have hpos : (0 : ℝ) < (EBaseRat : ℝ) := by exact_mod_cast EBaseRat_pos
  have hE0_pos : (0 : ℝ) < (E0HomRat 0 : ℝ) := by exact_mod_cast E0HomRat_pos 0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos one_pos (mul_pos hC hE0_pos)) hlt1
  refine ⟨7 * N, ?_⟩
  have hdiv : (7 * N) / 7 = N := Nat.mul_div_right N (by omega)
  have hmod : (7 * N) % 7 = 0 := Nat.mul_mod_right 7 N
  unfold epsHomRat
  simp only [hdiv, hmod]
  push_cast
  have hpow : (EBaseRat : ℝ) ^ (2 * N) ≤ (EBaseRat : ℝ) ^ N :=
    pow_le_pow_of_le_one (le_of_lt hpos) (le_of_lt hlt1) (by omega)
  have hlt : (EBaseRat : ℝ) ^ (2 * N) < 1 / (C * (E0HomRat 0 : ℝ)) := lt_of_le_of_lt hpow hN
  rw [lt_div_iff₀ (mul_pos hC hE0_pos)] at hlt
  linarith

/-- Existence of a step `m` with `C * eps3tRat m < 1`. -/
private theorem exists_eps3t_lt (C : ℝ) (hC : 0 < C) :
    ∃ m : ℕ, C * (eps3tRat m : ℝ) < 1 := by
  have hlt1 : (EBaseRat : ℝ) < 1 := by exact_mod_cast EBaseRat_lt_one
  have hpos : (0 : ℝ) < (EBaseRat : ℝ) := by exact_mod_cast EBaseRat_pos
  have hE0_pos : (0 : ℝ) < (E03tRat 0 : ℝ) := by exact_mod_cast E03tRat_pos 0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos one_pos (mul_pos hC hE0_pos)) hlt1
  refine ⟨7 * N, ?_⟩
  have hdiv : (7 * N) / 7 = N := Nat.mul_div_right N (by omega)
  have hmod : (7 * N) % 7 = 0 := Nat.mul_mod_right 7 N
  unfold eps3tRat
  simp only [hdiv, hmod]
  push_cast
  have hpow : (EBaseRat : ℝ) ^ (2 * N) ≤ (EBaseRat : ℝ) ^ N :=
    pow_le_pow_of_le_one (le_of_lt hpos) (le_of_lt hlt1) (by omega)
  have hlt : (EBaseRat : ℝ) ^ (2 * N) < 1 / (C * (E03tRat 0 : ℝ)) := lt_of_le_of_lt hpow hN
  rw [lt_div_iff₀ (mul_pos hC hE0_pos)] at hlt
  linarith

/-- Small-`k` check (`1 ≤ k ≤ 6`): `|S * log 2 - k * log 3| ≥ 1 / 25` for all `S ≥ 1`. -/
private theorem log2_log3_small_k {k S : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    (1 / 25 : ℝ) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  have h2lo : (693 / 1000 : ℝ) < Real.log 2 := by
    have h := log2_gt_lo; unfold log2NumLo at h; linarith
  have h2hi : Real.log 2 < (694 / 1000 : ℝ) := by
    have h := log2_lt_hi; unfold log2NumHi at h; linarith
  have h3lo : (1098 / 1000 : ℝ) < Real.log 3 := by
    have h := log3_gt_lo; unfold log3NumLo at h; linarith
  have h3hi : Real.log 3 < (1099 / 1000 : ℝ) := by
    have h := log3_lt_hi; unfold log3NumHi at h; linarith
  by_cases hSbig : 11 ≤ S
  · have hSR : (11 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hSbig
    have hkR : (k : ℝ) ≤ 6 := by exact_mod_cast hk6
    have hdiff : (1 / 25 : ℝ) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by nlinarith
    exact le_trans hdiff (le_abs_self _)
  · push Not at hSbig
    interval_cases k <;> interval_cases S <;>
      (rw [le_abs]; first | (left; push_cast; linarith) | (right; push_cast; linarith))

/-- **Theorem 1 (Parameterized by `hLcm`)**: for ALL `k ≥ 1, S ≥ 1`,
`10^(-13) * k^(-133/10) ≤ |S * Real.log 2 - k * Real.log 3|`. -/
theorem rhin_linear_form_log2_log3_of_lcm
    (hLcm : ∀ N : ℕ, 1 ≤ N → (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((108 / 100 : ℝ) * N))
    (k S : ℕ) (hk : 1 ≤ k) (_hS : 1 ≤ S) :
    (10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(133 / 10 : ℝ)) ≤
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  -- First handle k ≤ 6 via direct small-k bound (≥ 1/25 >> 10^-13)
  by_cases hk6 : k ≤ 6
  · have hsmall := log2_log3_small_k (S := S) hk hk6
    have hkp : (k : ℝ) ^ (-(133 / 10 : ℝ)) ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num : (-(133 / 10 : ℝ)) ≤ 0)
      simpa using this
    have h10 : (10 : ℝ) ^ (-13 : ℤ) ≤ 1 / 25 := by norm_num
    nlinarith [Real.rpow_pos_of_pos hk_pos (-(133 / 10 : ℝ))]
  push Not at hk6
  -- Now k ≥ 7. Handle |L| ≥ 1/2 trivially!
  set L : ℝ := (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3
  by_cases hLbig : (1 / 2 : ℝ) ≤ |L|
  · have hkp : (k : ℝ) ^ (-(133 / 10 : ℝ)) ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num : (-(133 / 10 : ℝ)) ≤ 0)
      simpa using this
    have h10 : (10 : ℝ) ^ (-13 : ℤ) ≤ 1 / 2 := by norm_num
    nlinarith [Real.rpow_pos_of_pos hk_pos (-(133 / 10 : ℝ))]
  push Not at hLbig
  -- Since |S log 2 - k log 3| < 1/2 and k ≥ 7, we have k < S < 2 * k!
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
      have hk7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
      nlinarith
    exact_mod_cast hR
  have hS_lt_2k : S < 2 * k := by
    have hR : (S : ℝ) < 2 * (k : ℝ) := by
      have hk7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
      nlinarith
    exact_mod_cast hR
  -- Rewrite L = v1 * log(3/2) + v2 * log(4/3) with v1 = S - 2k < 0 < S - k = v2 and |v1| + |v2| = k!
  set v1 : ℤ := (S : ℤ) - 2 * (k : ℤ)
  set v2 : ℤ := (S : ℤ) - (k : ℤ)
  have hv1_neg : v1 < 0 := by dsimp only [v1]; omega
  have hv2_pos : 0 < v2 := by dsimp only [v2]; omega
  have hopp : v1 * v2 < 0 := mul_neg_of_neg_of_pos hv1_neg hv2_pos
  have hv_sum : |(v1 : ℝ)| + |(v2 : ℝ)| = (k : ℝ) := by
    have hv1R : (v1 : ℝ) < 0 := by exact_mod_cast hv1_neg
    have hv2R : (0 : ℝ) < (v2 : ℝ) := by exact_mod_cast hv2_pos
    rw [abs_of_neg hv1R, abs_of_pos hv2R]
    dsimp only [v1, v2]; push_cast; ring
  have hL_basis : L = (v1 : ℝ) * (Real.log 3 - Real.log 2) + (v2 : ℝ) * (2 * Real.log 2 - Real.log 3) := by
    dsimp only [L, v1, v2]; push_cast; ring
  -- Pick minimal m with 2 * k * epsHomRat m < 1
  classical
  have hex := exists_epsHom_lt (2 * (k : ℝ)) (by positivity)
  set m := Nat.find hex
  have hm_lt : 2 * (k : ℝ) * (epsHomRat m : ℝ) < 1 := Nat.find_spec hex
  have hm_ge1 : 1 ≤ m := by
    by_contra hm0
    have hm_eq0 : m = 0 := by omega
    rw [hm_eq0] at hm_lt
    have h0 : 1 < 2 * (7 : ℝ) * (epsHomRat 0 : ℝ) := by
      unfold epsHomRat E0HomRat
      push_cast; norm_num
    have hk7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
    have hE0_pos : (0 : ℝ) < (epsHomRat 0 : ℝ) := by
      unfold epsHomRat; exact_mod_cast mul_pos (E0HomRat_pos _) (pow_pos EBaseRat_pos _)
    nlinarith
  have hm_prev : 1 ≤ 2 * (k : ℝ) * (epsHomRat (m - 1) : ℝ) := by
    by_contra hlt
    push Not at hlt
    exact Nat.find_min hex (show m - 1 < m by omega) hlt
  -- Instantiate step m = 7*N + s
  set N := m / 7
  set s : Fin 7 := ⟨m % 7, Nat.mod_lt m (by omega)⟩
  set t := odd7Tuple s
  set a := 12 * N + t.1
  set b := 14 * N + t.2.1
  set c := 8 * N + t.2.2.1
  set d := 14 * N + t.2.2.2
  have hp := odd7Tuple_props s 0
  change t.2.1 = t.2.2.2 ∧ 7 ≤ t.2.2.2 ∧ t.2.2.2 - 0 ≤ t.1 + t.2.1 + t.2.2.1 ∧
    Odd t.2.1 ∧ 2 ≤ t.2.2.2 ∧ t.2.2.2 ≤ t.1 + t.2.2.1 ∧ 2 * t.2.2.2 ≤ t.1 + 2 * t.2.2.1 at hp
  have hb_odd : Odd b := by
    rcases hp.2.2.2.1 with ⟨u, hu⟩
    exact ⟨7 * N + u, by dsimp only [b]; omega⟩
  have hd_props : 2 ≤ d ∧ d ≤ a + b + c ∧ d ≤ b ∧ d ≤ a + c ∧ 2 * d ≤ a + 2 * c := by
    dsimp only [a, b, c, d]; omega
  -- Apply Theorem B1 (odd b) to pick j ∈ {0, 1} with v1*P1^(j) + v2*P2^(j) ≠ 0
  rcases exists_nonzero_hom_odd_b hb_odd (by omega) hd_props.2.1 hopp with ⟨j, hj_ne⟩
  set D := d - j.1
  set M := a + b + c - D
  have hD_props : D ≤ b ∧ D ≤ a + c ∧ 2 * D ≤ a + 2 * c := by omega
  -- By Theorem A, d_M * P1 and d_M * P2 are integers!
  rcases lcm_mul_rhinP1_int hD_props.1 hD_props.2.1 with ⟨z1, hz1⟩
  rcases lcm_mul_rhinP2_int hD_props.1 hD_props.2.1 hD_props.2.2 with ⟨z2, hz2⟩
  change ((lcmIcc M : ℕ) : ℚ) * rhinP1 a b c D = z1 at hz1
  change ((lcmIcc M : ℕ) : ℚ) * rhinP2 a b c D = z2 at hz2
  set Iint : ℤ := v1 * z1 + v2 * z2
  have hIint_ne : Iint ≠ 0 := by
    intro h0
    have hq0 : ((lcmIcc M : ℕ) : ℚ) * ((v1 : ℚ) * rhinP1 a b c D + (v2 : ℚ) * rhinP2 a b c D) = 0 := by
      have : ((lcmIcc M : ℕ) : ℚ) * ((v1 : ℚ) * rhinP1 a b c D + (v2 : ℚ) * rhinP2 a b c D) =
          (v1 : ℚ) * (((lcmIcc M : ℕ) : ℚ) * rhinP1 a b c D) +
          (v2 : ℚ) * (((lcmIcc M : ℕ) : ℚ) * rhinP2 a b c D) := by ring
      rw [this, hz1, hz2]
      exact_mod_cast h0
    have hL_ne : ((lcmIcc M : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (lcmIcc_pos M).ne'
    exact hj_ne ((mul_eq_zero.mp hq0).resolve_left hL_ne)
  have hIint_ge1 : (1 : ℝ) ≤ |(Iint : ℝ)| := by
    have : (1 : ℤ) ≤ |Iint| := Int.one_le_abs hIint_ne
    exact_mod_cast this
  -- Identity: d_M * q * L = d_M * (v1 * I1 + v2 * I2) - Iint
  have hident : (lcmIcc M : ℝ) * (rhinQ a b c D : ℝ) * L =
      (lcmIcc M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D) - (Iint : ℝ) := by
    have hP1 : (lcmIcc M : ℝ) * (rhinP1 a b c D : ℝ) = (z1 : ℝ) := by exact_mod_cast hz1
    have hP2 : (lcmIcc M : ℝ) * (rhinP2 a b c D : ℝ) = (z2 : ℝ) := by exact_mod_cast hz2
    rw [hL_basis, rhinInt1_eq, rhinInt2_eq]
    dsimp only [Iint]; push_cast
    calc (lcmIcc M : ℝ) * (rhinQ a b c D : ℝ) *
          ((v1 : ℝ) * (Real.log 3 - Real.log 2) + (v2 : ℝ) * (2 * Real.log 2 - Real.log 3))
        = (lcmIcc M : ℝ) * ((v1 : ℝ) * ((rhinQ a b c D : ℝ) * (Real.log 3 - Real.log 2) + (rhinP1 a b c D : ℝ)) +
            (v2 : ℝ) * ((rhinQ a b c D : ℝ) * (2 * Real.log 2 - Real.log 3) + (rhinP2 a b c D : ℝ))) -
          ((v1 : ℝ) * ((lcmIcc M : ℝ) * (rhinP1 a b c D : ℝ)) +
           (v2 : ℝ) * ((lcmIcc M : ℝ) * (rhinP2 a b c D : ℝ))) := by ring
      _ = _ := by rw [hP1, hP2]
  -- Apply envelope bounds at step m, row j' = ⟨j.1, by omega⟩
  have hj_lt3 : j.1 < 3 := by have := j.isLt; omega
  have hj_le1 : j.1 ≤ 1 := by have := j.isLt; omega
  have hstep := (step_envelope_bounds hLcm m ⟨j.1, hj_lt3⟩).1 hj_le1
  rcases hstep with ⟨hE1, hE2, hQ⟩
  have hIerr : |(lcmIcc M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D)| ≤
      (k : ℝ) * (epsHomRat m : ℝ) := by
    have hlcm_nn : (0 : ℝ) ≤ (lcmIcc M : ℝ) := Nat.cast_nonneg _
    calc |(lcmIcc M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D)|
        = |(v1 : ℝ) * ((lcmIcc M : ℝ) * rhinInt1 a b c D) +
           (v2 : ℝ) * ((lcmIcc M : ℝ) * rhinInt2 a b c D)| := by congr 1; ring
      _ ≤ |(v1 : ℝ) * ((lcmIcc M : ℝ) * rhinInt1 a b c D)| +
          |(v2 : ℝ) * ((lcmIcc M : ℝ) * rhinInt2 a b c D)| := abs_add_le _ _
      _ = |(v1 : ℝ)| * ((lcmIcc M : ℝ) * |rhinInt1 a b c D|) +
          |(v2 : ℝ)| * ((lcmIcc M : ℝ) * |rhinInt2 a b c D|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hlcm_nn]
      _ ≤ |(v1 : ℝ)| * (epsHomRat m : ℝ) + |(v2 : ℝ)| * (epsHomRat m : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hE1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hE2 (abs_nonneg _))
      _ = (|(v1 : ℝ)| + |(v2 : ℝ)|) * (epsHomRat m : ℝ) := by ring
      _ = (k : ℝ) * (epsHomRat m : ℝ) := by rw [hv_sum]
  -- Triangle inequality: QHomRat m * |L| ≥ |d_M * q * L| ≥ 1 - k * epsHomRat m > 1/2
  have hQL : (1 / 2 : ℝ) ≤ (QHomRat m : ℝ) * |L| := by
    have htri : |(Iint : ℝ)| - |(lcmIcc M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D)| ≤
        |(lcmIcc M : ℝ) * (rhinQ a b c D : ℝ) * L| := by
      have h1 : (Iint : ℝ) = (lcmIcc M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D) -
          (lcmIcc M : ℝ) * (rhinQ a b c D : ℝ) * L := by linarith
      have h2 := abs_sub_le ((lcmIcc M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D))
        0 ((lcmIcc M : ℝ) * (rhinQ a b c D : ℝ) * L)
      have h3 := abs_add_le ((lcmIcc M : ℝ) * (rhinQ a b c D : ℝ) * L)
        (-((lcmIcc M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D)))
      have h4 : |(Iint : ℝ)| = |((lcmIcc M : ℝ) * (rhinQ a b c D : ℝ) * L) -
          ((lcmIcc M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D))| := by
        rw [← abs_neg]; congr 1; linarith
      linarith [abs_sub ((lcmIcc M : ℝ) * (rhinQ a b c D : ℝ) * L)
        ((lcmIcc M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D))]
    have hq_mul : |(lcmIcc M : ℝ) * (rhinQ a b c D : ℝ) * L| ≤ (QHomRat m : ℝ) * |L| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right hQ (abs_nonneg _)
    linarith
  -- Combine with 1 ≤ (2 * k * epsHomRat (m-1))^(133/10) and hom_envelope_bound!
  have h1le : (1 : ℝ) ≤ (2 * (k : ℝ) * (epsHomRat (m - 1) : ℝ)) ^ ((133 : ℝ) / 10) :=
    Real.one_le_rpow hm_prev (by norm_num)
  have hEm_pos : (0 : ℝ) < (epsHomRat (m - 1) : ℝ) := by
    unfold epsHomRat; exact_mod_cast mul_pos (E0HomRat_pos _) (pow_pos EBaseRat_pos _)
  have hsplit : (2 * (k : ℝ) * (epsHomRat (m - 1) : ℝ)) ^ ((133 : ℝ) / 10) =
      (2 * (epsHomRat (m - 1) : ℝ)) ^ ((133 : ℝ) / 10) * (k : ℝ) ^ ((133 : ℝ) / 10) := by
    rw [show 2 * (k : ℝ) * (epsHomRat (m - 1) : ℝ) = (2 * (epsHomRat (m - 1) : ℝ)) * (k : ℝ) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
  have hQm_le : 2 * (QHomRat m : ℝ) ≤ (10 : ℝ) ^ 13 * (k : ℝ) ^ ((133 : ℝ) / 10) := by
    have hQm_pos : (0 : ℝ) < (QHomRat m : ℝ) := by
      unfold QHomRat; exact_mod_cast mul_pos (Q0HomRat_pos _) (pow_pos QBaseRat_pos _)
    have h1 := mul_le_mul_of_nonneg_left h1le (show 0 ≤ 2 * (QHomRat m : ℝ) by positivity)
    rw [mul_one, hsplit, ← mul_assoc] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right (hom_envelope_bound hm_ge1) (by positivity))
  have hfinal : (1 : ℝ) ≤ ((10 : ℝ) ^ 13 * (k : ℝ) ^ ((133 : ℝ) / 10)) * |L| := by
    have h2QL : (1 : ℝ) ≤ (2 * (QHomRat m : ℝ)) * |L| := by linarith
    exact le_trans h2QL (mul_le_mul_of_nonneg_right hQm_le (abs_nonneg _))
  -- Divide by 10^13 * k^(133/10)!
  have hprod_eq : (10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(133 / 10 : ℝ)) *
      ((10 : ℝ) ^ 13 * (k : ℝ) ^ ((133 : ℝ) / 10)) = 1 := by
    have h10 : (10 : ℝ) ^ (-13 : ℤ) * (10 : ℝ) ^ (13 : ℕ) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    have hk1 : (k : ℝ) ^ (-(133 / 10 : ℝ)) * (k : ℝ) ^ ((133 : ℝ) / 10) = 1 := by
      rw [← Real.rpow_add hk_pos]; norm_num
    calc (10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(133 / 10 : ℝ)) *
          ((10 : ℝ) ^ 13 * (k : ℝ) ^ ((133 : ℝ) / 10))
        = ((10 : ℝ) ^ (-13 : ℤ) * (10 : ℝ) ^ (13 : ℕ)) *
          ((k : ℝ) ^ (-(133 / 10 : ℝ)) * (k : ℝ) ^ ((133 : ℝ) / 10)) := by ring
      _ = 1 * 1 := by rw [h10, hk1]
      _ = 1 := by ring
  have hmul := mul_le_mul_of_nonneg_left hfinal (by positivity :
    0 ≤ (10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(133 / 10 : ℝ)))
  rw [mul_one, ← mul_assoc, hprod_eq, one_mul] at hmul
  exact hmul

/-- **Theorem 2 (Parameterized by `hLcm`)**: Full 3-term linear independence measure for
`{1, Real.log 2, Real.log 3}`: for ALL integers `u0, u1, u2` with `u1 ≠ 0 ∨ u2 ≠ 0`,
`10^(-37) * H^(-133/10) ≤ |u0 + u1 * Real.log 2 + u2 * Real.log 3|` where `H = max |u1| |u2|`. -/
theorem rhin_linear_independence_1_log2_log3_of_lcm
    (hLcm : ∀ N : ℕ, 1 ≤ N → (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((108 / 100 : ℝ) * N))
    (u0 u1 u2 : ℤ) (h12 : u1 ≠ 0 ∨ u2 ≠ 0) :
    (10 : ℝ) ^ (-37 : ℤ) * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(133 / 10 : ℝ)) ≤
      |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| := by
  set H : ℕ := max u1.natAbs u2.natAbs
  have hH_pos_nat : 1 ≤ H := by
    dsimp only [H]
    rcases h12 with h1 | h2
    · exact le_trans (Int.natAbs_pos.mpr h1) (le_max_left _ _)
    · exact le_trans (Int.natAbs_pos.mpr h2) (le_max_right _ _)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos_nat
  -- Basis change: u0 + u1*log 2 + u2*log 3 = u0 + v1*log(3/2) + v2*log(4/3)
  set v1 : ℤ := u1 + 2 * u2
  set v2 : ℤ := u1 + u2
  have hv_ne : u0 ≠ 0 ∨ (-v1) ≠ 0 ∨ (-v2) ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨_, h1, h2⟩
    have hv10 : u1 + 2 * u2 = 0 := by dsimp only [v1] at h1; omega
    have hv20 : u1 + u2 = 0 := by dsimp only [v2] at h2; omega
    have : u1 = 0 ∧ u2 = 0 := by omega
    rcases h12 with h | h <;> [exact h this.1; exact h this.2]
  have hv_sum : |(v1 : ℝ)| + |(v2 : ℝ)| ≤ 5 * (H : ℝ) := by
    have hu1 : |(u1 : ℝ)| ≤ (H : ℝ) := by
      have : u1.natAbs ≤ H := le_max_left _ _
      rw [← int_natAbs_cast_eq_abs]; exact_mod_cast this
    have hu2 : |(u2 : ℝ)| ≤ (H : ℝ) := by
      have : u2.natAbs ≤ H := le_max_right _ _
      rw [← int_natAbs_cast_eq_abs]; exact_mod_cast this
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
  -- Pick minimal m with 10 * H * eps3tRat m < 1 (no monotonicity assumed!)
  classical
  have hex := exists_eps3t_lt (10 * (H : ℝ)) (by positivity)
  set m := Nat.find hex
  have hm_lt : 10 * (H : ℝ) * (eps3tRat m : ℝ) < 1 := Nat.find_spec hex
  have hm_ge1 : 1 ≤ m := by
    by_contra hm0
    have hm_eq0 : m = 0 := by omega
    rw [hm_eq0] at hm_lt
    have h0 : 1 < 10 * (1 : ℝ) * (eps3tRat 0 : ℝ) := by
      unfold eps3tRat E03tRat
      push_cast; norm_num
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_pos_nat
    have hE0_pos : (0 : ℝ) < (eps3tRat 0 : ℝ) := by
      unfold eps3tRat; exact_mod_cast mul_pos (E03tRat_pos _) (pow_pos EBaseRat_pos _)
    nlinarith
  have hm_prev : 1 ≤ 10 * (H : ℝ) * (eps3tRat (m - 1) : ℝ) := by
    by_contra hlt
    push Not at hlt
    exact Nat.find_min hex (show m - 1 < m by omega) hlt
  -- Instantiate step m = 7 * N + s
  set N := m / 7
  set s : Fin 7 := ⟨m % 7, Nat.mod_lt m (by omega)⟩
  set t := odd7Tuple s
  set a := 12 * N + t.1
  set b := 14 * N + t.2.1
  set c := 8 * N + t.2.2.1
  set d := 14 * N + t.2.2.2
  have hp := odd7Tuple_props s 0
  change t.2.1 = t.2.2.2 ∧ 7 ≤ t.2.2.2 ∧ t.2.2.2 - 0 ≤ t.1 + t.2.1 + t.2.2.1 ∧
    Odd t.2.1 ∧ 2 ≤ t.2.2.2 ∧ t.2.2.2 ≤ t.1 + t.2.2.1 ∧ 2 * t.2.2.2 ≤ t.1 + 2 * t.2.2.1 at hp
  have hd_props : 2 ≤ d ∧ d ≤ a + b + c ∧ d ≤ b ∧ d ≤ a + c ∧ 2 * d ≤ a + 2 * c := by
    dsimp only [a, b, c, d]; omega
  -- Apply Theorem B2 to (u0, -v1, -v2) to get j ∈ Fin 3 with u0*q^(j) - v1*P1^(j) - v2*P2^(j) ≠ 0!
  rcases exists_nonzero_inhom hd_props.1 hd_props.2.1 hv_ne with ⟨j, hj_ne⟩
  set D := d - j.1
  set M := a + b + c - D
  have hD_props : D ≤ b ∧ D ≤ a + c ∧ 2 * D ≤ a + 2 * c := by omega
  rcases lcm_mul_rhinP1_int hD_props.1 hD_props.2.1 with ⟨z1, hz1⟩
  rcases lcm_mul_rhinP2_int hD_props.1 hD_props.2.1 hD_props.2.2 with ⟨z2, hz2⟩
  change ((lcmIcc M : ℕ) : ℚ) * rhinP1 a b c D = z1 at hz1
  change ((lcmIcc M : ℕ) : ℚ) * rhinP2 a b c D = z2 at hz2
  set Iint : ℤ := u0 * ((lcmIcc M : ℤ) * rhinQ a b c D) - v1 * z1 - v2 * z2
  have hIint_ne : Iint ≠ 0 := by
    intro h0
    have hq0 : ((lcmIcc M : ℕ) : ℚ) * ((u0 : ℚ) * (rhinQ a b c D : ℚ) +
        ((-v1 : ℤ) : ℚ) * rhinP1 a b c D + ((-v2 : ℤ) : ℚ) * rhinP2 a b c D) = 0 := by
      have : ((lcmIcc M : ℕ) : ℚ) * ((u0 : ℚ) * (rhinQ a b c D : ℚ) +
          ((-v1 : ℤ) : ℚ) * rhinP1 a b c D + ((-v2 : ℤ) : ℚ) * rhinP2 a b c D) =
          (u0 : ℚ) * (((lcmIcc M : ℕ) : ℚ) * (rhinQ a b c D : ℚ)) -
          (v1 : ℚ) * (((lcmIcc M : ℕ) : ℚ) * rhinP1 a b c D) -
          (v2 : ℚ) * (((lcmIcc M : ℕ) : ℚ) * rhinP2 a b c D) := by push_cast; ring
      rw [this, hz1, hz2]
      exact_mod_cast h0
    have hL_ne : ((lcmIcc M : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (lcmIcc_pos M).ne'
    exact hj_ne ((mul_eq_zero.mp hq0).resolve_left hL_ne)
  have hIint_ge1 : (1 : ℝ) ≤ |(Iint : ℝ)| := by
    have : (1 : ℤ) ≤ |Iint| := Int.one_le_abs hIint_ne
    exact_mod_cast this
  -- Identity: d_M * q * L = Iint + d_M * (v1 * I1 + v2 * I2)
  have hident : (lcmIcc M : ℝ) * (rhinQ a b c D : ℝ) * L =
      (Iint : ℝ) + (lcmIcc M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D) := by
    have hP1 : (lcmIcc M : ℝ) * (rhinP1 a b c D : ℝ) = (z1 : ℝ) := by exact_mod_cast hz1
    have hP2 : (lcmIcc M : ℝ) * (rhinP2 a b c D : ℝ) = (z2 : ℝ) := by exact_mod_cast hz2
    rw [hL_basis, rhinInt1_eq, rhinInt2_eq]
    dsimp only [Iint]; push_cast
    calc (lcmIcc M : ℝ) * (rhinQ a b c D : ℝ) *
          ((u0 : ℝ) + (v1 : ℝ) * (Real.log 3 - Real.log 2) + (v2 : ℝ) * (2 * Real.log 2 - Real.log 3))
        = (u0 : ℝ) * ((lcmIcc M : ℝ) * (rhinQ a b c D : ℝ)) -
            (v1 : ℝ) * ((lcmIcc M : ℝ) * (rhinP1 a b c D : ℝ)) -
            (v2 : ℝ) * ((lcmIcc M : ℝ) * (rhinP2 a b c D : ℝ)) +
          (lcmIcc M : ℝ) *
            ((v1 : ℝ) * ((rhinQ a b c D : ℝ) * (Real.log 3 - Real.log 2) + (rhinP1 a b c D : ℝ)) +
             (v2 : ℝ) * ((rhinQ a b c D : ℝ) * (2 * Real.log 2 - Real.log 3) + (rhinP2 a b c D : ℝ))) := by ring
      _ = _ := by rw [hP1, hP2]
  have hstep := (step_envelope_bounds hLcm m j).2
  rcases hstep with ⟨hE1, hE2, hQ⟩
  have hIerr : |(lcmIcc M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D)| ≤
      5 * (H : ℝ) * (eps3tRat m : ℝ) := by
    have hlcm_nn : (0 : ℝ) ≤ (lcmIcc M : ℝ) := Nat.cast_nonneg _
    have hE_nn : (0 : ℝ) ≤ (eps3tRat m : ℝ) := by
      unfold eps3tRat; exact_mod_cast mul_nonneg (le_of_lt (E03tRat_pos _)) (pow_nonneg (le_of_lt EBaseRat_pos) _)
    calc |(lcmIcc M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D)|
        = |(v1 : ℝ) * ((lcmIcc M : ℝ) * rhinInt1 a b c D) +
           (v2 : ℝ) * ((lcmIcc M : ℝ) * rhinInt2 a b c D)| := by congr 1; ring
      _ ≤ |(v1 : ℝ) * ((lcmIcc M : ℝ) * rhinInt1 a b c D)| +
          |(v2 : ℝ) * ((lcmIcc M : ℝ) * rhinInt2 a b c D)| := abs_add_le _ _
      _ = |(v1 : ℝ)| * ((lcmIcc M : ℝ) * |rhinInt1 a b c D|) +
          |(v2 : ℝ)| * ((lcmIcc M : ℝ) * |rhinInt2 a b c D|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hlcm_nn]
      _ ≤ |(v1 : ℝ)| * (eps3tRat m : ℝ) + |(v2 : ℝ)| * (eps3tRat m : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hE1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hE2 (abs_nonneg _))
      _ = (|(v1 : ℝ)| + |(v2 : ℝ)|) * (eps3tRat m : ℝ) := by ring
      _ ≤ (5 * (H : ℝ)) * (eps3tRat m : ℝ) := mul_le_mul_of_nonneg_right hv_sum hE_nn
  have hQL : (1 / 2 : ℝ) ≤ (Q3tRat m : ℝ) * |L| := by
    have htri : |(Iint : ℝ)| - |(lcmIcc M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D)| ≤
        |(lcmIcc M : ℝ) * (rhinQ a b c D : ℝ) * L| := by
      have hsub := abs_sub ((lcmIcc M : ℝ) * (rhinQ a b c D : ℝ) * L)
        ((lcmIcc M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D))
      have heq : (lcmIcc M : ℝ) * (rhinQ a b c D : ℝ) * L -
          (lcmIcc M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D) = (Iint : ℝ) := by
        linarith
      rw [heq] at hsub
      linarith [abs_sub_abs_le_abs_sub ((lcmIcc M : ℝ) * (rhinQ a b c D : ℝ) * L)
        ((lcmIcc M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D))]
    have hq_mul : |(lcmIcc M : ℝ) * (rhinQ a b c D : ℝ) * L| ≤ (Q3tRat m : ℝ) * |L| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right hQ (abs_nonneg _)
    linarith
  have h1le : (1 : ℝ) ≤ (10 * (H : ℝ) * (eps3tRat (m - 1) : ℝ)) ^ ((133 : ℝ) / 10) :=
    Real.one_le_rpow hm_prev (by norm_num)
  have hEm_pos : (0 : ℝ) < (eps3tRat (m - 1) : ℝ) := by
    unfold eps3tRat; exact_mod_cast mul_pos (E03tRat_pos _) (pow_pos EBaseRat_pos _)
  have hsplit : (10 * (H : ℝ) * (eps3tRat (m - 1) : ℝ)) ^ ((133 : ℝ) / 10) =
      (10 * (eps3tRat (m - 1) : ℝ)) ^ ((133 : ℝ) / 10) * (H : ℝ) ^ ((133 : ℝ) / 10) := by
    rw [show 10 * (H : ℝ) * (eps3tRat (m - 1) : ℝ) = (10 * (eps3tRat (m - 1) : ℝ)) * (H : ℝ) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
  have hQm_le : 2 * (Q3tRat m : ℝ) ≤ (10 : ℝ) ^ 37 * (H : ℝ) ^ ((133 : ℝ) / 10) := by
    have hQm_pos : (0 : ℝ) < (Q3tRat m : ℝ) := by
      unfold Q3tRat; exact_mod_cast mul_pos (Q03tRat_pos _) (pow_pos QBaseRat_pos _)
    have h1 := mul_le_mul_of_nonneg_left h1le (show 0 ≤ 2 * (Q3tRat m : ℝ) by positivity)
    rw [mul_one, hsplit, ← mul_assoc] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right (inhom_envelope_bound hm_ge1) (by positivity))
  have hfinal : (1 : ℝ) ≤ ((10 : ℝ) ^ 37 * (H : ℝ) ^ ((133 : ℝ) / 10)) * |L| := by
    have h2QL : (1 : ℝ) ≤ (2 * (Q3tRat m : ℝ)) * |L| := by linarith
    exact le_trans h2QL (mul_le_mul_of_nonneg_right hQm_le (abs_nonneg _))
  have hprod_eq : (10 : ℝ) ^ (-37 : ℤ) * (H : ℝ) ^ (-(133 / 10 : ℝ)) *
      ((10 : ℝ) ^ 37 * (H : ℝ) ^ ((133 : ℝ) / 10)) = 1 := by
    have h10 : (10 : ℝ) ^ (-37 : ℤ) * (10 : ℝ) ^ (37 : ℕ) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    have hH1 : (H : ℝ) ^ (-(133 / 10 : ℝ)) * (H : ℝ) ^ ((133 : ℝ) / 10) = 1 := by
      rw [← Real.rpow_add hH_pos]; norm_num
    calc (10 : ℝ) ^ (-37 : ℤ) * (H : ℝ) ^ (-(133 / 10 : ℝ)) *
          ((10 : ℝ) ^ 37 * (H : ℝ) ^ ((133 : ℝ) / 10))
        = ((10 : ℝ) ^ (-37 : ℤ) * (10 : ℝ) ^ (37 : ℕ)) *
          ((H : ℝ) ^ (-(133 / 10 : ℝ)) * (H : ℝ) ^ ((133 : ℝ) / 10)) := by ring
      _ = 1 * 1 := by rw [h10, hH1]
      _ = 1 := by ring
  have hmul := mul_le_mul_of_nonneg_left hfinal (by positivity :
    0 ≤ (10 : ℝ) ^ (-37 : ℤ) * (H : ℝ) ^ (-(133 / 10 : ℝ)))
  rw [mul_one, ← mul_assoc, hprod_eq, one_mul] at hmul
  exact hmul

end LinearFormMeasures

/-!
## 5. Collatz Consequences (Parameterized by `hLcm`): `RhinLogBoundNat`, Level-3 `False`, Period & `|2^S - 3^k|`
-/

section CollatzConsequences

/-- Helper: `50-digit` real Farey push specialized for a rational-bound upper hypothesis
`(S : ℝ) * log 2 - (k : ℝ) * log 3 ≤ B`. -/
private theorem farey_push_of_bound {p₀ q₀ p₁ q₁ c k S : ℕ} {B : ℝ}
    (hq0 : 0 < q₀) (hp1 : 0 < p₁) (hk : 0 < k)
    (hunimod : p₁ * q₀ = p₀ * q₁ + 1)
    (hlow_nat : p₀ * log2NumHi ≤ q₀ * log3NumLo)
    (hgap_nat : q₁ * log3NumHi + c ≤ p₁ * log2NumLo)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hle : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≤ B)
    (hdom : (q₁ : ℝ) * B ≤ (k : ℝ) * ((c : ℝ) / (10 : ℝ) ^ 50)) :
    q₁ + q₀ ≤ k := by
  have h10 : (0 : ℝ) < (10 : ℝ) ^ 50 := by positivity
  have hlow : (p₀ : ℝ) * Real.log 2 < (q₀ : ℝ) * Real.log 3 := by
    have h2 := log2_lt_hi
    have h3 := log3_gt_lo
    have hnat : ((p₀ * log2NumHi : ℕ) : ℝ) ≤ ((q₀ * log3NumLo : ℕ) : ℝ) := Nat.cast_le.mpr hlow_nat
    push_cast at hnat
    have hq0R : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq0
    have hp0_le : (p₀ : ℝ) * Real.log 2 ≤ (p₀ : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ 50) :=
      mul_le_mul_of_nonneg_left (le_of_lt h2) (Nat.cast_nonneg p₀)
    have hq0_lt : (q₀ : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ 50) < (q₀ : ℝ) * Real.log 3 :=
      mul_lt_mul_of_pos_left h3 hq0R
    have hmid : (p₀ : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ 50) ≤ (q₀ : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ 50) := by
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right h10]; linarith
    linarith
  have hgap : (c : ℝ) / (10 : ℝ) ^ 50 < (p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3 := by
    have h2 := log2_gt_lo
    have h3 := log3_lt_hi
    have hnat : ((q₁ * log3NumHi + c : ℕ) : ℝ) ≤ ((p₁ * log2NumLo : ℕ) : ℝ) := Nat.cast_le.mpr hgap_nat
    push_cast at hnat
    have hp1R : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr hp1
    have hp1_lt : (p₁ : ℝ) * ((log2NumLo : ℝ) / (10 : ℝ) ^ 50) < (p₁ : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_left h2 hp1R
    have hq1_le : (q₁ : ℝ) * Real.log 3 ≤ (q₁ : ℝ) * ((log3NumHi : ℝ) / (10 : ℝ) ^ 50) :=
      mul_le_mul_of_nonneg_left (le_of_lt h3) (Nat.cast_nonneg q₁)
    have hmid : (c : ℝ) / (10 : ℝ) ^ 50 ≤
        (p₁ : ℝ) * ((log2NumLo : ℝ) / (10 : ℝ) ^ 50) - (q₁ : ℝ) * ((log3NumHi : ℝ) / (10 : ℝ) ^ 50) := by
      rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_le_div_iff_of_pos_right h10]; linarith
    linarith
  have hbound : (q₁ : ℝ) * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) <
      (k : ℝ) * ((p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3) := by
    have h1 := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg q₁)
    have h2 := mul_lt_mul_of_pos_left hgap (Nat.cast_pos.mpr hk)
    linarith
  exact (real_farey_sandwich_step hunimod hlow hk hpos hbound).2.1

/-- **Theorem 3a (Verbatim Discharge of `RhinLogBoundNat`, Parameterized by `hLcm`)**. -/
theorem rhinLogBoundNat_of_lcm
    (hLcm : ∀ N : ℕ, 1 ≤ N → (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((108 / 100 : ℝ) * N)) :
    RhinLogBoundNat := by
  apply rhinLogBoundNat_of_real
  intro m S hm hpow
  have hpos : 0 < (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
    have hpowR : (3 : ℝ) ^ m < (2 : ℝ) ^ S := by exact_mod_cast hpow
    have hlog := Real.log_lt_log (by positivity) hpowR
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith
  have hS1 : 1 ≤ S := by
    by_contra h0
    have hS0 : S = 0 := by omega
    rw [hS0, pow_zero] at hpow
    have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
    omega
  by_cases hbig : 6 * 10 ^ 14 ≤ m
  · -- Analytic bound: 10^(-13) * m^(-133/10) > 1 / (500 * m^14) for m ≥ 6 * 10^14!
    have hrhin := rhin_linear_form_log2_log3_of_lcm hLcm m S (by omega) hS1
    rw [abs_of_pos hpos] at hrhin
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hdom : (1 : ℝ) / (500 * (m : ℝ) ^ 14) < (10 : ℝ) ^ (-13 : ℤ) * (m : ℝ) ^ (-(133 / 10 : ℝ)) := by
      -- Multiply both sides by 500 * 10^13 * m^14 > 0: need 10^13 < 500 * m^(7/10), i.e., (2 * 10^10)^10 < m^7!
      have hpow7 : ((2 * 10 ^ 10 : ℝ)) ^ 10 < (m : ℝ) ^ 7 := by
        have hmR : (6 * 10 ^ 14 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hbig
        have h1 : ((2 * 10 ^ 10 : ℝ)) ^ 10 < (6 * 10 ^ 14 : ℝ) ^ 7 := by norm_num
        have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6 * 10 ^ 14) hmR 7
        linarith
      have hm710 : (2 * 10 ^ 10 : ℝ) < (m : ℝ) ^ ((7 : ℝ) / 10) := by
        by_contra hle
        push Not at hle
        have h10 := pow_le_pow_left₀ (by positivity) hle 10
        rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul (le_of_lt hm_pos),
            show ((7 : ℝ) / 10) * (10 : ℕ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h10
        linarith
      have hfactor : (m : ℝ) ^ (-(133 / 10 : ℝ)) * (m : ℝ) ^ (14 : ℕ) = (m : ℝ) ^ ((7 : ℝ) / 10) := by
        rw [← Real.rpow_natCast (m : ℝ) 14, ← Real.rpow_add hm_pos]
        congr 1; norm_num
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 500 * (m : ℝ) ^ 14)]
      have hrew : (10 : ℝ) ^ (-13 : ℤ) * (m : ℝ) ^ (-(133 / 10 : ℝ)) * (500 * (m : ℝ) ^ 14) =
          (500 * (10 : ℝ) ^ (-13 : ℤ)) * ((m : ℝ) ^ (-(133 / 10 : ℝ)) * (m : ℝ) ^ (14 : ℕ)) := by ring
      rw [hrew, hfactor]
      have h500 : (500 * (10 : ℝ) ^ (-13 : ℤ)) * (2 * 10 ^ 10 : ℝ) = 1 := by norm_num
      nlinarith
    linarith
  · -- Small/medium m < 6 * 10^14: 2 Farey steps (#7 → 359, #41 → 1.279 * 10^20)!
    push Not at hbig
    by_contra hle
    push Not at hle
    have h359 : 359 ≤ m := by
      have hdom : (306 : ℝ) * (1 / (500 * (m : ℝ) ^ 14)) ≤
          (m : ℝ) * ((102223913190950041253640892276989448545447095975 : ℝ) / (10 : ℝ) ^ 50) := by
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hm15 : (2 : ℝ) ^ 15 ≤ (m : ℝ) ^ 15 := pow_le_pow_left₀ (by norm_num) hm2 15
        rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 500 * (m : ℝ) ^ 14)]
        have hrhs : (m : ℝ) * ((102223913190950041253640892276989448545447095975 : ℝ) / (10 : ℝ) ^ 50) *
            (500 * (m : ℝ) ^ 14) =
            (500 * (102223913190950041253640892276989448545447095975 : ℝ) / (10 : ℝ) ^ 50) * (m : ℝ) ^ 15 := by ring
        rw [hrhs]
        nlinarith
      exact farey_push_of_bound
        (p₀ := 84) (q₀ := 53) (p₁ := 485) (q₁ := 306)
        (c := 102223913190950041253640892276989448545447095975)
        (by decide) (by decide) (by omega) (by decide)
        (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
        hpos hle hdom
    have h1e20 : 127940101513462006853 ≤ m := by
      have hdom : (77692117359936589403 : ℝ) * (1 / (500 * (m : ℝ) ^ 14)) ≤
          (m : ℝ) * ((340443909737773975701191925825 : ℝ) / (10 : ℝ) ^ 50) := by
        have hm359 : (359 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h359
        have hm15 : (359 : ℝ) ^ 15 ≤ (m : ℝ) ^ 15 := pow_le_pow_left₀ (by norm_num) hm359 15
        rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 500 * (m : ℝ) ^ 14)]
        have hrhs : (m : ℝ) * ((340443909737773975701191925825 : ℝ) / (10 : ℝ) ^ 50) *
            (500 * (m : ℝ) ^ 14) =
            (500 * (340443909737773975701191925825 : ℝ) / (10 : ℝ) ^ 50) * (m : ℝ) ^ 15 := by ring
        rw [hrhs]
        nlinarith
      exact farey_push_of_bound
        (p₀ := 79641170620168673833) (q₀ := 50247984153525417450)
        (p₁ := 123139092617126647266) (q₁ := 77692117359936589403)
        (c := 340443909737773975701191925825)
        (by decide) (by decide) (by omega) (by decide)
        (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
        hpos hle hdom
    omega

/-- **Theorem 3b (Effective Polynomial `2^S - 3^k` Lower Bound, Parameterized by `hLcm`)**. -/
theorem two_pow_sub_three_pow_poly_lower_of_lcm
    (hLcm : ∀ N : ℕ, 1 ≤ N → (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((108 / 100 : ℝ) * N))
    (k S : ℕ) (hk : 1 ≤ k) (hpow : 3 ^ k < 2 ^ S) :
    (10 : ℝ) ^ (-13 : ℤ) * (3 : ℝ) ^ k * (k : ℝ) ^ (-(133 / 10 : ℝ)) < (2 : ℝ) ^ S - (3 : ℝ) ^ k := by
  have hS1 : 1 ≤ S := by
    by_contra h0
    have hS0 : S = 0 := by omega
    rw [hS0, pow_zero] at hpow
    have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
    omega
  set u := (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3
  have hu_pos : 0 < u := by
    have hpowR : (3 : ℝ) ^ k < (2 : ℝ) ^ S := by exact_mod_cast hpow
    have hlog := Real.log_lt_log (by positivity) hpowR
    rw [Real.log_pow, Real.log_pow] at hlog
    dsimp only [u]; linarith
  have hrhin := rhin_linear_form_log2_log3_of_lcm hLcm k S hk hS1
  rw [abs_of_pos hu_pos] at hrhin
  have hexp_eq : Real.exp u = (2 : ℝ) ^ S / (3 : ℝ) ^ k := by
    dsimp only [u]
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have hexp_gt : 1 + u < Real.exp u := by
    have := Real.add_one_lt_exp (ne_of_gt hu_pos); linarith
  rw [hexp_eq, lt_div_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ k)] at hexp_gt
  have h1 : (3 : ℝ) ^ k * u < (2 : ℝ) ^ S - (3 : ℝ) ^ k := by linarith
  have h2 : (10 : ℝ) ^ (-13 : ℤ) * (3 : ℝ) ^ k * (k : ℝ) ^ (-(133 / 10 : ℝ)) ≤ (3 : ℝ) ^ k * u := by
    have := mul_le_mul_of_nonneg_left hrhin (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ k)
    linarith
  linarith

/-- Helper: minimal-period reduction so `no_nontrivial_cycle_amplitude_le_202` needs NO primitivity hypothesis! -/
private theorem exists_primitive_period_same_min_max {n₀ k : ℕ} (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    ∃ k', 0 < k' ∧ syracuseIter k' n₀ = n₀ ∧
      (∀ i < k', ∀ j < k', syracuseIter i n₀ = syracuseIter j n₀ → i = j) ∧
      syrCycleMin n₀ k' = syrCycleMin n₀ k ∧ syrCycleMax n₀ k' = syrCycleMax n₀ k := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ syracuseIter m n₀ = n₀ := ⟨k, hk, hcyc⟩
  set k' := Nat.find hex
  have hk'_spec := Nat.find_spec hex
  have hk'_pos : 0 < k' := hk'_spec.1
  have hk'_cyc : syracuseIter k' n₀ = n₀ := hk'_spec.2
  have hiter_add : ∀ a b : ℕ, syracuseIter (a + b) n₀ = syracuseIter a (syracuseIter b n₀) := by
    intro a b
    induction a with
    | zero => simp [syracuseIter]
    | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 by omega]
      simp only [syracuseIter, Function.iterate_succ_apply'] at ih ⊢
      rw [ih]
  have hiter_mod : ∀ j : ℕ, syracuseIter j n₀ = syracuseIter (j % k') n₀ := by
    intro j
    have hdiv : ∀ q r : ℕ, syracuseIter (q * k' + r) n₀ = syracuseIter r n₀ := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        rw [show (q + 1) * k' + r = (q * k' + r) + k' by ring, hiter_add, hk'_cyc, ih]
    conv_lhs => rw [← Nat.div_add_mod j k', mul_comm]
    exact hdiv (j / k') (j % k')
  have hprim : ∀ i < k', ∀ j < k', syracuseIter i n₀ = syracuseIter j n₀ → i = j := by
    intro i hi j hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi heq.symm (Ne.symm hne) (by omega)
    -- Then syracuseIter (j - i) n₀ = n₀? Careful: syracuseIter is injective on the cycle!
    -- From syracuseIter (k' - j + i) n₀ = syracuseIter (k' - j) (syracuseIter i n₀)
    -- = syracuseIter (k' - j) (syracuseIter j n₀) = syracuseIter k' n₀ = n₀, with 0 < k' - j + i < k'!
    have hsmall : syracuseIter (k' - j + i) n₀ = n₀ := by
      rw [hiter_add, heq, ← hiter_add, Nat.sub_add_cancel (le_of_lt hj), hk'_cyc]
    have hlt_k' : k' - j + i < k' := by omega
    have hpos_m : 0 < k' - j + i := by omega
    exact Nat.find_min hex hlt_k' ⟨hpos_m, hsmall⟩
  have himg : ((Finset.range k').image (fun j => syracuseIter j n₀)) =
      ((Finset.range k).image (fun j => syracuseIter j n₀)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hk'_le : k' ≤ k := Nat.find_min' hex ⟨hk, hcyc⟩
      exact ⟨j, lt_of_lt_of_le hj hk'_le, rfl⟩
    · rintro ⟨j, _, rfl⟩
      exact ⟨j % k', Nat.mod_lt j hk'_pos, (hiter_mod j).symm⟩
  refine ⟨k', hk'_pos, hk'_cyc, hprim, ?_, ?_⟩
  · unfold syrCycleMin; simp only [hk'_pos, hk, ↓reduceDIte, himg]
  · unfold syrCycleMax; simp only [hk'_pos, hk, ↓reduceDIte, himg]

/-- Helper: elementary bound `Real.log (107 / 100) / Real.log 3 < 31 / 500` via `Log23CF.log_div_lt_atanhPoly_add_tail`. -/
private theorem level3_eta_lt_31_div_500 :
    Real.log ((107 : ℝ) / 100) / Real.log 3 < 31 / 500 := by
  have hlog107 : Real.log ((107 : ℝ) / 100) < 68 / 1000 := by
    have h := log_div_lt_atanhPoly_add_tail 1 (x := (7 : ℝ) / 207) (by norm_num) (by norm_num)
    have harg : (1 + (7 : ℝ) / 207) / (1 - (7 : ℝ) / 207) = (107 : ℝ) / 100 := by norm_num
    rw [harg] at h
    unfold atanhPoly at h
    simp only [Finset.sum_range_one] at h
    norm_num at h
    linarith
  have hlog3 : (10986 / 10000 : ℝ) < Real.log 3 := by
    have h := log3_gt_lo; unfold log3NumLo at h; linarith
  rw [div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
  linarith

/-- **Theorem 4 (Complete Unconditional-on-`hLcm` `False` Strictly Above Amplitude 2 — Level-3 `n_max ≤ 2.02 * n_min`)**:
NO nontrivial positive odd Syracuse cycle (arbitrary period `k`, arbitrary wave count `m`, no primitivity needed!)
satisfies `50 * syrCycleMax n₀ k ≤ 101 * syrCycleMin n₀ k`! -/
theorem no_nontrivial_cycle_amplitude_le_202_of_lcm
    (hLcm : ∀ N : ℕ, 1 ≤ N → (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((108 / 100 : ℝ) * N))
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hamp : 50 * syrCycleMax n₀ k ≤ 101 * syrCycleMin n₀ k) : False := by
  -- Pass to minimal primitive period k' with identical syrCycleMin & syrCycleMax
  rcases exists_primitive_period_same_min_max hk hcyc with
    ⟨k', hk', hcyc', hprim', hmin_eq, hmax_eq⟩
  rw [← hmin_eq, ← hmax_eq] at hamp
  clear hk hcyc hmin_eq hmax_eq k
  set nmin := syrCycleMin n₀ k'
  set S := syracuseExpSum k' n₀
  -- 1. Lower bound k' ≥ 2966 from DeepCycleBound
  have hk2966 : 2966 ≤ k' := (nontrivial_cycle_length_ge_2966 hn hodd hk' hcyc').2.1
  -- 2. Level-3 subshift bound: k' ≤ 70 * nmin ^ η ≤ 70 * nmin ^ (31/500), hence k'^500 ≤ 70^500 * nmin^31!
  have hL3 := syracuse_cycle_level3_subshift_period_le hn hodd hk' hcyc' hprim' hamp
  have hnmin_gt1 : 1 < nmin := by
    rcases exists_syrCycleMin hk' (n₀ := n₀) with ⟨j, hj_lt, hj⟩
    have hn_iter : 1 < syracuseIter j n₀ := by
      -- Every element on a nontrivial odd cycle is > 1
      by_contra hle
      have hodd_j := syracuseIter_odd hodd j
      have hpos_j : 0 < syracuseIter j n₀ := by
        rcases hodd_j with ⟨m, hm⟩; omega
      have h1 : syracuseIter j n₀ = 1 := by omega
      have h1_fix : ∀ r : ℕ, syracuseIter r 1 = 1 := by
        intro r
        induction r with
        | zero => rfl
        | succ r ih => simp only [syracuseIter, Function.iterate_succ_apply'] at ih ⊢; rw [ih]; rfl
      have hiter_add : ∀ a b : ℕ, syracuseIter (a + b) n₀ = syracuseIter a (syracuseIter b n₀) := by
        intro a b
        induction a with
        | zero => simp [syracuseIter]
        | succ a ih =>
          rw [show a + 1 + b = (a + b) + 1 by omega]
          simp only [syracuseIter, Function.iterate_succ_apply'] at ih ⊢; rw [ih]
      have hne_1 : syracuseIter k' n₀ = 1 := by
        rw [show k' = (k' - j) + j by omega, hiter_add, h1, h1_fix]
      omega
    dsimp only [nmin]; omega
  -- Cleanly grab j < k' for hnmin_gt1:
  have hnmin_posR : (1 : ℝ) ≤ (nmin : ℝ) := by exact_mod_cast le_of_lt hnmin_gt1
  have hL3_31 : (k' : ℝ) ≤ 70 * (nmin : ℝ) ^ ((31 : ℝ) / 500) := by
    have hmono := Real.rpow_le_rpow_of_exponent_le hnmin_posR (le_of_lt level3_eta_lt_31_div_500)
    nlinarith
  have hk500 : (k' : ℝ) ^ 500 ≤ (70 : ℝ) ^ 500 * (nmin : ℝ) ^ 31 := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg k') hL3_31 500
    rw [mul_pow, ← Real.rpow_natCast ((nmin : ℝ) ^ ((31 : ℝ) / 500)) 500,
        ← Real.rpow_mul (by positivity),
        show ((31 : ℝ) / 500) * (500 : ℕ) = ((31 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow
    exact hpow
  -- 3. Log gap: 0 < S log 2 - k' log 3 < k' / (3 * nmin)
  have hpow : 3 ^ k' < 2 ^ S := syracuse_cycle_pow_lt hk' hcyc'
  have hS1 : 1 ≤ S := by
    by_contra h0
    have hS0 : S = 0 := by omega
    rw [hS0, pow_zero] at hpow
    have : 1 ≤ 3 ^ k' := Nat.one_le_pow k' 3 (by norm_num)
    omega
  have hgap_pos : 0 < (S : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3 := by
    have hpowR : (3 : ℝ) ^ k' < (2 : ℝ) ^ S := by exact_mod_cast hpow
    have hlog := Real.log_lt_log (by positivity) hpowR
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith
  have hgap_lt : (S : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3 < (k' : ℝ) / (3 * (nmin : ℝ)) :=
    syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk' hcyc'
  -- Helper: from k0 ≤ k', derive a concrete upper bound B on S log 2 - k' log 3:
  -- (S log 2 - k' log 3)^31 < (k'^31) / (3^31 * nmin^31) ≤ (70^500 / 3^31) / k'^469 ≤ (70^500 / 3^31) / k0^469!
  have hgap_pow31 : ((S : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3) ^ 31 * (3 : ℝ) ^ 31 * (k' : ℝ) ^ 469 <
      (70 : ℝ) ^ 500 := by
    have h1 := pow_lt_pow_left₀ hgap_lt (le_of_lt hgap_pos) (by norm_num : 31 ≠ 0)
    rw [div_pow, mul_pow] at h1
    have h2 : ((S : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3) ^ 31 * ((3 : ℝ) ^ 31 * (nmin : ℝ) ^ 31) <
        (k' : ℝ) ^ 31 := (lt_div_iff₀ (by positivity)).mp h1
    have hnn : 0 ≤ ((S : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3) ^ 31 * (3 : ℝ) ^ 31 :=
      mul_nonneg (pow_nonneg (le_of_lt hgap_pos) 31) (pow_nonneg (by norm_num) 31)
    have h70pos : (0 : ℝ) < (70 : ℝ) ^ 500 := pow_pos (by norm_num) 500
    have h5 : ((S : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3) ^ 31 * (3 : ℝ) ^ 31 * (k' : ℝ) ^ 469 * (k' : ℝ) ^ 31 <
        (70 : ℝ) ^ 500 * (k' : ℝ) ^ 31 := by
      set B70 : ℝ := (70 : ℝ) ^ 500
      have hpow500 : (k' : ℝ) ^ 469 * (k' : ℝ) ^ 31 = (k' : ℝ) ^ 500 := by
        rw [← pow_add]
      calc ((S : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3) ^ 31 * (3 : ℝ) ^ 31 * (k' : ℝ) ^ 469 * (k' : ℝ) ^ 31
          = (((S : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3) ^ 31 * (3 : ℝ) ^ 31) * (k' : ℝ) ^ 500 := by
              rw [mul_assoc, hpow500]
        _ ≤ (((S : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3) ^ 31 * (3 : ℝ) ^ 31) *
              (B70 * (nmin : ℝ) ^ 31) := mul_le_mul_of_nonneg_left hk500 hnn
        _ = B70 * (((S : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3) ^ 31 *
              ((3 : ℝ) ^ 31 * (nmin : ℝ) ^ 31)) := by
              rw [mul_left_comm, ← mul_assoc, mul_assoc B70, mul_assoc _ ((3 : ℝ) ^ 31)]
        _ < B70 * (k' : ℝ) ^ 31 := mul_lt_mul_of_pos_left h2 h70pos
    exact lt_of_mul_lt_mul_right h5 (pow_nonneg (Nat.cast_nonneg k') 31)
  -- 4. Step 1 Farey push (conv #25): k' ≥ 2966 → k' ≥ 6,162,414,764,360!
  have hk_6e12 : 6162414764360 ≤ k' := by
    have hub1 : (S : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3 ≤ (10 : ℝ) ^ (-23 : ℤ) := by
      by_contra hgt
      push Not at hgt
      have hpow31 := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 31 ≠ 0)
      have hk469 : (2966 : ℝ) ^ 469 ≤ (k' : ℝ) ^ 469 :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk2966) 469
      have hnum : (70 : ℝ) ^ 500 ≤ ((10 : ℝ) ^ (-23 : ℤ)) ^ 31 * (3 : ℝ) ^ 31 * (2966 : ℝ) ^ 469 := by
        have hnat : ((70 ^ 5 : ℕ) ^ 100) * (10 ^ 113 * (10 ^ 10) ^ 60) ≤
            3 ^ 31 * (2966 ^ 69 * (2966 ^ 2) ^ 200) := Nat.le_of_ble_eq_true rfl
        have hR : (((70 ^ 5 : ℕ) ^ 100 * (10 ^ 113 * (10 ^ 10) ^ 60) : ℕ) : ℝ) ≤
            ((3 ^ 31 * (2966 ^ 69 * (2966 ^ 2) ^ 200) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
        have h70 : ((70 : ℝ) ^ 5) ^ 100 = (70 : ℝ) ^ 500 := by rw [← pow_mul]
        have h10 : (10 : ℝ) ^ 113 * ((10 : ℝ) ^ 10) ^ 60 = (10 : ℝ) ^ 713 := by
          rw [← pow_mul, ← pow_add]
        have h2966 : (2966 : ℝ) ^ 69 * ((2966 : ℝ) ^ 2) ^ 200 = (2966 : ℝ) ^ 469 := by
          rw [← pow_mul, ← pow_add]
        rw [h70, h10, h2966] at hR
        have hpow_z : ((10 : ℝ) ^ (-23 : ℤ)) ^ 31 = (1 : ℝ) / (10 : ℝ) ^ 713 := by
          rw [← zpow_natCast, ← zpow_mul, show (-23 : ℤ) * ((31 : ℕ) : ℤ) = -((713 : ℕ) : ℤ) by omega,
              zpow_neg, zpow_natCast, one_div]
        rw [hpow_z,
            show (1 : ℝ) / (10 : ℝ) ^ 713 * (3 : ℝ) ^ 31 * (2966 : ℝ) ^ 469 =
              ((3 : ℝ) ^ 31 * (2966 : ℝ) ^ 469) / (10 : ℝ) ^ 713 by
              rw [mul_assoc, one_div, inv_mul_eq_div],
            le_div_iff₀ (pow_pos (by norm_num) 713)]
        exact hR
      have hmul1 : ((10 : ℝ) ^ (-23 : ℤ)) ^ 31 * (3 : ℝ) ^ 31 * (2966 : ℝ) ^ 469 <
          ((S : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3) ^ 31 * (3 : ℝ) ^ 31 * (k' : ℝ) ^ 469 := by
        have ha : ((10 : ℝ) ^ (-23 : ℤ)) ^ 31 * (3 : ℝ) ^ 31 <
            ((S : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3) ^ 31 * (3 : ℝ) ^ 31 :=
          mul_lt_mul_of_pos_right hpow31 (pow_pos (by norm_num) 31)
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_right ha (pow_pos (by norm_num) 469))
          (mul_le_mul_of_nonneg_left hk469 (mul_nonneg (pow_nonneg (le_of_lt hgap_pos) 31) (pow_nonneg (by norm_num) 31)))
      exact not_lt_of_ge hnum (lt_trans hmul1 hgap_pow31)
    have hdom1 : (5409303924479 : ℝ) * (10 : ℝ) ^ (-23 : ℤ) ≤
        (k' : ℝ) * ((6592877667006762669092317652301180850 : ℝ) / (10 : ℝ) ^ 50) := by
      have hkR : (2966 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk2966
      have hnum : (5409303924479 : ℝ) * (10 : ℝ) ^ (-23 : ℤ) ≤
          (2966 : ℝ) * ((6592877667006762669092317652301180850 : ℝ) / (10 : ℝ) ^ 50) := by norm_num
      nlinarith
    exact farey_push_of_bound
      (p₀ := 1193652440098) (q₀ := 753110839881)
      (p₁ := 8573543875303) (q₁ := 5409303924479)
      (c := 6592877667006762669092317652301180850)
      (by decide) (by decide) hk' (by decide)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      hgap_pos hub1 hdom1
  -- 5. Step 2 Farey push via ALREADY-PROVED Log23CF.cf_step_to_3e24: k' ≥ 6.16e12 → k' ≥ 3.473e24!
  have hk_3e24 : 3473229337418774934657366 ≤ k' := by
    apply cf_step_to_3e24 (by omega : 16266 ≤ k') hgap_pos
    by_contra hgt
    push Not at hgt
    have hinv : (1 : ℝ) / (2 : ℝ) ^ 149 < (S : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3 := by
      rw [div_lt_iff₀ (pow_pos (by norm_num) 149)]; linarith
    have hpow31 := pow_lt_pow_left₀ hinv (div_nonneg (by norm_num) (pow_nonneg (by norm_num) 149)) (by norm_num : 31 ≠ 0)
    have hk469 : ((10 : ℝ) ^ 12) ^ 469 ≤ (k' : ℝ) ^ 469 :=
      pow_le_pow_left₀ (pow_nonneg (by norm_num) 12) (by exact_mod_cast (show 10 ^ 12 ≤ k' by omega)) 469
    have hnum : (70 : ℝ) ^ 500 ≤ ((1 : ℝ) / (2 : ℝ) ^ 149) ^ 31 * (3 : ℝ) ^ 31 * ((10 : ℝ) ^ 12) ^ 469 := by
      have h70 : (70 : ℝ) ^ 500 ≤ (10 : ℝ) ^ 1000 := by
        calc (70 : ℝ) ^ 500 ≤ ((10 : ℝ) ^ 2) ^ 500 := pow_le_pow_left₀ (by norm_num) (by norm_num) 500
          _ = (10 : ℝ) ^ 1000 := by rw [← pow_mul]
      have h2 : (2 : ℝ) ^ 4619 ≤ (10 : ℝ) ^ 2000 := by
        calc (2 : ℝ) ^ 4619 ≤ (2 : ℝ) ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ = ((2 : ℝ) ^ 5) ^ 1000 := by rw [← pow_mul]
          _ ≤ ((10 : ℝ) ^ 2) ^ 1000 := pow_le_pow_left₀ (by norm_num) (by norm_num) 1000
          _ = (10 : ℝ) ^ 2000 := by rw [← pow_mul]
      have h10 : (10 : ℝ) ^ 3000 ≤ ((10 : ℝ) ^ 12) ^ 469 := by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      rw [div_pow, one_pow, ← pow_mul, show 149 * 31 = 4619 by omega,
          show (1 : ℝ) / (2 : ℝ) ^ 4619 * (3 : ℝ) ^ 31 * ((10 : ℝ) ^ 12) ^ 469 =
            ((3 : ℝ) ^ 31 * ((10 : ℝ) ^ 12) ^ 469) / (2 : ℝ) ^ 4619 by
            rw [mul_assoc, one_div, inv_mul_eq_div],
          le_div_iff₀ (pow_pos (by norm_num) 4619)]
      have h3ge : (1 : ℝ) ≤ (3 : ℝ) ^ 31 := one_le_pow₀ (by norm_num)
      calc (70 : ℝ) ^ 500 * (2 : ℝ) ^ 4619 ≤ (10 : ℝ) ^ 1000 * (10 : ℝ) ^ 2000 :=
            mul_le_mul h70 h2 (pow_nonneg (by norm_num) 4619) (pow_nonneg (by norm_num) 1000)
        _ = (10 : ℝ) ^ 3000 := by rw [← pow_add]
        _ ≤ 1 * ((10 : ℝ) ^ 12) ^ 469 := by rw [one_mul]; exact h10
        _ ≤ (3 : ℝ) ^ 31 * ((10 : ℝ) ^ 12) ^ 469 :=
            mul_le_mul_of_nonneg_right h3ge (pow_nonneg (pow_nonneg (by norm_num) 12) 469)
    have hmul1 : ((1 : ℝ) / (2 : ℝ) ^ 149) ^ 31 * (3 : ℝ) ^ 31 * ((10 : ℝ) ^ 12) ^ 469 <
        ((S : ℝ) * Real.log 2 - (k' : ℝ) * Real.log 3) ^ 31 * (3 : ℝ) ^ 31 * (k' : ℝ) ^ 469 := by
      have ha := mul_lt_mul_of_pos_right hpow31 (pow_pos (by norm_num : (0 : ℝ) < 3) 31)
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right ha (pow_pos (pow_pos (by norm_num) 12) 469))
        (mul_le_mul_of_nonneg_left hk469 (mul_nonneg (pow_nonneg (le_of_lt hgap_pos) 31) (pow_nonneg (by norm_num) 31)))
    exact not_lt_of_ge hnum (lt_trans hmul1 hgap_pow31)
  -- 6. Contradiction with Theorem 1 (pure integer powers: 3^310 * k'^567 < 70^5000 * 10^4030)!
  have hrhin := rhin_linear_form_log2_log3_of_lcm hLcm k' S (by omega) hS1
  rw [abs_of_pos hgap_pos] at hrhin
  have hlt_comb : (10 : ℝ) ^ (-13 : ℤ) * (k' : ℝ) ^ (-(133 / 10 : ℝ)) < (k' : ℝ) / (3 * (nmin : ℝ)) :=
    lt_of_le_of_lt hrhin hgap_lt
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast hk'
  have h3nmin : 3 * (nmin : ℝ) < (10 : ℝ) ^ 13 * (k' : ℝ) ^ ((143 : ℝ) / 10) := by
    rw [lt_div_iff₀ (by positivity)] at hlt_comb
    have hmul := mul_lt_mul_of_pos_right hlt_comb (by positivity : (0 : ℝ) < (10 : ℝ) ^ 13 * (k' : ℝ) ^ ((133 : ℝ) / 10))
    have hlhs : (10 : ℝ) ^ (-13 : ℤ) * (k' : ℝ) ^ (-(133 / 10 : ℝ)) * (3 * (nmin : ℝ)) *
        ((10 : ℝ) ^ 13 * (k' : ℝ) ^ ((133 : ℝ) / 10)) = 3 * (nmin : ℝ) := by
      have h10 : (10 : ℝ) ^ (-13 : ℤ) * (10 : ℝ) ^ (13 : ℕ) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      have hk1 : (k' : ℝ) ^ (-(133 / 10 : ℝ)) * (k' : ℝ) ^ ((133 : ℝ) / 10) = 1 := by
        rw [← Real.rpow_add hk'_pos]; norm_num
      calc (10 : ℝ) ^ (-13 : ℤ) * (k' : ℝ) ^ (-(133 / 10 : ℝ)) * (3 * (nmin : ℝ)) *
            ((10 : ℝ) ^ 13 * (k' : ℝ) ^ ((133 : ℝ) / 10))
          = ((10 : ℝ) ^ (-13 : ℤ) * (10 : ℝ) ^ (13 : ℕ)) *
            ((k' : ℝ) ^ (-(133 / 10 : ℝ)) * (k' : ℝ) ^ ((133 : ℝ) / 10)) * (3 * (nmin : ℝ)) := by ring
        _ = 1 * 1 * (3 * (nmin : ℝ)) := by rw [h10, hk1]
        _ = 3 * (nmin : ℝ) := by ring
    have hrhs : (k' : ℝ) * ((10 : ℝ) ^ 13 * (k' : ℝ) ^ ((133 : ℝ) / 10)) =
        (10 : ℝ) ^ 13 * (k' : ℝ) ^ ((143 : ℝ) / 10) := by
      have h1 : (k' : ℝ) * (k' : ℝ) ^ ((133 : ℝ) / 10) = (k' : ℝ) ^ ((143 : ℝ) / 10) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (k' : ℝ)]
        rw [← Real.rpow_add hk'_pos]; congr 1; norm_num
      linarith
    linarith
  have h3nmin10 : (3 * (nmin : ℝ)) ^ 10 < (10 : ℝ) ^ 130 * (k' : ℝ) ^ 143 := by
    have hpow := pow_lt_pow_left₀ h3nmin (by positivity) (by norm_num : 10 ≠ 0)
    have hrhs : ((10 : ℝ) ^ 13 * (k' : ℝ) ^ ((143 : ℝ) / 10)) ^ 10 = (10 : ℝ) ^ 130 * (k' : ℝ) ^ 143 := by
      rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((k' : ℝ) ^ ((143 : ℝ) / 10)) 10,
          ← Real.rpow_mul (le_of_lt hk'_pos),
          show ((143 : ℝ) / 10) * (10 : ℕ) = ((143 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rwa [hrhs] at hpow
  -- Combine hk500^10 and h3nmin10^31: 3^310 * k'^5000 < 70^5000 * 10^4030 * k'^4433!
  have hcomb : (3 : ℝ) ^ 310 * (k' : ℝ) ^ 5000 < (70 : ℝ) ^ 5000 * (10 : ℝ) ^ 4030 * (k' : ℝ) ^ 4433 := by
    have h10 := pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg k') 500) hk500 10
    have h10L : ((k' : ℝ) ^ 500) ^ 10 = (k' : ℝ) ^ 5000 := by rw [← pow_mul]
    have h10R : ((70 : ℝ) ^ 500 * (nmin : ℝ) ^ 31) ^ 10 = (70 : ℝ) ^ 5000 * (nmin : ℝ) ^ 310 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [h10L, h10R] at h10
    have hB := pow_lt_pow_left₀ h3nmin10 (pow_nonneg (by positivity) 10) (by norm_num : 31 ≠ 0)
    have hBL : ((3 * (nmin : ℝ)) ^ 10) ^ 31 = (3 : ℝ) ^ 310 * (nmin : ℝ) ^ 310 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    have hBR : ((10 : ℝ) ^ 130 * (k' : ℝ) ^ 143) ^ 31 = (10 : ℝ) ^ 4030 * (k' : ℝ) ^ 4433 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [hBL, hBR] at hB
    calc (3 : ℝ) ^ 310 * (k' : ℝ) ^ 5000
        ≤ (3 : ℝ) ^ 310 * ((70 : ℝ) ^ 5000 * (nmin : ℝ) ^ 310) :=
          mul_le_mul_of_nonneg_left h10 (pow_nonneg (by norm_num) 310)
      _ = (70 : ℝ) ^ 5000 * ((3 : ℝ) ^ 310 * (nmin : ℝ) ^ 310) := mul_left_comm _ _ _
      _ < (70 : ℝ) ^ 5000 * ((10 : ℝ) ^ 4030 * (k' : ℝ) ^ 4433) :=
          mul_lt_mul_of_pos_left hB (pow_pos (by norm_num) 5000)
      _ = (70 : ℝ) ^ 5000 * (10 : ℝ) ^ 4030 * (k' : ℝ) ^ 4433 := (mul_assoc _ _ _).symm
  have hk567_lt : (3 : ℝ) ^ 310 * (k' : ℝ) ^ 567 < (70 : ℝ) ^ 5000 * (10 : ℝ) ^ 4030 := by
    have hrew : (3 : ℝ) ^ 310 * (k' : ℝ) ^ 5000 = ((3 : ℝ) ^ 310 * (k' : ℝ) ^ 567) * (k' : ℝ) ^ 4433 := by
      rw [mul_assoc, ← pow_add]
    rw [hrew] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (pow_nonneg (Nat.cast_nonneg k') 4433)
  have hge : (70 : ℝ) ^ 5000 * (10 : ℝ) ^ 4030 ≤ (3 : ℝ) ^ 310 * (k' : ℝ) ^ 567 := by
    have h70 : (70 : ℝ) ^ 5000 ≤ (10 : ℝ) ^ 9500 := by
      calc (70 : ℝ) ^ 5000 = ((70 : ℝ) ^ 10) ^ 500 := by rw [← pow_mul]
        _ ≤ ((10 : ℝ) ^ 19) ^ 500 := pow_le_pow_left₀ (pow_nonneg (by norm_num) 10) (by norm_num) 500
        _ = (10 : ℝ) ^ 9500 := by rw [← pow_mul]
    have hk24 : (10 : ℝ) ^ 13608 ≤ (k' : ℝ) ^ 567 := by
      have hk10 : (10 : ℝ) ^ 24 ≤ (k' : ℝ) := by
        exact_mod_cast (show 10 ^ 24 ≤ k' by omega)
      calc (10 : ℝ) ^ 13608 = ((10 : ℝ) ^ 24) ^ 567 := by rw [← pow_mul]
        _ ≤ (k' : ℝ) ^ 567 := pow_le_pow_left₀ (pow_nonneg (by norm_num) 24) hk10 567
    have h3ge : (1 : ℝ) ≤ (3 : ℝ) ^ 310 := one_le_pow₀ (by norm_num)
    calc (70 : ℝ) ^ 5000 * (10 : ℝ) ^ 4030 ≤ (10 : ℝ) ^ 9500 * (10 : ℝ) ^ 4030 :=
          mul_le_mul_of_nonneg_right h70 (pow_nonneg (by norm_num) 4030)
      _ = (10 : ℝ) ^ 13530 := by rw [← pow_add]
      _ ≤ (10 : ℝ) ^ 13608 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 1 * (10 : ℝ) ^ 13608 := (one_mul _).symm
      _ ≤ (3 : ℝ) ^ 310 * (k' : ℝ) ^ 567 :=
          mul_le_mul h3ge hk24 (pow_nonneg (by norm_num) 13608) (pow_nonneg (by norm_num) 310)
  exact not_lt_of_ge hge hk567_lt

/-- **Theorem 5 (Universal Polynomial Cycle-Period Lower Bound, Parameterized by `hLcm`)**:
EVERY nontrivial positive odd Syracuse cycle satisfies `(1 / 8) * n_min ^ (10 / 143) < k`! -/
theorem syracuse_cycle_period_poly_lower_of_lcm
    (hLcm : ∀ N : ℕ, 1 ≤ N → (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((108 / 100 : ℝ) * N))
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (1 / 8 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((10 : ℝ) / 143) < (k : ℝ) := by
  set S := syracuseExpSum k n₀
  set nmin := syrCycleMin n₀ k
  have hpow : 3 ^ k < 2 ^ S := syracuse_cycle_pow_lt hk hcyc
  have hS1 : 1 ≤ S := by
    by_contra h0
    have hS0 : S = 0 := by omega
    rw [hS0, pow_zero] at hpow
    have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
    omega
  have hgap_pos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    have hpowR : (3 : ℝ) ^ k < (2 : ℝ) ^ S := by exact_mod_cast hpow
    have hlog := Real.log_lt_log (by positivity) hpowR
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith
  have hgap_lt : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 < (k : ℝ) / (3 * (nmin : ℝ)) :=
    syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
  have hrhin := rhin_linear_form_log2_log3_of_lcm hLcm k S hk hS1
  rw [abs_of_pos hgap_pos] at hrhin
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hnmin_pos : (0 : ℝ) < (nmin : ℝ) := by
    rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j, _, hj⟩
    have hodd_j := syracuseIter_odd hodd j
    have hpos_j : 0 < syracuseIter j n₀ := by rcases hodd_j with ⟨m, hm⟩; omega
    dsimp only [nmin]; rw [← hj]; exact_mod_cast hpos_j
  have h3nmin : 3 * (nmin : ℝ) < (10 : ℝ) ^ 13 * (k : ℝ) ^ ((143 : ℝ) / 10) := by
    have hlt := lt_of_le_of_lt hrhin hgap_lt
    rw [lt_div_iff₀ (by positivity)] at hlt
    have hmul := mul_lt_mul_of_pos_right hlt (by positivity : (0 : ℝ) < (10 : ℝ) ^ 13 * (k : ℝ) ^ ((133 : ℝ) / 10))
    have hlhs : (10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(133 / 10 : ℝ)) * (3 * (nmin : ℝ)) *
        ((10 : ℝ) ^ 13 * (k : ℝ) ^ ((133 : ℝ) / 10)) = 3 * (nmin : ℝ) := by
      have h10 : (10 : ℝ) ^ (-13 : ℤ) * (10 : ℝ) ^ (13 : ℕ) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      have hk1 : (k : ℝ) ^ (-(133 / 10 : ℝ)) * (k : ℝ) ^ ((133 : ℝ) / 10) = 1 := by
        rw [← Real.rpow_add hk_pos]; norm_num
      calc (10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(133 / 10 : ℝ)) * (3 * (nmin : ℝ)) *
            ((10 : ℝ) ^ 13 * (k : ℝ) ^ ((133 : ℝ) / 10))
          = ((10 : ℝ) ^ (-13 : ℤ) * (10 : ℝ) ^ (13 : ℕ)) *
            ((k : ℝ) ^ (-(133 / 10 : ℝ)) * (k : ℝ) ^ ((133 : ℝ) / 10)) * (3 * (nmin : ℝ)) := by ring
        _ = 1 * 1 * (3 * (nmin : ℝ)) := by rw [h10, hk1]
        _ = 3 * (nmin : ℝ) := by ring
    have hrhs : (k : ℝ) * ((10 : ℝ) ^ 13 * (k : ℝ) ^ ((133 : ℝ) / 10)) =
        (10 : ℝ) ^ 13 * (k : ℝ) ^ ((143 : ℝ) / 10) := by
      have h1 : (k : ℝ) * (k : ℝ) ^ ((133 : ℝ) / 10) = (k : ℝ) ^ ((143 : ℝ) / 10) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (k : ℝ)]
        rw [← Real.rpow_add hk_pos]; congr 1; norm_num
      linarith
    linarith
  -- Raise both sides of (1/8) * nmin^(10/143) < k to the (143/10)-th power!
  -- Equivalently check (1/8)^143 * nmin^10 < k^143:
  -- From h3nmin^10: 3^10 * nmin^10 < 10^130 * k^143; and 10^130 < 3^10 * 8^143 (since 3^10 * 8^143 = 59049 * 2^429 ~ 10^133.9 >> 10^130!)!
  have h10 : (3 : ℝ) ^ 10 * (nmin : ℝ) ^ 10 < (10 : ℝ) ^ 130 * (k : ℝ) ^ 143 := by
    have hpow10 := pow_lt_pow_left₀ h3nmin (by positivity) (by norm_num : 10 ≠ 0)
    rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((k : ℝ) ^ ((143 : ℝ) / 10)) 10,
        ← Real.rpow_mul (le_of_lt hk_pos),
        show ((143 : ℝ) / 10) * (10 : ℕ) = ((143 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow10
    exact hpow10
  have hconst : (10 : ℝ) ^ 130 ≤ (3 : ℝ) ^ 10 * (8 : ℝ) ^ 143 := by norm_num
  have hpow143 : (nmin : ℝ) ^ 10 < (8 : ℝ) ^ 143 * (k : ℝ) ^ 143 := by
    have h1 : (3 : ℝ) ^ 10 * (nmin : ℝ) ^ 10 < (3 : ℝ) ^ 10 * ((8 : ℝ) ^ 143 * (k : ℝ) ^ 143) := by
      have := mul_le_mul_of_nonneg_right hconst (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 143)
      linarith
    exact lt_of_mul_lt_mul_left h1 (by positivity)
  by_contra hle
  push Not at hle
  have h143 := pow_le_pow_left₀ (by positivity) hle 143
  rw [mul_pow, ← Real.rpow_natCast ((nmin : ℝ) ^ ((10 : ℝ) / 143)) 143,
      ← Real.rpow_mul (le_of_lt hnmin_pos),
      show ((10 : ℝ) / 143) * (143 : ℕ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h143
  have hmul := mul_le_mul_of_nonneg_left h143 (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ 143)
  have hlhs : (8 : ℝ) ^ 143 * ((1 / 8 : ℝ) ^ 143 * (nmin : ℝ) ^ 10) = (nmin : ℝ) ^ 10 := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  linarith

end CollatzConsequences

end
