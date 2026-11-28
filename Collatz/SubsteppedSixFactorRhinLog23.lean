module

public import Collatz.SmoothChebyshevLcm
public import Collatz.Log23CF
public import Collatz.CycleBounds
public import Collatz.CycleAmplitudeComplexity
public import Collatz.CounterexampleMaps
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Sub-Stepped (`ΔD = 1`) 6-Factor Smooth Rhin Zero-PNT Measure for `|S log 2 - K log 3|` and Sharpest Unconditional Zero-PNT Collatz Cycle-Length Lower Bounds

This module formalizes an unconditional, **100% Zero-PNT, Zero-Baker** effective linear-form
measure for `|S · log 2 - K · log 3|` via sub-stepped (`ΔD = 1`) 6-factor smooth `(3, 4, 6)`
Rhin–Viola integrals coupled with the elementary Smooth-27720 Chebyshev LCM bound
`Collatz.SmoothChebyshevLcm.smooth27720_lcm_le_exp` (`c = 1.046`) and 50-digit unimodular
Farey-sandwich convergents from `Collatz.Log23CF`:

1. **Universal Sub-Stepped 6-Factor Smooth `(3, 4, 6)` Integral Engine (Part 1)**:
   - Parameterized 6-factor family
     `P(a, b, c, d, e, f; w) = (w - 3)^a (w - 4)^b (w - 6)^c (w - 5)^d (w^2 - 9w + 19)^e (2w^2 - 17w + 34)^f`
     integrated against `w^{-(D+1)}` on `[3, 4]` and `[4, 6]` via explicit elementary
     antiderivatives and MVT (zero complex contour integrals, zero measure theory).
   - Exact `3, 4, 6` algebraic divisibility (`extra_denom = 1`) clearing all rational denominators
     purely by `lcmUpTo (max D (deg - D))`.
   - Sign-matched single-step non-vanishing (`Odd b`, `Even d, e, f`, parity `(deg - D + c) % 2`
     matched to `sign(S log 2 - K log 3)`), achieving exact `ΔD = 1` step spacing with zero
     determinants and zero Fubini machinery.
   - Universal 7-lobe concavity supremum engine (closed-form roots via `√5` and `√17`, automatic
     strict concavity from `a + c ≥ D`) and pure-`ℕ` saddle verifier at `t = 17 / 4`.
   - Two-step 50-digit Farey-sandwich closure for all `1 ≤ K < 6,586,818,670` (both signs).
2. **Sub-Stepped Family A (`D₀ = 40`, Base `[18, 28, 22, 4, 2, 2]`, Part 2)**:
   - Unconditional for all `S : ℤ`, `K ≥ 1`:
     `(10 : ℝ) ^ (-8 : ℤ) * (K : ℝ) ^ (-(886 / 100 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|`.
3. **Sub-Stepped Family B (`D₀ = 48`, Base `[22, 34, 26, 6, 2, 2]`, Part 3)**:
   - Unconditional for all `S : ℤ`, `K ≥ 1`:
     `(10 : ℝ) ^ (-10 : ℤ) * (K : ℝ) ^ (-(87 / 10 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|`.
4. **Sharpest Unconditional Zero-PNT Collatz Cycle-Length Lower Bounds (Part 4)**:
   - Every nontrivial positive odd `3x + 1` Syracuse cycle satisfies
     `(1 / 6 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ (50 / 493 : ℝ) < (k : ℝ)` (Family A) and
     `(1 / 10 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ (10 / 97 : ℝ) < (k : ℝ)` (Family B).
   - Every positive `3x - 1` compressed cycle (and hence every negative integer `compStepZ` cycle)
     satisfies the exact same universal polynomial lower bounds
     `(1 / 6 : ℝ) * (compMinusCycleMin n p : ℝ) ^ (50 / 493 : ℝ) < (compMinusOddCount p n : ℝ)` and
     `(1 / 10 : ℝ) * (compMinusCycleMin n p : ℝ) ^ (10 / 97 : ℝ) < (compMinusOddCount p n : ℝ)`.
5. **Master Capstone (Part 5)**: `substepped_six_factor_rhin_log23_master`.
-/

@[expose] public section

namespace SubsteppedSixFactorRhinLog23

open Polynomial

/-!
## Part 1. Universal Sub-Stepped (`ΔD = 1`) 6-Factor Smooth `(3, 4, 6)` Rhin Integral Engine
-/

/-- Exponent and pole-order tuple `(a, b, c, d, e, f; D)` for the 6-factor `(3, 4, 6)` family
`(w - 3)^a (w - 4)^b (w - 6)^c (w - 5)^d (w^2 - 9w + 19)^e (2w^2 - 17w + 34)^f / w^(D+1)`. -/
structure SixTuple where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  D : ℕ
  deriving DecidableEq, Repr

/-- Degree of the 6-factor polynomial for tuple `t`. -/
def SixTuple.deg (t : SixTuple) : ℕ :=
  t.a + t.b + t.c + t.d + 2 * t.e + 2 * t.f

/-- LCM denominator parameter `M(t) = max D (deg - D)`. -/
def SixTuple.lcmParam (t : SixTuple) : ℕ :=
  max t.D (t.deg - t.D)

/-- Componentwise addition of two 6-factor tuples (multiplying polynomials and adding pole orders). -/
def SixTuple.add (t₁ t₂ : SixTuple) : SixTuple :=
  ⟨t₁.a + t₂.a, t₁.b + t₂.b, t₁.c + t₂.c, t₁.d + t₂.d, t₁.e + t₂.e, t₁.f + t₂.f, t₁.D + t₂.D⟩

/-- Scalar multiple `n • t` (raising the polynomial to power `n` and scaling `D` by `n`). -/
def SixTuple.smul (n : ℕ) (t : SixTuple) : SixTuple :=
  ⟨n * t.a, n * t.b, n * t.c, n * t.d, n * t.e, n * t.f, n * t.D⟩

/-- Rational bracket `[pL / q, pR / q]` for a single concave lobe peak. -/
structure LobeBracket where
  pL : ℕ
  pR : ℕ
  q : ℕ
  deriving DecidableEq, Repr

/-- Certified shifted sub-step entry: a 6-factor tuple paired with its 7 lobe brackets. -/
structure ShiftEntry where
  tuple : SixTuple
  brackets : List LobeBracket
  deriving DecidableEq, Repr

section SixFactorPolynomialAndIntegrality

private noncomputable def q0Z : ℤ[X] := X - C 3
private noncomputable def q1Z : ℤ[X] := X - C 4
private noncomputable def q2Z : ℤ[X] := X - C 6
private noncomputable def q3Z : ℤ[X] := X - C 5
private noncomputable def q4Z : ℤ[X] := X ^ 2 - C 9 * X + C 19
private noncomputable def q5Z : ℤ[X] := C 2 * X ^ 2 - C 17 * X + C 34

private noncomputable def posQ4Z : ℤ[X] := X ^ 2 + C 9 * X + C 19
private noncomputable def posQ5Z : ℤ[X] := C 2 * X ^ 2 + C 17 * X + C 34

/-- Integer 6-factor polynomial `P(t; X) ∈ ℤ[X]`. -/
private noncomputable def polyZ (t : SixTuple) : ℤ[X] :=
  q0Z ^ t.a * q1Z ^ t.b * q2Z ^ t.c * q3Z ^ t.d * q4Z ^ t.e * q5Z ^ t.f

/-- Positive-coefficient companion polynomial `P^+(t; X) = (-1)^{deg t} P(t; -X) ∈ ℤ[X]`. -/
private noncomputable def posPolyZ (t : SixTuple) : ℤ[X] :=
  (X + C 3) ^ t.a * (X + C 4) ^ t.b * (X + C 6) ^ t.c *
    (X + C 5) ^ t.d * posQ4Z ^ t.e * posQ5Z ^ t.f

/-- Direct real evaluation of `P(t; w)`. -/
def evalR (t : SixTuple) (w : ℝ) : ℝ :=
  (w - 3) ^ t.a * (w - 4) ^ t.b * (w - 6) ^ t.c * (w - 5) ^ t.d *
    (w ^ 2 - 9 * w + 19) ^ t.e * (2 * w ^ 2 - 17 * w + 34) ^ t.f

/-- Direct real evaluation of `P^+(t; r)`. -/
def evalPosR (t : SixTuple) (r : ℝ) : ℝ :=
  (r + 3) ^ t.a * (r + 4) ^ t.b * (r + 6) ^ t.c * (r + 5) ^ t.d *
    (r ^ 2 + 9 * r + 19) ^ t.e * (2 * r ^ 2 + 17 * r + 34) ^ t.f

private theorem sixTuple_deg_add (t₁ t₂ : SixTuple) :
    (t₁.add t₂).deg = t₁.deg + t₂.deg := by
  simp only [SixTuple.add, SixTuple.deg]; ring

private theorem sixTuple_deg_smul (n : ℕ) (t : SixTuple) :
    (t.smul n).deg = n * t.deg := by
  simp only [SixTuple.smul, SixTuple.deg]; ring

private theorem polyZ_add (t₁ t₂ : SixTuple) :
    polyZ (t₁.add t₂) = polyZ t₁ * polyZ t₂ := by
  simp only [polyZ, SixTuple.add, pow_add]; ring

private theorem polyZ_smul (n : ℕ) (t : SixTuple) :
    polyZ (t.smul n) = polyZ t ^ n := by
  simp only [polyZ, SixTuple.smul, mul_pow]
  have h : ∀ p : ℤ[X], ∀ k : ℕ, p ^ (n * k) = (p ^ k) ^ n := fun p k => by
    rw [mul_comm, pow_mul]
  rw [h q0Z t.a, h q1Z t.b, h q2Z t.c, h q3Z t.d, h q4Z t.e, h q5Z t.f]

private theorem evalR_add (t₁ t₂ : SixTuple) (w : ℝ) :
    evalR (t₁.add t₂) w = evalR t₁ w * evalR t₂ w := by
  simp only [evalR, SixTuple.add, pow_add]; ring

private theorem evalR_smul (n : ℕ) (t : SixTuple) (w : ℝ) :
    evalR (t.smul n) w = (evalR t w) ^ n := by
  simp only [evalR, SixTuple.smul, mul_pow]
  have h : ∀ x : ℝ, ∀ k : ℕ, x ^ (n * k) = (x ^ k) ^ n := fun x k => by
    rw [mul_comm, pow_mul]
  rw [h, h, h, h, h, h]

private theorem evalPosR_add (t₁ t₂ : SixTuple) (r : ℝ) :
    evalPosR (t₁.add t₂) r = evalPosR t₁ r * evalPosR t₂ r := by
  simp only [evalPosR, SixTuple.add, pow_add]; ring

private theorem evalPosR_smul (n : ℕ) (t : SixTuple) (r : ℝ) :
    evalPosR (t.smul n) r = (evalPosR t r) ^ n := by
  simp only [evalPosR, SixTuple.smul, mul_pow]
  have h : ∀ x : ℝ, ∀ k : ℕ, x ^ (n * k) = (x ^ k) ^ n := fun x k => by
    rw [mul_comm, pow_mul]
  rw [h, h, h, h, h, h]

private theorem aeval_polyZ (t : SixTuple) (w : ℝ) :
    Polynomial.aeval w (polyZ t) = evalR t w := by
  simp only [polyZ, evalR, q0Z, q1Z, q2Z, q3Z, q4Z, q5Z,
    map_mul, map_pow, map_add, map_sub, aeval_X, map_ofNat]

private theorem aeval_posPolyZ (t : SixTuple) (r : ℝ) :
    Polynomial.aeval r (posPolyZ t) = evalPosR t r := by
  simp only [posPolyZ, evalPosR, posQ4Z, posQ5Z,
    map_mul, map_pow, map_add, aeval_X, map_ofNat]

private theorem natDegree_polyZ_le (t : SixTuple) : (polyZ t).natDegree ≤ t.deg := by
  have hlin : ∀ c : ℤ, (X - C c).natDegree ≤ 1 := fun c =>
    le_trans (Polynomial.natDegree_sub_le X (C c)) (by simp)
  have hq4 : q4Z.natDegree ≤ 2 := by
    unfold q4Z
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hq5 : q5Z.natDegree ≤ 2 := by
    unfold q5Z
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  have hp : ∀ (p : ℤ[X]) (d k : ℕ), p.natDegree ≤ d → (p ^ k).natDegree ≤ k * d := fun p d k hd =>
    le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left k hd)
  have h0 : (q0Z ^ t.a).natDegree ≤ t.a := by simpa using hp q0Z 1 t.a (hlin 3)
  have h1 : (q1Z ^ t.b).natDegree ≤ t.b := by simpa using hp q1Z 1 t.b (hlin 4)
  have h2 : (q2Z ^ t.c).natDegree ≤ t.c := by simpa using hp q2Z 1 t.c (hlin 6)
  have h3 : (q3Z ^ t.d).natDegree ≤ t.d := by simpa using hp q3Z 1 t.d (hlin 5)
  have h4 : (q4Z ^ t.e).natDegree ≤ t.e * 2 := hp q4Z 2 t.e hq4
  have h5 : (q5Z ^ t.f).natDegree ≤ t.f * 2 := hp q5Z 2 t.f hq5
  unfold polyZ SixTuple.deg
  have m1 := Polynomial.natDegree_mul_le (p := q0Z ^ t.a) (q := q1Z ^ t.b)
  have m2 := Polynomial.natDegree_mul_le (p := q0Z ^ t.a * q1Z ^ t.b) (q := q2Z ^ t.c)
  have m3 := Polynomial.natDegree_mul_le (p := q0Z ^ t.a * q1Z ^ t.b * q2Z ^ t.c) (q := q3Z ^ t.d)
  have m4 := Polynomial.natDegree_mul_le
    (p := q0Z ^ t.a * q1Z ^ t.b * q2Z ^ t.c * q3Z ^ t.d) (q := q4Z ^ t.e)
  have m5 := Polynomial.natDegree_mul_le
    (p := q0Z ^ t.a * q1Z ^ t.b * q2Z ^ t.c * q3Z ^ t.d * q4Z ^ t.e) (q := q5Z ^ t.f)
  omega

/-- Central integer coefficient `q(t) = coeff D (P(t; X))`. -/
private noncomputable def coeffQ (t : SixTuple) : ℤ :=
  (polyZ t).coeff t.D

/-- Rational remainder `p₁(t)` in `I₁(t) = q(t) log(4/3) + p₁(t)`. -/
private noncomputable def ratP1 (t : SixTuple) : ℚ :=
  ∑ m ∈ (Finset.range (t.deg + 1)).erase t.D,
    ((polyZ t).coeff m : ℚ) *
      ((4 : ℚ) ^ ((m : ℤ) - (t.D : ℤ)) - (3 : ℚ) ^ ((m : ℤ) - (t.D : ℤ))) /
      (((m : ℤ) - (t.D : ℤ) : ℤ) : ℚ)

/-- Rational remainder `p₂(t)` in `I₂(t) = q(t) log(3/2) + p₂(t)`. -/
private noncomputable def ratP2 (t : SixTuple) : ℚ :=
  ∑ m ∈ (Finset.range (t.deg + 1)).erase t.D,
    ((polyZ t).coeff m : ℚ) *
      ((6 : ℚ) ^ ((m : ℤ) - (t.D : ℤ)) - (4 : ℚ) ^ ((m : ℤ) - (t.D : ℤ))) /
      (((m : ℤ) - (t.D : ℤ) : ℤ) : ℚ)

/-- Explicit elementary antiderivative of `P(t; w) / w^(D+1)` on `(0, ∞)`. -/
private noncomputable def antiDerivF (t : SixTuple) (w : ℝ) : ℝ :=
  (coeffQ t : ℝ) * Real.log w +
    ∑ m ∈ (Finset.range (t.deg + 1)).erase t.D,
      ((polyZ t).coeff m : ℝ) * w ^ ((m : ℤ) - (t.D : ℤ)) /
        (((m : ℤ) - (t.D : ℤ) : ℤ) : ℝ)

/-- Elementary integral `I₁(t) = ∫₃⁴ P(t; w) / w^(D+1) dw` defined via `antiDerivF`. -/
private noncomputable def rhinInt1 (t : SixTuple) : ℝ :=
  antiDerivF t 4 - antiDerivF t 3

/-- Elementary integral `I₂(t) = ∫₄⁶ P(t; w) / w^(D+1) dw` defined via `antiDerivF`. -/
private noncomputable def rhinInt2 (t : SixTuple) : ℝ :=
  antiDerivF t 6 - antiDerivF t 4

private theorem hasDerivAt_zpow_div (k : ℤ) (hk : k ≠ 0) {w : ℝ} (hw : w ≠ 0) :
    HasDerivAt (fun x : ℝ => x ^ k / (k : ℝ)) (w ^ (k - 1)) w := by
  have hd := (hasDerivAt_zpow k w (Or.inl hw)).div_const (k : ℝ)
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have heq : (k : ℝ) * w ^ (k - 1) / (k : ℝ) = w ^ (k - 1) := by field_simp [hkR]
  rwa [heq] at hd

private theorem hasDerivAt_antiDerivF (t : SixTuple) (hD : t.D ≤ t.deg) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (antiDerivF t) (evalR t w / w ^ (t.D + 1)) w := by
  have hw_ne : w ≠ 0 := ne_of_gt hw
  have hlog : HasDerivAt (fun x : ℝ => (coeffQ t : ℝ) * Real.log x)
      ((coeffQ t : ℝ) * w⁻¹) w := (Real.hasDerivAt_log hw_ne).const_mul _
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ m ∈ (Finset.range (t.deg + 1)).erase t.D,
        ((polyZ t).coeff m : ℝ) * x ^ ((m : ℤ) - (t.D : ℤ)) /
          (((m : ℤ) - (t.D : ℤ) : ℤ) : ℝ))
      (∑ m ∈ (Finset.range (t.deg + 1)).erase t.D,
        ((polyZ t).coeff m : ℝ) * w ^ (((m : ℤ) - (t.D : ℤ)) - 1)) w := by
    have h1 := HasDerivAt.fun_sum
      (u := (Finset.range (t.deg + 1)).erase t.D)
      (A := fun m x => ((polyZ t).coeff m : ℝ) *
        (x ^ ((m : ℤ) - (t.D : ℤ)) / (((m : ℤ) - (t.D : ℤ) : ℤ) : ℝ)))
      (A' := fun m => ((polyZ t).coeff m : ℝ) * w ^ (((m : ℤ) - (t.D : ℤ)) - 1))
      (fun m hm => by
        have hne : (m : ℤ) - (t.D : ℤ) ≠ 0 := by
          have hm' := (Finset.mem_erase.mp hm).1; omega
        exact (hasDerivAt_zpow_div _ hne hw_ne).const_mul _)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have htot := hlog.add hsum
  have hval : (coeffQ t : ℝ) * w⁻¹ +
      ∑ m ∈ (Finset.range (t.deg + 1)).erase t.D,
        ((polyZ t).coeff m : ℝ) * w ^ (((m : ℤ) - (t.D : ℤ)) - 1) =
      evalR t w / w ^ (t.D + 1) := by
    have hmem : t.D ∈ Finset.range (t.deg + 1) := Finset.mem_range.mpr (by omega)
    have hD_term : (coeffQ t : ℝ) * w⁻¹ =
        ((polyZ t).coeff t.D : ℝ) * w ^ ((((t.D : ℕ) : ℤ) - (t.D : ℤ)) - 1) := by
      simp [coeffQ]
    rw [hD_term, Finset.add_sum_erase (Finset.range (t.deg + 1))
      (fun m => ((polyZ t).coeff m : ℝ) * w ^ (((m : ℤ) - (t.D : ℤ)) - 1)) hmem]
    have hpoly : evalR t w =
        ∑ m ∈ Finset.range (t.deg + 1), ((polyZ t).coeff m : ℝ) * w ^ m := by
      rw [← aeval_polyZ t w,
        Polynomial.aeval_eq_sum_range' (n := t.deg + 1) (Nat.lt_succ_of_le (natDegree_polyZ_le t))]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [Algebra.smul_def]
    rw [hpoly, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_div_assoc]
    congr 1
    have hsub : ((m : ℤ) - (t.D : ℤ)) - 1 = (m : ℤ) - ((t.D + 1 : ℕ) : ℤ) := by omega
    rw [hsub, zpow_sub₀ hw_ne, zpow_natCast, zpow_natCast]
  rwa [hval] at htot

private theorem rhinInt1_eq (t : SixTuple) :
    rhinInt1 t = (coeffQ t : ℝ) * Real.log ((4 : ℝ) / 3) + (ratP1 t : ℝ) := by
  unfold rhinInt1 antiDerivF ratP1
  rw [Real.log_div (by norm_num) (by norm_num), mul_sub]
  push_cast
  have hsum :
      (∑ m ∈ (Finset.range (t.deg + 1)).erase t.D,
          ((polyZ t).coeff m : ℝ) * (4 : ℝ) ^ ((m : ℤ) - (t.D : ℤ)) /
            (((m : ℤ) - (t.D : ℤ) : ℤ) : ℝ)) -
      (∑ m ∈ (Finset.range (t.deg + 1)).erase t.D,
          ((polyZ t).coeff m : ℝ) * (3 : ℝ) ^ ((m : ℤ) - (t.D : ℤ)) /
            (((m : ℤ) - (t.D : ℤ) : ℤ) : ℝ)) =
      ∑ m ∈ (Finset.range (t.deg + 1)).erase t.D,
          ((polyZ t).coeff m : ℝ) *
            ((4 : ℝ) ^ ((m : ℤ) - (t.D : ℤ)) - (3 : ℝ) ^ ((m : ℤ) - (t.D : ℤ))) /
            (((m : ℤ) - (t.D : ℤ) : ℤ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_; ring
  push_cast at hsum ⊢
  linarith

private theorem rhinInt2_eq (t : SixTuple) :
    rhinInt2 t = (coeffQ t : ℝ) * Real.log ((3 : ℝ) / 2) + (ratP2 t : ℝ) := by
  unfold rhinInt2 antiDerivF ratP2
  have hlog : Real.log ((3 : ℝ) / 2) = Real.log 6 - Real.log 4 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
  rw [hlog, mul_sub]
  push_cast
  have hsum :
      (∑ m ∈ (Finset.range (t.deg + 1)).erase t.D,
          ((polyZ t).coeff m : ℝ) * (6 : ℝ) ^ ((m : ℤ) - (t.D : ℤ)) /
            (((m : ℤ) - (t.D : ℤ) : ℤ) : ℝ)) -
      (∑ m ∈ (Finset.range (t.deg + 1)).erase t.D,
          ((polyZ t).coeff m : ℝ) * (4 : ℝ) ^ ((m : ℤ) - (t.D : ℤ)) /
            (((m : ℤ) - (t.D : ℤ) : ℤ) : ℝ)) =
      ∑ m ∈ (Finset.range (t.deg + 1)).erase t.D,
          ((polyZ t).coeff m : ℝ) *
            ((6 : ℝ) ^ ((m : ℤ) - (t.D : ℤ)) - (4 : ℝ) ^ ((m : ℤ) - (t.D : ℤ))) /
            (((m : ℤ) - (t.D : ℤ) : ℤ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_; ring
  push_cast at hsum ⊢
  linarith

/-! ### Exact `3, 4, 6` Algebraic Divisibility (`extra_denom = 1`) -/

private theorem coeff_comp_C_mul_X (p : ℤ[X]) (a : ℤ) (m : ℕ) :
    (p.comp (C a * X)).coeff m = p.coeff m * a ^ m := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hf, hg, add_mul]
  | monomial k c =>
    rw [Polynomial.monomial_comp, mul_pow, ← C_pow, ← C_mul_X_pow_eq_monomial,
      ← mul_assoc, ← C_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · ring

private theorem coeff_dvd_of_comp_C_mul_X_dvd {p : ℤ[X]} {a : ℤ} (ha : a ≠ 0) {D m : ℕ}
    (hm : m ≤ D) (hdvd : C (a ^ D) ∣ p.comp (C a * X)) :
    a ^ (D - m) ∣ p.coeff m := by
  rcases hdvd with ⟨q, hq⟩
  have hc := congrArg (fun f => f.coeff m) hq
  rw [coeff_comp_C_mul_X, Polynomial.coeff_C_mul] at hc
  have hsplit : a ^ D = a ^ (D - m) * a ^ m := by rw [← pow_add, Nat.sub_add_cancel hm]
  rw [hsplit] at hc
  have hmul : p.coeff m * a ^ m = (a ^ (D - m) * q.coeff m) * a ^ m := by linarith
  exact ⟨q.coeff m, mul_right_cancel₀ (pow_ne_zero m ha) hmul⟩

private theorem polyZ_comp_3_dvd {t : SixTuple} (h3 : t.D ≤ t.a + t.c) :
    C ((3 : ℤ) ^ t.D) ∣ (polyZ t).comp (C 3 * X) := by
  have h0 : C (3 : ℤ) ∣ q0Z.comp (C 3 * X) :=
    ⟨X - 1, by simp [q0Z, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h2 : C (3 : ℤ) ∣ q2Z.comp (C 3 * X) :=
    ⟨X - C 2, by simp [q2Z, Polynomial.sub_comp, map_ofNat]; ring⟩
  have hprod : C (3 : ℤ) ^ (t.a + t.c) ∣ (q0Z.comp (C 3 * X)) ^ t.a * (q2Z.comp (C 3 * X)) ^ t.c := by
    rw [pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd h0 t.a) (pow_dvd_pow_of_dvd h2 t.c)
  have hle : C ((3 : ℤ) ^ t.D) ∣ C (3 : ℤ) ^ (t.a + t.c) := by
    rw [map_pow]; exact pow_dvd_pow _ h3
  have hexp : (polyZ t).comp (C 3 * X) =
      ((q0Z.comp (C 3 * X)) ^ t.a * (q2Z.comp (C 3 * X)) ^ t.c) *
      ((q1Z.comp (C 3 * X)) ^ t.b * (q3Z.comp (C 3 * X)) ^ t.d *
       (q4Z.comp (C 3 * X)) ^ t.e * (q5Z.comp (C 3 * X)) ^ t.f) := by
    simp only [polyZ, Polynomial.mul_comp, Polynomial.pow_comp]; ring
  rw [hexp]
  exact dvd_mul_of_dvd_left (dvd_trans hle hprod) _

private theorem polyZ_comp_4_dvd {t : SixTuple} (h4 : 2 * t.D ≤ 2 * t.b + t.c + t.f) :
    C ((4 : ℤ) ^ t.D) ∣ (polyZ t).comp (C 4 * X) := by
  have h1 : C (4 : ℤ) ∣ q1Z.comp (C 4 * X) :=
    ⟨X - 1, by simp [q1Z, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h2 : C (2 : ℤ) ∣ q2Z.comp (C 4 * X) :=
    ⟨C 2 * X - C 3, by simp [q2Z, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h5 : C (2 : ℤ) ∣ q5Z.comp (C 4 * X) :=
    ⟨C 16 * X ^ 2 - C 34 * X + C 17, by
      simp [q5Z, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, map_ofNat]; ring⟩
  have h4eq : C (4 : ℤ) = C (2 : ℤ) ^ 2 := by rw [← map_pow]; norm_num
  have hprod : C (2 : ℤ) ^ (2 * t.b + t.c + t.f) ∣
      (q1Z.comp (C 4 * X)) ^ t.b * (q2Z.comp (C 4 * X)) ^ t.c * (q5Z.comp (C 4 * X)) ^ t.f := by
    have hb : C (2 : ℤ) ^ (2 * t.b) ∣ (q1Z.comp (C 4 * X)) ^ t.b := by
      rw [pow_mul, ← h4eq]; exact pow_dvd_pow_of_dvd h1 t.b
    rw [pow_add, pow_add]
    exact mul_dvd_mul (mul_dvd_mul hb (pow_dvd_pow_of_dvd h2 t.c)) (pow_dvd_pow_of_dvd h5 t.f)
  have hle : C ((4 : ℤ) ^ t.D) ∣ C (2 : ℤ) ^ (2 * t.b + t.c + t.f) := by
    rw [map_pow, h4eq, ← pow_mul]
    exact pow_dvd_pow _ h4
  have hexp : (polyZ t).comp (C 4 * X) =
      ((q1Z.comp (C 4 * X)) ^ t.b * (q2Z.comp (C 4 * X)) ^ t.c * (q5Z.comp (C 4 * X)) ^ t.f) *
      ((q0Z.comp (C 4 * X)) ^ t.a * (q3Z.comp (C 4 * X)) ^ t.d * (q4Z.comp (C 4 * X)) ^ t.e) := by
    simp only [polyZ, Polynomial.mul_comp, Polynomial.pow_comp]; ring
  rw [hexp]
  exact dvd_mul_of_dvd_left (dvd_trans hle hprod) _

private theorem polyZ_comp_6_dvd {t : SixTuple} (h3 : t.D ≤ t.a + t.c)
    (h4 : 2 * t.D ≤ 2 * t.b + t.c + t.f) :
    C ((6 : ℤ) ^ t.D) ∣ (polyZ t).comp (C 6 * X) := by
  have h0 : C (3 : ℤ) ∣ q0Z.comp (C 6 * X) :=
    ⟨C 2 * X - 1, by simp [q0Z, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h1 : C (2 : ℤ) ∣ q1Z.comp (C 6 * X) :=
    ⟨C 3 * X - C 2, by simp [q1Z, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h2 : C (6 : ℤ) ∣ q2Z.comp (C 6 * X) :=
    ⟨X - 1, by simp [q2Z, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h5 : C (2 : ℤ) ∣ q5Z.comp (C 6 * X) :=
    ⟨C 36 * X ^ 2 - C 51 * X + C 17, by
      simp [q5Z, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, map_ofNat]; ring⟩
  have h6eq : C (6 : ℤ) = C (2 : ℤ) * C (3 : ℤ) := by rw [← map_mul]; norm_num
  have h2ge : t.D ≤ t.b + t.c + t.f := by omega
  have hprod : C (2 : ℤ) ^ (t.b + t.c + t.f) * C (3 : ℤ) ^ (t.a + t.c) ∣
      (q0Z.comp (C 6 * X)) ^ t.a * (q1Z.comp (C 6 * X)) ^ t.b *
      (q2Z.comp (C 6 * X)) ^ t.c * (q5Z.comp (C 6 * X)) ^ t.f := by
    have h23 : C (2 : ℤ) ^ (t.b + t.c + t.f) * C (3 : ℤ) ^ (t.a + t.c) =
        C (3 : ℤ) ^ t.a * C (2 : ℤ) ^ t.b * C (6 : ℤ) ^ t.c * C (2 : ℤ) ^ t.f := by
      rw [h6eq, mul_pow, pow_add, pow_add, pow_add]; ring
    rw [h23]
    exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
      (pow_dvd_pow_of_dvd h0 t.a) (pow_dvd_pow_of_dvd h1 t.b))
      (pow_dvd_pow_of_dvd h2 t.c)) (pow_dvd_pow_of_dvd h5 t.f)
  have hle : C ((6 : ℤ) ^ t.D) ∣ C (2 : ℤ) ^ (t.b + t.c + t.f) * C (3 : ℤ) ^ (t.a + t.c) := by
    rw [map_pow, h6eq, mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ h2ge) (pow_dvd_pow _ h3)
  have hexp : (polyZ t).comp (C 6 * X) =
      ((q0Z.comp (C 6 * X)) ^ t.a * (q1Z.comp (C 6 * X)) ^ t.b *
       (q2Z.comp (C 6 * X)) ^ t.c * (q5Z.comp (C 6 * X)) ^ t.f) *
      ((q3Z.comp (C 6 * X)) ^ t.d * (q4Z.comp (C 6 * X)) ^ t.e) := by
    simp only [polyZ, Polynomial.mul_comp, Polynomial.pow_comp]; ring
  rw [hexp]
  exact dvd_mul_of_dvd_left (dvd_trans hle hprod) _

private theorem term_mul_lcmUpTo_int {a : ℤ} (ha : a ≠ 0) {c : ℤ} {m D M : ℕ}
    (hne : m ≠ D) (hgap : (m - D) ≤ M ∧ (D - m) ≤ M)
    (hdvd : m < D → a ^ (D - m) ∣ c) :
    ∃ z : ℤ, ((lcmUpTo M : ℕ) : ℚ) * ((c : ℚ) * (a : ℚ) ^ ((m : ℤ) - (D : ℤ)) /
      (((m : ℤ) - (D : ℤ) : ℤ) : ℚ)) = (z : ℚ) := by
  by_cases hlt : m < D
  · set k : ℕ := D - m
    have hk1 : 1 ≤ k := by omega
    have hkM : k ≤ M := hgap.2
    have hkdvd : k ∣ lcmUpTo M := dvd_lcmUpTo hk1 hkM
    rcases hkdvd with ⟨qL, hqL⟩
    rcases hdvd hlt with ⟨qc, hqc⟩
    refine ⟨-(qL : ℤ) * qc, ?_⟩
    have hsub : (m : ℤ) - (D : ℤ) = -(k : ℤ) := by omega
    have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsub, zpow_neg, zpow_natCast, hqc, hqL]
    push_cast
    field_simp [haQ, hkQ]
  · set k : ℕ := m - D
    have hk1 : 1 ≤ k := by omega
    have hkM : k ≤ M := hgap.1
    have hkdvd : k ∣ lcmUpTo M := dvd_lcmUpTo hk1 hkM
    rcases hkdvd with ⟨qL, hqL⟩
    refine ⟨(qL : ℤ) * c * a ^ k, ?_⟩
    have hsub : (m : ℤ) - (D : ℤ) = (k : ℤ) := by omega
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsub, zpow_natCast, hqL]
    push_cast
    field_simp [hkQ]

private theorem lcmUpTo_mul_ratP1_ratP2_int {t : SixTuple} (h3 : t.D ≤ t.a + t.c)
    (h4 : 2 * t.D ≤ 2 * t.b + t.c + t.f) :
    (∃ z1 : ℤ, ((lcmUpTo t.lcmParam : ℕ) : ℚ) * ratP1 t = (z1 : ℚ)) ∧
    (∃ z2 : ℤ, ((lcmUpTo t.lcmParam : ℕ) : ℚ) * ratP2 t = (z2 : ℚ)) := by
  have hd3 := polyZ_comp_3_dvd h3
  have hd4 := polyZ_comp_4_dvd h4
  have hd6 := polyZ_comp_6_dvd h3 h4
  have hsum_int : ∀ (a b : ℤ), a ≠ 0 → b ≠ 0 →
      (C (a ^ t.D) ∣ (polyZ t).comp (C a * X)) →
      (C (b ^ t.D) ∣ (polyZ t).comp (C b * X)) →
      ∃ z : ℤ, ((lcmUpTo t.lcmParam : ℕ) : ℚ) *
        (∑ m ∈ (Finset.range (t.deg + 1)).erase t.D,
          ((polyZ t).coeff m : ℚ) *
            ((a : ℚ) ^ ((m : ℤ) - (t.D : ℤ)) - (b : ℚ) ^ ((m : ℤ) - (t.D : ℤ))) /
            (((m : ℤ) - (t.D : ℤ) : ℤ) : ℚ)) = (z : ℚ) := by
    intro a b ha hb hda hdb
    have hterm : ∀ m ∈ (Finset.range (t.deg + 1)).erase t.D, ∃ z : ℤ,
        ((lcmUpTo t.lcmParam : ℕ) : ℚ) *
          (((polyZ t).coeff m : ℚ) *
            ((a : ℚ) ^ ((m : ℤ) - (t.D : ℤ)) - (b : ℚ) ^ ((m : ℤ) - (t.D : ℤ))) /
            (((m : ℤ) - (t.D : ℤ) : ℤ) : ℚ)) = (z : ℚ) := by
      intro m hm
      have hne : m ≠ t.D := (Finset.mem_erase.mp hm).1
      have hlt_deg : m ≤ t.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hm).2)
      have hgap : (m - t.D) ≤ t.lcmParam ∧ (t.D - m) ≤ t.lcmParam := by
        unfold SixTuple.lcmParam; omega
      rcases term_mul_lcmUpTo_int ha hne hgap
        (fun hmlt => coeff_dvd_of_comp_C_mul_X_dvd ha (le_of_lt hmlt) hda) with ⟨za, hza⟩
      rcases term_mul_lcmUpTo_int hb hne hgap
        (fun hmlt => coeff_dvd_of_comp_C_mul_X_dvd hb (le_of_lt hmlt) hdb) with ⟨zb, hzb⟩
      refine ⟨za - zb, ?_⟩
      push_cast at hza hzb ⊢
      rw [← hza, ← hzb]
      ring
    choose fz hfz using hterm
    refine ⟨∑ m ∈ ((Finset.range (t.deg + 1)).erase t.D).attach, fz m.1 m.2, ?_⟩
    rw [Finset.mul_sum, ← Finset.sum_attach ((Finset.range (t.deg + 1)).erase t.D), Int.cast_sum]
    exact Finset.sum_congr rfl fun x _ => hfz x.1 x.2
  exact ⟨hsum_int 4 3 (by norm_num) (by norm_num) hd4 hd3,
         hsum_int 6 4 (by norm_num) (by norm_num) hd6 hd4⟩

end SixFactorPolynomialAndIntegrality

/-! ### Positive Companion, Exact Signs, Saddle Bound, and Single-Step Sign-Matched Non-Vanishing -/

section SignsSaddleAndNonVanishing

private def AllPosUpTo (d : ℕ) (p : ℤ[X]) : Prop :=
  (∀ m ≤ d, 0 < p.coeff m) ∧ (∀ m, d < m → p.coeff m = 0)

private theorem allPosUpTo_one : AllPosUpTo 0 (1 : ℤ[X]) := by
  constructor
  · intro m hm; have : m = 0 := by omega
    subst this; simp
  · intro m hm; rw [Polynomial.coeff_one]; split_ifs <;> omega

private theorem allPosUpTo_X_add_C {c : ℤ} (hc : 0 < c) : AllPosUpTo 1 (X + C c) := by
  constructor
  · intro m hm
    rcases m with _ | _ | m
    · simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]; simpa using hc
    · simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    · omega
  · intro m hm
    rcases m with _ | _ | m
    · omega
    · omega
    · simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]; simp

private theorem allPosUpTo_quad {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    AllPosUpTo 2 (C a * X ^ 2 + C b * X + C c) := by
  constructor
  · intro m hm
    rcases m with _ | _ | _ | m
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      simpa using hc
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      simpa using hb
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      simpa using ha
    · omega
  · intro m hm
    rcases m with _ | _ | _ | m
    · omega
    · omega
    · omega
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      simp

private theorem allPosUpTo_mul {d₁ d₂ : ℕ} {p q : ℤ[X]}
    (hp : AllPosUpTo d₁ p) (hq : AllPosUpTo d₂ q) :
    AllPosUpTo (d₁ + d₂) (p * q) := by
  constructor
  · intro m hm
    rw [Polynomial.coeff_mul]
    have hnn : ∀ x ∈ Finset.antidiagonal m, 0 ≤ p.coeff x.1 * q.coeff x.2 := by
      intro x _
      have hp0 : 0 ≤ p.coeff x.1 := by
        by_cases h1 : x.1 ≤ d₁
        · exact le_of_lt (hp.1 x.1 h1)
        · rw [hp.2 x.1 (by omega)]
      have hq0 : 0 ≤ q.coeff x.2 := by
        by_cases h2 : x.2 ≤ d₂
        · exact le_of_lt (hq.1 x.2 h2)
        · rw [hq.2 x.2 (by omega)]
      exact mul_nonneg hp0 hq0
    set a : ℕ := min m d₁
    have hmem : (a, m - a) ∈ Finset.antidiagonal m :=
      Finset.mem_antidiagonal.mpr (by dsimp only [a]; omega)
    have hpos : 0 < p.coeff a * q.coeff (m - a) :=
      mul_pos (hp.1 a (min_le_right m d₁)) (hq.1 (m - a) (by dsimp only [a]; omega))
    exact lt_of_lt_of_le hpos (Finset.single_le_sum hnn hmem)
  · intro m hm
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    by_cases h1 : d₁ < x.1
    · rw [hp.2 x.1 h1, zero_mul]
    · rw [hq.2 x.2 (by omega), mul_zero]

private theorem allPosUpTo_pow {d : ℕ} {p : ℤ[X]} (hp : AllPosUpTo d p) (k : ℕ) :
    AllPosUpTo (k * d) (p ^ k) := by
  induction k with
  | zero => simpa using allPosUpTo_one
  | succ k ih =>
    have heq : (k + 1) * d = k * d + d := by ring
    rw [heq, pow_succ]
    exact allPosUpTo_mul ih hp

private theorem allPosUpTo_posPolyZ (t : SixTuple) : AllPosUpTo t.deg (posPolyZ t) := by
  have h0 := allPosUpTo_pow (allPosUpTo_X_add_C (c := 3) (by norm_num)) t.a
  have h1 := allPosUpTo_pow (allPosUpTo_X_add_C (c := 4) (by norm_num)) t.b
  have h2 := allPosUpTo_pow (allPosUpTo_X_add_C (c := 6) (by norm_num)) t.c
  have h3 := allPosUpTo_pow (allPosUpTo_X_add_C (c := 5) (by norm_num)) t.d
  have hq4 : AllPosUpTo 2 posQ4Z := by
    have h := allPosUpTo_quad (a := 1) (b := 9) (c := 19) (by norm_num) (by norm_num) (by norm_num)
    simpa [posQ4Z] using h
  have hq5 : AllPosUpTo 2 posQ5Z :=
    allPosUpTo_quad (a := 2) (b := 17) (c := 34) (by norm_num) (by norm_num) (by norm_num)
  have h4 := allPosUpTo_pow hq4 t.e
  have h5 := allPosUpTo_pow hq5 t.f
  have htot := allPosUpTo_mul (allPosUpTo_mul (allPosUpTo_mul (allPosUpTo_mul
    (allPosUpTo_mul h0 h1) h2) h3) h4) h5
  have hdeg : t.a * 1 + t.b * 1 + t.c * 1 + t.d * 1 + t.e * 2 + t.f * 2 = t.deg := by
    unfold SixTuple.deg; ring
  rwa [hdeg] at htot

private theorem polyZ_comp_neg_X (t : SixTuple) :
    (polyZ t).comp (-X) = (-1 : ℤ[X]) ^ t.deg * posPolyZ t := by
  have flin : ∀ c : ℤ, (X - C c).comp (-X) = (-1 : ℤ[X]) * (X + C c) := fun c => by
    simp [Polynomial.sub_comp]; ring
  have f4 : q4Z.comp (-X) = posQ4Z := by
    simp [q4Z, posQ4Z, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, map_ofNat]
  have f5 : q5Z.comp (-X) = posQ5Z := by
    simp [q5Z, posQ5Z, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, map_ofNat]
  have hdeg_sign : (-1 : ℤ[X]) ^ t.deg = (-1 : ℤ[X]) ^ (t.a + t.b + t.c + t.d) := by
    unfold SixTuple.deg
    rw [pow_add, pow_add]
    have he : (-1 : ℤ[X]) ^ (2 * t.e) = 1 := by rw [pow_mul]; norm_num
    have hf : (-1 : ℤ[X]) ^ (2 * t.f) = 1 := by rw [pow_mul]; norm_num
    rw [he, hf, mul_one, mul_one]
  unfold polyZ posPolyZ
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, q0Z, q1Z, q2Z, q3Z, flin, f4, f5, mul_pow]
  rw [hdeg_sign, pow_add, pow_add, pow_add]
  ring

/-- Exact sign and positivity formula: `q(t) = (-1)^{deg(t) - D} · coeff_D(P^+(t))`. -/
private theorem coeffQ_eq_sign_mul_pos {t : SixTuple} (hD : t.D ≤ t.deg) :
    coeffQ t = (-1 : ℤ) ^ (t.deg - t.D) * (posPolyZ t).coeff t.D := by
  have hcomp := congrArg (fun f => f.coeff t.D) (polyZ_comp_neg_X t)
  have hlhs : ((polyZ t).comp (-X)).coeff t.D = (polyZ t).coeff t.D * (-1 : ℤ) ^ t.D := by
    have h1 : (-X : ℤ[X]) = C (-1 : ℤ) * X := by simp
    rw [h1, coeff_comp_C_mul_X]
  have hrhs : ((-1 : ℤ[X]) ^ t.deg * posPolyZ t).coeff t.D =
      (-1 : ℤ) ^ t.deg * (posPolyZ t).coeff t.D := by
    rw [show (-1 : ℤ[X]) ^ t.deg = C ((-1 : ℤ) ^ t.deg) by simp, Polynomial.coeff_C_mul]
  rw [hlhs, hrhs] at hcomp
  have hmul : coeffQ t * ((-1 : ℤ) ^ t.D * (-1 : ℤ) ^ t.D) =
      (-1 : ℤ) ^ t.deg * (-1 : ℤ) ^ t.D * (posPolyZ t).coeff t.D := by
    unfold coeffQ; linarith [congrArg (· * (-1 : ℤ) ^ t.D) hcomp]
  have hsq : (-1 : ℤ) ^ t.D * (-1 : ℤ) ^ t.D = 1 := by
    rw [← pow_add, show t.D + t.D = 2 * t.D by omega, pow_mul]; norm_num
  have hpow : (-1 : ℤ) ^ t.deg * (-1 : ℤ) ^ t.D = (-1 : ℤ) ^ (t.deg - t.D) := by
    conv_lhs => rw [show t.deg = (t.deg - t.D) + t.D by omega, pow_add, mul_assoc, hsq, mul_one]
  rw [hsq, mul_one, hpow] at hmul
  exact hmul

private theorem posPolyZ_coeff_D_pos {t : SixTuple} (hD : t.D ≤ t.deg) :
    0 < (posPolyZ t).coeff t.D :=
  (allPosUpTo_posPolyZ t).1 t.D hD

/-- Elementary real saddle bound on `|q(t)|` for ANY `r > 0` (zero complex analysis!). -/
private theorem abs_coeffQ_le_saddle {t : SixTuple} (hD : t.D ≤ t.deg) {r : ℝ} (hr : 0 < r) :
    |(coeffQ t : ℝ)| ≤ evalPosR t r / r ^ t.D := by
  have habs : |(coeffQ t : ℝ)| = ((posPolyZ t).coeff t.D : ℝ) := by
    rw [coeffQ_eq_sign_mul_pos hD]
    push_cast
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Int.cast_pos.mpr (posPolyZ_coeff_D_pos hD))]
  rw [habs, le_div_iff₀ (pow_pos hr t.D)]
  have hdeg : (posPolyZ t).natDegree < t.deg + 1 := by
    have hle : (posPolyZ t).natDegree ≤ t.deg :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => (allPosUpTo_posPolyZ t).2 m hm
    omega
  rw [← aeval_posPolyZ t r, Polynomial.aeval_eq_sum_range' hdeg]
  have hnn : ∀ m ∈ Finset.range (t.deg + 1), 0 ≤ ((posPolyZ t).coeff m : ℝ) * r ^ m := by
    intro m hm
    have hmle : m ≤ t.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact mul_nonneg (le_of_lt (Int.cast_pos.mpr ((allPosUpTo_posPolyZ t).1 m hmle)))
      (pow_nonneg hr.le m)
  have hmem : t.D ∈ Finset.range (t.deg + 1) := Finset.mem_range.mpr (by omega)
  simpa [Algebra.smul_def] using Finset.single_le_sum hnn hmem

/-- Log-scaled integral upper bound on `[3, 4]`: `|I₁(t)| ≤ U · log(4/3)`. -/
private theorem abs_rhinInt1_le {t : SixTuple} (hD : t.D ≤ t.deg) {U : ℝ}
    (hU : ∀ w ∈ Set.Icc (3 : ℝ) 4, |evalR t w| / w ^ t.D ≤ U) :
    |rhinInt1 t| ≤ U * Real.log ((4 : ℝ) / 3) := by
  have hmono_sub : MonotoneOn (fun w => U * Real.log w - antiDerivF t w) (Set.Icc 3 4) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 3 4)
    · refine ContinuousOn.sub ?_ ?_
      · exact (Real.continuousOn_log.mono fun w hw => ne_of_gt (by linarith [hw.1])).const_mul U
      · exact fun w hw => (hasDerivAt_antiDerivF t hD (by linarith [hw.1])).continuousAt.continuousWithinAt
    · intro w hw
      rw [interior_Icc] at hw
      exact (((Real.hasDerivAt_log (by linarith [hw.1])).const_mul U).sub
        (hasDerivAt_antiDerivF t hD (by linarith [hw.1]))).differentiableAt.differentiableWithinAt
    · intro w hw
      rw [interior_Icc] at hw
      have hwpos : 0 < w := by linarith [hw.1]
      have hd := ((Real.hasDerivAt_log hwpos.ne').const_mul U).sub (hasDerivAt_antiDerivF t hD hwpos)
      change 0 ≤ deriv ((fun y => U * Real.log y) - antiDerivF t) w
      rw [hd.deriv]
      have hbw := hU w ⟨hw.1.le, hw.2.le⟩
      have habs : evalR t w / w ^ (t.D + 1) ≤ U * w⁻¹ := by
        have h1 : evalR t w ≤ |evalR t w| := le_abs_self _
        have h2 : |evalR t w| / w ^ t.D * w⁻¹ ≤ U * w⁻¹ :=
          mul_le_mul_of_nonneg_right hbw (inv_nonneg.mpr hwpos.le)
        have h3 : evalR t w / w ^ (t.D + 1) = (evalR t w / w ^ t.D) * w⁻¹ := by
          rw [pow_succ, div_mul_eq_div_div, div_eq_mul_inv]
        rw [h3]
        exact le_trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right h1 (pow_nonneg hwpos.le _)) (inv_nonneg.mpr hwpos.le)) h2
      linarith
  have hmono_add : MonotoneOn (fun w => U * Real.log w + antiDerivF t w) (Set.Icc 3 4) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 3 4)
    · refine ContinuousOn.add ?_ ?_
      · exact (Real.continuousOn_log.mono fun w hw => ne_of_gt (by linarith [hw.1])).const_mul U
      · exact fun w hw => (hasDerivAt_antiDerivF t hD (by linarith [hw.1])).continuousAt.continuousWithinAt
    · intro w hw
      rw [interior_Icc] at hw
      exact (((Real.hasDerivAt_log (by linarith [hw.1])).const_mul U).add
        (hasDerivAt_antiDerivF t hD (by linarith [hw.1]))).differentiableAt.differentiableWithinAt
    · intro w hw
      rw [interior_Icc] at hw
      have hwpos : 0 < w := by linarith [hw.1]
      have hd := ((Real.hasDerivAt_log hwpos.ne').const_mul U).add (hasDerivAt_antiDerivF t hD hwpos)
      change 0 ≤ deriv ((fun y => U * Real.log y) + antiDerivF t) w
      rw [hd.deriv]
      have hbw := hU w ⟨hw.1.le, hw.2.le⟩
      have habs : -(evalR t w / w ^ (t.D + 1)) ≤ U * w⁻¹ := by
        have h1 : -evalR t w ≤ |evalR t w| := neg_le_abs _
        have h2 : |evalR t w| / w ^ t.D * w⁻¹ ≤ U * w⁻¹ :=
          mul_le_mul_of_nonneg_right hbw (inv_nonneg.mpr hwpos.le)
        have h3 : -(evalR t w / w ^ (t.D + 1)) = ((-evalR t w) / w ^ t.D) * w⁻¹ := by
          rw [pow_succ, div_mul_eq_div_div, div_eq_mul_inv]; ring
        rw [h3]
        exact le_trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right h1 (pow_nonneg hwpos.le _)) (inv_nonneg.mpr hwpos.le)) h2
      linarith
  have h1 := hmono_sub ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (3 : ℝ) ≤ 4)
  have h2 := hmono_add ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (3 : ℝ) ≤ 4)
  have hlog : U * Real.log 4 - U * Real.log 3 = U * Real.log ((4 : ℝ) / 3) := by
    rw [Real.log_div (by norm_num) (by norm_num)]; ring
  unfold rhinInt1
  rw [abs_le]
  constructor <;> linarith

/-- Log-scaled integral upper bound on `[4, 6]`: `|I₂(t)| ≤ U · log(3/2)`. -/
private theorem abs_rhinInt2_le {t : SixTuple} (hD : t.D ≤ t.deg) {U : ℝ}
    (hU : ∀ w ∈ Set.Icc (4 : ℝ) 6, |evalR t w| / w ^ t.D ≤ U) :
    |rhinInt2 t| ≤ U * Real.log ((3 : ℝ) / 2) := by
  have hmono_sub : MonotoneOn (fun w => U * Real.log w - antiDerivF t w) (Set.Icc 4 6) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 4 6)
    · refine ContinuousOn.sub ?_ ?_
      · exact (Real.continuousOn_log.mono fun w hw => ne_of_gt (by linarith [hw.1])).const_mul U
      · exact fun w hw => (hasDerivAt_antiDerivF t hD (by linarith [hw.1])).continuousAt.continuousWithinAt
    · intro w hw
      rw [interior_Icc] at hw
      exact (((Real.hasDerivAt_log (by linarith [hw.1])).const_mul U).sub
        (hasDerivAt_antiDerivF t hD (by linarith [hw.1]))).differentiableAt.differentiableWithinAt
    · intro w hw
      rw [interior_Icc] at hw
      have hwpos : 0 < w := by linarith [hw.1]
      have hd := ((Real.hasDerivAt_log hwpos.ne').const_mul U).sub (hasDerivAt_antiDerivF t hD hwpos)
      change 0 ≤ deriv ((fun y => U * Real.log y) - antiDerivF t) w
      rw [hd.deriv]
      have hbw := hU w ⟨hw.1.le, hw.2.le⟩
      have habs : evalR t w / w ^ (t.D + 1) ≤ U * w⁻¹ := by
        have h1 : evalR t w ≤ |evalR t w| := le_abs_self _
        have h2 : |evalR t w| / w ^ t.D * w⁻¹ ≤ U * w⁻¹ :=
          mul_le_mul_of_nonneg_right hbw (inv_nonneg.mpr hwpos.le)
        have h3 : evalR t w / w ^ (t.D + 1) = (evalR t w / w ^ t.D) * w⁻¹ := by
          rw [pow_succ, div_mul_eq_div_div, div_eq_mul_inv]
        rw [h3]
        exact le_trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right h1 (pow_nonneg hwpos.le _)) (inv_nonneg.mpr hwpos.le)) h2
      linarith
  have hmono_add : MonotoneOn (fun w => U * Real.log w + antiDerivF t w) (Set.Icc 4 6) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 4 6)
    · refine ContinuousOn.add ?_ ?_
      · exact (Real.continuousOn_log.mono fun w hw => ne_of_gt (by linarith [hw.1])).const_mul U
      · exact fun w hw => (hasDerivAt_antiDerivF t hD (by linarith [hw.1])).continuousAt.continuousWithinAt
    · intro w hw
      rw [interior_Icc] at hw
      exact (((Real.hasDerivAt_log (by linarith [hw.1])).const_mul U).add
        (hasDerivAt_antiDerivF t hD (by linarith [hw.1]))).differentiableAt.differentiableWithinAt
    · intro w hw
      rw [interior_Icc] at hw
      have hwpos : 0 < w := by linarith [hw.1]
      have hd := ((Real.hasDerivAt_log hwpos.ne').const_mul U).add (hasDerivAt_antiDerivF t hD hwpos)
      change 0 ≤ deriv ((fun y => U * Real.log y) + antiDerivF t) w
      rw [hd.deriv]
      have hbw := hU w ⟨hw.1.le, hw.2.le⟩
      have habs : -(evalR t w / w ^ (t.D + 1)) ≤ U * w⁻¹ := by
        have h1 : -evalR t w ≤ |evalR t w| := neg_le_abs _
        have h2 : |evalR t w| / w ^ t.D * w⁻¹ ≤ U * w⁻¹ :=
          mul_le_mul_of_nonneg_right hbw (inv_nonneg.mpr hwpos.le)
        have h3 : -(evalR t w / w ^ (t.D + 1)) = ((-evalR t w) / w ^ t.D) * w⁻¹ := by
          rw [pow_succ, div_mul_eq_div_div, div_eq_mul_inv]; ring
        rw [h3]
        exact le_trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right h1 (pow_nonneg hwpos.le _)) (inv_nonneg.mpr hwpos.le)) h2
      linarith
  have h1 := hmono_sub ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (4 : ℝ) ≤ 6)
  have h2 := hmono_add ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (4 : ℝ) ≤ 6)
  have hlog : U * Real.log 6 - U * Real.log 4 = U * Real.log ((3 : ℝ) / 2) := by
    have : Real.log ((3 : ℝ) / 2) = Real.log 6 - Real.log 4 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; congr 1; norm_num
    rw [this]; ring
  unfold rhinInt2
  rw [abs_le]
  constructor <;> linarith

private theorem even_pow_nonneg_real {k : ℕ} (hk : Even k) (x : ℝ) : 0 ≤ x ^ k := by
  rcases hk with ⟨m, rfl⟩
  rw [← two_mul, pow_mul]
  exact pow_nonneg (sq_nonneg x) m

private theorem even_pow_pos_real {k : ℕ} (hk : Even k) {x : ℝ} (hx : x ≠ 0) : 0 < x ^ k := by
  rcases hk with ⟨m, rfl⟩
  rw [← two_mul, pow_mul]
  exact pow_pos (sq_pos_of_ne_zero hx) m

private theorem odd_pow_neg_real {k : ℕ} (hk : Odd k) {x : ℝ} (hx : x < 0) : x ^ k < 0 := by
  rcases hk with ⟨m, rfl⟩
  rw [pow_succ, pow_mul]
  exact mul_neg_of_pos_of_neg (pow_pos (sq_pos_of_ne_zero hx.ne) m) hx

private theorem neg_one_pow_mul_neg_pow_nonneg (c : ℕ) {x : ℝ} (hx : x ≤ 0) :
    0 ≤ (-1 : ℝ) ^ c * x ^ c := by
  rw [← mul_pow]
  exact pow_nonneg (by linarith) c

private theorem neg_one_pow_mul_neg_pow_pos (c : ℕ) {x : ℝ} (hx : x < 0) :
    0 < (-1 : ℝ) ^ c * x ^ c := by
  rw [← mul_pow]
  exact pow_pos (by linarith) c

/-- Strict sign of `I₁(t)`: when `b` is odd and `d, e, f` are even, `(-1)^{c+1} · I₁(t) > 0`. -/
private theorem rhinInt1_strict_sign {t : SixTuple} (hD : t.D ≤ t.deg)
    (hb : Odd t.b) (hd : Even t.d) (he : Even t.e) (hf : Even t.f) :
    0 < (-1 : ℝ) ^ (t.c + 1) * rhinInt1 t := by
  let G : ℝ → ℝ := fun w => (-1 : ℝ) ^ (t.c + 1) * antiDerivF t w
  have hGd : ∀ w > 0, HasDerivAt G ((-1 : ℝ) ^ (t.c + 1) * (evalR t w / w ^ (t.D + 1))) w :=
    fun w hw => (hasDerivAt_antiDerivF t hD hw).const_mul _
  have hnonneg : ∀ w ∈ Set.Icc (3 : ℝ) 4, 0 ≤ (-1 : ℝ) ^ (t.c + 1) * (evalR t w / w ^ (t.D + 1)) := by
    intro w hw
    have hwpos : 0 < w := by linarith [hw.1]
    have h0 : 0 ≤ (w - 3) ^ t.a := pow_nonneg (by linarith [hw.1]) _
    have h1 : 0 ≤ -((w - 4) ^ t.b) := by
      rcases eq_or_lt_of_le hw.2 with rfl | hlt
      · rcases hb with ⟨m, hm⟩; rw [hm]; simp
      · linarith [odd_pow_neg_real hb (show w - 4 < 0 by linarith)]
    have h2 : 0 ≤ (-1 : ℝ) ^ t.c * (w - 6) ^ t.c :=
      neg_one_pow_mul_neg_pow_nonneg t.c (by linarith [hw.2])
    have h3 : 0 ≤ (w - 5) ^ t.d := even_pow_nonneg_real hd _
    have h4 : 0 ≤ (w ^ 2 - 9 * w + 19) ^ t.e := even_pow_nonneg_real he _
    have h5 : 0 ≤ (2 * w ^ 2 - 17 * w + 34) ^ t.f := even_pow_nonneg_real hf _
    have hrew : (-1 : ℝ) ^ (t.c + 1) * (evalR t w / w ^ (t.D + 1)) =
        ((w - 3) ^ t.a * (-((w - 4) ^ t.b)) * ((-1 : ℝ) ^ t.c * (w - 6) ^ t.c) *
          (w - 5) ^ t.d * (w ^ 2 - 9 * w + 19) ^ t.e * (2 * w ^ 2 - 17 * w + 34) ^ t.f) /
          w ^ (t.D + 1) := by
      unfold evalR; rw [pow_succ]; ring
    rw [hrew]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h0 h1) h2) h3) h4) h5)
      (pow_nonneg hwpos.le _)
  have hmono : MonotoneOn G (Set.Icc 3 4) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 3 4)
    · exact fun w hw => (hGd w (by linarith [hw.1])).continuousAt.continuousWithinAt
    · intro w hw; rw [interior_Icc] at hw
      exact (hGd w (by linarith [hw.1])).differentiableAt.differentiableWithinAt
    · intro w hw; rw [interior_Icc] at hw
      rw [(hGd w (by linarith [hw.1])).deriv]
      exact hnonneg w ⟨hw.1.le, hw.2.le⟩
  have h3_35 : G 3 ≤ G (7 / 2) := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h39_4 : G (39 / 10) ≤ G 4 := hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hmvt : ∃ c ∈ Set.Ioo ((7 : ℝ) / 2) (39 / 10),
      deriv G c = (G (39 / 10) - G (7 / 2)) / (39 / 10 - 7 / 2) := by
    apply exists_deriv_eq_slope G (by norm_num)
    · exact fun w hw => (hGd w (by linarith [hw.1])).continuousAt.continuousWithinAt
    · exact fun w hw => (hGd w (by linarith [hw.1])).differentiableAt.differentiableWithinAt
  rcases hmvt with ⟨c, hc, hslope⟩
  have hcpos : 0 < c := by linarith [hc.1]
  have hd_pos : 0 < deriv G c := by
    rw [(hGd c hcpos).deriv]
    have h0 : 0 < (c - 3) ^ t.a := pow_pos (by linarith [hc.1]) _
    have h1 : 0 < -((c - 4) ^ t.b) := by
      linarith [odd_pow_neg_real hb (show c - 4 < 0 by linarith [hc.2])]
    have h2 : 0 < (-1 : ℝ) ^ t.c * (c - 6) ^ t.c :=
      neg_one_pow_mul_neg_pow_pos t.c (by linarith [hc.2])
    have h3 : 0 < (c - 5) ^ t.d := even_pow_pos_real hd (by linarith [hc.2])
    have h4 : 0 < (c ^ 2 - 9 * c + 19) ^ t.e := even_pow_pos_real he (by nlinarith [hc.1, hc.2])
    have h5 : 0 < (2 * c ^ 2 - 17 * c + 34) ^ t.f := even_pow_pos_real hf (by nlinarith [hc.1, hc.2])
    have hrew : (-1 : ℝ) ^ (t.c + 1) * (evalR t c / c ^ (t.D + 1)) =
        ((c - 3) ^ t.a * (-((c - 4) ^ t.b)) * ((-1 : ℝ) ^ t.c * (c - 6) ^ t.c) *
          (c - 5) ^ t.d * (c ^ 2 - 9 * c + 19) ^ t.e * (2 * c ^ 2 - 17 * c + 34) ^ t.f) /
          c ^ (t.D + 1) := by
      unfold evalR; rw [pow_succ]; ring
    rw [hrew]
    exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h0 h1) h2) h3) h4) h5)
      (pow_pos hcpos _)
  have hdiff : 0 < G (39 / 10) - G (7 / 2) := by
    rw [hslope] at hd_pos
    have hden : (0 : ℝ) < 39 / 10 - 7 / 2 := by norm_num
    exact (div_pos_iff_of_pos_right hden).mp hd_pos
  have hgoal : (-1 : ℝ) ^ (t.c + 1) * rhinInt1 t = G 4 - G 3 := by
    unfold rhinInt1; dsimp only [G]; ring
  linarith

/-- Strict sign of `I₂(t)`: when `b` is odd and `d, e, f` are even, `(-1)^c · I₂(t) > 0`. -/
private theorem rhinInt2_strict_sign {t : SixTuple} (hD : t.D ≤ t.deg)
    (hd : Even t.d) (he : Even t.e) (hf : Even t.f) :
    0 < (-1 : ℝ) ^ t.c * rhinInt2 t := by
  let G : ℝ → ℝ := fun w => (-1 : ℝ) ^ t.c * antiDerivF t w
  have hGd : ∀ w > 0, HasDerivAt G ((-1 : ℝ) ^ t.c * (evalR t w / w ^ (t.D + 1))) w :=
    fun w hw => (hasDerivAt_antiDerivF t hD hw).const_mul _
  have hnonneg : ∀ w ∈ Set.Icc (4 : ℝ) 6, 0 ≤ (-1 : ℝ) ^ t.c * (evalR t w / w ^ (t.D + 1)) := by
    intro w hw
    have hwpos : 0 < w := by linarith [hw.1]
    have h0 : 0 ≤ (w - 3) ^ t.a := pow_nonneg (by linarith [hw.1]) _
    have h1 : 0 ≤ (w - 4) ^ t.b := pow_nonneg (by linarith [hw.1]) _
    have h2 : 0 ≤ (-1 : ℝ) ^ t.c * (w - 6) ^ t.c :=
      neg_one_pow_mul_neg_pow_nonneg t.c (by linarith [hw.2])
    have h3 : 0 ≤ (w - 5) ^ t.d := even_pow_nonneg_real hd _
    have h4 : 0 ≤ (w ^ 2 - 9 * w + 19) ^ t.e := even_pow_nonneg_real he _
    have h5 : 0 ≤ (2 * w ^ 2 - 17 * w + 34) ^ t.f := even_pow_nonneg_real hf _
    have hrew : (-1 : ℝ) ^ t.c * (evalR t w / w ^ (t.D + 1)) =
        ((w - 3) ^ t.a * (w - 4) ^ t.b * ((-1 : ℝ) ^ t.c * (w - 6) ^ t.c) *
          (w - 5) ^ t.d * (w ^ 2 - 9 * w + 19) ^ t.e * (2 * w ^ 2 - 17 * w + 34) ^ t.f) /
          w ^ (t.D + 1) := by
      unfold evalR; ring
    rw [hrew]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h0 h1) h2) h3) h4) h5)
      (pow_nonneg hwpos.le _)
  have hmono : MonotoneOn G (Set.Icc 4 6) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 4 6)
    · exact fun w hw => (hGd w (by linarith [hw.1])).continuousAt.continuousWithinAt
    · intro w hw; rw [interior_Icc] at hw
      exact (hGd w (by linarith [hw.1])).differentiableAt.differentiableWithinAt
    · intro w hw; rw [interior_Icc] at hw
      rw [(hGd w (by linarith [hw.1])).deriv]
      exact hnonneg w ⟨hw.1.le, hw.2.le⟩
  have h4_41 : G 4 ≤ G (41 / 10) := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h49_6 : G (49 / 10) ≤ G 6 := hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hmvt : ∃ c ∈ Set.Ioo ((41 : ℝ) / 10) (49 / 10),
      deriv G c = (G (49 / 10) - G (41 / 10)) / (49 / 10 - 41 / 10) := by
    apply exists_deriv_eq_slope G (by norm_num)
    · exact fun w hw => (hGd w (by linarith [hw.1])).continuousAt.continuousWithinAt
    · exact fun w hw => (hGd w (by linarith [hw.1])).differentiableAt.differentiableWithinAt
  rcases hmvt with ⟨c, hc, hslope⟩
  have hcpos : 0 < c := by linarith [hc.1]
  have hd_pos : 0 < deriv G c := by
    rw [(hGd c hcpos).deriv]
    have h0 : 0 < (c - 3) ^ t.a := pow_pos (by linarith [hc.1]) _
    have h1 : 0 < (c - 4) ^ t.b := pow_pos (by linarith [hc.1]) _
    have h2 : 0 < (-1 : ℝ) ^ t.c * (c - 6) ^ t.c :=
      neg_one_pow_mul_neg_pow_pos t.c (by linarith [hc.2])
    have h3 : 0 < (c - 5) ^ t.d := even_pow_pos_real hd (by linarith [hc.2])
    have h4 : 0 < (c ^ 2 - 9 * c + 19) ^ t.e := even_pow_pos_real he (by nlinarith [hc.1, hc.2])
    have h5 : 0 < (2 * c ^ 2 - 17 * c + 34) ^ t.f := even_pow_pos_real hf (by nlinarith [hc.1, hc.2])
    have hrew : (-1 : ℝ) ^ t.c * (evalR t c / c ^ (t.D + 1)) =
        ((c - 3) ^ t.a * (c - 4) ^ t.b * ((-1 : ℝ) ^ t.c * (c - 6) ^ t.c) *
          (c - 5) ^ t.d * (c ^ 2 - 9 * c + 19) ^ t.e * (2 * c ^ 2 - 17 * c + 34) ^ t.f) /
          c ^ (t.D + 1) := by
      unfold evalR; ring
    rw [hrew]
    exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h0 h1) h2) h3) h4) h5)
      (pow_pos hcpos _)
  have hdiff : 0 < G (49 / 10) - G (41 / 10) := by
    rw [hslope] at hd_pos
    have hden : (0 : ℝ) < 49 / 10 - 41 / 10 := by norm_num
    exact (div_pos_iff_of_pos_right hden).mp hd_pos
  have hgoal : (-1 : ℝ) ^ t.c * rhinInt2 t = G 6 - G 4 := by
    unfold rhinInt2; dsimp only [G]; ring
  linarith

/-- **Single-Step Sign-Matched Non-Vanishing Theorem (Zero Determinants, True `ΔD = 1`)**:
for any tuple `t` with `Odd b`, `Even d, e, f`, `D ≤ deg`, and any integers `v₁ > 0 > v₂`
defining `L = v₁ log(4/3) + v₂ log(3/2)`:
- If `0 < L` and `(deg - D + c) % 2 = 0`, then `v₁ · ratP1 t + v₂ · ratP2 t ≠ 0`.
- If `L < 0` and `(deg - D + c) % 2 = 1`, then `v₁ · ratP1 t + v₂ · ratP2 t ≠ 0`. -/
private theorem sign_matched_nonvanishing {t : SixTuple} (hD : t.D ≤ t.deg)
    (hb : Odd t.b) (hd : Even t.d) (he : Even t.e) (hf : Even t.f)
    {v1 v2 : ℤ} (hv1 : 0 < v1) (hv2 : v2 < 0) :
    let L : ℝ := (v1 : ℝ) * Real.log ((4 : ℝ) / 3) + (v2 : ℝ) * Real.log ((3 : ℝ) / 2)
    ((0 < L → (t.deg - t.D + t.c) % 2 = 0 → (v1 : ℚ) * ratP1 t + (v2 : ℚ) * ratP2 t ≠ 0) ∧
     (L < 0 → (t.deg - t.D + t.c) % 2 = 1 → (v1 : ℚ) * ratP1 t + (v2 : ℚ) * ratP2 t ≠ 0)) := by
  intro L
  have hI1 := rhinInt1_strict_sign hD hb hd he hf
  have hI2 := rhinInt2_strict_sign hD hd he hf
  have hcomb_pos : 0 < (-1 : ℝ) ^ (t.c + 1) * ((v1 : ℝ) * rhinInt1 t + (v2 : ℝ) * rhinInt2 t) := by
    have hv1R : (0 : ℝ) < (v1 : ℝ) := Int.cast_pos.mpr hv1
    have hv2R : (0 : ℝ) < -((v2 : ℝ)) := by have : (v2 : ℝ) < 0 := Int.cast_lt_zero.mpr hv2; linarith
    have hrew : (-1 : ℝ) ^ (t.c + 1) * ((v1 : ℝ) * rhinInt1 t + (v2 : ℝ) * rhinInt2 t) =
        (v1 : ℝ) * ((-1 : ℝ) ^ (t.c + 1) * rhinInt1 t) +
        (-(v2 : ℝ)) * ((-1 : ℝ) ^ t.c * rhinInt2 t) := by
      rw [pow_succ]; ring
    rw [hrew]
    exact add_pos (mul_pos hv1R hI1) (mul_pos hv2R hI2)
  have hq_pos : (0 : ℝ) < ((posPolyZ t).coeff t.D : ℝ) :=
    Int.cast_pos.mpr (posPolyZ_coeff_D_pos hD)
  have hcore : (v1 : ℚ) * ratP1 t + (v2 : ℚ) * ratP2 t = 0 →
      0 < (-1 : ℝ) ^ (t.deg - t.D + t.c + 1) * ((posPolyZ t).coeff t.D : ℝ) * L := by
    intro hzero
    have hzeroR : (v1 : ℝ) * (ratP1 t : ℝ) + (v2 : ℝ) * (ratP2 t : ℝ) = 0 := by
      exact_mod_cast hzero
    have heq : (coeffQ t : ℝ) * L = (v1 : ℝ) * rhinInt1 t + (v2 : ℝ) * rhinInt2 t := by
      rw [rhinInt1_eq, rhinInt2_eq]
      dsimp only [L]
      linear_combination -hzeroR
    rw [← heq, coeffQ_eq_sign_mul_pos hD] at hcomb_pos
    push_cast at hcomb_pos
    have hpow : (-1 : ℝ) ^ (t.c + 1) * ((-1 : ℝ) ^ (t.deg - t.D) * ((posPolyZ t).coeff t.D : ℝ) * L) =
        (-1 : ℝ) ^ (t.deg - t.D + t.c + 1) * ((posPolyZ t).coeff t.D : ℝ) * L := by
      rw [show t.deg - t.D + t.c + 1 = (t.c + 1) + (t.deg - t.D) by omega, pow_add]; ring
    rwa [hpow] at hcomb_pos
  constructor
  · intro hL hpar hzero
    have hpos := hcore hzero
    have hodd : (-1 : ℝ) ^ (t.deg - t.D + t.c + 1) = -1 := by
      obtain ⟨k, hk⟩ : ∃ k, t.deg - t.D + t.c = 2 * k := ⟨(t.deg - t.D + t.c) / 2, by omega⟩
      rw [hk, pow_succ, pow_mul]; norm_num
    rw [hodd] at hpos
    nlinarith
  · intro hL hpar hzero
    have hpos := hcore hzero
    have heven : (-1 : ℝ) ^ (t.deg - t.D + t.c + 1) = 1 := by
      obtain ⟨k, hk⟩ : ∃ k, t.deg - t.D + t.c + 1 = 2 * k := ⟨(t.deg - t.D + t.c + 1) / 2, by omega⟩
      rw [hk, pow_mul]; norm_num
    rw [heven] at hpos
    nlinarith

/-- **2-Step Opposite-Sign Non-Vanishing Corollary**: given ANY two valid tuples of opposite
parity `(deg - D + c) % 2` and `L ≠ 0`, at least one produces a nonzero rational form. -/
private theorem exists_nonzero_of_opposite_parity {t₀ t₁ : SixTuple}
    (hD0 : t₀.D ≤ t₀.deg) (hb0 : Odd t₀.b) (hd0 : Even t₀.d) (he0 : Even t₀.e) (hf0 : Even t₀.f)
    (hp0 : (t₀.deg - t₀.D + t₀.c) % 2 = 0)
    (hD1 : t₁.D ≤ t₁.deg) (hb1 : Odd t₁.b) (hd1 : Even t₁.d) (he1 : Even t₁.e) (hf1 : Even t₁.f)
    (hp1 : (t₁.deg - t₁.D + t₁.c) % 2 = 1)
    {v1 v2 : ℤ} (hv1 : 0 < v1) (hv2 : v2 < 0)
    (hLne : (v1 : ℝ) * Real.log ((4 : ℝ) / 3) + (v2 : ℝ) * Real.log ((3 : ℝ) / 2) ≠ 0) :
    (v1 : ℚ) * ratP1 t₀ + (v2 : ℚ) * ratP2 t₀ ≠ 0 ∨
    (v1 : ℚ) * ratP1 t₁ + (v2 : ℚ) * ratP2 t₁ ≠ 0 := by
  rcases lt_or_gt_of_ne hLne with hlt | hgt
  · exact Or.inr ((sign_matched_nonvanishing hD1 hb1 hd1 he1 hf1 hv1 hv2).2 hlt hp1)
  · exact Or.inl ((sign_matched_nonvanishing hD0 hb0 hd0 he0 hf0 hv1 hv2).1 hgt hp0)

end SignsSaddleAndNonVanishing

/-! ### Universal 7-Lobe Pure-Rational Concavity Supremum Engine & Saddle Verifier -/

section SevenLobeConcavityEngine

private noncomputable def rBeta1 : ℝ := (17 - Real.sqrt 17) / 4
private noncomputable def rAlpha1 : ℝ := (9 - Real.sqrt 5) / 2
private noncomputable def rBeta2 : ℝ := (17 + Real.sqrt 17) / 4
private noncomputable def rAlpha2 : ℝ := (9 + Real.sqrt 5) / 2

/-- The 8 ordered roots in `[3, 6]`: `3 < β₁ < α₁ < 4 < 5 < β₂ < α₂ < 6`. -/
private noncomputable def lobeRoot : Fin 8 → ℝ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => rBeta1
  | ⟨2, _⟩ => rAlpha1
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => rBeta2
  | ⟨6, _⟩ => rAlpha2
  | ⟨7, _⟩ => 6

private theorem sqrt5_bounds : (223 / 100 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < (224 / 100 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private theorem sqrt17_bounds : (412 / 100 : ℝ) < Real.sqrt 17 ∧ Real.sqrt 17 < (413 / 100 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private theorem lobeRoots_ordered :
    (3 : ℝ) < rBeta1 ∧ rBeta1 < rAlpha1 ∧ rAlpha1 < 4 ∧
    (4 : ℝ) < 17 / 4 ∧ (17 / 4 : ℝ) < 9 / 2 ∧ (9 / 2 : ℝ) < 5 ∧
    (5 : ℝ) < rBeta2 ∧ rBeta2 < rAlpha2 ∧ rAlpha2 < 6 := by
  have h5 := sqrt5_bounds
  have h17 := sqrt17_bounds
  unfold rBeta1 rAlpha1 rBeta2 rAlpha2
  refine ⟨by linarith, by linarith, by linarith, by norm_num, by norm_num, by norm_num,
    by linarith, by linarith, by linarith⟩

private theorem q4_factor (w : ℝ) :
    w ^ 2 - 9 * w + 19 = (w - rAlpha1) * (w - rAlpha2) := by
  unfold rAlpha1 rAlpha2
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private theorem q5_factor (w : ℝ) :
    2 * w ^ 2 - 17 * w + 34 = 2 * (w - rBeta1) * (w - rBeta2) := by
  unfold rBeta1 rBeta2
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Logarithmic derivative of `|P(t; w)| / w^D` on `(3, 6) \ {roots}`. -/
private noncomputable def logDeriv6 (t : SixTuple) (w : ℝ) : ℝ :=
  (t.a : ℝ) / (w - 3) + (t.b : ℝ) / (w - 4) + (t.c : ℝ) / (w - 6) + (t.d : ℝ) / (w - 5) +
    (t.e : ℝ) * (2 * w - 9) / (w ^ 2 - 9 * w + 19) +
    (t.f : ℝ) * (4 * w - 17) / (2 * w ^ 2 - 17 * w + 34) -
    (t.D : ℝ) / w

private theorem logDeriv6_eq_roots (t : SixTuple) {w : ℝ}
    (h4 : w ^ 2 - 9 * w + 19 ≠ 0) (h5 : 2 * w ^ 2 - 17 * w + 34 ≠ 0) :
    logDeriv6 t w =
      (t.a : ℝ) / (w - 3) + (t.b : ℝ) / (w - 4) + (t.c : ℝ) / (w - 6) + (t.d : ℝ) / (w - 5) +
      (t.e : ℝ) * (1 / (w - rAlpha1) + 1 / (w - rAlpha2)) +
      (t.f : ℝ) * (1 / (w - rBeta1) + 1 / (w - rBeta2)) -
      (t.D : ℝ) / w := by
  have hfa1 : w - rAlpha1 ≠ 0 := by
    intro h0; apply h4; rw [q4_factor, h0, zero_mul]
  have hfa2 : w - rAlpha2 ≠ 0 := by
    intro h0; apply h4; rw [q4_factor, h0, mul_zero]
  have hfb1 : w - rBeta1 ≠ 0 := by
    intro h0; apply h5; rw [q5_factor, h0, mul_zero, zero_mul]
  have hfb2 : w - rBeta2 ≠ 0 := by
    intro h0; apply h5; rw [q5_factor, h0, mul_zero]
  have hq4_split : (2 * w - 9) / (w ^ 2 - 9 * w + 19) =
      1 / (w - rAlpha1) + 1 / (w - rAlpha2) := by
    rw [q4_factor]
    have hsum : rAlpha1 + rAlpha2 = 9 := by unfold rAlpha1 rAlpha2; ring
    field_simp [hfa1, hfa2]
    linarith
  have hq5_split : (4 * w - 17) / (2 * w ^ 2 - 17 * w + 34) =
      1 / (w - rBeta1) + 1 / (w - rBeta2) := by
    rw [q5_factor]
    have hsum : rBeta1 + rBeta2 = 17 / 2 := by unfold rBeta1 rBeta2; ring
    field_simp [hfb1, hfb2]
    linarith
  unfold logDeriv6
  rw [mul_div_assoc, hq4_split, mul_div_assoc, hq5_split]

private theorem hasDerivAt_log_abs_comp {f : ℝ → ℝ} {f' z : ℝ}
    (hf : HasDerivAt f f' z) (hne : f z ≠ 0) :
    HasDerivAt (fun x => Real.log |f x|) (f' / f z) z := by
  have h1 := (Real.hasDerivAt_log hne).comp z hf
  have h2 : (Real.log ∘ f) = (fun x => Real.log |f x|) := by
    ext x; exact (Real.log_abs (f x)).symm
  rw [h2] at h1
  simpa [div_eq_inv_mul, mul_comm] using h1

private theorem lobe_factors_ne_zero (k : Fin 7) {w : ℝ}
    (hw1 : lobeRoot ⟨k.1, by omega⟩ < w) (hw2 : w < lobeRoot ⟨k.1 + 1, by omega⟩) :
    3 < w ∧ w < 6 ∧ w - 3 ≠ 0 ∧ w - 4 ≠ 0 ∧ w - 6 ≠ 0 ∧ w - 5 ≠ 0 ∧
    w ^ 2 - 9 * w + 19 ≠ 0 ∧ 2 * w ^ 2 - 17 * w + 34 ≠ 0 := by
  have ho := lobeRoots_ordered
  fin_cases k <;> simp only [lobeRoot] at hw1 hw2
  · refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
    · rw [q4_factor]; exact mul_ne_zero (by linarith) (by linarith)
    · rw [q5_factor]; exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)
  · refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
    · rw [q4_factor]; exact mul_ne_zero (by linarith) (by linarith)
    · rw [q5_factor]; exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)
  · refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
    · rw [q4_factor]; exact mul_ne_zero (by linarith) (by linarith)
    · rw [q5_factor]; exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)
  · refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
    · rw [q4_factor]; exact mul_ne_zero (by linarith) (by linarith)
    · rw [q5_factor]; exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)
  · refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
    · rw [q4_factor]; exact mul_ne_zero (by linarith) (by linarith)
    · rw [q5_factor]; exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)
  · refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
    · rw [q4_factor]; exact mul_ne_zero (by linarith) (by linarith)
    · rw [q5_factor]; exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)
  · refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
    · rw [q4_factor]; exact mul_ne_zero (by linarith) (by linarith)
    · rw [q5_factor]; exact mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (by linarith)

/-- **Universal Automatic Log-Concavity**: whenever `1 ≤ D` and `D ≤ a + c`, `logDeriv6 t`
is antitone (decreasing) on EVERY open lobe `(r_k, r_{k+1})` (zero numerical concavity checks!). -/
private theorem logDeriv6_antitone_on_lobe {t : SixTuple} (_hD1 : 1 ≤ t.D) (h3 : t.D ≤ t.a + t.c)
    (k : Fin 7) :
    AntitoneOn (logDeriv6 t) (Set.Ioo (lobeRoot ⟨k.1, by omega⟩) (lobeRoot ⟨k.1 + 1, by omega⟩)) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  have hfx := lobe_factors_ne_zero k hx.1 hx.2
  have hfy := lobe_factors_ne_zero k hy.1 hy.2
  rw [logDeriv6_eq_roots t hfx.2.2.2.2.2.2.1 hfx.2.2.2.2.2.2.2,
      logDeriv6_eq_roots t hfy.2.2.2.2.2.2.1 hfy.2.2.2.2.2.2.2]
  -- Every single 1/(w - r) term is strictly decreasing on a single open lobe (no poles inside [x, y]!)
  have hdec_pole : ∀ r : ℝ, (r < x ∨ y < r) → 1 / (y - r) ≤ 1 / (x - r) := by
    intro r hr
    rcases hr with hrx | hyr
    · exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · have hxneg : x - r < 0 := by linarith
      have hyneg : y - r < 0 := by linarith
      have hr1 : 0 < r - y := by linarith
      have hr2 : 0 < r - x := by linarith
      have hpos : 0 < (r - y) * (r - x) := mul_pos hr1 hr2
      have hdiff : 1 / (x - r) - 1 / (y - r) = (y - x) / ((r - y) * (r - x)) := by
        field_simp [hxneg.ne, hyneg.ne, hr1.ne', hr2.ne']; ring
      linarith [div_pos (show 0 < y - x by linarith) hpos]
  -- Key 3-line concavity inequality: a/(x-3) + c/(x-6) - D/x ≥ a/(y-3) + c/(y-6) - D/y!
  have hac_dec : (t.a : ℝ) / (y - 3) + (t.c : ℝ) / (y - 6) - (t.D : ℝ) / y ≤
      (t.a : ℝ) / (x - 3) + (t.c : ℝ) / (x - 6) - (t.D : ℝ) / x := by
    have hx3 : 0 < x - 3 := by linarith [hfx.1]
    have hy3 : 0 < y - 3 := by linarith [hfy.1]
    have h6x : 0 < 6 - x := by linarith [hfx.2.1]
    have h6y : 0 < 6 - y := by linarith [hfy.2.1]
    have hxpos : 0 < x := by linarith [hfx.1]
    have hypos : 0 < y := by linarith [hfy.1]
    have h1 : 1 / (x * y) ≤ 1 / ((x - 3) * (y - 3)) :=
      one_div_le_one_div_of_le (mul_pos hx3 hy3) (by nlinarith [hfx.1, hfy.1])
    have h2 : 1 / (x * y) ≤ 1 / ((6 - x) * (6 - y)) :=
      one_div_le_one_div_of_le (mul_pos h6x h6y) (by nlinarith [hfx.1, hfy.1, hfx.2.1, hfy.2.1])
    have hD_le : (t.D : ℝ) ≤ (t.a : ℝ) + (t.c : ℝ) := by exact_mod_cast h3
    have hcomb : (t.D : ℝ) / (x * y) ≤
        (t.a : ℝ) / ((x - 3) * (y - 3)) + (t.c : ℝ) / ((6 - x) * (6 - y)) := by
      have ha_nn : (0 : ℝ) ≤ (t.a : ℝ) := Nat.cast_nonneg _
      have hc_nn : (0 : ℝ) ≤ (t.c : ℝ) := Nat.cast_nonneg _
      calc (t.D : ℝ) / (x * y) ≤ ((t.a : ℝ) + (t.c : ℝ)) / (x * y) :=
            div_le_div_of_nonneg_right hD_le (mul_pos hxpos hypos).le
        _ = (t.a : ℝ) * (1 / (x * y)) + (t.c : ℝ) * (1 / (x * y)) := by ring
        _ ≤ (t.a : ℝ) * (1 / ((x - 3) * (y - 3))) + (t.c : ℝ) * (1 / ((6 - x) * (6 - y))) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 ha_nn) (mul_le_mul_of_nonneg_left h2 hc_nn)
        _ = _ := by ring
    have hdiff : ((t.a : ℝ) / (x - 3) + (t.c : ℝ) / (x - 6) - (t.D : ℝ) / x) -
        ((t.a : ℝ) / (y - 3) + (t.c : ℝ) / (y - 6) - (t.D : ℝ) / y) =
        (y - x) * ((t.a : ℝ) / ((x - 3) * (y - 3)) + (t.c : ℝ) / ((6 - x) * (6 - y)) -
          (t.D : ℝ) / (x * y)) := by
      have h6xn : x - 6 ≠ 0 := by linarith [hfx.2.1]
      have h6yn : y - 6 ≠ 0 := by linarith [hfy.2.1]
      field_simp [hx3.ne', hy3.ne', h6x.ne', h6y.ne', h6xn, h6yn, hxpos.ne', hypos.ne']
      ring
    nlinarith [show 0 < y - x by linarith]
  -- Remaining poles (4, 5, α₁, α₂, β₁, β₂) never lie inside [x, y] on any open lobe!
  have hpoles : (4 < x ∨ y < 4) ∧ (5 < x ∨ y < 5) ∧ (rAlpha1 < x ∨ y < rAlpha1) ∧
      (rAlpha2 < x ∨ y < rAlpha2) ∧ (rBeta1 < x ∨ y < rBeta1) ∧ (rBeta2 < x ∨ y < rBeta2) := by
    have ho := lobeRoots_ordered
    fin_cases k <;> simp only [lobeRoot] at hx hy <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | (left; linarith [hx.1, hx.2, hy.1, hy.2, ho.1, ho.2.1, ho.2.2.1,
                ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2.1, ho.2.2.2.2.2.2.1,
                ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2])
            | (right; linarith [hx.1, hx.2, hy.1, hy.2, ho.1, ho.2.1, ho.2.2.1,
                ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2.1, ho.2.2.2.2.2.2.1,
                ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2])
  have hb := mul_le_mul_of_nonneg_left (hdec_pole 4 hpoles.1) (Nat.cast_nonneg t.b)
  have hd := mul_le_mul_of_nonneg_left (hdec_pole 5 hpoles.2.1) (Nat.cast_nonneg t.d)
  have he1 := hdec_pole rAlpha1 hpoles.2.2.1
  have he2 := hdec_pole rAlpha2 hpoles.2.2.2.1
  have he := mul_le_mul_of_nonneg_left (add_le_add he1 he2) (Nat.cast_nonneg t.e)
  have hf1 := hdec_pole rBeta1 hpoles.2.2.2.2.1
  have hf2 := hdec_pole rBeta2 hpoles.2.2.2.2.2
  have hf := mul_le_mul_of_nonneg_left (add_le_add hf1 hf2) (Nat.cast_nonneg t.f)
  simp only [mul_one_div] at hb hd
  linarith

private noncomputable def logAbsScaled (t : SixTuple) (w : ℝ) : ℝ :=
  (t.a : ℝ) * Real.log |w - 3| + (t.b : ℝ) * Real.log |w - 4| +
    (t.c : ℝ) * Real.log |w - 6| + (t.d : ℝ) * Real.log |w - 5| +
    (t.e : ℝ) * Real.log |w ^ 2 - 9 * w + 19| +
    (t.f : ℝ) * Real.log |2 * w ^ 2 - 17 * w + 34| -
    (t.D : ℝ) * Real.log w

private theorem exp_logAbsScaled (t : SixTuple) (k : Fin 7) {w : ℝ}
    (hw1 : lobeRoot ⟨k.1, by omega⟩ < w) (hw2 : w < lobeRoot ⟨k.1 + 1, by omega⟩) :
    Real.exp (logAbsScaled t w) = |evalR t w| / w ^ t.D := by
  have hf := lobe_factors_ne_zero k hw1 hw2
  have hwpos : 0 < w := by linarith [hf.1]
  unfold logAbsScaled evalR
  rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
  have hp : ∀ (n : ℕ) {x : ℝ}, x ≠ 0 → Real.exp ((n : ℝ) * Real.log |x|) = |x| ^ n := by
    intro n x hx
    rw [Real.exp_nat_mul, Real.exp_log (abs_pos.mpr hx)]
  rw [hp t.a hf.2.2.1, hp t.b hf.2.2.2.1, hp t.c hf.2.2.2.2.1, hp t.d hf.2.2.2.2.2.1,
      hp t.e hf.2.2.2.2.2.2.1, hp t.f hf.2.2.2.2.2.2.2,
      Real.exp_nat_mul, Real.exp_log hwpos]
  simp only [abs_mul, abs_pow]

private theorem hasDerivAt_logAbsScaled (t : SixTuple) (k : Fin 7) {w : ℝ}
    (hw1 : lobeRoot ⟨k.1, by omega⟩ < w) (hw2 : w < lobeRoot ⟨k.1 + 1, by omega⟩) :
    HasDerivAt (logAbsScaled t) (logDeriv6 t w) w := by
  have hf := lobe_factors_ne_zero k hw1 hw2
  have hwpos : 0 < w := by linarith [hf.1]
  have d0 := (hasDerivAt_log_abs_comp ((hasDerivAt_id w).sub_const 3) hf.2.2.1).const_mul (t.a : ℝ)
  have d1 := (hasDerivAt_log_abs_comp ((hasDerivAt_id w).sub_const 4) hf.2.2.2.1).const_mul (t.b : ℝ)
  have d2 := (hasDerivAt_log_abs_comp ((hasDerivAt_id w).sub_const 6) hf.2.2.2.2.1).const_mul (t.c : ℝ)
  have d3 := (hasDerivAt_log_abs_comp ((hasDerivAt_id w).sub_const 5) hf.2.2.2.2.2.1).const_mul (t.d : ℝ)
  have hq4d : HasDerivAt (fun x : ℝ => x ^ 2 - 9 * x + 19) (2 * w - 9) w := by
    have h1 := ((hasDerivAt_pow 2 w).sub ((hasDerivAt_id w).const_mul 9)).add_const 19
    simpa [mul_one, pow_one] using h1
  have hq5d : HasDerivAt (fun x : ℝ => 2 * x ^ 2 - 17 * x + 34) (4 * w - 17) w := by
    have h1 := (((hasDerivAt_pow 2 w).const_mul 2).sub ((hasDerivAt_id w).const_mul 17)).add_const 34
    refine h1.congr_deriv ?_
    simp [pow_one]; ring
  have d4 := (hasDerivAt_log_abs_comp hq4d hf.2.2.2.2.2.2.1).const_mul (t.e : ℝ)
  have d5 := (hasDerivAt_log_abs_comp hq5d hf.2.2.2.2.2.2.2).const_mul (t.f : ℝ)
  have d6 := (Real.hasDerivAt_log hwpos.ne').const_mul (t.D : ℝ)
  have htot := (((((d0.add d1).add d2).add d3).add d4).add d5).sub d6
  have hfeq : (fun x => (t.a : ℝ) * Real.log |id x - 3| + (t.b : ℝ) * Real.log |id x - 4| +
      (t.c : ℝ) * Real.log |id x - 6| + (t.d : ℝ) * Real.log |id x - 5| +
      (t.e : ℝ) * Real.log |x ^ 2 - 9 * x + 19| +
      (t.f : ℝ) * Real.log |2 * x ^ 2 - 17 * x + 34| - (t.D : ℝ) * Real.log x) = logAbsScaled t := by
    ext x; rfl
  have hdeq : (t.a : ℝ) * (1 / (id w - 3)) + (t.b : ℝ) * (1 / (id w - 4)) +
      (t.c : ℝ) * (1 / (id w - 6)) + (t.d : ℝ) * (1 / (id w - 5)) +
      (t.e : ℝ) * ((2 * w - 9) / (w ^ 2 - 9 * w + 19)) +
      (t.f : ℝ) * ((4 * w - 17) / (2 * w ^ 2 - 17 * w + 34)) -
      (t.D : ℝ) * w⁻¹ = logDeriv6 t w := by
    unfold logDeriv6; simp only [id_eq]; ring
  exact (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => congrFun hfeq x)).congr_deriv hdeq

/-- **Core 7-Lobe Peak-Bracket Soundness Theorem**: if `xL < xR` lie in open lobe `k`,
`logDeriv6 t xL ≥ 0`, `logDeriv6 t xR ≤ 0`, and `|evalR t w| / w^D ≤ U` on `[xL, xR]`,
then `|evalR t w| / w^D ≤ U` on the ENTIRE closed lobe `[r_k, r_{k+1}]`! -/
private theorem lobe_sup_of_bracket {t : SixTuple} (hD1 : 1 ≤ t.D) (h3 : t.D ≤ t.a + t.c)
    (ha : 1 ≤ t.a) (hb : 1 ≤ t.b) (hc : 1 ≤ t.c) (hd : 1 ≤ t.d) (he : 1 ≤ t.e) (hf : 1 ≤ t.f)
    (k : Fin 7) {xL xR U : ℝ} (hU_nn : 0 ≤ U)
    (hxL1 : lobeRoot ⟨k.1, by omega⟩ < xL) (hxR2 : xR < lobeRoot ⟨k.1 + 1, by omega⟩)
    (hLR : xL < xR) (hdL : 0 ≤ logDeriv6 t xL) (hdR : logDeriv6 t xR ≤ 0)
    (hbox : ∀ w ∈ Set.Icc xL xR, |evalR t w| / w ^ t.D ≤ U) :
    ∀ w ∈ Set.Icc (lobeRoot ⟨k.1, by omega⟩) (lobeRoot ⟨k.1 + 1, by omega⟩),
      |evalR t w| / w ^ t.D ≤ U := by
  have hanti := logDeriv6_antitone_on_lobe hD1 h3 k
  have hroot_zero : ∀ r_idx : Fin 8, evalR t (lobeRoot r_idx) = 0 := by
    intro r_idx
    fin_cases r_idx <;> simp only [lobeRoot, evalR]
    · rw [sub_self, zero_pow (by omega)]; ring
    · have : 2 * rBeta1 ^ 2 - 17 * rBeta1 + 34 = 0 := by rw [q5_factor]; ring
      rw [this, zero_pow (by omega)]; ring
    · have : rAlpha1 ^ 2 - 9 * rAlpha1 + 19 = 0 := by rw [q4_factor]; ring
      rw [this, zero_pow (by omega)]; ring
    · rw [sub_self, zero_pow (by omega)]; ring
    · rw [sub_self, zero_pow (by omega)]; ring
    · have : 2 * rBeta2 ^ 2 - 17 * rBeta2 + 34 = 0 := by rw [q5_factor]; ring
      rw [this, zero_pow (by omega)]; ring
    · have : rAlpha2 ^ 2 - 9 * rAlpha2 + 19 = 0 := by rw [q4_factor]; ring
      rw [this, zero_pow (by omega)]; ring
    · rw [sub_self, zero_pow (by omega)]; ring
  intro w hw
  rcases eq_or_lt_of_le hw.1 with rfl | hw1
  · rw [hroot_zero, abs_zero, zero_div]; exact hU_nn
  rcases eq_or_lt_of_le hw.2 with rfl | hw2
  · rw [hroot_zero, abs_zero, zero_div]; exact hU_nn
  by_cases hleft : w < xL
  · -- w ∈ (r_k, xL): logDeriv6 ≥ logDeriv6 xL ≥ 0 on [w, xL] => logAbsScaled w ≤ logAbsScaled xL
    have hmono : MonotoneOn (logAbsScaled t) (Set.Icc w xL) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc w xL)
      · exact fun z hz => (hasDerivAt_logAbsScaled t k (lt_of_lt_of_le hw1 hz.1)
          (lt_trans (lt_of_le_of_lt hz.2 hLR) hxR2)).continuousAt.continuousWithinAt
      · intro z hz; rw [interior_Icc] at hz
        exact (hasDerivAt_logAbsScaled t k (lt_trans hw1 hz.1)
          (lt_trans (lt_trans hz.2 hLR) hxR2)).differentiableAt.differentiableWithinAt
      · intro z hz; rw [interior_Icc] at hz
        have hz1 : lobeRoot ⟨k.1, by omega⟩ < z := lt_trans hw1 hz.1
        have hz2 : z < lobeRoot ⟨k.1 + 1, by omega⟩ := lt_trans (lt_trans hz.2 hLR) hxR2
        rw [(hasDerivAt_logAbsScaled t k hz1 hz2).deriv]
        exact le_trans hdL (hanti ⟨hz1, hz2⟩ ⟨hxL1, lt_trans hLR hxR2⟩ hz.2.le)
    have hle := hmono ⟨le_rfl, hleft.le⟩ ⟨hleft.le, le_rfl⟩ hleft.le
    have hexp := Real.exp_le_exp.mpr hle
    rw [exp_logAbsScaled t k hw1 hw2, exp_logAbsScaled t k hxL1 (lt_trans hLR hxR2)] at hexp
    exact le_trans hexp (hbox xL ⟨le_rfl, hLR.le⟩)
  · push Not at hleft
    by_cases hmid : w ≤ xR
    · exact hbox w ⟨hleft, hmid⟩
    · push Not at hmid
      -- w ∈ (xR, r_{k+1}): logDeriv6 ≤ logDeriv6 xR ≤ 0 on [xR, w] => logAbsScaled w ≤ logAbsScaled xR
      have hanti_r : AntitoneOn (logAbsScaled t) (Set.Icc xR w) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc xR w)
        · exact fun z hz => (hasDerivAt_logAbsScaled t k (lt_trans hxL1 (lt_of_lt_of_le hLR hz.1))
            (lt_of_le_of_lt hz.2 hw2)).continuousAt.continuousWithinAt
        · intro z hz; rw [interior_Icc] at hz
          exact (hasDerivAt_logAbsScaled t k (lt_trans hxL1 (lt_trans hLR hz.1))
            (lt_trans hz.2 hw2)).differentiableAt.differentiableWithinAt
        · intro z hz; rw [interior_Icc] at hz
          have hz1 : lobeRoot ⟨k.1, by omega⟩ < z := lt_trans (lt_trans hxL1 hLR) hz.1
          have hz2 : z < lobeRoot ⟨k.1 + 1, by omega⟩ := lt_trans hz.2 hw2
          rw [(hasDerivAt_logAbsScaled t k hz1 hz2).deriv]
          exact le_trans (hanti ⟨lt_trans hxL1 hLR, hxR2⟩ ⟨hz1, hz2⟩ hz.1.le) hdR
      have hle := hanti_r ⟨le_rfl, hmid.le⟩ ⟨hmid.le, le_rfl⟩ hmid.le
      have hexp := Real.exp_le_exp.mpr hle
      rw [exp_logAbsScaled t k hw1 hw2, exp_logAbsScaled t k (lt_trans hxL1 hLR) hxR2] at hexp
      exact le_trans hexp (hbox xR ⟨hLR.le, le_rfl⟩)

/-! ### Pure-`ℕ`/`ℤ` Kernel Checkers for 7-Lobe Bounds and Saddle Bounds -/

private def q4Num (p q : ℕ) : ℤ :=
  (p : ℤ) ^ 2 - 9 * (p : ℤ) * (q : ℤ) + 19 * (q : ℤ) ^ 2

private def q5Num (p q : ℕ) : ℤ :=
  2 * (p : ℤ) ^ 2 - 17 * (p : ℤ) * (q : ℤ) + 34 * (q : ℤ) ^ 2

private def inOpenLobeCheck (k : ℕ) (p q : ℕ) : Bool :=
  if Nat.beq q 0 then false
  else
    let v4 := q4Num p q
    let v5 := q5Num p q
    match k with
    | 0 => decide (3 * q < p ∧ 4 * p < 17 * q ∧ 0 < v5)
    | 1 => decide (3 * q < p ∧ p < 4 * q ∧ v5 < 0 ∧ 0 < v4)
    | 2 => decide (3 * q < p ∧ p < 4 * q ∧ v4 < 0)
    | 3 => decide (4 * q < p ∧ p < 5 * q)
    | 4 => decide (5 * q < p ∧ p < 6 * q ∧ v5 < 0)
    | 5 => decide (5 * q < p ∧ p < 6 * q ∧ 0 < v5 ∧ v4 < 0)
    | 6 => decide (9 * q < 2 * p ∧ p < 6 * q ∧ 0 < v4)
    | _ => false

private def logDerivSignCheck (t : SixTuple) (p q : ℕ) (wantNonneg : Bool) : Bool :=
  let d0 : ℤ := (p : ℤ) - 3 * (q : ℤ)
  let d1 : ℤ := (p : ℤ) - 4 * (q : ℤ)
  let d2 : ℤ := (p : ℤ) - 6 * (q : ℤ)
  let d3 : ℤ := (p : ℤ) - 5 * (q : ℤ)
  let d4 : ℤ := q4Num p q
  let d5 : ℤ := q5Num p q
  let d6 : ℤ := (p : ℤ)
  let S : ℤ := d0 * d1 * d2 * d3 * d4 * d5 * d6
  if S == 0 then false
  else
    let N : ℤ :=
      (t.a : ℤ) * d1 * d2 * d3 * d4 * d5 * d6 +
      (t.b : ℤ) * d0 * d2 * d3 * d4 * d5 * d6 +
      (t.c : ℤ) * d0 * d1 * d3 * d4 * d5 * d6 +
      (t.d : ℤ) * d0 * d1 * d2 * d4 * d5 * d6 +
      (t.e : ℤ) * (2 * (p : ℤ) - 9 * (q : ℤ)) * d0 * d1 * d2 * d3 * d5 * d6 +
      (t.f : ℤ) * (4 * (p : ℤ) - 17 * (q : ℤ)) * d0 * d1 * d2 * d3 * d4 * d6 -
      (t.D : ℤ) * d0 * d1 * d2 * d3 * d4 * d5
    if wantNonneg then decide (0 ≤ S * N) else decide (S * N ≤ 0)

private def boxUpperCheck (t : SixTuple) (pL pR q uNum uDen : ℕ) : Bool :=
  if Nat.beq q 0 || Nat.beq uDen 0 then false
  else if !(decide (3 * q < pL ∧ pL < pR ∧ pR < 6 * q ∧ t.D ≤ t.deg)) then false
  else
    let b0 : ℕ := pR - 3 * q
    let b1 : ℕ := max (Int.natAbs ((pL : ℤ) - 4 * (q : ℤ))) (Int.natAbs ((pR : ℤ) - 4 * (q : ℤ)))
    let b2 : ℕ := 6 * q - pL
    let b3 : ℕ := max (Int.natAbs ((pL : ℤ) - 5 * (q : ℤ))) (Int.natAbs ((pR : ℤ) - 5 * (q : ℤ)))
    let b4 : ℕ := max (max (4 * Int.natAbs (q4Num pL q)) (4 * Int.natAbs (q4Num pR q)))
      (if decide (2 * pL ≤ 9 * q ∧ 9 * q ≤ 2 * pR) then 5 * q * q else 0)
    let b5 : ℕ := max (max (8 * Int.natAbs (q5Num pL q)) (8 * Int.natAbs (q5Num pR q)))
      (if decide (4 * pL ≤ 17 * q ∧ 17 * q ≤ 4 * pR) then 17 * q * q else 0)
    Nat.ble
      (uDen * b0 ^ t.a * b1 ^ t.b * b2 ^ t.c * b3 ^ t.d * b4 ^ t.e * b5 ^ t.f)
      (uNum * q ^ (t.deg - t.D) * 4 ^ t.e * 8 ^ t.f * pL ^ t.D)

private def lobeCertCheck (t : SixTuple) (k : ℕ) (br : LobeBracket) (uNum uDen : ℕ) : Bool :=
  inOpenLobeCheck k br.pL br.q &&
  inOpenLobeCheck k br.pR br.q &&
  Nat.ble (br.pL + 1) br.pR &&
  logDerivSignCheck t br.pL br.q true &&
  logDerivSignCheck t br.pR br.q false &&
  boxUpperCheck t br.pL br.pR br.q uNum uDen

private def saddleCheck (t : SixTuple) (sNum sDen : ℕ) : Bool :=
  if Nat.beq sDen 0 then false
  else
    Nat.ble
      (sDen * 29 ^ t.a * 33 ^ t.b * 41 ^ t.c * 37 ^ t.d * 1205 ^ t.e * 1139 ^ t.f * 4 ^ t.D)
      (sNum * 4 ^ (t.a + t.b + t.c + t.d + 2 * t.e) * 8 ^ t.f * 17 ^ t.D)

private theorem q4_at_div (p q : ℕ) (hq : (q : ℝ) ≠ 0) :
    ((p : ℝ) / q) ^ 2 - 9 * ((p : ℝ) / q) + 19 = (q4Num p q : ℝ) / (q : ℝ) ^ 2 := by
  unfold q4Num; push_cast; field_simp [hq]

private theorem q5_at_div (p q : ℕ) (hq : (q : ℝ) ≠ 0) :
    2 * ((p : ℝ) / q) ^ 2 - 17 * ((p : ℝ) / q) + 34 = (q5Num p q : ℝ) / (q : ℝ) ^ 2 := by
  unfold q5Num; push_cast; field_simp [hq]

private theorem inOpenLobeCheck_sound (k : Fin 7) {p q : ℕ}
    (h : inOpenLobeCheck k.1 p q = true) :
    0 < q ∧ lobeRoot ⟨k.1, by omega⟩ < (p : ℝ) / q ∧
      (p : ℝ) / q < lobeRoot ⟨k.1 + 1, by omega⟩ := by
  unfold inOpenLobeCheck at h
  have hq0 : q ≠ 0 := by
    intro h0; simp [h0] at h
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqpos
  have hqR2 : (0 : ℝ) < (q : ℝ) ^ 2 := pow_pos hqR 2
  have hbeq : Nat.beq q 0 = false := by
    cases hb : Nat.beq q 0 with
    | false => rfl
    | true => exfalso; exact hq0 (Nat.beq_eq.mp hb)
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
  have ho := lobeRoots_ordered
  set w : ℝ := (p : ℝ) / q
  have hq4w : w ^ 2 - 9 * w + 19 = (q4Num p q : ℝ) / (q : ℝ) ^ 2 := q4_at_div p q hqR.ne'
  have hq5w : 2 * w ^ 2 - 17 * w + 34 = (q5Num p q : ℝ) / (q : ℝ) ^ 2 := q5_at_div p q hqR.ne'
  refine ⟨hqpos, ?_⟩
  fin_cases k <;> simp only [lobeRoot] at h ⊢
  · rw [decide_eq_true_eq] at h
    have h1 : (3 : ℝ) < w := by
      rw [lt_div_iff₀ hqR]; exact_mod_cast h.1
    have h2 : w < 17 / 4 := by
      rw [div_lt_iff₀ hqR]
      have : (4 : ℝ) * p < 17 * q := by exact_mod_cast h.2.1
      linarith
    have hv5 : 0 < 2 * (w - rBeta1) * (w - rBeta2) := by
      rw [← q5_factor, hq5w]; exact div_pos (Int.cast_pos.mpr h.2.2) hqR2
    have hlt2 : w - rBeta2 < 0 := by linarith
    have hlt1 : w < rBeta1 := by nlinarith
    exact ⟨h1, hlt1⟩
  · rw [decide_eq_true_eq] at h
    have h1 : (3 : ℝ) < w := by rw [lt_div_iff₀ hqR]; exact_mod_cast h.1
    have h2 : w < 4 := by rw [div_lt_iff₀ hqR]; exact_mod_cast h.2.1
    have hv5 : 2 * (w - rBeta1) * (w - rBeta2) < 0 := by
      rw [← q5_factor, hq5w]; exact div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr h.2.2.1) hqR2
    have hv4 : 0 < (w - rAlpha1) * (w - rAlpha2) := by
      rw [← q4_factor, hq4w]; exact div_pos (Int.cast_pos.mpr h.2.2.2) hqR2
    have hgt1 : rBeta1 < w := by nlinarith
    have hlt2 : w < rAlpha1 := by nlinarith
    exact ⟨hgt1, hlt2⟩
  · rw [decide_eq_true_eq] at h
    have h1 : (3 : ℝ) < w := by rw [lt_div_iff₀ hqR]; exact_mod_cast h.1
    have h2 : w < 4 := by rw [div_lt_iff₀ hqR]; exact_mod_cast h.2.1
    have hv4 : (w - rAlpha1) * (w - rAlpha2) < 0 := by
      rw [← q4_factor, hq4w]; exact div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr h.2.2) hqR2
    exact ⟨by nlinarith, h2⟩
  · rw [decide_eq_true_eq] at h
    exact ⟨by rw [lt_div_iff₀ hqR]; exact_mod_cast h.1,
           by rw [div_lt_iff₀ hqR]; exact_mod_cast h.2⟩
  · rw [decide_eq_true_eq] at h
    have h1 : (5 : ℝ) < w := by rw [lt_div_iff₀ hqR]; exact_mod_cast h.1
    have h2 : w < 6 := by rw [div_lt_iff₀ hqR]; exact_mod_cast h.2.1
    have hv5 : 2 * (w - rBeta1) * (w - rBeta2) < 0 := by
      rw [← q5_factor, hq5w]; exact div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr h.2.2) hqR2
    exact ⟨h1, by nlinarith⟩
  · rw [decide_eq_true_eq] at h
    have h1 : (5 : ℝ) < w := by rw [lt_div_iff₀ hqR]; exact_mod_cast h.1
    have h2 : w < 6 := by rw [div_lt_iff₀ hqR]; exact_mod_cast h.2.1
    have hv5 : 0 < 2 * (w - rBeta1) * (w - rBeta2) := by
      rw [← q5_factor, hq5w]; exact div_pos (Int.cast_pos.mpr h.2.2.1) hqR2
    have hv4 : (w - rAlpha1) * (w - rAlpha2) < 0 := by
      rw [← q4_factor, hq4w]; exact div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr h.2.2.2) hqR2
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [decide_eq_true_eq] at h
    have h1 : (9 / 2 : ℝ) < w := by
      rw [lt_div_iff₀ hqR]
      have : (9 : ℝ) * q < 2 * p := by exact_mod_cast h.1
      linarith
    have h2 : w < 6 := by rw [div_lt_iff₀ hqR]; exact_mod_cast h.2.1
    have hv4 : 0 < (w - rAlpha1) * (w - rAlpha2) := by
      rw [← q4_factor, hq4w]; exact div_pos (Int.cast_pos.mpr h.2.2) hqR2
    exact ⟨by nlinarith, h2⟩

private theorem logDerivSignCheck_sound {t : SixTuple} {p q : ℕ} (hq : 0 < q)
    {wantNonneg : Bool} (h : logDerivSignCheck t p q wantNonneg = true) :
    if wantNonneg then 0 ≤ logDeriv6 t ((p : ℝ) / q) else logDeriv6 t ((p : ℝ) / q) ≤ 0 := by
  unfold logDerivSignCheck at h
  dsimp only at h
  set d0 : ℤ := (p : ℤ) - 3 * (q : ℤ)
  set d1 : ℤ := (p : ℤ) - 4 * (q : ℤ)
  set d2 : ℤ := (p : ℤ) - 6 * (q : ℤ)
  set d3 : ℤ := (p : ℤ) - 5 * (q : ℤ)
  set d4 : ℤ := q4Num p q
  set d5 : ℤ := q5Num p q
  set d6 : ℤ := (p : ℤ)
  set S : ℤ := d0 * d1 * d2 * d3 * d4 * d5 * d6
  have hSne : S ≠ 0 := by
    intro h0; simp [h0] at h
  have hSbeq : (S == 0) = false := beq_false_of_ne hSne
  simp only [hSbeq, Bool.false_eq_true, ↓reduceIte] at h
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hd0 : (d0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hSne (by simp [S, h0])
  have hd1 : (d1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hSne (by simp [S, h0])
  have hd2 : (d2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hSne (by simp [S, h0])
  have hd3 : (d3 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hSne (by simp [S, h0])
  have hd4 : (d4 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hSne (by simp [S, h0])
  have hd5 : (d5 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hSne (by simp [S, h0])
  have hd6 : (d6 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 => hSne (by simp [S, h0])
  have hSR : (S : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hSne
  set N : ℤ :=
    (t.a : ℤ) * d1 * d2 * d3 * d4 * d5 * d6 +
    (t.b : ℤ) * d0 * d2 * d3 * d4 * d5 * d6 +
    (t.c : ℤ) * d0 * d1 * d3 * d4 * d5 * d6 +
    (t.d : ℤ) * d0 * d1 * d2 * d4 * d5 * d6 +
    (t.e : ℤ) * (2 * (p : ℤ) - 9 * (q : ℤ)) * d0 * d1 * d2 * d3 * d5 * d6 +
    (t.f : ℤ) * (4 * (p : ℤ) - 17 * (q : ℤ)) * d0 * d1 * d2 * d3 * d4 * d6 -
    (t.D : ℤ) * d0 * d1 * d2 * d3 * d4 * d5
  have hld_eq : logDeriv6 t ((p : ℝ) / q) = (q : ℝ) * ((S : ℝ) * (N : ℝ)) / (S : ℝ) ^ 2 := by
    unfold logDeriv6
    rw [q4_at_div p q hqR.ne', q5_at_div p q hqR.ne']
    have hw3 : (p : ℝ) / q - 3 = (d0 : ℝ) / q := by dsimp only [d0]; push_cast; field_simp [hqR.ne']
    have hw4 : (p : ℝ) / q - 4 = (d1 : ℝ) / q := by dsimp only [d1]; push_cast; field_simp [hqR.ne']
    have hw6 : (p : ℝ) / q - 6 = (d2 : ℝ) / q := by dsimp only [d2]; push_cast; field_simp [hqR.ne']
    have hw5 : (p : ℝ) / q - 5 = (d3 : ℝ) / q := by dsimp only [d3]; push_cast; field_simp [hqR.ne']
    have h29 : 2 * ((p : ℝ) / q) - 9 = (2 * (p : ℝ) - 9 * (q : ℝ)) / q := by field_simp [hqR.ne']
    have h417 : 4 * ((p : ℝ) / q) - 17 = (4 * (p : ℝ) - 17 * (q : ℝ)) / q := by field_simp [hqR.ne']
    rw [hw3, hw4, hw6, hw5, h29, h417]
    have hS_cast : (S : ℝ) = (d0 : ℝ) * d1 * d2 * d3 * d4 * d5 * d6 := by dsimp only [S]; push_cast; rfl
    have hN_cast : (N : ℝ) =
        (t.a : ℝ) * d1 * d2 * d3 * d4 * d5 * d6 +
        (t.b : ℝ) * d0 * d2 * d3 * d4 * d5 * d6 +
        (t.c : ℝ) * d0 * d1 * d3 * d4 * d5 * d6 +
        (t.d : ℝ) * d0 * d1 * d2 * d4 * d5 * d6 +
        (t.e : ℝ) * (2 * (p : ℝ) - 9 * (q : ℝ)) * d0 * d1 * d2 * d3 * d5 * d6 +
        (t.f : ℝ) * (4 * (p : ℝ) - 17 * (q : ℝ)) * d0 * d1 * d2 * d3 * d4 * d6 -
        (t.D : ℝ) * d0 * d1 * d2 * d3 * d4 * d5 := by dsimp only [N]; push_cast; rfl
    have hpR : (p : ℝ) = (d6 : ℝ) := by dsimp only [d6]; push_cast; rfl
    have hq4R : (q4Num p q : ℝ) = (d4 : ℝ) := rfl
    have hq5R : (q5Num p q : ℝ) = (d5 : ℝ) := rfl
    rw [hS_cast, hN_cast, hq4R, hq5R]
    field_simp [hqR.ne', hd0, hd1, hd2, hd3, hd4, hd5, hd6, show (p : ℝ) ≠ 0 by rw [hpR]; exact hd6]
    rw [hpR]; ring
  rw [hld_eq]
  cases wantNonneg with
  | true =>
    simp only [↓reduceIte, decide_eq_true_eq] at h ⊢
    have hSN : (0 : ℝ) ≤ (S : ℝ) * (N : ℝ) := by exact_mod_cast h
    exact div_nonneg (mul_nonneg hqR.le hSN) (sq_nonneg _)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h ⊢
    have hSN : (S : ℝ) * (N : ℝ) ≤ 0 := by exact_mod_cast h
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hqR.le hSN) (sq_nonneg _)

private theorem boxUpperCheck_sound {t : SixTuple} {pL pR q uNum uDen : ℕ}
    (h : boxUpperCheck t pL pR q uNum uDen = true) :
    ∀ w ∈ Set.Icc ((pL : ℝ) / q) ((pR : ℝ) / q),
      |evalR t w| / w ^ t.D ≤ (uNum : ℝ) / (uDen : ℝ) := by
  unfold boxUpperCheck at h
  have hq0 : q ≠ 0 := by intro h0; simp [h0] at h
  have huDen0 : uDen ≠ 0 := by intro h0; simp [h0] at h
  have hqbeq : Nat.beq q 0 = false := by
    cases hb : Nat.beq q 0 with
    | false => rfl
    | true => exfalso; exact hq0 (Nat.beq_eq.mp hb)
  have hubeq : Nat.beq uDen 0 = false := by
    cases hb : Nat.beq uDen 0 with
    | false => rfl
    | true => exfalso; exact huDen0 (Nat.beq_eq.mp hb)
  simp only [hqbeq, hubeq, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at h
  have hord : 3 * q < pL ∧ pL < pR ∧ pR < 6 * q ∧ t.D ≤ t.deg := by
    by_contra hc
    have hd : decide (3 * q < pL ∧ pL < pR ∧ pR < 6 * q ∧ t.D ≤ t.deg) = false :=
      decide_eq_false hc
    simp [hd] at h
  have hd_true : decide (3 * q < pL ∧ pL < pR ∧ pR < 6 * q ∧ t.D ≤ t.deg) = true :=
    decide_eq_true hord
  simp only [hd_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at h
  set b0 : ℕ := pR - 3 * q
  set b1 : ℕ := max (Int.natAbs ((pL : ℤ) - 4 * (q : ℤ))) (Int.natAbs ((pR : ℤ) - 4 * (q : ℤ)))
  set b2 : ℕ := 6 * q - pL
  set b3 : ℕ := max (Int.natAbs ((pL : ℤ) - 5 * (q : ℤ))) (Int.natAbs ((pR : ℤ) - 5 * (q : ℤ)))
  set b4 : ℕ := max (max (4 * Int.natAbs (q4Num pL q)) (4 * Int.natAbs (q4Num pR q)))
    (if decide (2 * pL ≤ 9 * q ∧ 9 * q ≤ 2 * pR) then 5 * q * q else 0)
  set b5 : ℕ := max (max (8 * Int.natAbs (q5Num pL q)) (8 * Int.natAbs (q5Num pR q)))
    (if decide (4 * pL ≤ 17 * q ∧ 17 * q ≤ 4 * pR) then 17 * q * q else 0)
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
  have huDenR : (0 : ℝ) < (uDen : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero huDen0)
  have hpLR : (0 : ℝ) < (pL : ℝ) := by
    have : 0 < pL := by omega
    exact Nat.cast_pos.mpr this
  intro w hw
  have hw_lo : (pL : ℝ) / q ≤ w := hw.1
  have hw_hi : w ≤ (pR : ℝ) / q := hw.2
  have hw_gt3 : (3 : ℝ) < w := by
    have : (3 : ℝ) < (pL : ℝ) / q := by rw [lt_div_iff₀ hqR]; exact_mod_cast hord.1
    linarith
  have hw_lt6 : w < 6 := by
    have : (pR : ℝ) / q < 6 := by rw [div_lt_iff₀ hqR]; exact_mod_cast hord.2.2.1
    linarith
  have hb0 : |w - 3| ≤ (b0 : ℝ) / q := by
    rw [abs_of_pos (by linarith), le_div_iff₀ hqR]
    have hsub : (b0 : ℝ) = (pR : ℝ) - 3 * q := by
      dsimp only [b0]; rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hsub]
    have h1 : w * q ≤ pR := (le_div_iff₀ hqR).mp hw_hi
    linarith
  have hb1 : |w - 4| ≤ (b1 : ℝ) / q := by
    have hL : |(pL : ℝ) / q - 4| ≤ (b1 : ℝ) / q := by
      have h1 : (Int.natAbs ((pL : ℤ) - 4 * (q : ℤ)) : ℝ) ≤ (b1 : ℝ) :=
        Nat.cast_le.mpr (le_max_left _ _)
      have h2 : |(pL : ℝ) / q - 4| = (Int.natAbs ((pL : ℤ) - 4 * (q : ℤ)) : ℝ) / q := by
        rw [show (pL : ℝ) / q - 4 = (((pL : ℤ) - 4 * (q : ℤ) : ℤ) : ℝ) / q by
            push_cast; field_simp [hqR.ne'],
          abs_div, abs_of_pos hqR, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
      rw [h2]; exact div_le_div_of_nonneg_right h1 hqR.le
    have hR : |(pR : ℝ) / q - 4| ≤ (b1 : ℝ) / q := by
      have h1 : (Int.natAbs ((pR : ℤ) - 4 * (q : ℤ)) : ℝ) ≤ (b1 : ℝ) :=
        Nat.cast_le.mpr (le_max_right _ _)
      have h2 : |(pR : ℝ) / q - 4| = (Int.natAbs ((pR : ℤ) - 4 * (q : ℤ)) : ℝ) / q := by
        rw [show (pR : ℝ) / q - 4 = (((pR : ℤ) - 4 * (q : ℤ) : ℤ) : ℝ) / q by
            push_cast; field_simp [hqR.ne'],
          abs_div, abs_of_pos hqR, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
      rw [h2]; exact div_le_div_of_nonneg_right h1 hqR.le
    rw [abs_le] at hL hR ⊢; constructor <;> linarith
  have hb2 : |w - 6| ≤ (b2 : ℝ) / q := by
    rw [abs_of_neg (by linarith), le_div_iff₀ hqR]
    have hsub : (b2 : ℝ) = 6 * q - (pL : ℝ) := by
      dsimp only [b2]; rw [Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hsub]
    have h1 : (pL : ℝ) ≤ w * q := by rwa [div_le_iff₀ hqR] at hw_lo
    linarith
  have hb3 : |w - 5| ≤ (b3 : ℝ) / q := by
    have hL : |(pL : ℝ) / q - 5| ≤ (b3 : ℝ) / q := by
      have h1 : (Int.natAbs ((pL : ℤ) - 5 * (q : ℤ)) : ℝ) ≤ (b3 : ℝ) :=
        Nat.cast_le.mpr (le_max_left _ _)
      have h2 : |(pL : ℝ) / q - 5| = (Int.natAbs ((pL : ℤ) - 5 * (q : ℤ)) : ℝ) / q := by
        rw [show (pL : ℝ) / q - 5 = (((pL : ℤ) - 5 * (q : ℤ) : ℤ) : ℝ) / q by
            push_cast; field_simp [hqR.ne'],
          abs_div, abs_of_pos hqR, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
      rw [h2]; exact div_le_div_of_nonneg_right h1 hqR.le
    have hR : |(pR : ℝ) / q - 5| ≤ (b3 : ℝ) / q := by
      have h1 : (Int.natAbs ((pR : ℤ) - 5 * (q : ℤ)) : ℝ) ≤ (b3 : ℝ) :=
        Nat.cast_le.mpr (le_max_right _ _)
      have h2 : |(pR : ℝ) / q - 5| = (Int.natAbs ((pR : ℤ) - 5 * (q : ℤ)) : ℝ) / q := by
        rw [show (pR : ℝ) / q - 5 = (((pR : ℤ) - 5 * (q : ℤ) : ℤ) : ℝ) / q by
            push_cast; field_simp [hqR.ne'],
          abs_div, abs_of_pos hqR, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
      rw [h2]; exact div_le_div_of_nonneg_right h1 hqR.le
    rw [abs_le] at hL hR ⊢; constructor <;> linarith
  have hb4 : |w ^ 2 - 9 * w + 19| ≤ (b4 : ℝ) / (4 * (q : ℝ) ^ 2) := by
    have hq4L : |((pL : ℝ) / q) ^ 2 - 9 * ((pL : ℝ) / q) + 19| ≤ (b4 : ℝ) / (4 * (q : ℝ) ^ 2) := by
      rw [q4_at_div pL q hqR.ne', abs_div, abs_of_pos (pow_pos hqR 2),
          ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have h1 : (4 * Int.natAbs (q4Num pL q) : ℝ) ≤ (b4 : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
      rw [div_le_div_iff₀ (pow_pos hqR 2) (by positivity)]
      nlinarith only [h1, pow_pos hqR 2]
    have hq4R : |((pR : ℝ) / q) ^ 2 - 9 * ((pR : ℝ) / q) + 19| ≤ (b4 : ℝ) / (4 * (q : ℝ) ^ 2) := by
      rw [q4_at_div pR q hqR.ne', abs_div, abs_of_pos (pow_pos hqR 2),
          ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have h1 : (4 * Int.natAbs (q4Num pR q) : ℝ) ≤ (b4 : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
      rw [div_le_div_iff₀ (pow_pos hqR 2) (by positivity)]
      nlinarith only [h1, pow_pos hqR 2]
    -- Convexity of q4(w) = (w - 9/2)^2 - 5/4: upper bounded by max of endpoints; lower bounded by endpoints or -5/4!
    have hup : w ^ 2 - 9 * w + 19 ≤ (b4 : ℝ) / (4 * (q : ℝ) ^ 2) := by
      have hcvx : w ^ 2 - 9 * w + 19 ≤
          max (((pL : ℝ) / q) ^ 2 - 9 * ((pL : ℝ) / q) + 19)
              (((pR : ℝ) / q) ^ 2 - 9 * ((pR : ℝ) / q) + 19) := by
        rw [le_max_iff]
        by_cases hw92 : w ≤ 9 / 2
        · left; nlinarith [hw_lo]
        · right; nlinarith [hw_hi]
      exact le_trans hcvx (max_le (le_trans (le_abs_self _) hq4L) (le_trans (le_abs_self _) hq4R))
    have hdn : -((b4 : ℝ) / (4 * (q : ℝ) ^ 2)) ≤ w ^ 2 - 9 * w + 19 := by
      by_cases hmid : 2 * pL ≤ 9 * q ∧ 9 * q ≤ 2 * pR
      · have h54 : (5 / 4 : ℝ) ≤ (b4 : ℝ) / (4 * (q : ℝ) ^ 2) := by
          have h1 : (5 * q * q : ℝ) ≤ (b4 : ℝ) := by
            have hd' : decide (2 * pL ≤ 9 * q ∧ 9 * q ≤ 2 * pR) = true := decide_eq_true hmid
            have hle : (if decide (2 * pL ≤ 9 * q ∧ 9 * q ≤ 2 * pR) then 5 * q * q else 0) ≤ b4 :=
              le_max_right _ _
            rw [hd'] at hle; exact_mod_cast hle
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith only [h1]
        have hmin : -(5 / 4 : ℝ) ≤ w ^ 2 - 9 * w + 19 := by nlinarith only [sq_nonneg (w - 9 / 2)]
        linarith only [h54, hmin]
      · -- 9/2 ∉ [pL/q, pR/q], so q4 is monotone on [pL/q, pR/q]!
        have hcase : (pR : ℝ) / q < 9 / 2 ∨ 9 / 2 < (pL : ℝ) / q := by
          by_cases h1 : 9 * q < 2 * pL
          · right; rw [lt_div_iff₀ hqR]; have : (9 : ℝ) * q < 2 * pL := by exact_mod_cast h1
            linarith only [this]
          · left; have h2 : 2 * pR < 9 * q := by omega
            rw [div_lt_iff₀ hqR]; have : (2 : ℝ) * pR < 9 * q := by exact_mod_cast h2
            linarith only [this]
        rcases hcase with hlt | hgt
        · have : ((pR : ℝ) / q) ^ 2 - 9 * ((pR : ℝ) / q) + 19 ≤ w ^ 2 - 9 * w + 19 := by
            nlinarith only [hw_hi, hlt]
          linarith only [this, (abs_le.mp hq4R).1]
        · have : ((pL : ℝ) / q) ^ 2 - 9 * ((pL : ℝ) / q) + 19 ≤ w ^ 2 - 9 * w + 19 := by
            nlinarith only [hw_lo, hgt]
          linarith only [this, (abs_le.mp hq4L).1]
    exact abs_le.mpr ⟨hdn, hup⟩
  have hb5 : |2 * w ^ 2 - 17 * w + 34| ≤ (b5 : ℝ) / (8 * (q : ℝ) ^ 2) := by
    have hq5L : |2 * ((pL : ℝ) / q) ^ 2 - 17 * ((pL : ℝ) / q) + 34| ≤ (b5 : ℝ) / (8 * (q : ℝ) ^ 2) := by
      rw [q5_at_div pL q hqR.ne', abs_div, abs_of_pos (pow_pos hqR 2),
          ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have h1 : (8 * Int.natAbs (q5Num pL q) : ℝ) ≤ (b5 : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _)
      rw [div_le_div_iff₀ (pow_pos hqR 2) (by positivity)]
      nlinarith only [h1, pow_pos hqR 2]
    have hq5R : |2 * ((pR : ℝ) / q) ^ 2 - 17 * ((pR : ℝ) / q) + 34| ≤ (b5 : ℝ) / (8 * (q : ℝ) ^ 2) := by
      rw [q5_at_div pR q hqR.ne', abs_div, abs_of_pos (pow_pos hqR 2),
          ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have h1 : (8 * Int.natAbs (q5Num pR q) : ℝ) ≤ (b5 : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
      rw [div_le_div_iff₀ (pow_pos hqR 2) (by positivity)]
      nlinarith only [h1, pow_pos hqR 2]
    have hup : 2 * w ^ 2 - 17 * w + 34 ≤ (b5 : ℝ) / (8 * (q : ℝ) ^ 2) := by
      have hcvx : 2 * w ^ 2 - 17 * w + 34 ≤
          max (2 * ((pL : ℝ) / q) ^ 2 - 17 * ((pL : ℝ) / q) + 34)
              (2 * ((pR : ℝ) / q) ^ 2 - 17 * ((pR : ℝ) / q) + 34) := by
        rw [le_max_iff]
        by_cases hw17 : w ≤ 17 / 4
        · left; nlinarith only [hw_lo, hw17]
        · right; nlinarith only [hw_hi, hw17]
      exact le_trans hcvx (max_le (le_trans (le_abs_self _) hq5L) (le_trans (le_abs_self _) hq5R))
    have hdn : -((b5 : ℝ) / (8 * (q : ℝ) ^ 2)) ≤ 2 * w ^ 2 - 17 * w + 34 := by
      by_cases hmid : 4 * pL ≤ 17 * q ∧ 17 * q ≤ 4 * pR
      · have h178 : (17 / 8 : ℝ) ≤ (b5 : ℝ) / (8 * (q : ℝ) ^ 2) := by
          have h1 : (17 * q * q : ℝ) ≤ (b5 : ℝ) := by
            have hd' : decide (4 * pL ≤ 17 * q ∧ 17 * q ≤ 4 * pR) = true := decide_eq_true hmid
            have hle : (if decide (4 * pL ≤ 17 * q ∧ 17 * q ≤ 4 * pR) then 17 * q * q else 0) ≤ b5 :=
              le_max_right _ _
            rw [hd'] at hle; exact_mod_cast hle
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith only [h1]
        have hmin : -(17 / 8 : ℝ) ≤ 2 * w ^ 2 - 17 * w + 34 := by nlinarith only [sq_nonneg (w - 17 / 4)]
        linarith only [h178, hmin]
      · have hcase : (pR : ℝ) / q < 17 / 4 ∨ 17 / 4 < (pL : ℝ) / q := by
          by_cases h1 : 17 * q < 4 * pL
          · right; rw [lt_div_iff₀ hqR]; have : (17 : ℝ) * q < 4 * pL := by exact_mod_cast h1
            linarith only [this]
          · left; have h2 : 4 * pR < 17 * q := by omega
            rw [div_lt_iff₀ hqR]; have : (4 : ℝ) * pR < 17 * q := by exact_mod_cast h2
            linarith only [this]
        rcases hcase with hlt | hgt
        · have : 2 * ((pR : ℝ) / q) ^ 2 - 17 * ((pR : ℝ) / q) + 34 ≤ 2 * w ^ 2 - 17 * w + 34 := by
            nlinarith only [hw_hi, hlt]
          linarith only [this, (abs_le.mp hq5R).1]
        · have : 2 * ((pL : ℝ) / q) ^ 2 - 17 * ((pL : ℝ) / q) + 34 ≤ 2 * w ^ 2 - 17 * w + 34 := by
            nlinarith only [hw_lo, hgt]
          linarith only [this, (abs_le.mp hq5L).1]
    exact abs_le.mpr ⟨hdn, hup⟩
  -- Combine all 6 factor bounds and lower bound w^D ≥ (pL/q)^D!
  have hnum : |evalR t w| ≤
      ((b0 : ℝ) / q) ^ t.a * ((b1 : ℝ) / q) ^ t.b * ((b2 : ℝ) / q) ^ t.c * ((b3 : ℝ) / q) ^ t.d *
        ((b4 : ℝ) / (4 * (q : ℝ) ^ 2)) ^ t.e * ((b5 : ℝ) / (8 * (q : ℝ) ^ 2)) ^ t.f := by
    unfold evalR
    simp only [abs_mul, abs_pow]
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul
      (pow_le_pow_left₀ (abs_nonneg _) hb0 _) (pow_le_pow_left₀ (abs_nonneg _) hb1 _)
      (by positivity) (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) hb2 _)
      (by positivity) (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) hb3 _)
      (by positivity) (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) hb4 _)
      (by positivity) (by positivity)) (pow_le_pow_left₀ (abs_nonneg _) hb5 _)
      (by positivity) (by positivity)
  have hden : ((pL : ℝ) / q) ^ t.D ≤ w ^ t.D :=
    pow_le_pow_left₀ (div_nonneg hpLR.le hqR.le) hw_lo t.D
  have hdiv : |evalR t w| / w ^ t.D ≤
      (((b0 : ℝ) / q) ^ t.a * ((b1 : ℝ) / q) ^ t.b * ((b2 : ℝ) / q) ^ t.c * ((b3 : ℝ) / q) ^ t.d *
        ((b4 : ℝ) / (4 * (q : ℝ) ^ 2)) ^ t.e * ((b5 : ℝ) / (8 * (q : ℝ) ^ 2)) ^ t.f) /
        ((pL : ℝ) / q) ^ t.D :=
    div_le_div₀ (by positivity) hnum (pow_pos (div_pos hpLR hqR) t.D) hden
  have hnatR : ((uDen * b0 ^ t.a * b1 ^ t.b * b2 ^ t.c * b3 ^ t.d * b4 ^ t.e * b5 ^ t.f : ℕ) : ℝ) ≤
      ((uNum * q ^ (t.deg - t.D) * 4 ^ t.e * 8 ^ t.f * pL ^ t.D : ℕ) : ℝ) := Nat.cast_le.mpr h
  push_cast at hnatR
  have hqpow : (q : ℝ) ^ t.a * (q : ℝ) ^ t.b * (q : ℝ) ^ t.c * (q : ℝ) ^ t.d *
      ((q : ℝ) ^ 2) ^ t.e * ((q : ℝ) ^ 2) ^ t.f = (q : ℝ) ^ (t.deg - t.D) * (q : ℝ) ^ t.D := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    have hDle : t.D ≤ t.deg := hord.2.2.2
    unfold SixTuple.deg at hDle ⊢; omega
  have hrhs_eq :
      (((b0 : ℝ) / q) ^ t.a * ((b1 : ℝ) / q) ^ t.b * ((b2 : ℝ) / q) ^ t.c * ((b3 : ℝ) / q) ^ t.d *
        ((b4 : ℝ) / (4 * (q : ℝ) ^ 2)) ^ t.e * ((b5 : ℝ) / (8 * (q : ℝ) ^ 2)) ^ t.f) /
        ((pL : ℝ) / q) ^ t.D =
      ((b0 : ℝ) ^ t.a * (b1 : ℝ) ^ t.b * (b2 : ℝ) ^ t.c * (b3 : ℝ) ^ t.d *
        (b4 : ℝ) ^ t.e * (b5 : ℝ) ^ t.f) /
        ((q : ℝ) ^ (t.deg - t.D) * (4 : ℝ) ^ t.e * (8 : ℝ) ^ t.f * (pL : ℝ) ^ t.D) := by
    simp only [div_pow, mul_pow]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have hq_ne : (q : ℝ) ≠ 0 := hqR.ne'
    have hpL_ne : (pL : ℝ) ≠ 0 := hpLR.ne'
    field_simp [hq_ne, hpL_ne]
    rw [show (b0 : ℝ) ^ t.a * (b1 : ℝ) ^ t.b * (b2 : ℝ) ^ t.c * (b3 : ℝ) ^ t.d *
          (b4 : ℝ) ^ t.e * (b5 : ℝ) ^ t.f * (q : ℝ) ^ (t.deg - t.D) * (q : ℝ) ^ t.D =
        (b0 : ℝ) ^ t.a * (b1 : ℝ) ^ t.b * (b2 : ℝ) ^ t.c * (b3 : ℝ) ^ t.d *
          (b4 : ℝ) ^ t.e * (b5 : ℝ) ^ t.f * ((q : ℝ) ^ (t.deg - t.D) * (q : ℝ) ^ t.D) by ring,
      ← hqpow]
    ring
  refine le_trans hdiv ?_
  rw [hrhs_eq, div_le_div_iff₀ (by positivity) huDenR]
  linarith

private theorem lobeCertCheck_sound {t : SixTuple} (hD1 : 1 ≤ t.D) (h3 : t.D ≤ t.a + t.c)
    (ha : 1 ≤ t.a) (hb : 1 ≤ t.b) (hc : 1 ≤ t.c) (hd : 1 ≤ t.d) (he : 1 ≤ t.e) (hf : 1 ≤ t.f)
    (k : Fin 7) {br : LobeBracket} {uNum uDen : ℕ}
    (h : lobeCertCheck t k.1 br uNum uDen = true) :
    ∀ w ∈ Set.Icc (lobeRoot ⟨k.1, by omega⟩) (lobeRoot ⟨k.1 + 1, by omega⟩),
      |evalR t w| / w ^ t.D ≤ (uNum : ℝ) / (uDen : ℝ) := by
  unfold lobeCertCheck at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hL, hR⟩, hLR⟩, hdL⟩, hdR⟩, hbox⟩ := h
  have hL' := inOpenLobeCheck_sound k hL
  have hR' := inOpenLobeCheck_sound k hR
  have hqR : (0 : ℝ) < (br.q : ℝ) := Nat.cast_pos.mpr hL'.1
  have hLR_R : (br.pL : ℝ) / br.q < (br.pR : ℝ) / br.q :=
    div_lt_div_of_pos_right (by exact_mod_cast (show br.pL < br.pR by omega)) hqR
  have hdL' := logDerivSignCheck_sound hL'.1 hdL
  have hdR' := logDerivSignCheck_sound hL'.1 hdR
  simp only [↓reduceIte, Bool.false_eq_true] at hdL' hdR'
  have hbox' := boxUpperCheck_sound hbox
  exact lobe_sup_of_bracket hD1 h3 ha hb hc hd he hf k (by positivity)
    hL'.2.1 hR'.2.2 hLR_R hdL' hdR' hbox'

private def all7LobesCheck (t : SixTuple) (brs : List LobeBracket)
    (u1Num u1Den u2Num u2Den : ℕ) : Bool :=
  match brs with
  | [b0, b1, b2, b3, b4, b5, b6] =>
      lobeCertCheck t 0 b0 u1Num u1Den &&
      lobeCertCheck t 1 b1 u1Num u1Den &&
      lobeCertCheck t 2 b2 u1Num u1Den &&
      lobeCertCheck t 3 b3 u2Num u2Den &&
      lobeCertCheck t 4 b4 u2Num u2Den &&
      lobeCertCheck t 5 b5 u2Num u2Den &&
      lobeCertCheck t 6 b6 u2Num u2Den
  | _ => false

private theorem all7LobesCheck_sound {t : SixTuple} (hD1 : 1 ≤ t.D) (h3 : t.D ≤ t.a + t.c)
    (ha : 1 ≤ t.a) (hb : 1 ≤ t.b) (hc : 1 ≤ t.c) (hd : 1 ≤ t.d) (he : 1 ≤ t.e) (hf : 1 ≤ t.f)
    {brs : List LobeBracket} {u1Num u1Den u2Num u2Den : ℕ}
    (h : all7LobesCheck t brs u1Num u1Den u2Num u2Den = true) :
    (∀ w ∈ Set.Icc (3 : ℝ) 4, |evalR t w| / w ^ t.D ≤ (u1Num : ℝ) / (u1Den : ℝ)) ∧
    (∀ w ∈ Set.Icc (4 : ℝ) 6, |evalR t w| / w ^ t.D ≤ (u2Num : ℝ) / (u2Den : ℝ)) := by
  unfold all7LobesCheck at h
  rcases brs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at h; done)
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3'⟩, h4⟩, h5⟩, h6⟩ := h
  have s0 := lobeCertCheck_sound hD1 h3 ha hb hc hd he hf ⟨0, by decide⟩ h0
  have s1 := lobeCertCheck_sound hD1 h3 ha hb hc hd he hf ⟨1, by decide⟩ h1
  have s2 := lobeCertCheck_sound hD1 h3 ha hb hc hd he hf ⟨2, by decide⟩ h2
  have s3 := lobeCertCheck_sound hD1 h3 ha hb hc hd he hf ⟨3, by decide⟩ h3'
  have s4 := lobeCertCheck_sound hD1 h3 ha hb hc hd he hf ⟨4, by decide⟩ h4
  have s5 := lobeCertCheck_sound hD1 h3 ha hb hc hd he hf ⟨5, by decide⟩ h5
  have s6 := lobeCertCheck_sound hD1 h3 ha hb hc hd he hf ⟨6, by decide⟩ h6
  simp only [lobeRoot] at s0 s1 s2 s3 s4 s5 s6
  constructor
  · intro w hw
    by_cases hw1 : w ≤ rBeta1
    · exact s0 w ⟨hw.1, hw1⟩
    · by_cases hw2 : w ≤ rAlpha1
      · exact s1 w ⟨le_of_not_ge hw1, hw2⟩
      · exact s2 w ⟨le_of_not_ge hw2, hw.2⟩
  · intro w hw
    by_cases hw1 : w ≤ 5
    · exact s3 w ⟨hw.1, hw1⟩
    · by_cases hw2 : w ≤ rBeta2
      · exact s4 w ⟨le_of_not_ge hw1, hw2⟩
      · by_cases hw3 : w ≤ rAlpha2
        · exact s5 w ⟨le_of_not_ge hw2, hw3⟩
        · exact s6 w ⟨le_of_not_ge hw3, hw.2⟩

private theorem saddleCheck_sound {t : SixTuple} {sNum sDen : ℕ}
    (h : saddleCheck t sNum sDen = true) :
    evalPosR t ((17 : ℝ) / 4) / ((17 : ℝ) / 4) ^ t.D ≤ (sNum : ℝ) / (sDen : ℝ) := by
  unfold saddleCheck at h
  have hs0 : sDen ≠ 0 := by intro h0; simp [h0] at h
  have hbeq : Nat.beq sDen 0 = false := by
    cases hb : Nat.beq sDen 0 with
    | false => rfl
    | true => exfalso; exact hs0 (Nat.beq_eq.mp hb)
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at h
  have hnatR : ((sDen * 29 ^ t.a * 33 ^ t.b * 41 ^ t.c * 37 ^ t.d *
      1205 ^ t.e * 1139 ^ t.f * 4 ^ t.D : ℕ) : ℝ) ≤
      ((sNum * 4 ^ (t.a + t.b + t.c + t.d + 2 * t.e) * 8 ^ t.f * 17 ^ t.D : ℕ) : ℝ) :=
    Nat.cast_le.mpr h
  push_cast at hnatR
  have hsDenR : (0 : ℝ) < (sDen : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
  have hval : evalPosR t ((17 : ℝ) / 4) / ((17 : ℝ) / 4) ^ t.D =
      ((29 : ℝ) ^ t.a * (33 : ℝ) ^ t.b * (41 : ℝ) ^ t.c * (37 : ℝ) ^ t.d *
        (1205 : ℝ) ^ t.e * (1139 : ℝ) ^ t.f * (4 : ℝ) ^ t.D) /
      ((4 : ℝ) ^ (t.a + t.b + t.c + t.d + 2 * t.e) * (8 : ℝ) ^ t.f * (17 : ℝ) ^ t.D) := by
    unfold evalPosR
    have h0 : (17 : ℝ) / 4 + 3 = 29 / 4 := by norm_num
    have h1 : (17 : ℝ) / 4 + 4 = 33 / 4 := by norm_num
    have h2 : (17 : ℝ) / 4 + 6 = 41 / 4 := by norm_num
    have h3 : (17 : ℝ) / 4 + 5 = 37 / 4 := by norm_num
    have h4 : ((17 : ℝ) / 4) ^ 2 + 9 * ((17 : ℝ) / 4) + 19 = 1205 / 16 := by norm_num
    have h5 : 2 * ((17 : ℝ) / 4) ^ 2 + 17 * ((17 : ℝ) / 4) + 34 = 1139 / 8 := by norm_num
    rw [h0, h1, h2, h3, h4, h5]
    have h16 : (16 : ℝ) ^ t.e = (4 : ℝ) ^ (2 * t.e) := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul]
    simp only [div_pow, h16]
    rw [pow_add, pow_add, pow_add, pow_add]
    field_simp [show (4 : ℝ) ≠ 0 by norm_num, show (8 : ℝ) ≠ 0 by norm_num,
      show (17 : ℝ) ≠ 0 by norm_num]
  rw [hval, div_le_div_iff₀ (by positivity) hsDenR]
  linarith

end SevenLobeConcavityEngine

/-! ### Smooth-27720 LCM Exponential Bound, Unified Sub-Stepped Master Theorem, and 2-Step Farey Closure -/

section MasterSubstepAndFarey

private theorem exp_le_taylor9 {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp y ≤ (∑ m ∈ Finset.range 9, y ^ m / (m.factorial : ℝ)) +
      y ^ 9 * (10 / (Nat.factorial 9 * 9 : ℝ)) := by
  have hb := Real.exp_bound (x := y) (n := 9) (by rw [abs_of_nonneg hy0]; exact hy1) (by decide)
  rw [abs_le] at hb
  have h1 := hb.2
  rw [abs_of_nonneg hy0] at h1
  have h10 : ((9 : ℕ).succ : ℝ) / ((Nat.factorial 9 : ℝ) * (9 : ℕ)) =
      10 / (Nat.factorial 9 * 9 : ℝ) := by norm_num
  rw [h10] at h1; linarith

private theorem exp_1046_le_2277_800 : Real.exp ((1046 : ℝ) / 1000) ≤ 2277 / 800 := by
  have hhalf := exp_le_taylor9 (y := 523 / 1000) (by norm_num) (by norm_num)
  have hnum : (∑ m ∈ Finset.range 9, ((523 : ℝ) / 1000) ^ m / (m.factorial : ℝ)) +
      ((523 : ℝ) / 1000) ^ 9 * (10 / (Nat.factorial 9 * 9 : ℝ)) ≤ 1687083 / 1000000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have hle : Real.exp ((523 : ℝ) / 1000) ≤ 1687083 / 1000000 := le_trans hhalf hnum
  have hsplit : Real.exp ((1046 : ℝ) / 1000) =
      Real.exp ((523 : ℝ) / 1000) * Real.exp ((523 : ℝ) / 1000) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [hsplit]
  calc Real.exp ((523 : ℝ) / 1000) * Real.exp ((523 : ℝ) / 1000)
      ≤ (1687083 / 1000000 : ℝ) * (1687083 / 1000000) :=
        mul_le_mul hle hle (Real.exp_pos _).le (by norm_num)
    _ ≤ 2277 / 800 := by norm_num

/-- Unconditional Zero-PNT rational exponential bound on `lcmUpTo N` for ALL `N : ℕ`
(from `Collatz.SmoothChebyshevLcm.smooth27720_lcm_le_exp`). -/
theorem lcmUpTo_le_pow_2277_800 (N : ℕ) :
    (lcmUpTo N : ℝ) ≤ (2277 / 800 : ℝ) ^ N := by
  cases N with
  | zero => rw [lcmUpTo_zero]; norm_num
  | succ n =>
    have h1 := smooth27720_lcm_le_exp (n + 1) (by omega)
    change (lcmUpTo (n + 1) : ℝ) ≤ Real.exp ((1046 / 1000 : ℝ) * ((n + 1 : ℕ) : ℝ)) at h1
    rw [mul_comm, Real.exp_nat_mul] at h1
    exact le_trans h1 (pow_le_pow_left₀ (Real.exp_pos _).le exp_1046_le_2277_800 _)

private theorem log_4_3_le_29_100 : Real.log ((4 : ℝ) / 3) ≤ 29 / 100 := by
  have h2 := log2_lt_hi
  have h3 := log3_gt_lo
  have h4 : Real.log ((4 : ℝ) / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show Real.log (4 : ℝ) = 2 * Real.log 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring]
  rw [h4]
  unfold log2NumHi at h2
  unfold log3NumLo at h3
  linarith

private theorem log_3_2_le_41_100 : Real.log ((3 : ℝ) / 2) ≤ 41 / 100 := by
  have h2 := log2_gt_lo
  have h3 := log3_lt_hi
  rw [Real.log_div (by norm_num) (by norm_num)]
  unfold log2NumLo at h2
  unfold log3NumHi at h3
  linarith

/-- Certified check for a single shifted sub-step entry `entry` at residue `r` with
uniform envelope constants `CE = ceNum / ceDen`, `CQ = cqNum / cqDen` and per-step
rates `rE = rENum / rEDen`, `rQ = rQNum / rQDen`. -/
private def shiftEntryValid (par r : ℕ)
    (rENum rEDen rQNum rQDen ceNum ceDen cqNum cqDen : ℕ) (entry : ShiftEntry) : Bool :=
  let t := entry.tuple
  let M := t.lcmParam
  decide (1 ≤ t.a ∧ 1 ≤ t.b ∧ 1 ≤ t.c ∧ 2 ≤ t.d ∧ 2 ≤ t.e ∧ 2 ≤ t.f ∧
    1 ≤ t.D ∧ t.D ≤ t.deg ∧
    t.b % 2 = 1 ∧ t.d % 2 = 0 ∧ t.e % 2 = 0 ∧ t.f % 2 = 0 ∧
    t.D ≤ t.a + t.c ∧ 2 * t.D ≤ 2 * t.b + t.c + t.f ∧
    (t.deg - t.D + t.c) % 2 = par) &&
  all7LobesCheck t entry.brackets
    (100 * ceNum * rENum ^ r * 800 ^ M) (29 * ceDen * rEDen ^ r * 2277 ^ M)
    (100 * ceNum * rENum ^ r * 800 ^ M) (41 * ceDen * rEDen ^ r * 2277 ^ M) &&
  saddleCheck t
    (cqNum * rQNum ^ r * 800 ^ M) (cqDen * rQDen ^ r * 2277 ^ M)

private def shiftSliceValid (par startIdx : ℕ)
    (rENum rEDen rQNum rQDen ceNum ceDen cqNum cqDen : ℕ) : List ShiftEntry → Bool
  | [] => true
  | e :: rest =>
      shiftEntryValid par startIdx rENum rEDen rQNum rQDen ceNum ceDen cqNum cqDen e &&
      shiftSliceValid par (startIdx + 1) rENum rEDen rQNum rQDen ceNum ceDen cqNum cqDen rest

private theorem shiftSliceValid_sound (par startIdx rENum rEDen rQNum rQDen ceNum ceDen cqNum cqDen : ℕ) :
    ∀ (L : List ShiftEntry),
      shiftSliceValid par startIdx rENum rEDen rQNum rQDen ceNum ceDen cqNum cqDen L = true →
      ∀ (i : ℕ) (hi : i < L.length),
        shiftEntryValid par (startIdx + i) rENum rEDen rQNum rQDen ceNum ceDen cqNum cqDen L[i] = true := by
  intro L
  induction L generalizing startIdx with
  | nil => intro _ i hi; simp at hi
  | cons e rest ih =>
    intro h i hi
    unfold shiftSliceValid at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i' =>
      have hi' : i' < rest.length := by simp at hi; omega
      have hrec := ih (startIdx + 1) h.2 i' hi'
      simpa [show startIdx + 1 + i' = startIdx + (i' + 1) by omega] using hrec

private theorem shiftEntryValid_sound {par r rENum rEDen rQNum rQDen ceNum ceDen cqNum cqDen : ℕ}
    (hrEDen : 0 < rEDen) (hrQDen : 0 < rQDen) (hceDen : 0 < ceDen) (hcqDen : 0 < cqDen)
    {entry : ShiftEntry}
    (h : shiftEntryValid par r rENum rEDen rQNum rQDen ceNum ceDen cqNum cqDen entry = true) :
    let t := entry.tuple
    t.D ≤ t.deg ∧ Odd t.b ∧ Even t.d ∧ Even t.e ∧ Even t.f ∧
    t.D ≤ t.a + t.c ∧ 2 * t.D ≤ 2 * t.b + t.c + t.f ∧
    (t.deg - t.D + t.c) % 2 = par ∧
    (∀ w ∈ Set.Icc (3 : ℝ) 4,
      (2277 / 800 : ℝ) ^ t.lcmParam * (29 / 100 : ℝ) * (|evalR t w| / w ^ t.D) ≤
        ((ceNum : ℝ) / ceDen) * ((rENum : ℝ) / rEDen) ^ r) ∧
    (∀ w ∈ Set.Icc (4 : ℝ) 6,
      (2277 / 800 : ℝ) ^ t.lcmParam * (41 / 100 : ℝ) * (|evalR t w| / w ^ t.D) ≤
        ((ceNum : ℝ) / ceDen) * ((rENum : ℝ) / rEDen) ^ r) ∧
    ((2277 / 800 : ℝ) ^ t.lcmParam * (evalPosR t ((17 : ℝ) / 4) / ((17 : ℝ) / 4) ^ t.D) ≤
      ((cqNum : ℝ) / cqDen) * ((rQNum : ℝ) / rQDen) ^ r) := by
  unfold shiftEntryValid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hprops, hlobes⟩, hsad⟩ := h
  set t := entry.tuple
  set M := t.lcmParam
  obtain ⟨ha, hb1, hc, hd2, he2, hf2, hD1, hDdeg, hbodd, hdeven, heeven, hfeven, h3, h4, hpar⟩ := hprops
  have hL := all7LobesCheck_sound hD1 h3 ha hb1 hc (by omega) (by omega) (by omega) hlobes
  have hS := saddleCheck_sound hsad
  have hrEDenR : (0 : ℝ) < (rEDen : ℝ) := Nat.cast_pos.mpr hrEDen
  have hrQDenR : (0 : ℝ) < (rQDen : ℝ) := Nat.cast_pos.mpr hrQDen
  have hceDenR : (0 : ℝ) < (ceDen : ℝ) := Nat.cast_pos.mpr hceDen
  have hcqDenR : (0 : ℝ) < (cqDen : ℝ) := Nat.cast_pos.mpr hcqDen
  refine ⟨hDdeg, Nat.odd_iff.mpr hbodd, Nat.even_iff.mpr hdeven, Nat.even_iff.mpr heeven,
    Nat.even_iff.mpr hfeven, h3, h4, hpar, ?_, ?_, ?_⟩
  · intro w hw
    have h1 := hL.1 w hw
    have hrew : ((100 * ceNum * rENum ^ r * 800 ^ M : ℕ) : ℝ) /
        ((29 * ceDen * rEDen ^ r * 2277 ^ M : ℕ) : ℝ) =
        (((ceNum : ℝ) / ceDen) * ((rENum : ℝ) / rEDen) ^ r) /
          ((2277 / 800 : ℝ) ^ M * (29 / 100 : ℝ)) := by
      push_cast; simp only [div_pow]; field_simp [hrEDenR.ne', hceDenR.ne']
    rw [hrew, le_div_iff₀' (by positivity)] at h1
    exact h1
  · intro w hw
    have h1 := hL.2 w hw
    have hrew : ((100 * ceNum * rENum ^ r * 800 ^ M : ℕ) : ℝ) /
        ((41 * ceDen * rEDen ^ r * 2277 ^ M : ℕ) : ℝ) =
        (((ceNum : ℝ) / ceDen) * ((rENum : ℝ) / rEDen) ^ r) /
          ((2277 / 800 : ℝ) ^ M * (41 / 100 : ℝ)) := by
      push_cast; simp only [div_pow]; field_simp [hrEDenR.ne', hceDenR.ne']
    rw [hrew, le_div_iff₀' (by positivity)] at h1
    exact h1
  · have hrew : ((cqNum * rQNum ^ r * 800 ^ M : ℕ) : ℝ) /
        ((cqDen * rQDen ^ r * 2277 ^ M : ℕ) : ℝ) =
        (((cqNum : ℝ) / cqDen) * ((rQNum : ℝ) / rQDen) ^ r) /
          ((2277 / 800 : ℝ) ^ M) := by
      push_cast; simp only [div_pow]; field_simp [hrQDenR.ne', hcqDenR.ne']
    rw [hrew, le_div_iff₀' (by positivity)] at hS
    exact hS

/-- **Unified Sub-Stepped (`ΔD = 1`) Master Linear-Form Theorem (One Sign)**:
for a certified base tuple `base` (`deg = 2·D₀`, `Even b,c,d,e,f`) and a certified `D₀`-entry
shifted table of parity `par` (`0` for `L > 0`, `1` for `L < 0`), every `(K, S)` in the hard
strip `K < S < 2K` with `1 ≤ 2·K·C_E` and matching sign of `L = S log 2 - K log 3` satisfies:
`1 / (2 · C_Q · rQ · (2 · C_E)^(κNum / κDen)) · K^(-(κNum / κDen)) ≤ |L|`. -/
private theorem substepped_linear_form_one_sign
    (base : SixTuple) (hD0_pos : 0 < base.D) (hdeg0 : base.deg = 2 * base.D)
    (hb0 : Even base.b) (hd0 : Even base.d) (he0 : Even base.e) (hf0 : Even base.f)
    (hpar0 : Even (base.D + base.c))
    (h3_0 : base.D ≤ base.a + base.c) (h4_0 : 2 * base.D ≤ 2 * base.b + base.c + base.f)
    {rE rQ C_E C_Q : ℝ} (hrE_pos : 0 < rE) (hrE_lt1 : rE < 1) (hrQ_ge1 : 1 ≤ rQ)
    (hCE_pos : 0 < C_E) (hCQ_pos : 0 < C_Q)
    (hbaseE : ∀ w ∈ Set.Icc (3 : ℝ) 6,
      (2277 / 800 : ℝ) ^ base.D * (|evalR base w| / w ^ base.D) ≤ rE ^ base.D)
    (hbaseQ : (2277 / 800 : ℝ) ^ base.D * (evalPosR base ((17 : ℝ) / 4) / ((17 : ℝ) / 4) ^ base.D) ≤
      rQ ^ base.D)
    {κNum κDen : ℕ} (hκNum : 0 < κNum) (hκDen : 0 < κDen)
    (hκ : rQ ^ κDen * rE ^ κNum ≤ 1)
    (par : ℕ)
    (table : Fin base.D → SixTuple)
    (htable : ∀ r : Fin base.D,
      let t := table r
      t.D ≤ t.deg ∧ Odd t.b ∧ Even t.d ∧ Even t.e ∧ Even t.f ∧
      t.D ≤ t.a + t.c ∧ 2 * t.D ≤ 2 * t.b + t.c + t.f ∧
      (t.deg - t.D + t.c) % 2 = par ∧
      (∀ w ∈ Set.Icc (3 : ℝ) 4,
        (2277 / 800 : ℝ) ^ t.lcmParam * (29 / 100 : ℝ) * (|evalR t w| / w ^ t.D) ≤ C_E * rE ^ r.1) ∧
      (∀ w ∈ Set.Icc (4 : ℝ) 6,
        (2277 / 800 : ℝ) ^ t.lcmParam * (41 / 100 : ℝ) * (|evalR t w| / w ^ t.D) ≤ C_E * rE ^ r.1) ∧
      ((2277 / 800 : ℝ) ^ t.lcmParam * (evalPosR t ((17 : ℝ) / 4) / ((17 : ℝ) / 4) ^ t.D) ≤
        C_Q * rQ ^ r.1))
    {K S : ℕ} (hK1 : 1 ≤ K) (hKS : K < S) (hS2K : S < 2 * K)
    (hK_large : 1 ≤ 2 * (K : ℝ) * C_E)
    (hsign : (par = 0 ∧ 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) ∨
             (par = 1 ∧ (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 < 0)) :
    (1 / (2 * C_Q * rQ * (2 * C_E) ^ ((κNum : ℝ) / (κDen : ℝ)))) *
      (K : ℝ) ^ (-((κNum : ℝ) / (κDen : ℝ))) ≤
      |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| := by
  classical
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hrQ_pos : 0 < rQ := lt_of_lt_of_le zero_lt_one hrQ_ge1
  set v1 : ℤ := (S : ℤ) - (K : ℤ)
  set v2 : ℤ := (S : ℤ) - 2 * (K : ℤ)
  have hv1 : 0 < v1 := by dsimp only [v1]; omega
  have hv2 : v2 < 0 := by dsimp only [v2]; omega
  have hv_sum : |(v1 : ℝ)| + |(v2 : ℝ)| = (K : ℝ) := by
    rw [abs_of_pos (Int.cast_pos.mpr hv1), abs_of_neg (Int.cast_lt_zero.mpr hv2)]
    dsimp only [v1, v2]; push_cast; ring
  set L : ℝ := (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3
  have hL_basis : L = (v1 : ℝ) * Real.log ((4 : ℝ) / 3) + (v2 : ℝ) * Real.log ((3 : ℝ) / 2) := by
    have h2 : Real.log (2 : ℝ) = Real.log ((4 : ℝ) / 3) + Real.log ((3 : ℝ) / 2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; congr 1; norm_num
    have h3 : Real.log (3 : ℝ) = Real.log ((4 : ℝ) / 3) + 2 * Real.log ((3 : ℝ) / 2) := by
      rw [show 2 * Real.log ((3 : ℝ) / 2) = Real.log (((3 : ℝ) / 2) ^ 2) by
          rw [Real.log_pow]; push_cast; ring,
        ← Real.log_mul (by norm_num) (by norm_num)]
      congr 1; norm_num
    dsimp only [L, v1, v2]; rw [h2, h3]; push_cast; ring
  have hex : ∃ m : ℕ, 2 * (K : ℝ) * C_E * rE ^ m < 1 := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos one_pos (by positivity : 0 < 2 * (K : ℝ) * C_E)) hrE_lt1
    refine ⟨m, ?_⟩
    rwa [lt_div_iff₀' (by positivity : 0 < 2 * (K : ℝ) * C_E)] at hm
  set m : ℕ := Nat.find hex
  have hm_lt : 2 * (K : ℝ) * C_E * rE ^ m < 1 := Nat.find_spec hex
  have hm_ge1 : 1 ≤ m := by
    by_contra hm0
    have hm_eq0 : m = 0 := by omega
    rw [hm_eq0, pow_zero, mul_one] at hm_lt
    linarith
  have hm_prev : 1 ≤ 2 * (K : ℝ) * C_E * rE ^ (m - 1) := by
    by_contra hlt; push Not at hlt
    exact Nat.find_min hex (show m - 1 < m by omega) hlt
  set n : ℕ := m / base.D
  set r : Fin base.D := ⟨m % base.D, Nat.mod_lt m hD0_pos⟩
  have hm_eq : n * base.D + r.1 = m := by
    dsimp only [n, r]; rw [mul_comm]; exact Nat.div_add_mod m base.D
  set tr : SixTuple := table r
  set T : SixTuple := tr.add (base.smul n)
  have htr : tr.D ≤ tr.deg ∧ Odd tr.b ∧ Even tr.d ∧ Even tr.e ∧ Even tr.f ∧
      tr.D ≤ tr.a + tr.c ∧ 2 * tr.D ≤ 2 * tr.b + tr.c + tr.f ∧
      (tr.deg - tr.D + tr.c) % 2 = par ∧
      (∀ w ∈ Set.Icc (3 : ℝ) 4,
        (2277 / 800 : ℝ) ^ tr.lcmParam * (29 / 100 : ℝ) * (|evalR tr w| / w ^ tr.D) ≤ C_E * rE ^ r.1) ∧
      (∀ w ∈ Set.Icc (4 : ℝ) 6,
        (2277 / 800 : ℝ) ^ tr.lcmParam * (41 / 100 : ℝ) * (|evalR tr w| / w ^ tr.D) ≤ C_E * rE ^ r.1) ∧
      ((2277 / 800 : ℝ) ^ tr.lcmParam * (evalPosR tr ((17 : ℝ) / 4) / ((17 : ℝ) / 4) ^ tr.D) ≤
        C_Q * rQ ^ r.1) := htable r
  obtain ⟨htr_D, htr_b, htr_d, htr_e, htr_f, htr_3, htr_4, htr_par, htr_E1, htr_E2, htr_Q⟩ := htr
  have hT_D : T.D ≤ T.deg := by
    dsimp only [T]; rw [sixTuple_deg_add, sixTuple_deg_smul, hdeg0]
    simp only [SixTuple.add, SixTuple.smul]
    have hmul : n * (2 * base.D) = 2 * (n * base.D) := by ring
    omega
  have hT_b : Odd T.b := by
    rcases htr_b with ⟨u, hu⟩; rcases hb0 with ⟨v, hv⟩
    exact ⟨u + n * v, by
      dsimp only [T]; simp only [SixTuple.add, SixTuple.smul]
      rw [hu, hv]; ring⟩
  have hT_d : Even T.d := by
    rcases htr_d with ⟨u, hu⟩; rcases hd0 with ⟨v, hv⟩
    exact ⟨u + n * v, by
      dsimp only [T]; simp only [SixTuple.add, SixTuple.smul]
      rw [hu, hv]; ring⟩
  have hT_e : Even T.e := by
    rcases htr_e with ⟨u, hu⟩; rcases he0 with ⟨v, hv⟩
    exact ⟨u + n * v, by
      dsimp only [T]; simp only [SixTuple.add, SixTuple.smul]
      rw [hu, hv]; ring⟩
  have hT_f : Even T.f := by
    rcases htr_f with ⟨u, hu⟩; rcases hf0 with ⟨v, hv⟩
    exact ⟨u + n * v, by
      dsimp only [T]; simp only [SixTuple.add, SixTuple.smul]
      rw [hu, hv]; ring⟩
  have hT_3 : T.D ≤ T.a + T.c := by
    dsimp only [T]; simp only [SixTuple.add, SixTuple.smul]
    have := Nat.mul_le_mul_left n h3_0
    rw [mul_add] at this; omega
  have hT_4 : 2 * T.D ≤ 2 * T.b + T.c + T.f := by
    dsimp only [T]; simp only [SixTuple.add, SixTuple.smul]
    have hmul := Nat.mul_le_mul_left n h4_0
    have h1 : n * (2 * base.D) = 2 * (n * base.D) := by ring
    have h2 : n * (2 * base.b + base.c + base.f) = 2 * (n * base.b) + n * base.c + n * base.f := by ring
    rw [h1, h2] at hmul; omega
  have hT_par : (T.deg - T.D + T.c) % 2 = par := by
    rcases hpar0 with ⟨u, hu⟩
    have h1 : n * (2 * base.D) = 2 * (n * base.D) := by ring
    have h2 : n * base.D + n * base.c = 2 * (n * u) := by
      calc n * base.D + n * base.c = n * (base.D + base.c) := by ring
        _ = n * (u + u) := by rw [hu]
        _ = 2 * (n * u) := by ring
    have hsub : T.deg - T.D = (tr.deg - tr.D) + n * base.D := by
      dsimp only [T]; rw [sixTuple_deg_add, sixTuple_deg_smul, hdeg0]
      simp only [SixTuple.add, SixTuple.smul]; omega
    have hTc : T.c = tr.c + n * base.c := rfl
    have heq : T.deg - T.D + T.c = (tr.deg - tr.D + tr.c) + 2 * (n * u) := by
      rw [hsub, hTc]; omega
    rw [heq]; omega
  -- Exact LCM parameter bound: T.lcmParam ≤ tr.lcmParam + n * base.D
  have hM_le : T.lcmParam ≤ tr.lcmParam + n * base.D := by
    dsimp only [T, SixTuple.lcmParam]
    rw [sixTuple_deg_add, sixTuple_deg_smul, hdeg0]
    simp only [SixTuple.add, SixTuple.smul]
    have h1 : n * (2 * base.D) = 2 * (n * base.D) := by ring
    omega
  -- Exact integrality (`extra_denom = 1`) and single-step sign-matched non-vanishing!
  obtain ⟨⟨z1, hz1⟩, ⟨z2, hz2⟩⟩ := lcmUpTo_mul_ratP1_ratP2_int hT_3 hT_4
  have hnv : (v1 : ℚ) * ratP1 T + (v2 : ℚ) * ratP2 T ≠ 0 := by
    have hsm := sign_matched_nonvanishing hT_D hT_b hT_d hT_e hT_f hv1 hv2
    dsimp only at hsm
    rw [← hL_basis] at hsm
    rcases hsign with ⟨rfl, hLpos⟩ | ⟨rfl, hLneg⟩
    · exact hsm.1 hLpos hT_par
    · exact hsm.2 hLneg hT_par
  set Iint : ℤ := v1 * z1 + v2 * z2
  have hIint_ne : Iint ≠ 0 := by
    intro h0
    have hq0 : ((lcmUpTo T.lcmParam : ℕ) : ℚ) * ((v1 : ℚ) * ratP1 T + (v2 : ℚ) * ratP2 T) = 0 := by
      have : ((lcmUpTo T.lcmParam : ℕ) : ℚ) * ((v1 : ℚ) * ratP1 T + (v2 : ℚ) * ratP2 T) =
          (v1 : ℚ) * (((lcmUpTo T.lcmParam : ℕ) : ℚ) * ratP1 T) +
          (v2 : ℚ) * (((lcmUpTo T.lcmParam : ℕ) : ℚ) * ratP2 T) := by ring
      rw [this, hz1, hz2]
      exact_mod_cast h0
    have hL_ne : ((lcmUpTo T.lcmParam : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (lcmUpTo_ne_zero _)
    exact hnv ((mul_eq_zero.mp hq0).resolve_left hL_ne)
  have hIint_ge1 : (1 : ℝ) ≤ |(Iint : ℝ)| := by
    have : (1 : ℤ) ≤ |Iint| := Int.one_le_abs hIint_ne
    exact_mod_cast this
  -- Fundamental identity: d_M * q * L = d_M * (v1 * I1 + v2 * I2) - Iint
  have hident : (lcmUpTo T.lcmParam : ℝ) * (coeffQ T : ℝ) * L =
      (lcmUpTo T.lcmParam : ℝ) * ((v1 : ℝ) * rhinInt1 T + (v2 : ℝ) * rhinInt2 T) - (Iint : ℝ) := by
    have hP1 : (lcmUpTo T.lcmParam : ℝ) * (ratP1 T : ℝ) = (z1 : ℝ) := by exact_mod_cast hz1
    have hP2 : (lcmUpTo T.lcmParam : ℝ) * (ratP2 T : ℝ) = (z2 : ℝ) := by exact_mod_cast hz2
    rw [hL_basis, rhinInt1_eq, rhinInt2_eq]
    dsimp only [Iint]; push_cast
    calc (lcmUpTo T.lcmParam : ℝ) * (coeffQ T : ℝ) *
          ((v1 : ℝ) * Real.log ((4 : ℝ) / 3) + (v2 : ℝ) * Real.log ((3 : ℝ) / 2))
        = (lcmUpTo T.lcmParam : ℝ) *
            ((v1 : ℝ) * ((coeffQ T : ℝ) * Real.log ((4 : ℝ) / 3) + (ratP1 T : ℝ)) +
             (v2 : ℝ) * ((coeffQ T : ℝ) * Real.log ((3 : ℝ) / 2) + (ratP2 T : ℝ))) -
          ((v1 : ℝ) * ((lcmUpTo T.lcmParam : ℝ) * (ratP1 T : ℝ)) +
           (v2 : ℝ) * ((lcmUpTo T.lcmParam : ℝ) * (ratP2 T : ℝ))) := by ring
      _ = _ := by rw [hP1, hP2]
  -- Bound (lcmUpTo T.lcmParam : ℝ) ≤ (2277/800)^(tr.lcmParam) * ((2277/800)^base.D)^n
  have hlcm_bound : (lcmUpTo T.lcmParam : ℝ) ≤
      (2277 / 800 : ℝ) ^ tr.lcmParam * ((2277 / 800 : ℝ) ^ base.D) ^ n := by
    calc (lcmUpTo T.lcmParam : ℝ)
        ≤ (2277 / 800 : ℝ) ^ T.lcmParam := lcmUpTo_le_pow_2277_800 T.lcmParam
      _ ≤ (2277 / 800 : ℝ) ^ (tr.lcmParam + n * base.D) :=
          pow_le_pow_right₀ (by norm_num) hM_le
      _ = (2277 / 800 : ℝ) ^ tr.lcmParam * ((2277 / 800 : ℝ) ^ base.D) ^ n := by
          rw [pow_add, mul_comm n base.D, pow_mul]
  -- Bound d_M * |I₁(T)| ≤ C_E * rE^m and d_M * |I₂(T)| ≤ C_E * rE^m!
  have hrE_split : rE ^ r.1 * (rE ^ base.D) ^ n = rE ^ m := by
    rw [← pow_mul, ← pow_add, show r.1 + base.D * n = m by rw [add_comm, mul_comm]; exact hm_eq]
  have hrQ_split : rQ ^ r.1 * (rQ ^ base.D) ^ n = rQ ^ m := by
    rw [← pow_mul, ← pow_add, show r.1 + base.D * n = m by rw [add_comm, mul_comm]; exact hm_eq]
  have hI1_bound : (lcmUpTo T.lcmParam : ℝ) * |rhinInt1 T| ≤ C_E * rE ^ m := by
    have hsup1 : ∀ w ∈ Set.Icc (3 : ℝ) 4,
        |evalR T w| / w ^ T.D ≤
          (C_E * rE ^ m) / ((2277 / 800 : ℝ) ^ tr.lcmParam * ((2277 / 800 : ℝ) ^ base.D) ^ n *
            (29 / 100 : ℝ)) := by
      intro w hw
      have hwpos : 0 < w := by linarith [hw.1]
      have hfac : |evalR T w| / w ^ T.D =
          (|evalR tr w| / w ^ tr.D) * (|evalR base w| / w ^ base.D) ^ n := by
        dsimp only [T]; rw [evalR_add, evalR_smul, abs_mul, abs_pow]
        simp only [SixTuple.add, SixTuple.smul, pow_add, div_pow, mul_comm n base.D, pow_mul]
        ring
      rw [hfac, le_div_iff₀' (by positivity)]
      have h1 := htr_E1 w hw
      have h2 := pow_le_pow_left₀ (by positivity) (hbaseE w ⟨hw.1, by linarith [hw.2]⟩) n
      rw [mul_pow] at h2
      have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
      calc (2277 / 800 : ℝ) ^ tr.lcmParam * ((2277 / 800 : ℝ) ^ base.D) ^ n * (29 / 100 : ℝ) *
            ((|evalR tr w| / w ^ tr.D) * (|evalR base w| / w ^ base.D) ^ n)
          = ((2277 / 800 : ℝ) ^ tr.lcmParam * (29 / 100 : ℝ) * (|evalR tr w| / w ^ tr.D)) *
            (((2277 / 800 : ℝ) ^ base.D) ^ n * (|evalR base w| / w ^ base.D) ^ n) := by ring
        _ ≤ (C_E * rE ^ r.1) * (rE ^ base.D) ^ n := hmul
        _ = C_E * rE ^ m := by rw [mul_assoc, hrE_split]
    have hI := abs_rhinInt1_le hT_D hsup1
    have hlog := mul_le_mul_of_nonneg_left log_4_3_le_29_100
      (show 0 ≤ (C_E * rE ^ m) / ((2277 / 800 : ℝ) ^ tr.lcmParam *
        ((2277 / 800 : ℝ) ^ base.D) ^ n * (29 / 100 : ℝ)) by positivity)
    have hI' : |rhinInt1 T| ≤
        (C_E * rE ^ m) / ((2277 / 800 : ℝ) ^ tr.lcmParam * ((2277 / 800 : ℝ) ^ base.D) ^ n) := by
      refine le_trans (le_trans hI hlog) ?_
      have heq : (C_E * rE ^ m) / ((2277 / 800 : ℝ) ^ tr.lcmParam *
          ((2277 / 800 : ℝ) ^ base.D) ^ n * (29 / 100 : ℝ)) * (29 / 100 : ℝ) =
          (C_E * rE ^ m) / ((2277 / 800 : ℝ) ^ tr.lcmParam * ((2277 / 800 : ℝ) ^ base.D) ^ n) := by
        field_simp
      rw [heq]
    calc (lcmUpTo T.lcmParam : ℝ) * |rhinInt1 T|
        ≤ ((2277 / 800 : ℝ) ^ tr.lcmParam * ((2277 / 800 : ℝ) ^ base.D) ^ n) *
            ((C_E * rE ^ m) / ((2277 / 800 : ℝ) ^ tr.lcmParam * ((2277 / 800 : ℝ) ^ base.D) ^ n)) :=
          mul_le_mul hlcm_bound hI' (abs_nonneg _) (by positivity)
      _ = C_E * rE ^ m := by field_simp
  have hI2_bound : (lcmUpTo T.lcmParam : ℝ) * |rhinInt2 T| ≤ C_E * rE ^ m := by
    have hsup2 : ∀ w ∈ Set.Icc (4 : ℝ) 6,
        |evalR T w| / w ^ T.D ≤
          (C_E * rE ^ m) / ((2277 / 800 : ℝ) ^ tr.lcmParam * ((2277 / 800 : ℝ) ^ base.D) ^ n *
            (41 / 100 : ℝ)) := by
      intro w hw
      have hwpos : 0 < w := by linarith [hw.1]
      have hfac : |evalR T w| / w ^ T.D =
          (|evalR tr w| / w ^ tr.D) * (|evalR base w| / w ^ base.D) ^ n := by
        dsimp only [T]; rw [evalR_add, evalR_smul, abs_mul, abs_pow]
        simp only [SixTuple.add, SixTuple.smul, pow_add, div_pow, mul_comm n base.D, pow_mul]
        ring
      rw [hfac, le_div_iff₀' (by positivity)]
      have h1 := htr_E2 w hw
      have h2 := pow_le_pow_left₀ (by positivity) (hbaseE w ⟨by linarith [hw.1], hw.2⟩) n
      rw [mul_pow] at h2
      have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
      calc (2277 / 800 : ℝ) ^ tr.lcmParam * ((2277 / 800 : ℝ) ^ base.D) ^ n * (41 / 100 : ℝ) *
            ((|evalR tr w| / w ^ tr.D) * (|evalR base w| / w ^ base.D) ^ n)
          = ((2277 / 800 : ℝ) ^ tr.lcmParam * (41 / 100 : ℝ) * (|evalR tr w| / w ^ tr.D)) *
            (((2277 / 800 : ℝ) ^ base.D) ^ n * (|evalR base w| / w ^ base.D) ^ n) := by ring
        _ ≤ (C_E * rE ^ r.1) * (rE ^ base.D) ^ n := hmul
        _ = C_E * rE ^ m := by rw [mul_assoc, hrE_split]
    have hI := abs_rhinInt2_le hT_D hsup2
    have hlog := mul_le_mul_of_nonneg_left log_3_2_le_41_100
      (show 0 ≤ (C_E * rE ^ m) / ((2277 / 800 : ℝ) ^ tr.lcmParam *
        ((2277 / 800 : ℝ) ^ base.D) ^ n * (41 / 100 : ℝ)) by positivity)
    have hI' : |rhinInt2 T| ≤
        (C_E * rE ^ m) / ((2277 / 800 : ℝ) ^ tr.lcmParam * ((2277 / 800 : ℝ) ^ base.D) ^ n) := by
      refine le_trans (le_trans hI hlog) ?_
      have heq : (C_E * rE ^ m) / ((2277 / 800 : ℝ) ^ tr.lcmParam *
          ((2277 / 800 : ℝ) ^ base.D) ^ n * (41 / 100 : ℝ)) * (41 / 100 : ℝ) =
          (C_E * rE ^ m) / ((2277 / 800 : ℝ) ^ tr.lcmParam * ((2277 / 800 : ℝ) ^ base.D) ^ n) := by
        field_simp
      rw [heq]
    calc (lcmUpTo T.lcmParam : ℝ) * |rhinInt2 T|
        ≤ ((2277 / 800 : ℝ) ^ tr.lcmParam * ((2277 / 800 : ℝ) ^ base.D) ^ n) *
            ((C_E * rE ^ m) / ((2277 / 800 : ℝ) ^ tr.lcmParam * ((2277 / 800 : ℝ) ^ base.D) ^ n)) :=
          mul_le_mul hlcm_bound hI' (abs_nonneg _) (by positivity)
      _ = C_E * rE ^ m := by field_simp
  -- Bound d_M * |q(T)| ≤ C_Q * rQ^m!
  have hQ_bound : (lcmUpTo T.lcmParam : ℝ) * |(coeffQ T : ℝ)| ≤ C_Q * rQ ^ m := by
    have hsad := abs_coeffQ_le_saddle hT_D (r := (17 : ℝ) / 4) (by norm_num)
    have hfac : evalPosR T ((17 : ℝ) / 4) / ((17 : ℝ) / 4) ^ T.D =
        (evalPosR tr ((17 : ℝ) / 4) / ((17 : ℝ) / 4) ^ tr.D) *
          (evalPosR base ((17 : ℝ) / 4) / ((17 : ℝ) / 4) ^ base.D) ^ n := by
      dsimp only [T]; rw [evalPosR_add, evalPosR_smul]
      simp only [SixTuple.add, SixTuple.smul, pow_add, div_pow, mul_comm n base.D, pow_mul]
      ring
    have hpos_base : 0 ≤ evalPosR base ((17 : ℝ) / 4) := by unfold evalPosR; positivity
    have hpos_tr : 0 ≤ evalPosR tr ((17 : ℝ) / 4) := by unfold evalPosR; positivity
    have hbaseQn := pow_le_pow_left₀ (by positivity) hbaseQ n
    rw [mul_pow] at hbaseQn
    have hmul := mul_le_mul htr_Q hbaseQn (by positivity) (by positivity)
    calc (lcmUpTo T.lcmParam : ℝ) * |(coeffQ T : ℝ)|
        ≤ ((2277 / 800 : ℝ) ^ tr.lcmParam * ((2277 / 800 : ℝ) ^ base.D) ^ n) *
            (evalPosR T ((17 : ℝ) / 4) / ((17 : ℝ) / 4) ^ T.D) :=
          mul_le_mul hlcm_bound hsad (abs_nonneg _) (by positivity)
      _ = ((2277 / 800 : ℝ) ^ tr.lcmParam *
            (evalPosR tr ((17 : ℝ) / 4) / ((17 : ℝ) / 4) ^ tr.D)) *
          (((2277 / 800 : ℝ) ^ base.D) ^ n *
            (evalPosR base ((17 : ℝ) / 4) / ((17 : ℝ) / 4) ^ base.D) ^ n) := by rw [hfac]; ring
      _ ≤ (C_Q * rQ ^ r.1) * (rQ ^ base.D) ^ n := hmul
      _ = C_Q * rQ ^ m := by rw [mul_assoc, hrQ_split]
  -- Combine triangle inequality: 1/2 ≤ C_Q * rQ^m * |L|
  have hIerr : |(lcmUpTo T.lcmParam : ℝ) * ((v1 : ℝ) * rhinInt1 T + (v2 : ℝ) * rhinInt2 T)| ≤
      (K : ℝ) * (C_E * rE ^ m) := by
    have hlcm_nn : (0 : ℝ) ≤ (lcmUpTo T.lcmParam : ℝ) := Nat.cast_nonneg _
    calc |(lcmUpTo T.lcmParam : ℝ) * ((v1 : ℝ) * rhinInt1 T + (v2 : ℝ) * rhinInt2 T)|
        = |(v1 : ℝ) * ((lcmUpTo T.lcmParam : ℝ) * rhinInt1 T) +
           (v2 : ℝ) * ((lcmUpTo T.lcmParam : ℝ) * rhinInt2 T)| := by congr 1; ring
      _ ≤ |(v1 : ℝ) * ((lcmUpTo T.lcmParam : ℝ) * rhinInt1 T)| +
          |(v2 : ℝ) * ((lcmUpTo T.lcmParam : ℝ) * rhinInt2 T)| := abs_add_le _ _
      _ = |(v1 : ℝ)| * ((lcmUpTo T.lcmParam : ℝ) * |rhinInt1 T|) +
          |(v2 : ℝ)| * ((lcmUpTo T.lcmParam : ℝ) * |rhinInt2 T|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hlcm_nn]
      _ ≤ |(v1 : ℝ)| * (C_E * rE ^ m) + |(v2 : ℝ)| * (C_E * rE ^ m) :=
          add_le_add (mul_le_mul_of_nonneg_left hI1_bound (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hI2_bound (abs_nonneg _))
      _ = (|(v1 : ℝ)| + |(v2 : ℝ)|) * (C_E * rE ^ m) := by ring
      _ = (K : ℝ) * (C_E * rE ^ m) := by rw [hv_sum]
  have hQL : (1 / 2 : ℝ) ≤ (C_Q * rQ ^ m) * |L| := by
    have htri : |(Iint : ℝ)| -
        |(lcmUpTo T.lcmParam : ℝ) * ((v1 : ℝ) * rhinInt1 T + (v2 : ℝ) * rhinInt2 T)| ≤
        |(lcmUpTo T.lcmParam : ℝ) * (coeffQ T : ℝ) * L| := by
      have heq : (Iint : ℝ) =
          (lcmUpTo T.lcmParam : ℝ) * ((v1 : ℝ) * rhinInt1 T + (v2 : ℝ) * rhinInt2 T) +
          (-((lcmUpTo T.lcmParam : ℝ) * (coeffQ T : ℝ) * L)) := by linarith
      have habs := abs_add_le
        ((lcmUpTo T.lcmParam : ℝ) * ((v1 : ℝ) * rhinInt1 T + (v2 : ℝ) * rhinInt2 T))
        (-((lcmUpTo T.lcmParam : ℝ) * (coeffQ T : ℝ) * L))
      rw [← heq, abs_neg] at habs
      linarith
    have hq_mul : |(lcmUpTo T.lcmParam : ℝ) * (coeffQ T : ℝ) * L| ≤ (C_Q * rQ ^ m) * |L| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right hQ_bound (abs_nonneg _)
    linarith
  -- Eliminate m via 1 ≤ 2 * K * C_E * rE^(m-1) and rQ^κDen * rE^κNum ≤ 1!
  set κ : ℝ := (κNum : ℝ) / (κDen : ℝ)
  have hκ_pos : 0 < κ := div_pos (Nat.cast_pos.mpr hκNum) (Nat.cast_pos.mpr hκDen)
  have hQ_le_E : rQ ^ (m - 1) ≤ (rE ^ (m - 1)) ^ (-κ) := by
    have h1 : (rQ ^ (m - 1)) ^ κDen * (rE ^ (m - 1)) ^ κNum ≤ 1 := by
      have hrew : (rQ ^ (m - 1)) ^ κDen * (rE ^ (m - 1)) ^ κNum = (rQ ^ κDen * rE ^ κNum) ^ (m - 1) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (m - 1) κDen, mul_comm (m - 1) κNum]
      rw [hrew]
      exact pow_le_one₀ (by positivity) hκ
    have h2 : (rQ ^ (m - 1)) ^ (κDen : ℝ) ≤ ((rE ^ (m - 1)) ^ (-κ)) ^ (κDen : ℝ) := by
      rw [Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hmulκ : -κ * (κDen : ℝ) = -(κNum : ℝ) := by
        dsimp only [κ]; field_simp [show (κDen : ℝ) ≠ 0 by positivity]
      rw [hmulκ, Real.rpow_neg (by positivity), Real.rpow_natCast, ← one_div,
        le_div_iff₀ (by positivity)]
      exact h1
    have h3 := Real.rpow_le_rpow (by positivity) h2 (show (0 : ℝ) ≤ 1 / (κDen : ℝ) by positivity)
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (by positivity : (κDen : ℝ) ≠ 0), Real.rpow_one, Real.rpow_one] at h3
    exact h3
  have hinv_E : (rE ^ (m - 1)) ^ (-κ) ≤ (2 * (K : ℝ) * C_E) ^ κ := by
    have h1 : (2 * (K : ℝ) * C_E)⁻¹ ≤ rE ^ (m - 1) := by
      rw [inv_le_iff_one_le_mul₀' (by positivity)]; exact hm_prev
    have h2 := Real.rpow_le_rpow (by positivity) h1 hκ_pos.le
    rw [Real.rpow_neg (by positivity), inv_le_iff_one_le_mul₀' (by positivity)]
    have h3 := Real.inv_rpow (by positivity : 0 ≤ 2 * (K : ℝ) * C_E) κ
    rw [h3, inv_le_iff_one_le_mul₀' (by positivity)] at h2
    linarith
  have hm_split : rQ ^ m = rQ * rQ ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
  have hQ_all : 2 * C_Q * rQ ^ m ≤ (2 * C_Q * rQ * (2 * C_E) ^ κ) * (K : ℝ) ^ κ := by
    have hsplitK : (2 * (K : ℝ) * C_E) ^ κ = (2 * C_E) ^ κ * (K : ℝ) ^ κ := by
      rw [show 2 * (K : ℝ) * C_E = (2 * C_E) * (K : ℝ) by ring,
          Real.mul_rpow (by positivity) (by positivity)]
    have h1 : rQ ^ (m - 1) ≤ (2 * C_E) ^ κ * (K : ℝ) ^ κ := by
      rw [← hsplitK]; exact le_trans hQ_le_E hinv_E
    rw [hm_split]
    calc 2 * C_Q * (rQ * rQ ^ (m - 1))
        = (2 * C_Q * rQ) * rQ ^ (m - 1) := by ring
      _ ≤ (2 * C_Q * rQ) * ((2 * C_E) ^ κ * (K : ℝ) ^ κ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 * C_Q * rQ * (2 * C_E) ^ κ) * (K : ℝ) ^ κ := by ring
  have h1_le : (1 : ℝ) ≤ ((2 * C_Q * rQ * (2 * C_E) ^ κ) * (K : ℝ) ^ κ) * |L| := by
    have h2QL : (1 : ℝ) ≤ (2 * C_Q * rQ ^ m) * |L| := by linarith
    exact le_trans h2QL (mul_le_mul_of_nonneg_right hQ_all (abs_nonneg _))
  rw [Real.rpow_neg hK_pos.le, one_div, ← mul_inv, inv_le_iff_one_le_mul₀' (by positivity)]
  linarith [show (2 * C_Q * rQ * (2 * C_E) ^ κ * (K : ℝ) ^ κ) * |L| =
      |L| * (2 * C_Q * rQ * (2 * C_E) ^ κ * (K : ℝ) ^ κ) by ring]

/-! ### 2-Step Unimodular 50-Digit Farey-Sandwich Closure for `1 ≤ K < 6,586,818,670` (Both Signs!) -/

/-- Symmetric unimodular Farey-sandwich step for the negative side `0 < K log 3 - S log 2`. -/
private theorem real_farey_sandwich_step_neg {p₀ q₀ p₁ q₁ K S : ℕ}
    (hunimod : p₁ * q₀ = p₀ * q₁ + 1)
    (hhigh : (q₁ : ℝ) * Real.log 3 < (p₁ : ℝ) * Real.log 2)
    (hK : 0 < K)
    (hneg : 0 < (K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2)
    (hbound : (q₀ : ℝ) * ((K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) <
      (K : ℝ) * ((q₀ : ℝ) * Real.log 3 - (p₀ : ℝ) * Real.log 2)) :
    q₁ + q₀ ≤ K := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hratio_hi : q₁ * S < p₁ * K := by
    by_cases hq1 : q₁ = 0
    · subst hq1
      simp only [Nat.cast_zero, zero_mul] at hhigh
      have hp1 : 0 < p₁ := by
        by_contra hp0
        have hpz : p₁ = 0 := by omega
        subst hpz; simp at hhigh
      exact by simpa using Nat.mul_pos hp1 hK
    · have hq1p : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq1)
      have h1 : (q₁ : ℝ) * (S : ℝ) * Real.log 2 < (q₁ : ℝ) * (K : ℝ) * Real.log 3 := by nlinarith
      have h2 : (q₁ : ℝ) * (K : ℝ) * Real.log 3 < (p₁ : ℝ) * (K : ℝ) * Real.log 2 := by nlinarith
      have hltR : (q₁ : ℝ) * (S : ℝ) < (p₁ : ℝ) * (K : ℝ) := by nlinarith
      have hcast : ((q₁ * S : ℕ) : ℝ) < ((p₁ * K : ℕ) : ℝ) := by push_cast; exact hltR
      exact Nat.cast_lt.mp hcast
  have hratio_lo : p₀ * K < q₀ * S := by
    have hdiff : ((q₀ : ℝ) * (S : ℝ) - (p₀ : ℝ) * (K : ℝ)) * Real.log 2 =
        (K : ℝ) * ((q₀ : ℝ) * Real.log 3 - (p₀ : ℝ) * Real.log 2) -
        (q₀ : ℝ) * ((K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) := by ring
    have hpos_mul : 0 < ((q₀ : ℝ) * (S : ℝ) - (p₀ : ℝ) * (K : ℝ)) * Real.log 2 := by linarith
    have hltR : (p₀ : ℝ) * (K : ℝ) < (q₀ : ℝ) * (S : ℝ) := by nlinarith
    have hcast : ((p₀ * K : ℕ) : ℝ) < ((q₀ * S : ℕ) : ℝ) := by push_cast; exact hltR
    exact Nat.cast_lt.mp hcast
  set a : ℕ := q₀ * S - p₀ * K
  set b : ℕ := p₁ * K - q₁ * S
  have ha : 1 ≤ a := by omega
  have hb : 1 ≤ b := by omega
  have huniZ : (p₁ : ℤ) * (q₀ : ℤ) - (p₀ : ℤ) * (q₁ : ℤ) = 1 := by
    have hZ : ((p₁ * q₀ : ℕ) : ℤ) = ((p₀ * q₁ + 1 : ℕ) : ℤ) := by exact_mod_cast hunimod
    push_cast at hZ; linarith
  have hK_eq : K = a * q₁ + b * q₀ := by
    have hZ : (K : ℤ) = (a : ℤ) * (q₁ : ℤ) + (b : ℤ) * (q₀ : ℤ) := by
      have haZ : (a : ℤ) = (q₀ : ℤ) * (S : ℤ) - (p₀ : ℤ) * (K : ℤ) := by
        dsimp only [a]; rw [Int.ofNat_sub (le_of_lt hratio_lo)]; push_cast; rfl
      have hbZ : (b : ℤ) = (p₁ : ℤ) * (K : ℤ) - (q₁ : ℤ) * (S : ℤ) := by
        dsimp only [b]; rw [Int.ofNat_sub (le_of_lt hratio_hi)]; push_cast; rfl
      rw [haZ, hbZ]; linear_combination -(K : ℤ) * huniZ
    exact_mod_cast hZ
  have h1 : q₁ ≤ a * q₁ := Nat.le_mul_of_pos_left q₁ ha
  have h2 : q₀ ≤ b * q₀ := Nat.le_mul_of_pos_left q₀ hb
  omega

/-- Pure-`ℕ` 50-digit two-sided Farey-sandwich step: if `|S log 2 - K log 3| < 10^(-8) * K^(-8)`
and `K ≥ K₀`, pushes `K` to `q₁ + q₀ ≤ K` for BOTH signs simultaneously! -/
private theorem farey_push_both_signs {p₀ q₀ p₁ q₁ c₀ c₁ K₀ K S : ℕ}
    (hq0 : 0 < q₀) (hp1 : 0 < p₁) (hK : K₀ ≤ K) (hK1 : 1 ≤ K)
    (hunimod : p₁ * q₀ = p₀ * q₁ + 1)
    (hgap0 : p₀ * log2NumHi + c₀ ≤ q₀ * log3NumLo)
    (hgap1 : q₁ * log3NumHi + c₁ ≤ p₁ * log2NumLo)
    (hdom0 : q₀ * 10 ^ 42 ≤ K₀ ^ 9 * c₀)
    (hdom1 : q₁ * 10 ^ 42 ≤ K₀ ^ 9 * c₁)
    (hsmall : |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| < (10 : ℝ) ^ (-8 : ℤ) * (K : ℝ) ^ (-8 : ℤ)) :
    q₁ + q₀ ≤ K := by
  have h10_50 : (0 : ℝ) < (10 : ℝ) ^ 50 := by positivity
  have hlow0 : (c₀ : ℝ) / (10 : ℝ) ^ 50 < (q₀ : ℝ) * Real.log 3 - (p₀ : ℝ) * Real.log 2 := by
    have hnat : ((p₀ * log2NumHi + c₀ : ℕ) : ℝ) ≤ ((q₀ * log3NumLo : ℕ) : ℝ) := Nat.cast_le.mpr hgap0
    push_cast at hnat
    have hq3 : (q₀ : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ 50) < (q₀ : ℝ) * Real.log 3 :=
      mul_lt_mul_of_pos_left log3_gt_lo (Nat.cast_pos.mpr hq0)
    have hp2 : (p₀ : ℝ) * Real.log 2 ≤ (p₀ : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ 50) :=
      mul_le_mul_of_nonneg_left (le_of_lt log2_lt_hi) (Nat.cast_nonneg p₀)
    have hmid : (c₀ : ℝ) / (10 : ℝ) ^ 50 ≤
        (q₀ : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ 50) - (p₀ : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ 50) := by
      rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_le_div_iff_of_pos_right h10_50]; linarith
    linarith
  have hhigh1 : (c₁ : ℝ) / (10 : ℝ) ^ 50 < (p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3 := by
    have hnat : ((q₁ * log3NumHi + c₁ : ℕ) : ℝ) ≤ ((p₁ * log2NumLo : ℕ) : ℝ) := Nat.cast_le.mpr hgap1
    push_cast at hnat
    have hp2 : (p₁ : ℝ) * ((log2NumLo : ℝ) / (10 : ℝ) ^ 50) < (p₁ : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_left log2_gt_lo (Nat.cast_pos.mpr hp1)
    have hq3 : (q₁ : ℝ) * Real.log 3 ≤ (q₁ : ℝ) * ((log3NumHi : ℝ) / (10 : ℝ) ^ 50) :=
      mul_le_mul_of_nonneg_left (le_of_lt log3_lt_hi) (Nat.cast_nonneg q₁)
    have hmid : (c₁ : ℝ) / (10 : ℝ) ^ 50 ≤
        (p₁ : ℝ) * ((log2NumLo : ℝ) / (10 : ℝ) ^ 50) - (q₁ : ℝ) * ((log3NumHi : ℝ) / (10 : ℝ) ^ 50) := by
      rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_le_div_iff_of_pos_right h10_50]; linarith
    linarith
  have hlow_strict : (p₀ : ℝ) * Real.log 2 < (q₀ : ℝ) * Real.log 3 := by
    have : (0 : ℝ) ≤ (c₀ : ℝ) / (10 : ℝ) ^ 50 := by positivity
    linarith
  have hhigh_strict : (q₁ : ℝ) * Real.log 3 < (p₁ : ℝ) * Real.log 2 := by
    have : (0 : ℝ) ≤ (c₁ : ℝ) / (10 : ℝ) ^ 50 := by positivity
    linarith
  have hLne : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 ≠ 0 := by
    intro h0
    have heq : (S : ℝ) * Real.log 2 = (K : ℝ) * Real.log 3 := by linarith
    have hexp := congrArg Real.exp heq
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log (by norm_num)] at hexp
    have hnat : 2 ^ S = 3 ^ K := by exact_mod_cast hexp
    have h3 : 3 ∣ 2 ^ S := by rw [hnat]; exact dvd_pow_self 3 (by omega)
    have hcop : Nat.Coprime 3 (2 ^ S) := (by decide : Nat.Coprime 3 2).pow_right S
    have h1 : 3 ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl 3) h3
      rwa [hcop.gcd_eq_one] at this
    omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hK9 : (K₀ : ℝ) ^ 9 ≤ (K : ℝ) ^ 9 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hK) 9
  rcases lt_or_gt_of_ne hLne with hLneg | hLpos
  · have hpos' : 0 < (K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by linarith
    rw [abs_of_neg hLneg] at hsmall
    have hdomR : (q₀ : ℝ) * ((10 : ℝ) ^ (-8 : ℤ) * (K : ℝ) ^ (-8 : ℤ)) ≤
        (K : ℝ) * ((c₀ : ℝ) / (10 : ℝ) ^ 50) := by
      have hn : ((q₀ * 10 ^ 42 : ℕ) : ℝ) ≤ ((K₀ ^ 9 * c₀ : ℕ) : ℝ) := Nat.cast_le.mpr hdom0
      push_cast at hn
      have hK9c : (q₀ : ℝ) * (10 : ℝ) ^ 42 ≤ (K : ℝ) ^ 9 * (c₀ : ℝ) := by
        nlinarith only [hn, hK9, Nat.cast_nonneg (α := ℝ) c₀]
      have hrew1 : (q₀ : ℝ) * ((10 : ℝ) ^ (-8 : ℤ) * (K : ℝ) ^ (-8 : ℤ)) =
          ((q₀ : ℝ) * (10 : ℝ) ^ 42) / ((10 : ℝ) ^ 50 * (K : ℝ) ^ 8) := by
        have h10 : (10 : ℝ) ^ (-8 : ℤ) = ((10 : ℝ) ^ 8)⁻¹ := by norm_num
        have hK8 : (K : ℝ) ^ (-8 : ℤ) = ((K : ℝ) ^ 8)⁻¹ := by
          rw [zpow_neg, show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, zpow_natCast]
        have h50 : (10 : ℝ) ^ 50 = (10 : ℝ) ^ 8 * (10 : ℝ) ^ 42 := by rw [← pow_add]
        rw [h10, hK8, h50]; field_simp [hK_pos.ne']
      have hrew2 : (K : ℝ) * ((c₀ : ℝ) / (10 : ℝ) ^ 50) =
          ((K : ℝ) ^ 9 * (c₀ : ℝ)) / ((10 : ℝ) ^ 50 * (K : ℝ) ^ 8) := by
        have h9 : (K : ℝ) ^ 9 = (K : ℝ) * (K : ℝ) ^ 8 := by rw [pow_succ']
        rw [h9]; field_simp [hK_pos.ne']
      rw [hrew1, hrew2]
      exact div_le_div_of_nonneg_right hK9c (by positivity)
    have hbound : (q₀ : ℝ) * ((K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) <
        (K : ℝ) * ((q₀ : ℝ) * Real.log 3 - (p₀ : ℝ) * Real.log 2) := by
      have h1 : (q₀ : ℝ) * ((K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) ≤
          (q₀ : ℝ) * ((10 : ℝ) ^ (-8 : ℤ) * (K : ℝ) ^ (-8 : ℤ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg q₀)
      have h2 := mul_lt_mul_of_pos_left hlow0 hK_pos
      exact lt_of_le_of_lt (le_trans h1 hdomR) h2
    exact real_farey_sandwich_step_neg hunimod hhigh_strict hK1 hpos' hbound
  · rw [abs_of_pos hLpos] at hsmall
    have hdomR : (q₁ : ℝ) * ((10 : ℝ) ^ (-8 : ℤ) * (K : ℝ) ^ (-8 : ℤ)) ≤
        (K : ℝ) * ((c₁ : ℝ) / (10 : ℝ) ^ 50) := by
      have hn : ((q₁ * 10 ^ 42 : ℕ) : ℝ) ≤ ((K₀ ^ 9 * c₁ : ℕ) : ℝ) := Nat.cast_le.mpr hdom1
      push_cast at hn
      have hK9c : (q₁ : ℝ) * (10 : ℝ) ^ 42 ≤ (K : ℝ) ^ 9 * (c₁ : ℝ) := by
        nlinarith only [hn, hK9, Nat.cast_nonneg (α := ℝ) c₁]
      have hrew1 : (q₁ : ℝ) * ((10 : ℝ) ^ (-8 : ℤ) * (K : ℝ) ^ (-8 : ℤ)) =
          ((q₁ : ℝ) * (10 : ℝ) ^ 42) / ((10 : ℝ) ^ 50 * (K : ℝ) ^ 8) := by
        have h10 : (10 : ℝ) ^ (-8 : ℤ) = ((10 : ℝ) ^ 8)⁻¹ := by norm_num
        have hK8 : (K : ℝ) ^ (-8 : ℤ) = ((K : ℝ) ^ 8)⁻¹ := by
          rw [zpow_neg, show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, zpow_natCast]
        have h50 : (10 : ℝ) ^ 50 = (10 : ℝ) ^ 8 * (10 : ℝ) ^ 42 := by rw [← pow_add]
        rw [h10, hK8, h50]; field_simp [hK_pos.ne']
      have hrew2 : (K : ℝ) * ((c₁ : ℝ) / (10 : ℝ) ^ 50) =
          ((K : ℝ) ^ 9 * (c₁ : ℝ)) / ((10 : ℝ) ^ 50 * (K : ℝ) ^ 8) := by
        have h9 : (K : ℝ) ^ 9 = (K : ℝ) * (K : ℝ) ^ 8 := by rw [pow_succ']
        rw [h9]; field_simp [hK_pos.ne']
      rw [hrew1, hrew2]
      exact div_le_div_of_nonneg_right hK9c (by positivity)
    have hbound : (q₁ : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) <
        (K : ℝ) * ((p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3) := by
      have h1 : (q₁ : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) ≤
          (q₁ : ℝ) * ((10 : ℝ) ^ (-8 : ℤ) * (K : ℝ) ^ (-8 : ℤ)) :=
        mul_le_mul_of_nonneg_left (le_of_lt hsmall) (Nat.cast_nonneg q₁)
      have h2 := mul_lt_mul_of_pos_left hhigh1 hK_pos
      exact lt_of_le_of_lt (le_trans h1 hdomR) h2
    exact (real_farey_sandwich_step hunimod hlow_strict hK1 hLpos hbound).2.1

/-- **Universal 2-Step Farey-Sandwich Small-`K` Closure (`1 ≤ K < 6,586,818,670`, BOTH Signs)**:
for ALL `S : ℤ` and `1 ≤ K < 6,586,818,670`,
`(10 : ℝ) ^ (-8 : ℤ) * (K : ℝ) ^ (-(886 / 100 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|`. -/
theorem small_K_linear_form_familyA (S : ℤ) (K : ℕ) (hK1 : 1 ≤ K) (hKlt : K < 6586818670) :
    (10 : ℝ) ^ (-8 : ℤ) * (K : ℝ) ^ (-(886 / 100 : ℝ)) ≤
      |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| := by
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  by_cases hSneg : S ≤ 0
  · have hSR : (S : ℝ) ≤ 0 := by exact_mod_cast hSneg
    have h2pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have h3gt1 : (1 : ℝ) < Real.log 3 := by
      have h := log3_gt_lo; unfold log3NumLo at h; linarith
    have hdiff : (1 : ℝ) < (K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by nlinarith
    have habs : (1 : ℝ) < |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| := by
      rw [abs_sub_comm, abs_of_pos (by linarith)]; exact hdiff
    have hpow : (K : ℝ) ^ (-(886 / 100 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hK_ge1 (by norm_num)
    have h10 : (10 : ℝ) ^ (-8 : ℤ) ≤ 1 := by norm_num
    nlinarith [Real.rpow_pos_of_pos hK_pos (-(886 / 100 : ℝ))]
  · push Not at hSneg
    obtain ⟨Sn, rfl⟩ : ∃ Sn : ℕ, S = (Sn : ℤ) := ⟨S.toNat, by omega⟩
    by_contra hlt
    push Not at hlt
    have hpow_le : (K : ℝ) ^ (-(886 / 100 : ℝ)) ≤ (K : ℝ) ^ (-8 : ℤ) := by
      rw [← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le hK_ge1 (by norm_num)
    have hsmall : |(Sn : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| <
        (10 : ℝ) ^ (-8 : ℤ) * (K : ℝ) ^ (-8 : ℤ) := by
      have : (10 : ℝ) ^ (-8 : ℤ) * (K : ℝ) ^ (-(886 / 100 : ℝ)) ≤
          (10 : ℝ) ^ (-8 : ℤ) * (K : ℝ) ^ (-8 : ℤ) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have hcast : ((Sn : ℤ) : ℝ) = (Sn : ℝ) := by push_cast; rfl
      rw [hcast] at hlt
      exact lt_of_lt_of_le hlt this
    -- Step 1: unimodular pair (19, 12) / (65, 41) pushes K ≥ 1 → K ≥ 53
    have h53 : 53 ≤ K := by
      have h := farey_push_both_signs
        (p₀ := 19) (q₀ := 12) (p₁ := 65) (q₁ := 41)
        (c₀ := 1355103337835541781553253536495366233538414102794)
        (c₁ := 1146290100394776491503318095792303436039586268350)
        (K₀ := 1) (by decide) (by decide) hK1 hK1 (by decide)
        (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
        (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hsmall
      omega
    -- Step 2: unimodular pair (9809721694, 6189245291) / (630138897, 397573379) pushes K ≥ 53 → K ≥ 6,586,818,670
    have hbig : 6586818670 ≤ K := by
      have h := farey_push_both_signs
        (p₀ := 9809721694) (q₀ := 6189245291) (p₁ := 630138897) (q₁ := 397573379)
        (c₀ := 9572036311100395578323625203759942423690)
        (c₁ := 10584348843168130862728224244493413507200)
        (K₀ := 53) (by decide) (by decide) h53 hK1 (by decide)
        (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
        (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) hsmall
      omega
    omega

/-- Small-`K` closure for Family B (`10^{-10} K^{-8.70} ≤ 10^{-8} K^{-8.86}` for all `K < 6.58×10⁹`). -/
theorem small_K_linear_form_familyB (S : ℤ) (K : ℕ) (hK1 : 1 ≤ K) (hKlt : K < 6586818670) :
    (10 : ℝ) ^ (-10 : ℤ) * (K : ℝ) ^ (-(87 / 10 : ℝ)) ≤
      |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| := by
  have hA := small_K_linear_form_familyA S K hK1 hKlt
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hK_le : (K : ℝ) ≤ (10 : ℝ) ^ 10 := by
    have : (K : ℝ) < 6586818670 := by exact_mod_cast hKlt
    linarith [show (6586818670 : ℝ) ≤ (10 : ℝ) ^ 10 by norm_num]
  have hKpow : (K : ℝ) ^ ((16 : ℝ) / 100) ≤ (10 : ℝ) ^ 2 := by
    calc (K : ℝ) ^ ((16 : ℝ) / 100)
        ≤ ((10 : ℝ) ^ 10) ^ ((16 : ℝ) / 100) := Real.rpow_le_rpow hK_pos.le hK_le (by norm_num)
      _ = ((10 : ℝ) ^ ((10 : ℕ) : ℝ)) ^ ((16 : ℝ) / 100) := by rw [Real.rpow_natCast]
      _ = (10 : ℝ) ^ (((10 : ℕ) : ℝ) * (16 / 100)) := by rw [← Real.rpow_mul (by norm_num)]
      _ ≤ (10 : ℝ) ^ ((2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = (10 : ℝ) ^ 2 := Real.rpow_natCast _ 2
  have hcomp : (10 : ℝ) ^ (-10 : ℤ) * (K : ℝ) ^ (-(87 / 10 : ℝ)) ≤
      (10 : ℝ) ^ (-8 : ℤ) * (K : ℝ) ^ (-(886 / 100 : ℝ)) := by
    have hsplit : (K : ℝ) ^ (-(87 / 10 : ℝ)) = (K : ℝ) ^ (-(886 / 100 : ℝ)) * (K : ℝ) ^ ((16 : ℝ) / 100) := by
      rw [← Real.rpow_add hK_pos]; congr 1; norm_num
    have h10 : (10 : ℝ) ^ (-10 : ℤ) * (10 : ℝ) ^ 2 = (10 : ℝ) ^ (-8 : ℤ) := by norm_num
    rw [hsplit]
    calc (10 : ℝ) ^ (-10 : ℤ) * ((K : ℝ) ^ (-(886 / 100 : ℝ)) * (K : ℝ) ^ ((16 : ℝ) / 100))
        ≤ (10 : ℝ) ^ (-10 : ℤ) * ((K : ℝ) ^ (-(886 / 100 : ℝ)) * (10 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hKpow (Real.rpow_pos_of_pos hK_pos _).le) (by positivity)
      _ = ((10 : ℝ) ^ (-10 : ℤ) * (10 : ℝ) ^ 2) * (K : ℝ) ^ (-(886 / 100 : ℝ)) := by ring
      _ = (10 : ℝ) ^ (-8 : ℤ) * (K : ℝ) ^ (-(886 / 100 : ℝ)) := by rw [h10]
  exact le_trans hcomp hA

/-- Easy strip cases (`S ≤ K` or `2K ≤ S`, or `S ≤ 0`) for any exponent `κ ≥ 0` and `C ≤ 1/4`. -/
private theorem easy_cases_linear_form {C κ : ℝ} (_hC_nn : 0 ≤ C) (hC_le : C ≤ 1 / 4) (hκ_nn : 0 ≤ κ)
    {S : ℤ} {K : ℕ} (hK1 : 1 ≤ K) (hband : S ≤ (K : ℤ) ∨ 2 * (K : ℤ) ≤ S) :
    C * (K : ℝ) ^ (-κ) ≤ |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| := by
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 ∧ Real.log 2 < (70 / 100 : ℝ) := by
    have hlo := log2_gt_lo; have hhi := log2_lt_hi
    unfold log2NumLo at hlo; unfold log2NumHi at hhi; constructor <;> linarith
  have hlog3 : (109 / 100 : ℝ) < Real.log 3 ∧ Real.log 3 < (110 / 100 : ℝ) := by
    have hlo := log3_gt_lo; have hhi := log3_lt_hi
    unfold log3NumLo at hlo; unfold log3NumHi at hhi; constructor <;> linarith
  have h14 : (1 / 4 : ℝ) ≤ |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| := by
    rcases hband with hle | hge
    · have hSR : (S : ℝ) ≤ (K : ℝ) := by exact_mod_cast hle
      have hdiff : (1 / 4 : ℝ) ≤ (K : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by nlinarith
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact hdiff
    · have hSR : 2 * (K : ℝ) ≤ (S : ℝ) := by exact_mod_cast hge
      have hdiff : (1 / 4 : ℝ) ≤ (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by nlinarith
      rw [abs_of_nonneg (by linarith)]; exact hdiff
  have hpow : (K : ℝ) ^ (-κ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hK_ge1 (by linarith)
  calc C * (K : ℝ) ^ (-κ) ≤ (1 / 4 : ℝ) * 1 := mul_le_mul hC_le hpow (by positivity) (by norm_num)
    _ ≤ _ := by linarith

end MasterSubstepAndFarey


private theorem shiftSliceValid_append (par startIdx rENum rEDen rQNum rQDen ceNum ceDen cqNum cqDen : ℕ)
    (L₁ L₂ : List ShiftEntry)
    (h1 : shiftSliceValid par startIdx rENum rEDen rQNum rQDen ceNum ceDen cqNum cqDen L₁ = true)
    (h2 : shiftSliceValid par (startIdx + L₁.length) rENum rEDen rQNum rQDen ceNum ceDen cqNum cqDen L₂ = true) :
    shiftSliceValid par startIdx rENum rEDen rQNum rQDen ceNum ceDen cqNum cqDen (L₁ ++ L₂) = true := by
  induction L₁ generalizing startIdx with
  | nil => simpa using h2
  | cons e rest ih =>
    rw [List.cons_append]
    unfold shiftSliceValid at h1 ⊢
    rw [Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih (startIdx + 1) h1.2 ?_⟩
    simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h2

/-!
## Part 2. Sub-Stepped Family A (`D₀ = 40`, Base `[18, 28, 22, 4, 2, 2]`, `κ = 8.86`, `C = 10⁻⁸`)
-/

section FamilyA

/-- Base tuple for Sub-Stepped Family A (`D₀ = 40`, `deg = 80`). -/
def baseTupleA : SixTuple := ⟨18, 28, 22, 4, 2, 2, 40⟩

private def baseBracketsA : List LobeBracket := [⟨202, 203, 64⟩, ⟨210, 211, 64⟩, ⟨110, 111, 32⟩, ⟨95311, 95312, 20000⟩, ⟨331, 332, 64⟩, ⟨692, 693, 128⟩, ⟨90, 91, 16⟩]

private theorem baseA_lobes_valid :
    all7LobesCheck baseTupleA baseBracketsA
      (12827 ^ 40) (56925 ^ 40) (12827 ^ 40) (56925 ^ 40) = true := rfl

private theorem baseA_saddle_valid :
    saddleCheck baseTupleA (204476 ^ 40) (11385 ^ 40) = true := rfl

private theorem familyA_rate_nat_le :
    51119 ^ 50 * (12827 ^ 200 * 12827 ^ 200 * 12827 ^ 43) ≤
    1000 ^ 50 * (20000 ^ 200 * 20000 ^ 200 * 20000 ^ 43) :=
  Nat.le_of_ble_eq_true rfl

private theorem familyA_const_pos_nat_le :
    25661738 ^ 50 * (226 ^ 200 * 226 ^ 200 * 226 ^ 43) ≤
    10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 23 :=
  Nat.le_of_ble_eq_true rfl

private theorem familyA_const_neg_nat_le :
    23616978 ^ 50 * (1788 ^ 200 * 1788 ^ 200 * 1788 ^ 43) ≤
    10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 *
      10 ^ 200 * 10 ^ 16 :=
  Nat.le_of_ble_eq_true rfl

private def shiftTableAPos_s0 : List ShiftEntry := [
  ⟨⟨21, 35, 27, 4, 2, 2, 48⟩, [⟨126, 127, 40⟩, ⟨263, 264, 80⟩, ⟨68, 69, 20⟩, ⟨383, 384, 80⟩, ⟨413, 414, 80⟩, ⟨431, 432, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨22, 35, 27, 6, 2, 2, 49⟩, [⟨126, 127, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨95, 96, 20⟩, ⟨103, 104, 20⟩, ⟨216, 217, 40⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨23, 35, 28, 6, 2, 2, 50⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨94, 95, 20⟩, ⟨103, 104, 20⟩, ⟨216, 217, 40⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨22, 37, 29, 4, 2, 2, 51⟩, [⟨253, 254, 80⟩, ⟨526, 527, 160⟩, ⟨137, 138, 40⟩, ⟨383, 384, 80⟩, ⟨413, 414, 80⟩, ⟨431, 432, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨23, 37, 29, 6, 2, 2, 52⟩, [⟨253, 254, 80⟩, ⟨526, 527, 160⟩, ⟨137, 138, 40⟩, ⟨95, 96, 20⟩, ⟨103, 104, 20⟩, ⟨216, 217, 40⟩, ⟨113, 114, 20⟩]⟩
]
private def shiftTableAPos_s1 : List ShiftEntry := [
  ⟨⟨24, 37, 30, 6, 2, 2, 53⟩, [⟨254, 255, 80⟩, ⟨527, 528, 160⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨103, 104, 20⟩, ⟨216, 217, 40⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨25, 39, 30, 6, 2, 2, 54⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨68, 69, 20⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨432, 433, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨24, 39, 31, 4, 2, 2, 55⟩, [⟨254, 255, 80⟩, ⟨526, 527, 160⟩, ⟨137, 138, 40⟩, ⟨1921, 1922, 400⟩, ⟨2067, 2068, 400⟩, ⟨861, 862, 160⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨25, 41, 31, 6, 2, 2, 56⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨432, 433, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨26, 41, 31, 8, 2, 2, 57⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨56, 57, 12⟩, ⟨104, 105, 20⟩, ⟨216, 217, 40⟩, ⟨113, 114, 20⟩]⟩
]
private def shiftTableAPos_s2 : List ShiftEntry := [
  ⟨⟨27, 41, 32, 8, 2, 2, 58⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨94, 95, 20⟩, ⟨104, 105, 20⟩, ⟨216, 217, 40⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨26, 41, 33, 6, 2, 4, 59⟩, [⟨126, 127, 40⟩, ⟨265, 266, 80⟩, ⟨137, 138, 40⟩, ⟨380, 381, 80⟩, ⟨103, 104, 20⟩, ⟨217, 218, 40⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨27, 43, 33, 6, 2, 2, 60⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨191, 192, 40⟩, ⟨415, 416, 80⟩, ⟨864, 865, 160⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨28, 43, 34, 6, 2, 2, 61⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨191, 192, 40⟩, ⟨415, 416, 80⟩, ⟨2158, 2159, 400⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨27, 43, 35, 6, 2, 4, 62⟩, [⟨126, 127, 40⟩, ⟨529, 530, 160⟩, ⟨275, 276, 80⟩, ⟨380, 381, 80⟩, ⟨103, 104, 20⟩, ⟨217, 218, 40⟩, ⟨113, 114, 20⟩]⟩
]
private def shiftTableAPos_s3 : List ShiftEntry := [
  ⟨⟨28, 45, 35, 6, 4, 2, 63⟩, [⟨127, 128, 40⟩, ⟨130, 131, 40⟩, ⟨69, 70, 20⟩, ⟨191, 192, 40⟩, ⟨207, 208, 40⟩, ⟨215, 216, 40⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨29, 45, 36, 6, 2, 2, 64⟩, [⟨254, 255, 80⟩, ⟨1317, 1318, 400⟩, ⟨137, 138, 40⟩, ⟨382, 383, 80⟩, ⟨415, 416, 80⟩, ⟨2156, 2157, 400⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨28, 47, 37, 6, 4, 2, 65⟩, [⟨253, 254, 80⟩, ⟨523, 524, 160⟩, ⟨69, 70, 20⟩, ⟨191, 192, 40⟩, ⟨207, 208, 40⟩, ⟨214, 215, 40⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨29, 47, 37, 6, 4, 2, 66⟩, [⟨254, 255, 80⟩, ⟨261, 262, 80⟩, ⟨69, 70, 20⟩, ⟨382, 383, 80⟩, ⟨414, 415, 80⟩, ⟨214, 215, 40⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨30, 47, 37, 8, 2, 4, 67⟩, [⟨126, 127, 40⟩, ⟨265, 266, 80⟩, ⟨137, 138, 40⟩, ⟨189, 190, 40⟩, ⟨103, 104, 20⟩, ⟨217, 218, 40⟩, ⟨113, 114, 20⟩]⟩
]
private def shiftTableAPos_s4 : List ShiftEntry := [
  ⟨⟨31, 47, 38, 8, 2, 4, 68⟩, [⟨126, 127, 40⟩, ⟨530, 531, 160⟩, ⟨137, 138, 40⟩, ⟨189, 190, 40⟩, ⟨103, 104, 20⟩, ⟨217, 218, 40⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨30, 49, 39, 6, 4, 2, 69⟩, [⟨254, 255, 80⟩, ⟨523, 524, 160⟩, ⟨69, 70, 20⟩, ⟨382, 383, 80⟩, ⟨414, 415, 80⟩, ⟨429, 430, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨31, 49, 40, 6, 4, 2, 70⟩, [⟨254, 255, 80⟩, ⟨524, 525, 160⟩, ⟨69, 70, 20⟩, ⟨765, 766, 160⟩, ⟨414, 415, 80⟩, ⟨429, 430, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨32, 51, 39, 8, 4, 2, 71⟩, [⟨127, 128, 40⟩, ⟨262, 263, 80⟩, ⟨69, 70, 20⟩, ⟨190, 191, 40⟩, ⟨208, 209, 40⟩, ⟨430, 431, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨33, 51, 40, 8, 4, 2, 72⟩, [⟨127, 128, 40⟩, ⟨262, 263, 80⟩, ⟨69, 70, 20⟩, ⟨190, 191, 40⟩, ⟨208, 209, 40⟩, ⟨430, 431, 80⟩, ⟨68, 69, 12⟩]⟩
]
private def shiftTableAPos_s5 : List ShiftEntry := [
  ⟨⟨32, 53, 41, 8, 4, 2, 73⟩, [⟨508, 509, 160⟩, ⟨523, 524, 160⟩, ⟨68, 69, 20⟩, ⟨190, 191, 40⟩, ⟨208, 209, 40⟩, ⟨215, 216, 40⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨33, 53, 41, 8, 4, 2, 74⟩, [⟨254, 255, 80⟩, ⟨262, 263, 80⟩, ⟨68, 69, 20⟩, ⟨190, 191, 40⟩, ⟨208, 209, 40⟩, ⟨430, 431, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨34, 53, 42, 8, 4, 2, 75⟩, [⟨254, 255, 80⟩, ⟨262, 263, 80⟩, ⟨69, 70, 20⟩, ⟨190, 191, 40⟩, ⟨208, 209, 40⟩, ⟨430, 431, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨35, 53, 43, 8, 2, 4, 76⟩, [⟨126, 127, 40⟩, ⟨530, 531, 160⟩, ⟨274, 275, 80⟩, ⟨380, 381, 80⟩, ⟨207, 208, 40⟩, ⟨434, 435, 80⟩, ⟨225, 226, 40⟩]⟩,
  ⟨⟨34, 55, 43, 8, 4, 2, 77⟩, [⟨254, 255, 80⟩, ⟨523, 524, 160⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨208, 209, 40⟩, ⟨430, 431, 80⟩, ⟨68, 69, 12⟩]⟩
]
private def shiftTableAPos_s6 : List ShiftEntry := [
  ⟨⟨35, 55, 43, 8, 2, 4, 78⟩, [⟨126, 127, 40⟩, ⟨529, 530, 160⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨869, 870, 160⟩, ⟨225, 226, 40⟩]⟩,
  ⟨⟨36, 57, 43, 10, 4, 2, 79⟩, [⟨254, 255, 80⟩, ⟨262, 263, 80⟩, ⟨68, 69, 20⟩, ⟨95, 96, 20⟩, ⟨208, 209, 40⟩, ⟨431, 432, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨37, 57, 44, 10, 4, 2, 80⟩, [⟨127, 128, 40⟩, ⟨262, 263, 80⟩, ⟨68, 69, 20⟩, ⟨95, 96, 20⟩, ⟨208, 209, 40⟩, ⟨431, 432, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨36, 57, 45, 8, 4, 4, 81⟩, [⟨126, 127, 40⟩, ⟨263, 264, 80⟩, ⟨69, 70, 20⟩, ⟨381, 382, 80⟩, ⟨206, 207, 40⟩, ⟨216, 217, 40⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨37, 59, 45, 10, 4, 2, 82⟩, [⟨254, 255, 80⟩, ⟨524, 525, 160⟩, ⟨68, 69, 20⟩, ⟨95, 96, 20⟩, ⟨208, 209, 40⟩, ⟨430, 431, 80⟩, ⟨68, 69, 12⟩]⟩
]
private def shiftTableAPos_s7 : List ShiftEntry := [
  ⟨⟨38, 59, 46, 10, 4, 2, 83⟩, [⟨254, 255, 80⟩, ⟨524, 525, 160⟩, ⟨137, 138, 40⟩, ⟨95, 96, 20⟩, ⟨208, 209, 40⟩, ⟨430, 431, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨37, 59, 48, 8, 6, 2, 84⟩, [⟨508, 509, 160⟩, ⟨522, 523, 160⟩, ⟨69, 70, 20⟩, ⟨381, 382, 80⟩, ⟨415, 416, 80⟩, ⟨214, 215, 40⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨38, 61, 48, 8, 4, 2, 85⟩, [⟨254, 255, 80⟩, ⟨1310, 1311, 400⟩, ⟨137, 138, 40⟩, ⟨382, 383, 80⟩, ⟨832, 833, 160⟩, ⟨859, 860, 160⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨39, 61, 47, 10, 2, 4, 86⟩, [⟨126, 127, 40⟩, ⟨1324, 1325, 400⟩, ⟨273, 274, 80⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨869, 870, 160⟩, ⟨225, 226, 40⟩]⟩,
  ⟨⟨40, 63, 47, 12, 4, 2, 87⟩, [⟨254, 255, 80⟩, ⟨262, 263, 80⟩, ⟨68, 69, 20⟩, ⟨94, 95, 20⟩, ⟨209, 210, 40⟩, ⟨431, 432, 80⟩, ⟨68, 69, 12⟩]⟩
]
private theorem shiftTableAPos_s0_valid :
    shiftSliceValid 0 0 12827 20000 51119 1000 113 (10 ^ 11) (251 * 10 ^ 80) 1 shiftTableAPos_s0 = true := rfl
private theorem shiftTableAPos_s1_valid :
    shiftSliceValid 0 5 12827 20000 51119 1000 113 (10 ^ 11) (251 * 10 ^ 80) 1 shiftTableAPos_s1 = true := rfl
private theorem shiftTableAPos_s2_valid :
    shiftSliceValid 0 10 12827 20000 51119 1000 113 (10 ^ 11) (251 * 10 ^ 80) 1 shiftTableAPos_s2 = true := rfl
private theorem shiftTableAPos_s3_valid :
    shiftSliceValid 0 15 12827 20000 51119 1000 113 (10 ^ 11) (251 * 10 ^ 80) 1 shiftTableAPos_s3 = true := rfl
private theorem shiftTableAPos_s4_valid :
    shiftSliceValid 0 20 12827 20000 51119 1000 113 (10 ^ 11) (251 * 10 ^ 80) 1 shiftTableAPos_s4 = true := rfl
private theorem shiftTableAPos_s5_valid :
    shiftSliceValid 0 25 12827 20000 51119 1000 113 (10 ^ 11) (251 * 10 ^ 80) 1 shiftTableAPos_s5 = true := rfl
private theorem shiftTableAPos_s6_valid :
    shiftSliceValid 0 30 12827 20000 51119 1000 113 (10 ^ 11) (251 * 10 ^ 80) 1 shiftTableAPos_s6 = true := rfl
private theorem shiftTableAPos_s7_valid :
    shiftSliceValid 0 35 12827 20000 51119 1000 113 (10 ^ 11) (251 * 10 ^ 80) 1 shiftTableAPos_s7 = true := rfl
private def shiftTableAPos : List ShiftEntry := shiftTableAPos_s0 ++ shiftTableAPos_s1 ++ shiftTableAPos_s2 ++ shiftTableAPos_s3 ++ shiftTableAPos_s4 ++ shiftTableAPos_s5 ++ shiftTableAPos_s6 ++ shiftTableAPos_s7
private theorem shiftTableAPos_length : shiftTableAPos.length = 40 := rfl
private theorem shiftTableAPos_valid :
    shiftSliceValid 0 0 12827 20000 51119 1000 113 (10 ^ 11) (251 * 10 ^ 80) 1 shiftTableAPos = true := by
  unfold shiftTableAPos
  have h7 := shiftTableAPos_s7_valid
  have h6 := shiftSliceValid_append 0 30 12827 20000 51119 1000 113 (10 ^ 11) (251 * 10 ^ 80) 1 shiftTableAPos_s6 _ shiftTableAPos_s6_valid h7
  have h5 := shiftSliceValid_append 0 25 12827 20000 51119 1000 113 (10 ^ 11) (251 * 10 ^ 80) 1 shiftTableAPos_s5 _ shiftTableAPos_s5_valid h6
  have h4 := shiftSliceValid_append 0 20 12827 20000 51119 1000 113 (10 ^ 11) (251 * 10 ^ 80) 1 shiftTableAPos_s4 _ shiftTableAPos_s4_valid h5
  have h3 := shiftSliceValid_append 0 15 12827 20000 51119 1000 113 (10 ^ 11) (251 * 10 ^ 80) 1 shiftTableAPos_s3 _ shiftTableAPos_s3_valid h4
  have h2 := shiftSliceValid_append 0 10 12827 20000 51119 1000 113 (10 ^ 11) (251 * 10 ^ 80) 1 shiftTableAPos_s2 _ shiftTableAPos_s2_valid h3
  have h1 := shiftSliceValid_append 0 5 12827 20000 51119 1000 113 (10 ^ 11) (251 * 10 ^ 80) 1 shiftTableAPos_s1 _ shiftTableAPos_s1_valid h2
  have h0 := shiftSliceValid_append 0 0 12827 20000 51119 1000 113 (10 ^ 11) (251 * 10 ^ 80) 1 shiftTableAPos_s0 _ shiftTableAPos_s0_valid h1
  exact h0

private def shiftTableANeg_s0 : List ShiftEntry := [
  ⟨⟨22, 35, 27, 4, 2, 2, 48⟩, [⟨126, 127, 40⟩, ⟨131, 132, 40⟩, ⟨68, 69, 20⟩, ⟨767, 768, 160⟩, ⟨827, 828, 160⟩, ⟨2159, 2160, 400⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨21, 37, 28, 4, 2, 2, 49⟩, [⟨253, 254, 80⟩, ⟨262, 263, 80⟩, ⟨137, 138, 40⟩, ⟨384, 385, 80⟩, ⟨413, 414, 80⟩, ⟨431, 432, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨22, 35, 28, 4, 2, 2, 50⟩, [⟨126, 127, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨766, 767, 160⟩, ⟨413, 414, 80⟩, ⟨431, 432, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨23, 37, 28, 6, 2, 2, 51⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨95, 96, 20⟩, ⟨103, 104, 20⟩, ⟨433, 434, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨24, 37, 29, 6, 2, 2, 52⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨432, 433, 80⟩, ⟨113, 114, 20⟩]⟩
]
private def shiftTableANeg_s1 : List ShiftEntry := [
  ⟨⟨25, 37, 30, 6, 2, 2, 53⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨432, 433, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨24, 39, 30, 6, 2, 2, 54⟩, [⟨254, 255, 80⟩, ⟨526, 527, 160⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨432, 433, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨25, 39, 30, 6, 2, 2, 55⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨432, 433, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨26, 39, 32, 6, 2, 2, 56⟩, [⟨127, 128, 40⟩, ⟨527, 528, 160⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨431, 432, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨25, 39, 32, 6, 2, 4, 57⟩, [⟨126, 127, 40⟩, ⟨265, 266, 80⟩, ⟨137, 138, 40⟩, ⟨379, 380, 80⟩, ⟨103, 104, 20⟩, ⟨217, 218, 40⟩, ⟨113, 114, 20⟩]⟩
]
private def shiftTableANeg_s2 : List ShiftEntry := [
  ⟨⟨26, 41, 32, 6, 2, 2, 58⟩, [⟨254, 255, 80⟩, ⟨526, 527, 160⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨432, 433, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨27, 43, 32, 8, 2, 2, 59⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨94, 95, 20⟩, ⟨104, 105, 20⟩, ⟨433, 434, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨28, 43, 33, 8, 2, 2, 60⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨94, 95, 20⟩, ⟨208, 209, 40⟩, ⟨433, 434, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨27, 43, 34, 6, 4, 2, 61⟩, [⟨127, 128, 40⟩, ⟨262, 263, 80⟩, ⟨69, 70, 20⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨215, 216, 40⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨28, 45, 34, 8, 2, 2, 62⟩, [⟨254, 255, 80⟩, ⟨1316, 1317, 400⟩, ⟨137, 138, 40⟩, ⟨95, 96, 20⟩, ⟨208, 209, 40⟩, ⟨433, 434, 80⟩, ⟨113, 114, 20⟩]⟩
]
private def shiftTableANeg_s3 : List ShiftEntry := [
  ⟨⟨29, 45, 34, 8, 2, 2, 63⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨95, 96, 20⟩, ⟨208, 209, 40⟩, ⟨866, 867, 160⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨28, 45, 36, 6, 4, 2, 64⟩, [⟨254, 255, 80⟩, ⟨261, 262, 80⟩, ⟨69, 70, 20⟩, ⟨381, 382, 80⟩, ⟨207, 208, 40⟩, ⟨214, 215, 40⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨29, 47, 36, 6, 4, 2, 65⟩, [⟨127, 128, 40⟩, ⟨130, 131, 40⟩, ⟨69, 70, 20⟩, ⟨382, 383, 80⟩, ⟨415, 416, 80⟩, ⟨430, 431, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨30, 47, 36, 8, 2, 2, 66⟩, [⟨254, 255, 80⟩, ⟨1317, 1318, 400⟩, ⟨137, 138, 40⟩, ⟨95, 96, 20⟩, ⟨208, 209, 40⟩, ⟨865, 866, 160⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨29, 49, 38, 6, 4, 2, 67⟩, [⟨254, 255, 80⟩, ⟨523, 524, 160⟩, ⟨69, 70, 20⟩, ⟨383, 384, 80⟩, ⟨414, 415, 80⟩, ⟨429, 430, 80⟩, ⟨68, 69, 12⟩]⟩
]
private def shiftTableANeg_s4 : List ShiftEntry := [
  ⟨⟨30, 49, 38, 6, 4, 2, 68⟩, [⟨254, 255, 80⟩, ⟨261, 262, 80⟩, ⟨69, 70, 20⟩, ⟨383, 384, 80⟩, ⟨829, 830, 160⟩, ⟨429, 430, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨31, 49, 38, 8, 4, 2, 69⟩, [⟨254, 255, 80⟩, ⟨262, 263, 80⟩, ⟨69, 70, 20⟩, ⟨190, 191, 40⟩, ⟨208, 209, 40⟩, ⟨215, 216, 40⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨32, 49, 39, 8, 2, 4, 70⟩, [⟨126, 127, 40⟩, ⟨265, 266, 80⟩, ⟨137, 138, 40⟩, ⟨189, 190, 40⟩, ⟨207, 208, 40⟩, ⟨435, 436, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨33, 49, 40, 8, 2, 4, 71⟩, [⟨126, 127, 40⟩, ⟨530, 531, 160⟩, ⟨274, 275, 80⟩, ⟨379, 380, 80⟩, ⟨207, 208, 40⟩, ⟨434, 435, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨32, 51, 40, 8, 4, 2, 72⟩, [⟨254, 255, 80⟩, ⟨524, 525, 160⟩, ⟨69, 70, 20⟩, ⟨190, 191, 40⟩, ⟨208, 209, 40⟩, ⟨215, 216, 40⟩, ⟨68, 69, 12⟩]⟩
]
private def shiftTableANeg_s5 : List ShiftEntry := [
  ⟨⟨33, 51, 40, 8, 2, 4, 73⟩, [⟨126, 127, 40⟩, ⟨265, 266, 80⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨434, 435, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨32, 53, 42, 6, 4, 2, 74⟩, [⟨508, 509, 160⟩, ⟨1309, 1310, 400⟩, ⟨137, 138, 40⟩, ⟨767, 768, 160⟩, ⟨2073, 2074, 400⟩, ⟨429, 430, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨33, 55, 42, 8, 4, 2, 75⟩, [⟨254, 255, 80⟩, ⟨523, 524, 160⟩, ⟨68, 69, 20⟩, ⟨190, 191, 40⟩, ⟨208, 209, 40⟩, ⟨430, 431, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨34, 55, 42, 8, 4, 2, 76⟩, [⟨254, 255, 80⟩, ⟨262, 263, 80⟩, ⟨68, 69, 20⟩, ⟨190, 191, 40⟩, ⟨416, 417, 80⟩, ⟨430, 431, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨35, 55, 42, 10, 4, 2, 77⟩, [⟨254, 255, 80⟩, ⟨262, 263, 80⟩, ⟨68, 69, 20⟩, ⟨94, 95, 20⟩, ⟨208, 209, 40⟩, ⟨215, 216, 40⟩, ⟨68, 69, 12⟩]⟩
]
private def shiftTableANeg_s6 : List ShiftEntry := [
  ⟨⟨36, 55, 45, 8, 4, 2, 78⟩, [⟨254, 255, 80⟩, ⟨524, 525, 160⟩, ⟨137, 138, 40⟩, ⟨381, 382, 80⟩, ⟨415, 416, 80⟩, ⟨429, 430, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨35, 57, 44, 8, 4, 2, 79⟩, [⟨254, 255, 80⟩, ⟨523, 524, 160⟩, ⟨137, 138, 40⟩, ⟨191, 192, 40⟩, ⟨416, 417, 80⟩, ⟨430, 431, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨36, 57, 45, 8, 4, 2, 80⟩, [⟨254, 255, 80⟩, ⟨524, 525, 160⟩, ⟨137, 138, 40⟩, ⟨191, 192, 40⟩, ⟨416, 417, 80⟩, ⟨859, 860, 160⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨37, 57, 44, 10, 2, 4, 81⟩, [⟨126, 127, 40⟩, ⟨529, 530, 160⟩, ⟨137, 138, 40⟩, ⟨189, 190, 40⟩, ⟨103, 104, 20⟩, ⟨870, 871, 160⟩, ⟨225, 226, 40⟩]⟩,
  ⟨⟨36, 57, 46, 8, 4, 4, 82⟩, [⟨253, 254, 80⟩, ⟨263, 264, 80⟩, ⟨138, 139, 40⟩, ⟨381, 382, 80⟩, ⟨206, 207, 40⟩, ⟨216, 217, 40⟩, ⟨68, 69, 12⟩]⟩
]
private def shiftTableANeg_s7 : List ShiftEntry := [
  ⟨⟨37, 59, 46, 8, 6, 2, 83⟩, [⟨254, 255, 80⟩, ⟨261, 262, 80⟩, ⟨69, 70, 20⟩, ⟨382, 383, 80⟩, ⟨415, 416, 80⟩, ⟨428, 429, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨38, 59, 46, 10, 4, 4, 84⟩, [⟨126, 127, 40⟩, ⟨263, 264, 80⟩, ⟨138, 139, 40⟩, ⟨189, 190, 40⟩, ⟨207, 208, 40⟩, ⟨433, 434, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨37, 61, 48, 8, 6, 2, 85⟩, [⟨508, 509, 160⟩, ⟨522, 523, 160⟩, ⟨69, 70, 20⟩, ⟨382, 383, 80⟩, ⟨415, 416, 80⟩, ⟨428, 429, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨38, 61, 48, 8, 6, 2, 86⟩, [⟨254, 255, 80⟩, ⟨261, 262, 80⟩, ⟨69, 70, 20⟩, ⟨382, 383, 80⟩, ⟨415, 416, 80⟩, ⟨428, 429, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨39, 61, 48, 10, 4, 4, 87⟩, [⟨126, 127, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨216, 217, 40⟩, ⟨68, 69, 12⟩]⟩
]
private theorem shiftTableANeg_s0_valid :
    shiftSliceValid 1 0 12827 20000 51119 1000 894 (10 ^ 12) (231 * 10 ^ 81) 1 shiftTableANeg_s0 = true := rfl
private theorem shiftTableANeg_s1_valid :
    shiftSliceValid 1 5 12827 20000 51119 1000 894 (10 ^ 12) (231 * 10 ^ 81) 1 shiftTableANeg_s1 = true := rfl
private theorem shiftTableANeg_s2_valid :
    shiftSliceValid 1 10 12827 20000 51119 1000 894 (10 ^ 12) (231 * 10 ^ 81) 1 shiftTableANeg_s2 = true := rfl
private theorem shiftTableANeg_s3_valid :
    shiftSliceValid 1 15 12827 20000 51119 1000 894 (10 ^ 12) (231 * 10 ^ 81) 1 shiftTableANeg_s3 = true := rfl
private theorem shiftTableANeg_s4_valid :
    shiftSliceValid 1 20 12827 20000 51119 1000 894 (10 ^ 12) (231 * 10 ^ 81) 1 shiftTableANeg_s4 = true := rfl
private theorem shiftTableANeg_s5_valid :
    shiftSliceValid 1 25 12827 20000 51119 1000 894 (10 ^ 12) (231 * 10 ^ 81) 1 shiftTableANeg_s5 = true := rfl
private theorem shiftTableANeg_s6_valid :
    shiftSliceValid 1 30 12827 20000 51119 1000 894 (10 ^ 12) (231 * 10 ^ 81) 1 shiftTableANeg_s6 = true := rfl
private theorem shiftTableANeg_s7_valid :
    shiftSliceValid 1 35 12827 20000 51119 1000 894 (10 ^ 12) (231 * 10 ^ 81) 1 shiftTableANeg_s7 = true := rfl
private def shiftTableANeg : List ShiftEntry := shiftTableANeg_s0 ++ shiftTableANeg_s1 ++ shiftTableANeg_s2 ++ shiftTableANeg_s3 ++ shiftTableANeg_s4 ++ shiftTableANeg_s5 ++ shiftTableANeg_s6 ++ shiftTableANeg_s7
private theorem shiftTableANeg_length : shiftTableANeg.length = 40 := rfl
private theorem shiftTableANeg_valid :
    shiftSliceValid 1 0 12827 20000 51119 1000 894 (10 ^ 12) (231 * 10 ^ 81) 1 shiftTableANeg = true := by
  unfold shiftTableANeg
  have h7 := shiftTableANeg_s7_valid
  have h6 := shiftSliceValid_append 1 30 12827 20000 51119 1000 894 (10 ^ 12) (231 * 10 ^ 81) 1 shiftTableANeg_s6 _ shiftTableANeg_s6_valid h7
  have h5 := shiftSliceValid_append 1 25 12827 20000 51119 1000 894 (10 ^ 12) (231 * 10 ^ 81) 1 shiftTableANeg_s5 _ shiftTableANeg_s5_valid h6
  have h4 := shiftSliceValid_append 1 20 12827 20000 51119 1000 894 (10 ^ 12) (231 * 10 ^ 81) 1 shiftTableANeg_s4 _ shiftTableANeg_s4_valid h5
  have h3 := shiftSliceValid_append 1 15 12827 20000 51119 1000 894 (10 ^ 12) (231 * 10 ^ 81) 1 shiftTableANeg_s3 _ shiftTableANeg_s3_valid h4
  have h2 := shiftSliceValid_append 1 10 12827 20000 51119 1000 894 (10 ^ 12) (231 * 10 ^ 81) 1 shiftTableANeg_s2 _ shiftTableANeg_s2_valid h3
  have h1 := shiftSliceValid_append 1 5 12827 20000 51119 1000 894 (10 ^ 12) (231 * 10 ^ 81) 1 shiftTableANeg_s1 _ shiftTableANeg_s1_valid h2
  have h0 := shiftSliceValid_append 1 0 12827 20000 51119 1000 894 (10 ^ 12) (231 * 10 ^ 81) 1 shiftTableANeg_s0 _ shiftTableANeg_s0_valid h1
  exact h0

private theorem familyA_baseE :
    ∀ w ∈ Set.Icc (3 : ℝ) 6,
      (2277 / 800 : ℝ) ^ baseTupleA.D * (|evalR baseTupleA w| / w ^ baseTupleA.D) ≤
        (12827 / 20000 : ℝ) ^ baseTupleA.D := by
  have hL := all7LobesCheck_sound (t := baseTupleA) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) baseA_lobes_valid
  intro w hw
  have hbound : |evalR baseTupleA w| / w ^ baseTupleA.D ≤
      ((12827 ^ 40 : ℕ) : ℝ) / ((56925 ^ 40 : ℕ) : ℝ) := by
    by_cases hw4 : w ≤ 4
    · exact hL.1 w ⟨hw.1, hw4⟩
    · exact hL.2 w ⟨le_of_not_ge hw4, hw.2⟩
  have hrew : ((12827 ^ 40 : ℕ) : ℝ) / ((56925 ^ 40 : ℕ) : ℝ) =
      (12827 / 20000 : ℝ) ^ 40 / (2277 / 800 : ℝ) ^ 40 := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, ← div_pow, ← div_pow]
    congr 1; norm_num
  change (2277 / 800 : ℝ) ^ 40 * (|evalR baseTupleA w| / w ^ 40) ≤ (12827 / 20000 : ℝ) ^ 40
  rw [hrew, le_div_iff₀' (by positivity)] at hbound
  exact hbound

private theorem familyA_baseQ :
    (2277 / 800 : ℝ) ^ baseTupleA.D *
      (evalPosR baseTupleA ((17 : ℝ) / 4) / ((17 : ℝ) / 4) ^ baseTupleA.D) ≤
      (51119 / 1000 : ℝ) ^ baseTupleA.D := by
  have hS := saddleCheck_sound baseA_saddle_valid
  have hrew : ((204476 ^ 40 : ℕ) : ℝ) / ((11385 ^ 40 : ℕ) : ℝ) =
      (51119 / 1000 : ℝ) ^ 40 / (2277 / 800 : ℝ) ^ 40 := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, ← div_pow, ← div_pow]
    congr 1; norm_num
  change (2277 / 800 : ℝ) ^ 40 *
    (evalPosR baseTupleA ((17 : ℝ) / 4) / ((17 : ℝ) / 4) ^ 40) ≤ (51119 / 1000 : ℝ) ^ 40
  rw [hrew, le_div_iff₀' (by positivity)] at hS
  exact hS

private theorem familyA_rate_le_one :
    (51119 / 1000 : ℝ) ^ 50 * (12827 / 20000 : ℝ) ^ 443 ≤ 1 := by
  have hR : ((51119 ^ 50 * (12827 ^ 200 * 12827 ^ 200 * 12827 ^ 43) : ℕ) : ℝ) ≤
      ((1000 ^ 50 * (20000 ^ 200 * 20000 ^ 200 * 20000 ^ 43) : ℕ) : ℝ) :=
    Nat.cast_le.mpr familyA_rate_nat_le
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
  have hsplit : (443 : ℕ) = 200 + 200 + 43 := by decide
  rw [hsplit, div_pow, div_pow, div_mul_div_comm, div_le_one (by positivity),
      pow_add, pow_add, pow_add, pow_add]
  exact hR

private theorem familyA_const_pos_le :
    (10 : ℝ) ^ (-8 : ℤ) ≤
      1 / (2 * ((251 * 10 ^ 80 : ℕ) / (1 : ℕ) : ℝ) * (51119 / 1000 : ℝ) *
        (2 * ((113 : ℝ) / ((10 ^ 11 : ℕ) : ℝ))) ^ ((443 : ℝ) / (50 : ℝ))) := by
  rw [zpow_neg, one_div, inv_le_inv₀ (by positivity) (by positivity)]
  have hnatR : ((25661738 ^ 50 * (226 ^ 200 * 226 ^ 200 * 226 ^ 43) : ℕ) : ℝ) ≤
      ((10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 23 : ℕ) : ℝ) :=
    Nat.cast_le.mpr familyA_const_pos_nat_le
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnatR
  have hpow50 : (2 * ((251 * 10 ^ 80 : ℕ) / (1 : ℕ) : ℝ) * (51119 / 1000 : ℝ) *
      (2 * ((113 : ℝ) / ((10 ^ 11 : ℕ) : ℝ))) ^ ((443 : ℝ) / (50 : ℝ))) ^ (50 : ℕ) ≤
      ((10 : ℝ) ^ (8 : ℕ)) ^ (50 : ℕ) := by
    have hpre : 2 * ((251 * 10 ^ 80 : ℕ) / (1 : ℕ) : ℝ) * (51119 / 1000 : ℝ) =
        25661738 * (10 : ℝ) ^ 77 := by push_cast; norm_num
    have hce : 2 * ((113 : ℝ) / ((10 ^ 11 : ℕ) : ℝ)) = 226 / (10 : ℝ) ^ 11 := by push_cast; ring
    rw [hpre, hce, mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity),
      show ((443 : ℝ) / 50) * ((50 : ℕ) : ℝ) = ((443 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      mul_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have h226 : (226 : ℝ) ^ 443 = (226 : ℝ) ^ 200 * (226 : ℝ) ^ 200 * (226 : ℝ) ^ 43 := by
      rw [← pow_add, ← pow_add]
    have h10_rhs : (10 : ℝ) ^ 200 * (10 : ℝ) ^ 200 * (10 : ℝ) ^ 200 * (10 : ℝ) ^ 200 *
        (10 : ℝ) ^ 200 * (10 : ℝ) ^ 200 * (10 : ℝ) ^ 200 * (10 : ℝ) ^ 23 = (10 : ℝ) ^ 1423 := by
      simp only [← pow_add]
    have h10_split : (10 : ℝ) ^ (8 * 50) * (10 : ℝ) ^ (11 * 443) =
        (10 : ℝ) ^ (77 * 50) * (10 : ℝ) ^ 1423 := by rw [← pow_add, ← pow_add]
    rw [h226, h10_split]
    rw [h10_rhs] at hnatR
    have hcomm : (25661738 : ℝ) ^ 50 * (10 : ℝ) ^ (77 * 50) *
        ((226 : ℝ) ^ 200 * (226 : ℝ) ^ 200 * (226 : ℝ) ^ 43) =
        (10 : ℝ) ^ (77 * 50) * ((25661738 : ℝ) ^ 50 *
          ((226 : ℝ) ^ 200 * (226 : ℝ) ^ 200 * (226 : ℝ) ^ 43)) := by
      generalize (10 : ℝ) ^ (77 * 50) = P; ring
    rw [hcomm]
    exact mul_le_mul_of_nonneg_left hnatR (by positivity)
  have h50 := Real.rpow_le_rpow (by positivity) hpow50 (show (0 : ℝ) ≤ 1 / 50 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity),
      show ((50 : ℕ) : ℝ) * (1 / 50) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at h50
  simpa using h50

private theorem familyA_const_neg_le :
    (10 : ℝ) ^ (-8 : ℤ) ≤
      1 / (2 * ((231 * 10 ^ 81 : ℕ) / (1 : ℕ) : ℝ) * (51119 / 1000 : ℝ) *
        (2 * ((894 : ℝ) / ((10 ^ 12 : ℕ) : ℝ))) ^ ((443 : ℝ) / (50 : ℝ))) := by
  rw [zpow_neg, one_div, inv_le_inv₀ (by positivity) (by positivity)]
  have hnatR : ((23616978 ^ 50 * (1788 ^ 200 * 1788 ^ 200 * 1788 ^ 43) : ℕ) : ℝ) ≤
      ((10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 *
        10 ^ 200 * 10 ^ 16 : ℕ) : ℝ) :=
    Nat.cast_le.mpr familyA_const_neg_nat_le
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnatR
  have hpow50 : (2 * ((231 * 10 ^ 81 : ℕ) / (1 : ℕ) : ℝ) * (51119 / 1000 : ℝ) *
      (2 * ((894 : ℝ) / ((10 ^ 12 : ℕ) : ℝ))) ^ ((443 : ℝ) / (50 : ℝ))) ^ (50 : ℕ) ≤
      ((10 : ℝ) ^ (8 : ℕ)) ^ (50 : ℕ) := by
    have hpre : 2 * ((231 * 10 ^ 81 : ℕ) / (1 : ℕ) : ℝ) * (51119 / 1000 : ℝ) =
        23616978 * (10 : ℝ) ^ 78 := by push_cast; norm_num
    have hce : 2 * ((894 : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) = 1788 / (10 : ℝ) ^ 12 := by push_cast; ring
    rw [hpre, hce, mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity),
      show ((443 : ℝ) / 50) * ((50 : ℕ) : ℝ) = ((443 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      mul_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have h1788 : (1788 : ℝ) ^ 443 = (1788 : ℝ) ^ 200 * (1788 : ℝ) ^ 200 * (1788 : ℝ) ^ 43 := by
      rw [← pow_add, ← pow_add]
    have h10_rhs : (10 : ℝ) ^ 200 * (10 : ℝ) ^ 200 * (10 : ℝ) ^ 200 * (10 : ℝ) ^ 200 *
        (10 : ℝ) ^ 200 * (10 : ℝ) ^ 200 * (10 : ℝ) ^ 200 * (10 : ℝ) ^ 200 *
        (10 : ℝ) ^ 200 * (10 : ℝ) ^ 16 = (10 : ℝ) ^ 1816 := by
      simp only [← pow_add]
    have h10_split : (10 : ℝ) ^ (8 * 50) * (10 : ℝ) ^ (12 * 443) =
        (10 : ℝ) ^ (78 * 50) * (10 : ℝ) ^ 1816 := by rw [← pow_add, ← pow_add]
    rw [h1788, h10_split]
    rw [h10_rhs] at hnatR
    have hcomm : (23616978 : ℝ) ^ 50 * (10 : ℝ) ^ (78 * 50) *
        ((1788 : ℝ) ^ 200 * (1788 : ℝ) ^ 200 * (1788 : ℝ) ^ 43) =
        (10 : ℝ) ^ (78 * 50) * ((23616978 : ℝ) ^ 50 *
          ((1788 : ℝ) ^ 200 * (1788 : ℝ) ^ 200 * (1788 : ℝ) ^ 43)) := by
      generalize (10 : ℝ) ^ (78 * 50) = P; ring
    rw [hcomm]
    exact mul_le_mul_of_nonneg_left hnatR (by positivity)
  have h50 := Real.rpow_le_rpow (by positivity) hpow50 (show (0 : ℝ) ≤ 1 / 50 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity),
      show ((50 : ℕ) : ℝ) * (1 / 50) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at h50
  simpa using h50

/-- **Headline Theorem A (100% Unconditional Zero-PNT Sub-Stepped 6-Factor Rhin Measure, `κ = 8.86`, `C = 10⁻⁸`)**:
for ALL `S : ℤ` and ALL `K : ℕ` with `1 ≤ K`,
`(10 : ℝ) ^ (-8 : ℤ) * (K : ℝ) ^ (-(886 / 100 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|`. -/
theorem substepped_rhin_log2_log3_familyA (S : ℤ) (K : ℕ) (hK : 1 ≤ K) :
    (10 : ℝ) ^ (-8 : ℤ) * (K : ℝ) ^ (-(886 / 100 : ℝ)) ≤
      |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| := by
  by_cases hsmall : K < 6586818670
  · exact small_K_linear_form_familyA S K hK hsmall
  push Not at hsmall
  by_cases hband : S ≤ (K : ℤ) ∨ 2 * (K : ℤ) ≤ S
  · exact easy_cases_linear_form (by positivity) (by norm_num) (by norm_num) hK hband
  push Not at hband
  obtain ⟨Sn, rfl⟩ : ∃ Sn : ℕ, S = (Sn : ℤ) := ⟨S.toNat, by omega⟩
  have hKS : K < Sn := by omega
  have hS2K : Sn < 2 * K := by omega
  have hLne : (Sn : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 ≠ 0 := by
    intro h0
    have heq : (Sn : ℝ) * Real.log 2 = (K : ℝ) * Real.log 3 := by linarith
    have hexp := congrArg Real.exp heq
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log (by norm_num)] at hexp
    have hnat : 2 ^ Sn = 3 ^ K := by exact_mod_cast hexp
    have h3 : 3 ∣ 2 ^ Sn := by rw [hnat]; exact dvd_pow_self 3 (by omega)
    have hcop : Nat.Coprime 3 (2 ^ Sn) := (by decide : Nat.Coprime 3 2).pow_right Sn
    have h1 : 3 ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl 3) h3
      rwa [hcop.gcd_eq_one] at this
    omega
  have hcast : ((Sn : ℤ) : ℝ) = (Sn : ℝ) := by push_cast; rfl
  rw [hcast]
  have hκeq : -(((443 : ℕ) : ℝ) / ((50 : ℕ) : ℝ)) = -(886 / 100 : ℝ) := by norm_num
  rcases lt_or_gt_of_ne hLne with hLneg | hLpos
  · -- Negative side L < 0: use shiftTableANeg (par = 1)
    have htab : ∀ r : Fin baseTupleA.D,
        let t := (shiftTableANeg[r.1]'(by rw [shiftTableANeg_length]; exact r.isLt)).tuple
        t.D ≤ t.deg ∧ Odd t.b ∧ Even t.d ∧ Even t.e ∧ Even t.f ∧
        t.D ≤ t.a + t.c ∧ 2 * t.D ≤ 2 * t.b + t.c + t.f ∧
        (t.deg - t.D + t.c) % 2 = 1 ∧
        (∀ w ∈ Set.Icc (3 : ℝ) 4,
          (2277 / 800 : ℝ) ^ t.lcmParam * (29 / 100 : ℝ) * (|evalR t w| / w ^ t.D) ≤
            ((894 : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) * (12827 / 20000 : ℝ) ^ r.1) ∧
        (∀ w ∈ Set.Icc (4 : ℝ) 6,
          (2277 / 800 : ℝ) ^ t.lcmParam * (41 / 100 : ℝ) * (|evalR t w| / w ^ t.D) ≤
            ((894 : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) * (12827 / 20000 : ℝ) ^ r.1) ∧
        ((2277 / 800 : ℝ) ^ t.lcmParam * (evalPosR t ((17 : ℝ) / 4) / ((17 : ℝ) / 4) ^ t.D) ≤
          (((231 * 10 ^ 81 : ℕ) : ℝ) / (1 : ℕ)) * (51119 / 1000 : ℝ) ^ r.1) := by
      intro r
      have hvalid := shiftSliceValid_sound 1 0 12827 20000 51119 1000 894 (10 ^ 12) (231 * 10 ^ 81) 1
        shiftTableANeg shiftTableANeg_valid r.1 (by rw [shiftTableANeg_length]; exact r.isLt)
      simp only [zero_add] at hvalid
      simpa using shiftEntryValid_sound (by decide) (by decide) (by positivity) (by decide) hvalid
    have hK_large : (1 : ℝ) ≤ 2 * (K : ℝ) * ((894 : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) := by
      have hKR : (6586818670 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hsmall
      norm_num; linarith
    have hmain := substepped_linear_form_one_sign baseTupleA (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rE := 12827 / 20000) (rQ := 51119 / 1000)
      (C_E := (894 : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) (C_Q := ((231 * 10 ^ 81 : ℕ) : ℝ) / (1 : ℕ))
      (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity)
      familyA_baseE familyA_baseQ (κNum := 443) (κDen := 50) (by decide) (by decide)
      familyA_rate_le_one 1
      (fun r => (shiftTableANeg[r.1]'(by rw [shiftTableANeg_length]; exact r.isLt)).tuple)
      htab hK hKS hS2K hK_large (Or.inr ⟨rfl, hLneg⟩)
    rw [hκeq] at hmain
    exact le_trans (mul_le_mul_of_nonneg_right familyA_const_neg_le (by positivity)) hmain
  · -- Positive side L > 0: use shiftTableAPos (par = 0)
    have htab : ∀ r : Fin baseTupleA.D,
        let t := (shiftTableAPos[r.1]'(by rw [shiftTableAPos_length]; exact r.isLt)).tuple
        t.D ≤ t.deg ∧ Odd t.b ∧ Even t.d ∧ Even t.e ∧ Even t.f ∧
        t.D ≤ t.a + t.c ∧ 2 * t.D ≤ 2 * t.b + t.c + t.f ∧
        (t.deg - t.D + t.c) % 2 = 0 ∧
        (∀ w ∈ Set.Icc (3 : ℝ) 4,
          (2277 / 800 : ℝ) ^ t.lcmParam * (29 / 100 : ℝ) * (|evalR t w| / w ^ t.D) ≤
            ((113 : ℝ) / ((10 ^ 11 : ℕ) : ℝ)) * (12827 / 20000 : ℝ) ^ r.1) ∧
        (∀ w ∈ Set.Icc (4 : ℝ) 6,
          (2277 / 800 : ℝ) ^ t.lcmParam * (41 / 100 : ℝ) * (|evalR t w| / w ^ t.D) ≤
            ((113 : ℝ) / ((10 ^ 11 : ℕ) : ℝ)) * (12827 / 20000 : ℝ) ^ r.1) ∧
        ((2277 / 800 : ℝ) ^ t.lcmParam * (evalPosR t ((17 : ℝ) / 4) / ((17 : ℝ) / 4) ^ t.D) ≤
          (((251 * 10 ^ 80 : ℕ) : ℝ) / (1 : ℕ)) * (51119 / 1000 : ℝ) ^ r.1) := by
      intro r
      have hvalid := shiftSliceValid_sound 0 0 12827 20000 51119 1000 113 (10 ^ 11) (251 * 10 ^ 80) 1
        shiftTableAPos shiftTableAPos_valid r.1 (by rw [shiftTableAPos_length]; exact r.isLt)
      simp only [zero_add] at hvalid
      simpa using shiftEntryValid_sound (by decide) (by decide) (by positivity) (by decide) hvalid
    have hK_large : (1 : ℝ) ≤ 2 * (K : ℝ) * ((113 : ℝ) / ((10 ^ 11 : ℕ) : ℝ)) := by
      have hKR : (6586818670 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hsmall
      norm_num; linarith
    have hmain := substepped_linear_form_one_sign baseTupleA (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rE := 12827 / 20000) (rQ := 51119 / 1000)
      (C_E := (113 : ℝ) / ((10 ^ 11 : ℕ) : ℝ)) (C_Q := ((251 * 10 ^ 80 : ℕ) : ℝ) / (1 : ℕ))
      (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity)
      familyA_baseE familyA_baseQ (κNum := 443) (κDen := 50) (by decide) (by decide)
      familyA_rate_le_one 0
      (fun r => (shiftTableAPos[r.1]'(by rw [shiftTableAPos_length]; exact r.isLt)).tuple)
      htab hK hKS hS2K hK_large (Or.inl ⟨rfl, hLpos⟩)
    rw [hκeq] at hmain
    exact le_trans (mul_le_mul_of_nonneg_right familyA_const_pos_le (by positivity)) hmain

/-- Family A `ℕ`-typed corollary for `|S log 2 - K log 3|`. -/
theorem substepped_rhin_log2_log3_familyA_nat (K S : ℕ) (hK : 1 ≤ K) :
    (10 : ℝ) ^ (-8 : ℤ) * (K : ℝ) ^ (-(886 / 100 : ℝ)) ≤
      |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| := by
  simpa using substepped_rhin_log2_log3_familyA (S : ℤ) K hK

/-- Family A effective lower bound on `2^S - 3^K` (`3^K < 2^S`). -/
theorem two_pow_sub_three_pow_familyA {K S : ℕ} (hK : 1 ≤ K) (hpow : 3 ^ K < 2 ^ S) :
    (10 : ℝ) ^ (-8 : ℤ) * (3 : ℝ) ^ K * (K : ℝ) ^ (-(886 / 100 : ℝ)) < (2 : ℝ) ^ S - (3 : ℝ) ^ K := by
  have hpos := real_log_sub_pos_of_pow_lt hpow
  have hlow := substepped_rhin_log2_log3_familyA_nat K S hK
  rw [abs_of_pos hpos] at hlow
  have hup := real_log_sub_le_div_of_pow_lt hpow
  have hsub : ((2 ^ S - 3 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ S - (3 : ℝ) ^ K := by
    rw [Nat.cast_sub (le_of_lt hpow)]; push_cast; rfl
  have hstrict : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 <
      ((2 : ℝ) ^ S - (3 : ℝ) ^ K) / (3 : ℝ) ^ K := by
    have hexp : Real.exp ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) = (2 : ℝ) ^ S / (3 : ℝ) ^ K := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    have h1 := Real.add_one_lt_exp hpos.ne'
    rw [hexp] at h1
    rw [sub_div, div_self (by positivity : (3 : ℝ) ^ K ≠ 0)]
    linarith
  have hlt := lt_of_le_of_lt hlow hstrict
  rw [lt_div_iff₀ (by positivity)] at hlt
  linarith [hup, hsub]

end FamilyA

/-!
## Part 3. Sub-Stepped Family B (`D₀ = 48`, Base `[22, 34, 26, 6, 2, 2]`, `κ = 8.70`, `C = 10⁻¹⁰`)
-/

section FamilyB

/-- Base tuple for Sub-Stepped Family B (`D₀ = 48`, `deg = 96`). -/
def baseTupleB : SixTuple := ⟨22, 34, 26, 6, 2, 2, 48⟩

private def baseBracketsB : List LobeBracket := [⟨203, 204, 64⟩, ⟨843, 844, 256⟩, ⟨220, 221, 64⟩, ⟨303, 304, 64⟩, ⟨332, 333, 64⟩, ⟨108385, 108386, 20000⟩, ⟨90, 91, 16⟩]

private theorem baseB_lobes_valid :
    all7LobesCheck baseTupleB baseBracketsB
      (12724 ^ 48) (56925 ^ 48) (12724 ^ 48) (56925 ^ 48) = true := rfl

private theorem baseB_saddle_valid :
    saddleCheck baseTupleB (203048 ^ 48) (11385 ^ 48) = true := rfl

private theorem familyB_rate_nat_le :
    25381 ^ 10 * 3181 ^ 87 ≤ 500 ^ 10 * 5000 ^ 87 :=
  Nat.le_of_ble_eq_true rfl

private theorem familyB_const_pos_nat_le :
    27513004 ^ 10 * 24 ^ 87 ≤ 10 ^ 200 :=
  Nat.le_of_ble_eq_true rfl

private theorem familyB_const_neg_nat_le :
    30254152 ^ 10 * 1788 ^ 87 ≤ 10 ^ 200 * 10 ^ 164 :=
  Nat.le_of_ble_eq_true rfl

private def shiftTableBPos_s0 : List ShiftEntry := [
  ⟨⟨21, 35, 27, 4, 2, 2, 48⟩, [⟨126, 127, 40⟩, ⟨263, 264, 80⟩, ⟨68, 69, 20⟩, ⟨383, 384, 80⟩, ⟨413, 414, 80⟩, ⟨431, 432, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨22, 35, 27, 6, 2, 2, 49⟩, [⟨126, 127, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨95, 96, 20⟩, ⟨103, 104, 20⟩, ⟨216, 217, 40⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨23, 35, 28, 6, 2, 2, 50⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨94, 95, 20⟩, ⟨103, 104, 20⟩, ⟨216, 217, 40⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨22, 37, 29, 4, 2, 2, 51⟩, [⟨253, 254, 80⟩, ⟨526, 527, 160⟩, ⟨137, 138, 40⟩, ⟨383, 384, 80⟩, ⟨413, 414, 80⟩, ⟨431, 432, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨23, 37, 29, 6, 2, 2, 52⟩, [⟨253, 254, 80⟩, ⟨526, 527, 160⟩, ⟨137, 138, 40⟩, ⟨95, 96, 20⟩, ⟨103, 104, 20⟩, ⟨216, 217, 40⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨24, 37, 30, 6, 2, 2, 53⟩, [⟨254, 255, 80⟩, ⟨527, 528, 160⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨103, 104, 20⟩, ⟨216, 217, 40⟩, ⟨113, 114, 20⟩]⟩
]
private def shiftTableBPos_s1 : List ShiftEntry := [
  ⟨⟨25, 39, 30, 6, 2, 2, 54⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨68, 69, 20⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨432, 433, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨26, 39, 31, 6, 2, 2, 55⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨864, 865, 160⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨25, 41, 31, 6, 2, 2, 56⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨432, 433, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨26, 41, 31, 8, 2, 2, 57⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨56, 57, 12⟩, ⟨104, 105, 20⟩, ⟨216, 217, 40⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨27, 41, 32, 8, 2, 2, 58⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨94, 95, 20⟩, ⟨104, 105, 20⟩, ⟨216, 217, 40⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨26, 41, 33, 6, 2, 4, 59⟩, [⟨126, 127, 40⟩, ⟨265, 266, 80⟩, ⟨137, 138, 40⟩, ⟨380, 381, 80⟩, ⟨103, 104, 20⟩, ⟨217, 218, 40⟩, ⟨113, 114, 20⟩]⟩
]
private def shiftTableBPos_s2 : List ShiftEntry := [
  ⟨⟨27, 43, 33, 6, 2, 2, 60⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨191, 192, 40⟩, ⟨415, 416, 80⟩, ⟨864, 865, 160⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨28, 43, 34, 6, 2, 2, 61⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨382, 383, 80⟩, ⟨415, 416, 80⟩, ⟨2158, 2159, 400⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨27, 43, 35, 6, 2, 4, 62⟩, [⟨126, 127, 40⟩, ⟨529, 530, 160⟩, ⟨275, 276, 80⟩, ⟨380, 381, 80⟩, ⟨103, 104, 20⟩, ⟨217, 218, 40⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨28, 45, 35, 6, 4, 2, 63⟩, [⟨127, 128, 40⟩, ⟨130, 131, 40⟩, ⟨69, 70, 20⟩, ⟨191, 192, 40⟩, ⟨207, 208, 40⟩, ⟨215, 216, 40⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨29, 45, 36, 6, 2, 2, 64⟩, [⟨254, 255, 80⟩, ⟨1317, 1318, 400⟩, ⟨137, 138, 40⟩, ⟨382, 383, 80⟩, ⟨415, 416, 80⟩, ⟨2156, 2157, 400⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨28, 47, 37, 6, 4, 2, 65⟩, [⟨253, 254, 80⟩, ⟨523, 524, 160⟩, ⟨69, 70, 20⟩, ⟨191, 192, 40⟩, ⟨207, 208, 40⟩, ⟨214, 215, 40⟩, ⟨68, 69, 12⟩]⟩
]
private def shiftTableBPos_s3 : List ShiftEntry := [
  ⟨⟨29, 47, 37, 6, 4, 2, 66⟩, [⟨254, 255, 80⟩, ⟨261, 262, 80⟩, ⟨69, 70, 20⟩, ⟨382, 383, 80⟩, ⟨414, 415, 80⟩, ⟨429, 430, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨30, 47, 37, 8, 2, 4, 67⟩, [⟨126, 127, 40⟩, ⟨265, 266, 80⟩, ⟨137, 138, 40⟩, ⟨189, 190, 40⟩, ⟨103, 104, 20⟩, ⟨217, 218, 40⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨31, 47, 38, 8, 2, 4, 68⟩, [⟨126, 127, 40⟩, ⟨530, 531, 160⟩, ⟨274, 275, 80⟩, ⟨189, 190, 40⟩, ⟨103, 104, 20⟩, ⟨217, 218, 40⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨32, 49, 38, 8, 2, 2, 69⟩, [⟨127, 128, 40⟩, ⟨527, 528, 160⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨208, 209, 40⟩, ⟨2161, 2162, 400⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨31, 49, 39, 8, 2, 4, 70⟩, [⟨126, 127, 40⟩, ⟨1324, 1325, 400⟩, ⟨274, 275, 80⟩, ⟨189, 190, 40⟩, ⟨103, 104, 20⟩, ⟨217, 218, 40⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨32, 51, 39, 8, 4, 2, 71⟩, [⟨127, 128, 40⟩, ⟨262, 263, 80⟩, ⟨69, 70, 20⟩, ⟨190, 191, 40⟩, ⟨208, 209, 40⟩, ⟨430, 431, 80⟩, ⟨68, 69, 12⟩]⟩
]
private def shiftTableBPos_s4 : List ShiftEntry := [
  ⟨⟨33, 51, 40, 8, 4, 2, 72⟩, [⟨127, 128, 40⟩, ⟨262, 263, 80⟩, ⟨69, 70, 20⟩, ⟨190, 191, 40⟩, ⟨208, 209, 40⟩, ⟨430, 431, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨32, 53, 41, 8, 4, 2, 73⟩, [⟨508, 509, 160⟩, ⟨523, 524, 160⟩, ⟨68, 69, 20⟩, ⟨190, 191, 40⟩, ⟨208, 209, 40⟩, ⟨215, 216, 40⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨33, 53, 41, 8, 4, 2, 74⟩, [⟨254, 255, 80⟩, ⟨262, 263, 80⟩, ⟨68, 69, 20⟩, ⟨190, 191, 40⟩, ⟨208, 209, 40⟩, ⟨430, 431, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨34, 53, 42, 8, 4, 2, 75⟩, [⟨254, 255, 80⟩, ⟨262, 263, 80⟩, ⟨69, 70, 20⟩, ⟨190, 191, 40⟩, ⟨208, 209, 40⟩, ⟨430, 431, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨35, 53, 43, 8, 2, 4, 76⟩, [⟨126, 127, 40⟩, ⟨530, 531, 160⟩, ⟨274, 275, 80⟩, ⟨380, 381, 80⟩, ⟨207, 208, 40⟩, ⟨434, 435, 80⟩, ⟨225, 226, 40⟩]⟩,
  ⟨⟨34, 55, 43, 8, 4, 2, 77⟩, [⟨254, 255, 80⟩, ⟨523, 524, 160⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨208, 209, 40⟩, ⟨430, 431, 80⟩, ⟨68, 69, 12⟩]⟩
]
private def shiftTableBPos_s5 : List ShiftEntry := [
  ⟨⟨35, 55, 43, 8, 2, 4, 78⟩, [⟨126, 127, 40⟩, ⟨529, 530, 160⟩, ⟨137, 138, 40⟩, ⟨381, 382, 80⟩, ⟨207, 208, 40⟩, ⟨869, 870, 160⟩, ⟨225, 226, 40⟩]⟩,
  ⟨⟨36, 57, 43, 10, 4, 2, 79⟩, [⟨254, 255, 80⟩, ⟨262, 263, 80⟩, ⟨68, 69, 20⟩, ⟨95, 96, 20⟩, ⟨208, 209, 40⟩, ⟨431, 432, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨37, 57, 44, 10, 4, 2, 80⟩, [⟨254, 255, 80⟩, ⟨262, 263, 80⟩, ⟨68, 69, 20⟩, ⟨95, 96, 20⟩, ⟨208, 209, 40⟩, ⟨431, 432, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨36, 57, 45, 8, 4, 4, 81⟩, [⟨126, 127, 40⟩, ⟨263, 264, 80⟩, ⟨69, 70, 20⟩, ⟨381, 382, 80⟩, ⟨206, 207, 40⟩, ⟨216, 217, 40⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨37, 59, 45, 10, 4, 2, 82⟩, [⟨254, 255, 80⟩, ⟨524, 525, 160⟩, ⟨137, 138, 40⟩, ⟨95, 96, 20⟩, ⟨208, 209, 40⟩, ⟨430, 431, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨38, 59, 46, 10, 4, 2, 83⟩, [⟨254, 255, 80⟩, ⟨524, 525, 160⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨208, 209, 40⟩, ⟨430, 431, 80⟩, ⟨68, 69, 12⟩]⟩
]
private def shiftTableBPos_s6 : List ShiftEntry := [
  ⟨⟨37, 59, 48, 8, 6, 2, 84⟩, [⟨508, 509, 160⟩, ⟨522, 523, 160⟩, ⟨69, 70, 20⟩, ⟨381, 382, 80⟩, ⟨415, 416, 80⟩, ⟨214, 215, 40⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨38, 63, 47, 10, 4, 2, 85⟩, [⟨254, 255, 80⟩, ⟨523, 524, 160⟩, ⟨137, 138, 40⟩, ⟨95, 96, 20⟩, ⟨208, 209, 40⟩, ⟨861, 862, 160⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨39, 61, 47, 10, 2, 4, 86⟩, [⟨126, 127, 40⟩, ⟨1324, 1325, 400⟩, ⟨273, 274, 80⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨869, 870, 160⟩, ⟨225, 226, 40⟩]⟩,
  ⟨⟨40, 63, 47, 12, 4, 2, 87⟩, [⟨254, 255, 80⟩, ⟨524, 525, 160⟩, ⟨68, 69, 20⟩, ⟨94, 95, 20⟩, ⟨209, 210, 40⟩, ⟨431, 432, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨41, 63, 48, 12, 4, 2, 88⟩, [⟨255, 256, 80⟩, ⟨524, 525, 160⟩, ⟨137, 138, 40⟩, ⟨94, 95, 20⟩, ⟨209, 210, 40⟩, ⟨431, 432, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨40, 63, 49, 10, 4, 4, 89⟩, [⟨126, 127, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨433, 434, 80⟩, ⟨68, 69, 12⟩]⟩
]
private def shiftTableBPos_s7 : List ShiftEntry := [
  ⟨⟨41, 63, 50, 10, 4, 4, 90⟩, [⟨126, 127, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨432, 433, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨42, 65, 50, 12, 4, 2, 91⟩, [⟨255, 256, 80⟩, ⟨1311, 1312, 400⟩, ⟨137, 138, 40⟩, ⟨94, 95, 20⟩, ⟨209, 210, 40⟩, ⟨431, 432, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨41, 65, 51, 10, 4, 4, 92⟩, [⟨253, 254, 80⟩, ⟨526, 527, 160⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨432, 433, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨42, 65, 52, 10, 4, 4, 93⟩, [⟨126, 127, 40⟩, ⟨527, 528, 160⟩, ⟨137, 138, 40⟩, ⟨380, 381, 80⟩, ⟨207, 208, 40⟩, ⟨432, 433, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨43, 67, 52, 10, 6, 2, 94⟩, [⟨254, 255, 80⟩, ⟨261, 262, 80⟩, ⟨69, 70, 20⟩, ⟨190, 191, 40⟩, ⟨416, 417, 80⟩, ⟨858, 859, 160⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨42, 69, 53, 10, 6, 2, 95⟩, [⟨509, 510, 160⟩, ⟨522, 523, 160⟩, ⟨69, 70, 20⟩, ⟨190, 191, 40⟩, ⟨416, 417, 80⟩, ⟨429, 430, 80⟩, ⟨68, 69, 12⟩]⟩
]
private theorem shiftTableBPos_s0_valid :
    shiftSliceValid 0 0 3181 5000 25381 500 12 (10 ^ 10) (271 * 10 ^ 80) 1 shiftTableBPos_s0 = true := rfl
private theorem shiftTableBPos_s1_valid :
    shiftSliceValid 0 6 3181 5000 25381 500 12 (10 ^ 10) (271 * 10 ^ 80) 1 shiftTableBPos_s1 = true := rfl
private theorem shiftTableBPos_s2_valid :
    shiftSliceValid 0 12 3181 5000 25381 500 12 (10 ^ 10) (271 * 10 ^ 80) 1 shiftTableBPos_s2 = true := rfl
private theorem shiftTableBPos_s3_valid :
    shiftSliceValid 0 18 3181 5000 25381 500 12 (10 ^ 10) (271 * 10 ^ 80) 1 shiftTableBPos_s3 = true := rfl
private theorem shiftTableBPos_s4_valid :
    shiftSliceValid 0 24 3181 5000 25381 500 12 (10 ^ 10) (271 * 10 ^ 80) 1 shiftTableBPos_s4 = true := rfl
private theorem shiftTableBPos_s5_valid :
    shiftSliceValid 0 30 3181 5000 25381 500 12 (10 ^ 10) (271 * 10 ^ 80) 1 shiftTableBPos_s5 = true := rfl
private theorem shiftTableBPos_s6_valid :
    shiftSliceValid 0 36 3181 5000 25381 500 12 (10 ^ 10) (271 * 10 ^ 80) 1 shiftTableBPos_s6 = true := rfl
private theorem shiftTableBPos_s7_valid :
    shiftSliceValid 0 42 3181 5000 25381 500 12 (10 ^ 10) (271 * 10 ^ 80) 1 shiftTableBPos_s7 = true := rfl
private def shiftTableBPos : List ShiftEntry := shiftTableBPos_s0 ++ shiftTableBPos_s1 ++ shiftTableBPos_s2 ++ shiftTableBPos_s3 ++ shiftTableBPos_s4 ++ shiftTableBPos_s5 ++ shiftTableBPos_s6 ++ shiftTableBPos_s7
private theorem shiftTableBPos_length : shiftTableBPos.length = 48 := rfl
private theorem shiftTableBPos_valid :
    shiftSliceValid 0 0 3181 5000 25381 500 12 (10 ^ 10) (271 * 10 ^ 80) 1 shiftTableBPos = true := by
  unfold shiftTableBPos
  have h7 := shiftTableBPos_s7_valid
  have h6 := shiftSliceValid_append 0 36 3181 5000 25381 500 12 (10 ^ 10) (271 * 10 ^ 80) 1 shiftTableBPos_s6 _ shiftTableBPos_s6_valid h7
  have h5 := shiftSliceValid_append 0 30 3181 5000 25381 500 12 (10 ^ 10) (271 * 10 ^ 80) 1 shiftTableBPos_s5 _ shiftTableBPos_s5_valid h6
  have h4 := shiftSliceValid_append 0 24 3181 5000 25381 500 12 (10 ^ 10) (271 * 10 ^ 80) 1 shiftTableBPos_s4 _ shiftTableBPos_s4_valid h5
  have h3 := shiftSliceValid_append 0 18 3181 5000 25381 500 12 (10 ^ 10) (271 * 10 ^ 80) 1 shiftTableBPos_s3 _ shiftTableBPos_s3_valid h4
  have h2 := shiftSliceValid_append 0 12 3181 5000 25381 500 12 (10 ^ 10) (271 * 10 ^ 80) 1 shiftTableBPos_s2 _ shiftTableBPos_s2_valid h3
  have h1 := shiftSliceValid_append 0 6 3181 5000 25381 500 12 (10 ^ 10) (271 * 10 ^ 80) 1 shiftTableBPos_s1 _ shiftTableBPos_s1_valid h2
  have h0 := shiftSliceValid_append 0 0 3181 5000 25381 500 12 (10 ^ 10) (271 * 10 ^ 80) 1 shiftTableBPos_s0 _ shiftTableBPos_s0_valid h1
  exact h0

private def shiftTableBNeg_s0 : List ShiftEntry := [
  ⟨⟨22, 35, 27, 4, 2, 2, 48⟩, [⟨126, 127, 40⟩, ⟨131, 132, 40⟩, ⟨68, 69, 20⟩, ⟨767, 768, 160⟩, ⟨827, 828, 160⟩, ⟨2159, 2160, 400⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨21, 35, 28, 4, 2, 2, 49⟩, [⟨253, 254, 80⟩, ⟨1316, 1317, 400⟩, ⟨137, 138, 40⟩, ⟨383, 384, 80⟩, ⟨413, 414, 80⟩, ⟨215, 216, 40⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨22, 35, 28, 4, 2, 2, 50⟩, [⟨126, 127, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨1916, 1917, 400⟩, ⟨413, 414, 80⟩, ⟨431, 432, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨23, 37, 28, 6, 2, 2, 51⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨95, 96, 20⟩, ⟨103, 104, 20⟩, ⟨433, 434, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨24, 37, 29, 6, 2, 2, 52⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨432, 433, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨25, 37, 30, 6, 2, 2, 53⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨432, 433, 80⟩, ⟨113, 114, 20⟩]⟩
]
private def shiftTableBNeg_s1 : List ShiftEntry := [
  ⟨⟨24, 39, 30, 6, 2, 2, 54⟩, [⟨254, 255, 80⟩, ⟨526, 527, 160⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨432, 433, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨25, 39, 30, 6, 2, 2, 55⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨432, 433, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨26, 39, 32, 6, 2, 2, 56⟩, [⟨127, 128, 40⟩, ⟨527, 528, 160⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨431, 432, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨25, 39, 32, 6, 2, 4, 57⟩, [⟨126, 127, 40⟩, ⟨265, 266, 80⟩, ⟨275, 276, 80⟩, ⟨379, 380, 80⟩, ⟨103, 104, 20⟩, ⟨217, 218, 40⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨26, 41, 32, 6, 2, 2, 58⟩, [⟨254, 255, 80⟩, ⟨526, 527, 160⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨432, 433, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨27, 43, 32, 8, 2, 2, 59⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨94, 95, 20⟩, ⟨104, 105, 20⟩, ⟨433, 434, 80⟩, ⟨113, 114, 20⟩]⟩
]
private def shiftTableBNeg_s2 : List ShiftEntry := [
  ⟨⟨28, 43, 33, 8, 2, 2, 60⟩, [⟨127, 128, 40⟩, ⟨527, 528, 160⟩, ⟨137, 138, 40⟩, ⟨94, 95, 20⟩, ⟨208, 209, 40⟩, ⟨433, 434, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨27, 43, 34, 6, 4, 2, 61⟩, [⟨127, 128, 40⟩, ⟨262, 263, 80⟩, ⟨69, 70, 20⟩, ⟨381, 382, 80⟩, ⟨207, 208, 40⟩, ⟨215, 216, 40⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨28, 45, 34, 8, 2, 2, 62⟩, [⟨254, 255, 80⟩, ⟨1316, 1317, 400⟩, ⟨137, 138, 40⟩, ⟨95, 96, 20⟩, ⟨208, 209, 40⟩, ⟨433, 434, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨29, 45, 34, 8, 2, 2, 63⟩, [⟨127, 128, 40⟩, ⟨527, 528, 160⟩, ⟨137, 138, 40⟩, ⟨95, 96, 20⟩, ⟨208, 209, 40⟩, ⟨866, 867, 160⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨28, 45, 36, 6, 4, 2, 64⟩, [⟨254, 255, 80⟩, ⟨261, 262, 80⟩, ⟨69, 70, 20⟩, ⟨381, 382, 80⟩, ⟨207, 208, 40⟩, ⟨214, 215, 40⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨29, 47, 36, 6, 4, 2, 65⟩, [⟨127, 128, 40⟩, ⟨130, 131, 40⟩, ⟨69, 70, 20⟩, ⟨382, 383, 80⟩, ⟨415, 416, 80⟩, ⟨430, 431, 80⟩, ⟨68, 69, 12⟩]⟩
]
private def shiftTableBNeg_s3 : List ShiftEntry := [
  ⟨⟨30, 47, 36, 8, 2, 2, 66⟩, [⟨254, 255, 80⟩, ⟨1317, 1318, 400⟩, ⟨137, 138, 40⟩, ⟨95, 96, 20⟩, ⟨208, 209, 40⟩, ⟨865, 866, 160⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨29, 49, 38, 6, 4, 2, 67⟩, [⟨254, 255, 80⟩, ⟨523, 524, 160⟩, ⟨69, 70, 20⟩, ⟨383, 384, 80⟩, ⟨414, 415, 80⟩, ⟨429, 430, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨30, 49, 38, 6, 4, 2, 68⟩, [⟨254, 255, 80⟩, ⟨261, 262, 80⟩, ⟨69, 70, 20⟩, ⟨383, 384, 80⟩, ⟨829, 830, 160⟩, ⟨429, 430, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨31, 49, 38, 8, 4, 2, 69⟩, [⟨254, 255, 80⟩, ⟨262, 263, 80⟩, ⟨69, 70, 20⟩, ⟨190, 191, 40⟩, ⟨208, 209, 40⟩, ⟨215, 216, 40⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨32, 49, 39, 8, 2, 4, 70⟩, [⟨126, 127, 40⟩, ⟨530, 531, 160⟩, ⟨137, 138, 40⟩, ⟨189, 190, 40⟩, ⟨207, 208, 40⟩, ⟨435, 436, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨33, 49, 40, 8, 2, 4, 71⟩, [⟨126, 127, 40⟩, ⟨530, 531, 160⟩, ⟨274, 275, 80⟩, ⟨379, 380, 80⟩, ⟨207, 208, 40⟩, ⟨434, 435, 80⟩, ⟨113, 114, 20⟩]⟩
]
private def shiftTableBNeg_s4 : List ShiftEntry := [
  ⟨⟨32, 51, 40, 8, 4, 2, 72⟩, [⟨254, 255, 80⟩, ⟨524, 525, 160⟩, ⟨69, 70, 20⟩, ⟨190, 191, 40⟩, ⟨208, 209, 40⟩, ⟨215, 216, 40⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨33, 51, 40, 8, 2, 4, 73⟩, [⟨126, 127, 40⟩, ⟨530, 531, 160⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨869, 870, 160⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨34, 53, 41, 8, 4, 2, 74⟩, [⟨127, 128, 40⟩, ⟨262, 263, 80⟩, ⟨69, 70, 20⟩, ⟨190, 191, 40⟩, ⟨416, 417, 80⟩, ⟨860, 861, 160⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨33, 55, 42, 8, 4, 2, 75⟩, [⟨508, 509, 160⟩, ⟨523, 524, 160⟩, ⟨68, 69, 20⟩, ⟨190, 191, 40⟩, ⟨208, 209, 40⟩, ⟨430, 431, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨34, 55, 42, 8, 4, 2, 76⟩, [⟨254, 255, 80⟩, ⟨262, 263, 80⟩, ⟨68, 69, 20⟩, ⟨190, 191, 40⟩, ⟨416, 417, 80⟩, ⟨860, 861, 160⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨35, 55, 42, 10, 4, 2, 77⟩, [⟨254, 255, 80⟩, ⟨524, 525, 160⟩, ⟨68, 69, 20⟩, ⟨94, 95, 20⟩, ⟨208, 209, 40⟩, ⟨431, 432, 80⟩, ⟨68, 69, 12⟩]⟩
]
private def shiftTableBNeg_s5 : List ShiftEntry := [
  ⟨⟨36, 55, 45, 8, 4, 2, 78⟩, [⟨254, 255, 80⟩, ⟨1311, 1312, 400⟩, ⟨137, 138, 40⟩, ⟨381, 382, 80⟩, ⟨415, 416, 80⟩, ⟨859, 860, 160⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨35, 57, 44, 8, 4, 2, 79⟩, [⟨254, 255, 80⟩, ⟨523, 524, 160⟩, ⟨137, 138, 40⟩, ⟨191, 192, 40⟩, ⟨416, 417, 80⟩, ⟨860, 861, 160⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨36, 57, 45, 8, 4, 2, 80⟩, [⟨254, 255, 80⟩, ⟨524, 525, 160⟩, ⟨137, 138, 40⟩, ⟨382, 383, 80⟩, ⟨416, 417, 80⟩, ⟨859, 860, 160⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨37, 57, 44, 10, 2, 4, 81⟩, [⟨126, 127, 40⟩, ⟨529, 530, 160⟩, ⟨274, 275, 80⟩, ⟨189, 190, 40⟩, ⟨207, 208, 40⟩, ⟨870, 871, 160⟩, ⟨225, 226, 40⟩]⟩,
  ⟨⟨36, 57, 46, 8, 4, 4, 82⟩, [⟨253, 254, 80⟩, ⟨526, 527, 160⟩, ⟨138, 139, 40⟩, ⟨762, 763, 160⟩, ⟨206, 207, 40⟩, ⟨216, 217, 40⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨37, 59, 46, 8, 6, 2, 83⟩, [⟨254, 255, 80⟩, ⟨261, 262, 80⟩, ⟨69, 70, 20⟩, ⟨382, 383, 80⟩, ⟨415, 416, 80⟩, ⟨428, 429, 80⟩, ⟨68, 69, 12⟩]⟩
]
private def shiftTableBNeg_s6 : List ShiftEntry := [
  ⟨⟨38, 59, 46, 10, 4, 4, 84⟩, [⟨126, 127, 40⟩, ⟨263, 264, 80⟩, ⟨138, 139, 40⟩, ⟨379, 380, 80⟩, ⟨207, 208, 40⟩, ⟨433, 434, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨39, 61, 46, 12, 4, 2, 85⟩, [⟨254, 255, 80⟩, ⟨524, 525, 160⟩, ⟨137, 138, 40⟩, ⟨94, 95, 20⟩, ⟨209, 210, 40⟩, ⟨431, 432, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨40, 61, 48, 10, 4, 2, 86⟩, [⟨255, 256, 80⟩, ⟨524, 525, 160⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨417, 418, 80⟩, ⟨2152, 2153, 400⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨39, 61, 48, 10, 4, 4, 87⟩, [⟨126, 127, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨216, 217, 40⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨40, 63, 48, 10, 4, 2, 88⟩, [⟨254, 255, 80⟩, ⟨524, 525, 160⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨417, 418, 80⟩, ⟨2153, 2154, 400⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨41, 63, 50, 10, 4, 2, 89⟩, [⟨255, 256, 80⟩, ⟨1311, 1312, 400⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨417, 418, 80⟩, ⟨2150, 2151, 400⟩, ⟨113, 114, 20⟩]⟩
]
private def shiftTableBNeg_s7 : List ShiftEntry := [
  ⟨⟨40, 63, 50, 10, 4, 4, 90⟩, [⟨253, 254, 80⟩, ⟨526, 527, 160⟩, ⟨137, 138, 40⟩, ⟨190, 191, 40⟩, ⟨207, 208, 40⟩, ⟨216, 217, 40⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨41, 65, 50, 10, 6, 2, 91⟩, [⟨254, 255, 80⟩, ⟨261, 262, 80⟩, ⟨69, 70, 20⟩, ⟨190, 191, 40⟩, ⟨416, 417, 80⟩, ⟨429, 430, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨42, 65, 51, 10, 4, 4, 92⟩, [⟨126, 127, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨380, 381, 80⟩, ⟨207, 208, 40⟩, ⟨432, 433, 80⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨43, 65, 52, 10, 4, 4, 93⟩, [⟨127, 128, 40⟩, ⟨263, 264, 80⟩, ⟨137, 138, 40⟩, ⟨380, 381, 80⟩, ⟨207, 208, 40⟩, ⟨865, 866, 160⟩, ⟨113, 114, 20⟩]⟩,
  ⟨⟨42, 67, 52, 10, 6, 2, 94⟩, [⟨254, 255, 80⟩, ⟨522, 523, 160⟩, ⟨69, 70, 20⟩, ⟨190, 191, 40⟩, ⟨416, 417, 80⟩, ⟨429, 430, 80⟩, ⟨68, 69, 12⟩]⟩,
  ⟨⟨43, 67, 52, 12, 4, 4, 95⟩, [⟨253, 254, 80⟩, ⟨527, 528, 160⟩, ⟨137, 138, 40⟩, ⟨189, 190, 40⟩, ⟨103, 104, 20⟩, ⟨433, 434, 80⟩, ⟨113, 114, 20⟩]⟩
]
private theorem shiftTableBNeg_s0_valid :
    shiftSliceValid 1 0 3181 5000 25381 500 894 (10 ^ 12) (298 * 10 ^ 81) 1 shiftTableBNeg_s0 = true := rfl
private theorem shiftTableBNeg_s1_valid :
    shiftSliceValid 1 6 3181 5000 25381 500 894 (10 ^ 12) (298 * 10 ^ 81) 1 shiftTableBNeg_s1 = true := rfl
private theorem shiftTableBNeg_s2_valid :
    shiftSliceValid 1 12 3181 5000 25381 500 894 (10 ^ 12) (298 * 10 ^ 81) 1 shiftTableBNeg_s2 = true := rfl
private theorem shiftTableBNeg_s3_valid :
    shiftSliceValid 1 18 3181 5000 25381 500 894 (10 ^ 12) (298 * 10 ^ 81) 1 shiftTableBNeg_s3 = true := rfl
private theorem shiftTableBNeg_s4_valid :
    shiftSliceValid 1 24 3181 5000 25381 500 894 (10 ^ 12) (298 * 10 ^ 81) 1 shiftTableBNeg_s4 = true := rfl
private theorem shiftTableBNeg_s5_valid :
    shiftSliceValid 1 30 3181 5000 25381 500 894 (10 ^ 12) (298 * 10 ^ 81) 1 shiftTableBNeg_s5 = true := rfl
private theorem shiftTableBNeg_s6_valid :
    shiftSliceValid 1 36 3181 5000 25381 500 894 (10 ^ 12) (298 * 10 ^ 81) 1 shiftTableBNeg_s6 = true := rfl
private theorem shiftTableBNeg_s7_valid :
    shiftSliceValid 1 42 3181 5000 25381 500 894 (10 ^ 12) (298 * 10 ^ 81) 1 shiftTableBNeg_s7 = true := rfl
private def shiftTableBNeg : List ShiftEntry := shiftTableBNeg_s0 ++ shiftTableBNeg_s1 ++ shiftTableBNeg_s2 ++ shiftTableBNeg_s3 ++ shiftTableBNeg_s4 ++ shiftTableBNeg_s5 ++ shiftTableBNeg_s6 ++ shiftTableBNeg_s7
private theorem shiftTableBNeg_length : shiftTableBNeg.length = 48 := rfl
private theorem shiftTableBNeg_valid :
    shiftSliceValid 1 0 3181 5000 25381 500 894 (10 ^ 12) (298 * 10 ^ 81) 1 shiftTableBNeg = true := by
  unfold shiftTableBNeg
  have h7 := shiftTableBNeg_s7_valid
  have h6 := shiftSliceValid_append 1 36 3181 5000 25381 500 894 (10 ^ 12) (298 * 10 ^ 81) 1 shiftTableBNeg_s6 _ shiftTableBNeg_s6_valid h7
  have h5 := shiftSliceValid_append 1 30 3181 5000 25381 500 894 (10 ^ 12) (298 * 10 ^ 81) 1 shiftTableBNeg_s5 _ shiftTableBNeg_s5_valid h6
  have h4 := shiftSliceValid_append 1 24 3181 5000 25381 500 894 (10 ^ 12) (298 * 10 ^ 81) 1 shiftTableBNeg_s4 _ shiftTableBNeg_s4_valid h5
  have h3 := shiftSliceValid_append 1 18 3181 5000 25381 500 894 (10 ^ 12) (298 * 10 ^ 81) 1 shiftTableBNeg_s3 _ shiftTableBNeg_s3_valid h4
  have h2 := shiftSliceValid_append 1 12 3181 5000 25381 500 894 (10 ^ 12) (298 * 10 ^ 81) 1 shiftTableBNeg_s2 _ shiftTableBNeg_s2_valid h3
  have h1 := shiftSliceValid_append 1 6 3181 5000 25381 500 894 (10 ^ 12) (298 * 10 ^ 81) 1 shiftTableBNeg_s1 _ shiftTableBNeg_s1_valid h2
  have h0 := shiftSliceValid_append 1 0 3181 5000 25381 500 894 (10 ^ 12) (298 * 10 ^ 81) 1 shiftTableBNeg_s0 _ shiftTableBNeg_s0_valid h1
  exact h0

private theorem familyB_baseE :
    ∀ w ∈ Set.Icc (3 : ℝ) 6,
      (2277 / 800 : ℝ) ^ baseTupleB.D * (|evalR baseTupleB w| / w ^ baseTupleB.D) ≤
        (3181 / 5000 : ℝ) ^ baseTupleB.D := by
  have hL := all7LobesCheck_sound (t := baseTupleB) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) baseB_lobes_valid
  intro w hw
  have hbound : |evalR baseTupleB w| / w ^ baseTupleB.D ≤
      ((12724 ^ 48 : ℕ) : ℝ) / ((56925 ^ 48 : ℕ) : ℝ) := by
    by_cases hw4 : w ≤ 4
    · exact hL.1 w ⟨hw.1, hw4⟩
    · exact hL.2 w ⟨le_of_not_ge hw4, hw.2⟩
  have hrew : ((12724 ^ 48 : ℕ) : ℝ) / ((56925 ^ 48 : ℕ) : ℝ) =
      (3181 / 5000 : ℝ) ^ 48 / (2277 / 800 : ℝ) ^ 48 := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, ← div_pow, ← div_pow]
    congr 1; norm_num
  change (2277 / 800 : ℝ) ^ 48 * (|evalR baseTupleB w| / w ^ 48) ≤ (3181 / 5000 : ℝ) ^ 48
  rw [hrew, le_div_iff₀' (by positivity)] at hbound
  exact hbound

private theorem familyB_baseQ :
    (2277 / 800 : ℝ) ^ baseTupleB.D *
      (evalPosR baseTupleB ((17 : ℝ) / 4) / ((17 : ℝ) / 4) ^ baseTupleB.D) ≤
      (25381 / 500 : ℝ) ^ baseTupleB.D := by
  have hS := saddleCheck_sound baseB_saddle_valid
  have hrew : ((203048 ^ 48 : ℕ) : ℝ) / ((11385 ^ 48 : ℕ) : ℝ) =
      (25381 / 500 : ℝ) ^ 48 / (2277 / 800 : ℝ) ^ 48 := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, ← div_pow, ← div_pow]
    congr 1; norm_num
  change (2277 / 800 : ℝ) ^ 48 *
    (evalPosR baseTupleB ((17 : ℝ) / 4) / ((17 : ℝ) / 4) ^ 48) ≤ (25381 / 500 : ℝ) ^ 48
  rw [hrew, le_div_iff₀' (by positivity)] at hS
  exact hS

private theorem familyB_rate_le_one :
    (25381 / 500 : ℝ) ^ 10 * (3181 / 5000 : ℝ) ^ 87 ≤ 1 := by
  have hR : ((25381 ^ 10 * 3181 ^ 87 : ℕ) : ℝ) ≤ ((500 ^ 10 * 5000 ^ 87 : ℕ) : ℝ) :=
    Nat.cast_le.mpr familyB_rate_nat_le
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
  rw [div_pow, div_pow, div_mul_div_comm, div_le_one (by positivity)]
  exact hR

private theorem familyB_const_pos_le :
    (10 : ℝ) ^ (-10 : ℤ) ≤
      1 / (2 * ((271 * 10 ^ 80 : ℕ) / (1 : ℕ) : ℝ) * (25381 / 500 : ℝ) *
        (2 * ((12 : ℝ) / ((10 ^ 10 : ℕ) : ℝ))) ^ ((87 : ℝ) / (10 : ℝ))) := by
  rw [zpow_neg, one_div, inv_le_inv₀ (by positivity) (by positivity)]
  have hnatR : ((27513004 ^ 10 * 24 ^ 87 : ℕ) : ℝ) ≤ ((10 ^ 200 : ℕ) : ℝ) :=
    Nat.cast_le.mpr familyB_const_pos_nat_le
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnatR
  have hpow10 : (2 * ((271 * 10 ^ 80 : ℕ) / (1 : ℕ) : ℝ) * (25381 / 500 : ℝ) *
      (2 * ((12 : ℝ) / ((10 ^ 10 : ℕ) : ℝ))) ^ ((87 : ℝ) / (10 : ℝ))) ^ (10 : ℕ) ≤
      ((10 : ℝ) ^ (10 : ℕ)) ^ (10 : ℕ) := by
    have hpre : 2 * ((271 * 10 ^ 80 : ℕ) / (1 : ℕ) : ℝ) * (25381 / 500 : ℝ) =
        27513004 * (10 : ℝ) ^ 77 := by push_cast; norm_num
    have hce : 2 * ((12 : ℝ) / ((10 ^ 10 : ℕ) : ℝ)) = 24 / (10 : ℝ) ^ 10 := by push_cast; ring
    rw [hpre, hce, mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity),
      show ((87 : ℝ) / 10) * ((10 : ℕ) : ℝ) = ((87 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      mul_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have h10_split : (10 : ℝ) ^ (10 * 10) * (10 : ℝ) ^ (10 * 87) =
        (10 : ℝ) ^ (77 * 10) * (10 : ℝ) ^ 200 := by rw [← pow_add, ← pow_add]
    rw [h10_split]
    have hcomm : (27513004 : ℝ) ^ 10 * (10 : ℝ) ^ (77 * 10) * (24 : ℝ) ^ 87 =
        (10 : ℝ) ^ (77 * 10) * ((27513004 : ℝ) ^ 10 * (24 : ℝ) ^ 87) := by
      generalize (10 : ℝ) ^ (77 * 10) = P; ring
    rw [hcomm]
    exact mul_le_mul_of_nonneg_left hnatR (by positivity)
  have h10 := Real.rpow_le_rpow (by positivity) hpow10 (show (0 : ℝ) ≤ 1 / 10 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity),
      show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at h10
  simpa using h10

private theorem familyB_const_neg_le :
    (10 : ℝ) ^ (-10 : ℤ) ≤
      1 / (2 * ((298 * 10 ^ 81 : ℕ) / (1 : ℕ) : ℝ) * (25381 / 500 : ℝ) *
        (2 * ((894 : ℝ) / ((10 ^ 12 : ℕ) : ℝ))) ^ ((87 : ℝ) / (10 : ℝ))) := by
  rw [zpow_neg, one_div, inv_le_inv₀ (by positivity) (by positivity)]
  have hnatR : ((30254152 ^ 10 * 1788 ^ 87 : ℕ) : ℝ) ≤ ((10 ^ 200 * 10 ^ 164 : ℕ) : ℝ) :=
    Nat.cast_le.mpr familyB_const_neg_nat_le
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnatR
  have hpow10 : (2 * ((298 * 10 ^ 81 : ℕ) / (1 : ℕ) : ℝ) * (25381 / 500 : ℝ) *
      (2 * ((894 : ℝ) / ((10 ^ 12 : ℕ) : ℝ))) ^ ((87 : ℝ) / (10 : ℝ))) ^ (10 : ℕ) ≤
      ((10 : ℝ) ^ (10 : ℕ)) ^ (10 : ℕ) := by
    have hpre : 2 * ((298 * 10 ^ 81 : ℕ) / (1 : ℕ) : ℝ) * (25381 / 500 : ℝ) =
        30254152 * (10 : ℝ) ^ 78 := by push_cast; norm_num
    have hce : 2 * ((894 : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) = 1788 / (10 : ℝ) ^ 12 := by push_cast; ring
    rw [hpre, hce, mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity),
      show ((87 : ℝ) / 10) * ((10 : ℕ) : ℝ) = ((87 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      mul_pow, div_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have h10_rhs : (10 : ℝ) ^ 200 * (10 : ℝ) ^ 164 = (10 : ℝ) ^ 364 := by rw [← pow_add]
    have h10_split : (10 : ℝ) ^ (10 * 10) * (10 : ℝ) ^ (12 * 87) =
        (10 : ℝ) ^ (78 * 10) * (10 : ℝ) ^ 364 := by rw [← pow_add, ← pow_add]
    rw [h10_split]
    rw [h10_rhs] at hnatR
    have hcomm : (30254152 : ℝ) ^ 10 * (10 : ℝ) ^ (78 * 10) * (1788 : ℝ) ^ 87 =
        (10 : ℝ) ^ (78 * 10) * ((30254152 : ℝ) ^ 10 * (1788 : ℝ) ^ 87) := by
      generalize (10 : ℝ) ^ (78 * 10) = P; ring
    rw [hcomm]
    exact mul_le_mul_of_nonneg_left hnatR (by positivity)
  have h10 := Real.rpow_le_rpow (by positivity) hpow10 (show (0 : ℝ) ≤ 1 / 10 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity),
      show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at h10
  simpa using h10

/-- **Headline Theorem B (100% Unconditional Zero-PNT Sub-Stepped 6-Factor Rhin Measure, `κ = 8.70`, `C = 10⁻¹⁰`)**:
for ALL `S : ℤ` and ALL `K : ℕ` with `1 ≤ K`,
`(10 : ℝ) ^ (-10 : ℤ) * (K : ℝ) ^ (-(87 / 10 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|`. -/
theorem substepped_rhin_log2_log3_familyB (S : ℤ) (K : ℕ) (hK : 1 ≤ K) :
    (10 : ℝ) ^ (-10 : ℤ) * (K : ℝ) ^ (-(87 / 10 : ℝ)) ≤
      |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| := by
  by_cases hsmall : K < 6586818670
  · exact small_K_linear_form_familyB S K hK hsmall
  push Not at hsmall
  by_cases hband : S ≤ (K : ℤ) ∨ 2 * (K : ℤ) ≤ S
  · exact easy_cases_linear_form (by positivity) (by norm_num) (by norm_num) hK hband
  push Not at hband
  obtain ⟨Sn, rfl⟩ : ∃ Sn : ℕ, S = (Sn : ℤ) := ⟨S.toNat, by omega⟩
  have hKS : K < Sn := by omega
  have hS2K : Sn < 2 * K := by omega
  have hLne : (Sn : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 ≠ 0 := by
    intro h0
    have heq : (Sn : ℝ) * Real.log 2 = (K : ℝ) * Real.log 3 := by linarith
    have hexp := congrArg Real.exp heq
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log (by norm_num)] at hexp
    have hnat : 2 ^ Sn = 3 ^ K := by exact_mod_cast hexp
    have h3 : 3 ∣ 2 ^ Sn := by rw [hnat]; exact dvd_pow_self 3 (by omega)
    have hcop : Nat.Coprime 3 (2 ^ Sn) := (by decide : Nat.Coprime 3 2).pow_right Sn
    have h1 : 3 ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl 3) h3
      rwa [hcop.gcd_eq_one] at this
    omega
  have hcast : ((Sn : ℤ) : ℝ) = (Sn : ℝ) := by push_cast; rfl
  rw [hcast]
  have hκeq : -(((87 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) = -(87 / 10 : ℝ) := by norm_num
  rcases lt_or_gt_of_ne hLne with hLneg | hLpos
  · -- Negative side L < 0: use shiftTableBNeg (par = 1)
    have htab : ∀ r : Fin baseTupleB.D,
        let t := (shiftTableBNeg[r.1]'(by rw [shiftTableBNeg_length]; exact r.isLt)).tuple
        t.D ≤ t.deg ∧ Odd t.b ∧ Even t.d ∧ Even t.e ∧ Even t.f ∧
        t.D ≤ t.a + t.c ∧ 2 * t.D ≤ 2 * t.b + t.c + t.f ∧
        (t.deg - t.D + t.c) % 2 = 1 ∧
        (∀ w ∈ Set.Icc (3 : ℝ) 4,
          (2277 / 800 : ℝ) ^ t.lcmParam * (29 / 100 : ℝ) * (|evalR t w| / w ^ t.D) ≤
            ((894 : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) * (3181 / 5000 : ℝ) ^ r.1) ∧
        (∀ w ∈ Set.Icc (4 : ℝ) 6,
          (2277 / 800 : ℝ) ^ t.lcmParam * (41 / 100 : ℝ) * (|evalR t w| / w ^ t.D) ≤
            ((894 : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) * (3181 / 5000 : ℝ) ^ r.1) ∧
        ((2277 / 800 : ℝ) ^ t.lcmParam * (evalPosR t ((17 : ℝ) / 4) / ((17 : ℝ) / 4) ^ t.D) ≤
          (((298 * 10 ^ 81 : ℕ) : ℝ) / (1 : ℕ)) * (25381 / 500 : ℝ) ^ r.1) := by
      intro r
      have hvalid := shiftSliceValid_sound 1 0 3181 5000 25381 500 894 (10 ^ 12) (298 * 10 ^ 81) 1
        shiftTableBNeg shiftTableBNeg_valid r.1 (by rw [shiftTableBNeg_length]; exact r.isLt)
      simp only [zero_add] at hvalid
      simpa using shiftEntryValid_sound (by decide) (by decide) (by positivity) (by decide) hvalid
    have hK_large : (1 : ℝ) ≤ 2 * (K : ℝ) * ((894 : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) := by
      have hKR : (6586818670 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hsmall
      norm_num; linarith
    have hmain := substepped_linear_form_one_sign baseTupleB (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rE := 3181 / 5000) (rQ := 25381 / 500)
      (C_E := (894 : ℝ) / ((10 ^ 12 : ℕ) : ℝ)) (C_Q := ((298 * 10 ^ 81 : ℕ) : ℝ) / (1 : ℕ))
      (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity)
      familyB_baseE familyB_baseQ (κNum := 87) (κDen := 10) (by decide) (by decide)
      familyB_rate_le_one 1
      (fun r => (shiftTableBNeg[r.1]'(by rw [shiftTableBNeg_length]; exact r.isLt)).tuple)
      htab hK hKS hS2K hK_large (Or.inr ⟨rfl, hLneg⟩)
    rw [hκeq] at hmain
    exact le_trans (mul_le_mul_of_nonneg_right familyB_const_neg_le (by positivity)) hmain
  · -- Positive side L > 0: use shiftTableBPos (par = 0)
    have htab : ∀ r : Fin baseTupleB.D,
        let t := (shiftTableBPos[r.1]'(by rw [shiftTableBPos_length]; exact r.isLt)).tuple
        t.D ≤ t.deg ∧ Odd t.b ∧ Even t.d ∧ Even t.e ∧ Even t.f ∧
        t.D ≤ t.a + t.c ∧ 2 * t.D ≤ 2 * t.b + t.c + t.f ∧
        (t.deg - t.D + t.c) % 2 = 0 ∧
        (∀ w ∈ Set.Icc (3 : ℝ) 4,
          (2277 / 800 : ℝ) ^ t.lcmParam * (29 / 100 : ℝ) * (|evalR t w| / w ^ t.D) ≤
            ((12 : ℝ) / ((10 ^ 10 : ℕ) : ℝ)) * (3181 / 5000 : ℝ) ^ r.1) ∧
        (∀ w ∈ Set.Icc (4 : ℝ) 6,
          (2277 / 800 : ℝ) ^ t.lcmParam * (41 / 100 : ℝ) * (|evalR t w| / w ^ t.D) ≤
            ((12 : ℝ) / ((10 ^ 10 : ℕ) : ℝ)) * (3181 / 5000 : ℝ) ^ r.1) ∧
        ((2277 / 800 : ℝ) ^ t.lcmParam * (evalPosR t ((17 : ℝ) / 4) / ((17 : ℝ) / 4) ^ t.D) ≤
          (((271 * 10 ^ 80 : ℕ) : ℝ) / (1 : ℕ)) * (25381 / 500 : ℝ) ^ r.1) := by
      intro r
      have hvalid := shiftSliceValid_sound 0 0 3181 5000 25381 500 12 (10 ^ 10) (271 * 10 ^ 80) 1
        shiftTableBPos shiftTableBPos_valid r.1 (by rw [shiftTableBPos_length]; exact r.isLt)
      simp only [zero_add] at hvalid
      simpa using shiftEntryValid_sound (by decide) (by decide) (by positivity) (by decide) hvalid
    have hK_large : (1 : ℝ) ≤ 2 * (K : ℝ) * ((12 : ℝ) / ((10 ^ 10 : ℕ) : ℝ)) := by
      have hKR : (6586818670 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hsmall
      norm_num; linarith
    have hmain := substepped_linear_form_one_sign baseTupleB (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rE := 3181 / 5000) (rQ := 25381 / 500)
      (C_E := (12 : ℝ) / ((10 ^ 10 : ℕ) : ℝ)) (C_Q := ((271 * 10 ^ 80 : ℕ) : ℝ) / (1 : ℕ))
      (by norm_num) (by norm_num) (by norm_num) (by positivity) (by positivity)
      familyB_baseE familyB_baseQ (κNum := 87) (κDen := 10) (by decide) (by decide)
      familyB_rate_le_one 0
      (fun r => (shiftTableBPos[r.1]'(by rw [shiftTableBPos_length]; exact r.isLt)).tuple)
      htab hK hKS hS2K hK_large (Or.inl ⟨rfl, hLpos⟩)
    rw [hκeq] at hmain
    exact le_trans (mul_le_mul_of_nonneg_right familyB_const_pos_le (by positivity)) hmain

/-- Family B `ℕ`-typed corollary for `|S log 2 - K log 3|`. -/
theorem substepped_rhin_log2_log3_familyB_nat (K S : ℕ) (hK : 1 ≤ K) :
    (10 : ℝ) ^ (-10 : ℤ) * (K : ℝ) ^ (-(87 / 10 : ℝ)) ≤
      |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| := by
  simpa using substepped_rhin_log2_log3_familyB (S : ℤ) K hK

/-- Family B effective lower bound on `2^S - 3^K` (`3^K < 2^S`). -/
theorem two_pow_sub_three_pow_familyB {K S : ℕ} (hK : 1 ≤ K) (hpow : 3 ^ K < 2 ^ S) :
    (10 : ℝ) ^ (-10 : ℤ) * (3 : ℝ) ^ K * (K : ℝ) ^ (-(87 / 10 : ℝ)) < (2 : ℝ) ^ S - (3 : ℝ) ^ K := by
  have hpos := real_log_sub_pos_of_pow_lt hpow
  have hlow := substepped_rhin_log2_log3_familyB_nat K S hK
  rw [abs_of_pos hpos] at hlow
  have hstrict : (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 <
      ((2 : ℝ) ^ S - (3 : ℝ) ^ K) / (3 : ℝ) ^ K := by
    have hexp : Real.exp ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) = (2 : ℝ) ^ S / (3 : ℝ) ^ K := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    have h1 := Real.add_one_lt_exp hpos.ne'
    rw [hexp] at h1
    rw [sub_div, div_self (by positivity : (3 : ℝ) ^ K ≠ 0)]
    linarith
  have hlt := lt_of_le_of_lt hlow hstrict
  rw [lt_div_iff₀ (by positivity)] at hlt
  linarith

end FamilyB

/-!
## Part 4. Sharpest Unconditional Zero-PNT Collatz Cycle-Length Lower Bounds (`3x + 1` and `3x - 1`)
-/

section CycleLengthLowerBounds

private theorem cycle_const_familyA_nat :
    2 ^ 50 * (10 ^ 200 * 10 ^ 200) ≤ 5 ^ 50 * (6 ^ 200 * 6 ^ 200 * 6 ^ 93) :=
  Nat.le_of_ble_eq_true rfl

private theorem cycle_const_familyA_five_halves :
    (1 / 6 : ℝ) ≤ ((5 / 2 : ℝ) * (10 : ℝ) ^ (-8 : ℤ)) ^ ((50 : ℝ) / 493) := by
  have hpow : ((1 / 6 : ℝ)) ^ (493 : ℕ) ≤ ((5 / 2 : ℝ) * (10 : ℝ) ^ (-8 : ℤ)) ^ (50 : ℕ) := by
    have hnatR : ((2 ^ 50 * (10 ^ 200 * 10 ^ 200) : ℕ) : ℝ) ≤
        ((5 ^ 50 * (6 ^ 200 * 6 ^ 200 * 6 ^ 93) : ℕ) : ℝ) :=
      Nat.cast_le.mpr cycle_const_familyA_nat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnatR
    have h10 : (10 : ℝ) ^ (-8 : ℤ) = 1 / (10 : ℝ) ^ 8 := by rw [zpow_neg, one_div]; norm_num
    rw [h10, mul_pow, div_pow, div_pow, one_pow, div_pow, one_pow, ← pow_mul]
    have h400 : (10 : ℝ) ^ (8 * 50) = (10 : ℝ) ^ 200 * (10 : ℝ) ^ 200 := by rw [← pow_add]
    have h493 : (6 : ℝ) ^ 493 = (6 : ℝ) ^ 200 * (6 : ℝ) ^ 200 * (6 : ℝ) ^ 93 := by
      rw [← pow_add, ← pow_add]
    rw [h400, h493, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h1 := Real.rpow_le_rpow (by positivity) hpow (show (0 : ℝ) ≤ 1 / 493 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity),
      show ((493 : ℕ) : ℝ) * (1 / 493) = 1 by norm_num, Real.rpow_one,
      show ((50 : ℕ) : ℝ) * (1 / 493) = 50 / 493 by norm_num] at h1
  exact h1

private theorem cycle_const_familyB_five_halves :
    (1 / 10 : ℝ) ≤ ((5 / 2 : ℝ) * (10 : ℝ) ^ (-10 : ℤ)) ^ ((10 : ℝ) / 97) := by
  have hpow : ((1 / 10 : ℝ)) ^ (97 : ℕ) ≤ ((5 / 2 : ℝ) * (10 : ℝ) ^ (-10 : ℤ)) ^ (10 : ℕ) := by
    have h10 : (10 : ℝ) ^ (-10 : ℤ) = 1 / (10 : ℝ) ^ 10 := by rw [zpow_neg, one_div]; norm_num
    rw [h10, mul_pow, div_pow, div_pow, one_pow, div_pow, one_pow, ← pow_mul,
        div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    have h100 : (10 : ℝ) ^ (10 * 10) = (10 : ℝ) ^ 3 * (10 : ℝ) ^ 97 := by rw [← pow_add]
    rw [h100]
    have hnum : (2 : ℝ) ^ 10 * (10 : ℝ) ^ 3 ≤ (5 : ℝ) ^ 10 := by norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 10) 97]
  have h1 := Real.rpow_le_rpow (by positivity) hpow (show (0 : ℝ) ≤ 1 / 97 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity),
      show ((97 : ℕ) : ℝ) * (1 / 97) = 1 by norm_num, Real.rpow_one,
      show ((10 : ℕ) : ℝ) * (1 / 97) = 10 / 97 by norm_num] at h1
  exact h1

private theorem cycle_period_of_rhin {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hRhin : ∀ K S : ℕ, 1 ≤ K → c * (K : ℝ) ^ (-κ) ≤ |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|)
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (3 * c) ^ (1 / (κ + 1)) * (syrCycleMin n₀ k : ℝ) ^ (1 / (κ + 1)) < (k : ℝ) := by
  have hgap := syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
  have hlow := hRhin k (syracuseExpSum k n₀) hk
  have hpos_gap : 0 < (syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    have hpowR : (3 : ℝ) ^ k < (2 : ℝ) ^ syracuseExpSum k n₀ := by
      exact_mod_cast syracuse_cycle_pow_lt hk hcyc
    have hlog := Real.log_lt_log (by positivity) hpowR
    rw [Real.log_pow, Real.log_pow] at hlog; linarith
  rw [abs_of_pos hpos_gap] at hlow
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) := by
    rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j, _, hj⟩
    have hj_gt1 := syracuseIter_gt_one_of_cycle hn hodd hk hcyc j
    rw [hj] at hj_gt1; exact Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcomb : c * (k : ℝ) ^ (-κ) < (k : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)) := lt_of_le_of_lt hlow hgap
  have hmul : 3 * c * (syrCycleMin n₀ k : ℝ) < (k : ℝ) ^ (κ + 1) := by
    have h1 : 3 * (syrCycleMin n₀ k : ℝ) * (c * (k : ℝ) ^ (-κ)) < (k : ℝ) := by
      rwa [lt_div_iff₀' (by positivity)] at hcomb
    have h2 := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hk_pos κ)
    rw [mul_assoc, mul_assoc, mul_assoc c, ← Real.rpow_add hk_pos, neg_add_cancel,
      Real.rpow_zero, mul_one] at h2
    have h3 : (k : ℝ) * (k : ℝ) ^ κ = (k : ℝ) ^ (κ + 1) := by
      rw [Real.rpow_add hk_pos, Real.rpow_one, mul_comm]
    linarith
  have hpow := Real.rpow_lt_rpow (by positivity) hmul (by positivity : (0 : ℝ) < 1 / (κ + 1))
  rw [Real.mul_rpow (by positivity) hnmin_pos.le, ← Real.rpow_mul hk_pos.le,
    mul_one_div_cancel (by positivity : κ + 1 ≠ 0), Real.rpow_one] at hpow
  exact hpow

/-- **Unconditional Zero-PNT Syracuse Cycle-Length Lower Bound (Family A, `50/493 ≈ 0.10142`)**:
every nontrivial positive odd Syracuse cycle satisfies
`(1 / 6 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ (50 / 493 : ℝ) < (k : ℝ)`. -/
theorem syracuse_cycle_period_lower_familyA {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (1 / 6 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((50 : ℝ) / 493) < (k : ℝ) := by
  have h := cycle_period_of_rhin (c := (10 : ℝ) ^ (-8 : ℤ)) (κ := 886 / 100)
    (by positivity) (by norm_num) substepped_rhin_log2_log3_familyA_nat hn hodd hk hcyc
  have hexp : (1 : ℝ) / ((886 : ℝ) / 100 + 1) = 50 / 493 := by norm_num
  rw [hexp] at h
  have hc : (1 / 6 : ℝ) ≤ (3 * (10 : ℝ) ^ (-8 : ℤ)) ^ ((50 : ℝ) / 493) :=
    le_trans cycle_const_familyA_five_halves
      (Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (by positivity)) h

/-- **Sharpest Unconditional Zero-PNT Syracuse Cycle-Length Lower Bound (Family B, `10/97 ≈ 0.10309`)**:
every nontrivial positive odd Syracuse cycle satisfies
`(1 / 10 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ (10 / 97 : ℝ) < (k : ℝ)`. -/
theorem syracuse_cycle_period_lower_familyB {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (1 / 10 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((10 : ℝ) / 97) < (k : ℝ) := by
  have h := cycle_period_of_rhin (c := (10 : ℝ) ^ (-10 : ℤ)) (κ := 87 / 10)
    (by positivity) (by norm_num) substepped_rhin_log2_log3_familyB_nat hn hodd hk hcyc
  have hexp : (1 : ℝ) / ((87 : ℝ) / 10 + 1) = 10 / 97 := by norm_num
  rw [hexp] at h
  have hc : (1 / 10 : ℝ) ≤ (3 * (10 : ℝ) ^ (-10 : ℤ)) ^ ((10 : ℝ) / 97) :=
    le_trans cycle_const_familyB_five_halves
      (Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (by positivity)) h

/-! ### Negative Collatz / `3x - 1` Cycle-Length Lower Bounds (`compIterMinus` & `compIterZ`) -/

/-- Minimum element along a `p`-step compressed `3x - 1` cycle `{compIterMinus j n | j < p}` (`0` if `p = 0`). -/
def compMinusCycleMin (n p : ℕ) : ℕ :=
  if hp : 0 < p then
    ((Finset.range p).image (fun j => compIterMinus j n)).min'
      (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr hp⟩)
  else 0

theorem compMinusCycleMin_le {n p j : ℕ} (hj : j < p) :
    compMinusCycleMin n p ≤ compIterMinus j n := by
  have hp : 0 < p := by omega
  rw [compMinusCycleMin, dite_eq_left hp]
  exact Finset.min'_le _ _
    (Finset.mem_image_of_mem (fun j => compIterMinus j n) (Finset.mem_range.mpr hj))

theorem exists_compMinusCycleMin {n p : ℕ} (hp : 0 < p) :
    ∃ j < p, compIterMinus j n = compMinusCycleMin n p := by
  rw [compMinusCycleMin, dite_eq_left hp]
  have hmem := Finset.min'_mem ((Finset.range p).image (fun j => compIterMinus j n))
    (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr hp⟩)
  rcases Finset.mem_image.mp hmem with ⟨j, hj, heq⟩
  exact ⟨j, Finset.mem_range.mp hj, heq⟩

private theorem compStepMinus_pos {n : ℕ} (hn : 0 < n) : 0 < compStepMinus n := by
  unfold compStepMinus
  split_ifs <;> omega

private theorem compIterMinus_pos {n : ℕ} (hn : 0 < n) (j : ℕ) : 0 < compIterMinus j n := by
  induction j generalizing n with
  | zero => exact hn
  | succ j ih => rw [compIterMinus_succ]; exact ih (compStepMinus_pos hn)

private theorem compIterMinus_succ' (j n : ℕ) :
    compIterMinus (j + 1) n = compStepMinus (compIterMinus j n) := by
  simp [compIterMinus, Function.iterate_succ_apply']

private theorem two_mul_compStepMinus (x : ℕ) :
    2 * compStepMinus x = if x % 2 = 0 then x else 3 * x - 1 := by
  unfold compStepMinus
  split_ifs <;> omega

private theorem compMinusOddCount_eq_card_filter (p n : ℕ) :
    compMinusOddCount p n = ((Finset.range p).filter (fun j => compIterMinus j n % 2 = 1)).card := by
  induction p generalizing n with
  | zero => simp [compMinusOddCount]
  | succ p ih =>
    rw [compMinusOddCount, ih (compStepMinus n)]
    have hsplit : Finset.range (p + 1) = insert 0 ((Finset.range p).image Nat.succ) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      cases j with
      | zero => simp
      | succ k => simp
    have h0not : (0 : ℕ) ∉ (Finset.range p).image Nat.succ := by simp
    rw [hsplit, Finset.filter_insert]
    have hcard_img : (((Finset.range p).image Nat.succ).filter
          (fun j => compIterMinus j n % 2 = 1)).card =
        ((Finset.range p).filter (fun j => compIterMinus j (compStepMinus n) % 2 = 1)).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ Nat.succ_injective]
      congr 1
    simp only [compIterMinus_zero]
    by_cases h0 : n % 2 = 1
    · simp only [h0, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (fun hm => h0not (Finset.mem_filter.mp hm).1), hcard_img]
      omega
    · simp only [h0, ↓reduceIte, hcard_img, zero_add]

private theorem compIterMinus_prod_shift {p n : ℕ} (hn : 0 < n) (hcyc : compIterMinus p n = n) :
    (∏ j ∈ Finset.range p, compIterMinus (j + 1) n) =
      ∏ j ∈ Finset.range p, compIterMinus j n := by
  cases p with
  | zero => simp
  | succ p =>
    have h1 : (∏ j ∈ Finset.range (p + 1 + 1), compIterMinus j n) =
        (∏ j ∈ Finset.range (p + 1), compIterMinus j n) * n := by
      rw [Finset.prod_range_succ, hcyc]
    have h2 : (∏ j ∈ Finset.range (p + 1 + 1), compIterMinus j n) =
        (∏ j ∈ Finset.range (p + 1), compIterMinus (j + 1) n) * n := by
      rw [Finset.prod_range_succ', compIterMinus_zero]
    exact Nat.eq_of_mul_eq_mul_right hn (h2.symm.trans h1)

/-- **Exact `3x - 1` Compressed Cycle Product Equation**:
along any positive `p`-cycle `compIterMinus p n = n`,
`2^p · ∏_{j ∈ oddIdx} x_j = ∏_{j ∈ oddIdx} (3 x_j - 1)`. -/
theorem compIterMinus_cycle_prod {p n : ℕ} (hn : 0 < n) (hcyc : compIterMinus p n = n) :
    2 ^ p * ∏ j ∈ (Finset.range p).filter (fun j => compIterMinus j n % 2 = 1), compIterMinus j n =
      ∏ j ∈ (Finset.range p).filter (fun j => compIterMinus j n % 2 = 1),
        (3 * compIterMinus j n - 1) := by
  set oddIdx := (Finset.range p).filter (fun j => compIterMinus j n % 2 = 1)
  set evenIdx := (Finset.range p).filter (fun j => ¬ (compIterMinus j n % 2 = 1))
  have hfull : 2 ^ p * (∏ j ∈ Finset.range p, compIterMinus j n) =
      ∏ j ∈ Finset.range p, (if compIterMinus j n % 2 = 0 then compIterMinus j n
        else 3 * compIterMinus j n - 1) := by
    calc 2 ^ p * (∏ j ∈ Finset.range p, compIterMinus j n)
        = (∏ j ∈ Finset.range p, (2 : ℕ)) * (∏ j ∈ Finset.range p, compIterMinus (j + 1) n) := by
            rw [Finset.prod_const, Finset.card_range, compIterMinus_prod_shift hn hcyc]
      _ = ∏ j ∈ Finset.range p, (2 * compIterMinus (j + 1) n) := by rw [← Finset.prod_mul_distrib]
      _ = ∏ j ∈ Finset.range p, (if compIterMinus j n % 2 = 0 then compIterMinus j n
            else 3 * compIterMinus j n - 1) := by
            apply Finset.prod_congr rfl; intro j _
            rw [compIterMinus_succ', two_mul_compStepMinus]
  have hpartL : ∏ j ∈ Finset.range p, compIterMinus j n =
      (∏ j ∈ oddIdx, compIterMinus j n) * (∏ j ∈ evenIdx, compIterMinus j n) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range p) (fun j => compIterMinus j n % 2 = 1)]
  have hpartR : ∏ j ∈ Finset.range p, (if compIterMinus j n % 2 = 0 then compIterMinus j n
        else 3 * compIterMinus j n - 1) =
      (∏ j ∈ oddIdx, (3 * compIterMinus j n - 1)) * (∏ j ∈ evenIdx, compIterMinus j n) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range p) (fun j => compIterMinus j n % 2 = 1)]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hodd : compIterMinus j n % 2 = 1 := (Finset.mem_filter.mp hj).2
      have hne0 : compIterMinus j n % 2 ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hnot : ¬ (compIterMinus j n % 2 = 1) := (Finset.mem_filter.mp hj).2
      have hev : compIterMinus j n % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]
  rw [hpartL, hpartR, ← mul_assoc] at hfull
  have heven_pos : 0 < ∏ j ∈ evenIdx, compIterMinus j n :=
    Finset.prod_pos fun j _ => compIterMinus_pos hn j
  exact Nat.eq_of_mul_eq_mul_right heven_pos hfull

/-- Exact `3x - 1` logarithmic gap bound: for every positive `p`-cycle `compIterMinus p n = n`
(`p > 0, n > 0`), `k = compMinusOddCount p n ≥ 1`, `2^p < 3^k`, and
`0 < k · log 3 - p · log 2 < k / (3 · m - 1)` where `m = compMinusCycleMin n p ≥ 1`. -/
theorem compIterMinus_cycle_log_gap {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (hcyc : compIterMinus p n = n) :
    let k := compMinusOddCount p n
    let m := compMinusCycleMin n p
    1 ≤ k ∧ 1 ≤ m ∧ 2 ^ p < 3 ^ k ∧
    0 < (k : ℝ) * Real.log 3 - (p : ℝ) * Real.log 2 ∧
    (k : ℝ) * Real.log 3 - (p : ℝ) * Real.log 2 < (k : ℝ) / (3 * (m : ℝ) - 1) := by
  set oddIdx := (Finset.range p).filter (fun j => compIterMinus j n % 2 = 1)
  set k := compMinusOddCount p n
  set m := compMinusCycleMin n p
  have hcard : oddIdx.card = k := (compMinusOddCount_eq_card_filter p n).symm
  have hprod := compIterMinus_cycle_prod hn hcyc
  change 2 ^ p * ∏ j ∈ oddIdx, compIterMinus j n = ∏ j ∈ oddIdx, (3 * compIterMinus j n - 1) at hprod
  have hP_pos : 0 < ∏ j ∈ oddIdx, compIterMinus j n :=
    Finset.prod_pos fun j _ => compIterMinus_pos hn j
  have hm_ge1 : 1 ≤ m := by
    rcases exists_compMinusCycleMin hp (n := n) with ⟨j, _, hj⟩
    have := compIterMinus_pos hn j; omega
  have hk_ge1 : 1 ≤ k := by
    by_contra hk0
    have hkeq0 : oddIdx.card = 0 := by omega
    have hempty : oddIdx = ∅ := Finset.card_eq_zero.mp hkeq0
    rw [hempty] at hprod
    simp only [Finset.prod_empty, mul_one] at hprod
    have h2p : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    omega
  have hpow_lt : 2 ^ p < 3 ^ k := by
    have hlt_prod : (∏ j ∈ oddIdx, (3 * compIterMinus j n - 1)) <
        ∏ j ∈ oddIdx, (3 * compIterMinus j n) := by
      have hne : oddIdx.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨j₀, hj₀⟩
      rw [← Finset.mul_prod_erase oddIdx _ hj₀, ← Finset.mul_prod_erase oddIdx _ hj₀]
      have hhead : 3 * compIterMinus j₀ n - 1 < 3 * compIterMinus j₀ n := by
        have := compIterMinus_pos hn j₀; omega
      have htail_le : ∏ j ∈ oddIdx.erase j₀, (3 * compIterMinus j n - 1) ≤
          ∏ j ∈ oddIdx.erase j₀, (3 * compIterMinus j n) :=
        Finset.prod_le_prod (fun _ _ => Nat.sub_le _ _)
      have htail_pos : 0 < ∏ j ∈ oddIdx.erase j₀, (3 * compIterMinus j n) :=
        Finset.prod_pos fun j _ => by have := compIterMinus_pos hn j; omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ htail_le) (Nat.mul_lt_mul_of_pos_right hhead htail_pos)
    have hrhs : ∏ j ∈ oddIdx, (3 * compIterMinus j n) = 3 ^ k * ∏ j ∈ oddIdx, compIterMinus j n := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    rw [← hprod, hrhs] at hlt_prod
    exact Nat.lt_of_mul_lt_mul_right hlt_prod
  have hpos_gap : 0 < (k : ℝ) * Real.log 3 - (p : ℝ) * Real.log 2 := by
    have hR : (2 : ℝ) ^ p < (3 : ℝ) ^ k := by exact_mod_cast hpow_lt
    have hlog := Real.log_lt_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hlog; linarith
  -- Minimum-element inequality: (3m - 1)^k ≤ 2^p * m^k
  have hmin_ineq : (3 * m - 1) ^ k ≤ 2 ^ p * m ^ k := by
    have h1 : (∏ j ∈ oddIdx, ((3 * m - 1) * compIterMinus j n)) ≤
        ∏ j ∈ oddIdx, (m * (3 * compIterMinus j n - 1)) := by
      apply Finset.prod_le_prod
      intro j hj
      have hj_lt : j < p := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hmj : m ≤ compIterMinus j n := compMinusCycleMin_le hj_lt
      have hxj : 1 ≤ compIterMinus j n := compIterMinus_pos hn j
      have hZ : ((3 * m - 1 : ℕ) : ℤ) * (compIterMinus j n : ℤ) ≤
          (m : ℤ) * ((3 * compIterMinus j n - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        have : (m : ℤ) ≤ (compIterMinus j n : ℤ) := by exact_mod_cast hmj
        nlinarith
      exact_mod_cast hZ
    have hlhs : (∏ j ∈ oddIdx, ((3 * m - 1) * compIterMinus j n)) =
        (3 * m - 1) ^ k * (∏ j ∈ oddIdx, compIterMinus j n) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    have hrhs : (∏ j ∈ oddIdx, (m * (3 * compIterMinus j n - 1))) =
        (2 ^ p * m ^ k) * (∏ j ∈ oddIdx, compIterMinus j n) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, ← hprod]; ring
    rw [hlhs, hrhs] at h1
    exact Nat.le_of_mul_le_mul_right h1 hP_pos
  have hgap_lt : (k : ℝ) * Real.log 3 - (p : ℝ) * Real.log 2 < (k : ℝ) / (3 * (m : ℝ) - 1) := by
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    have h3m1_pos : (0 : ℝ) < 3 * (m : ℝ) - 1 := by linarith
    have hminR : (3 * (m : ℝ) - 1) ^ k ≤ (2 : ℝ) ^ p * (m : ℝ) ^ k := by
      have hcast : (((3 * m - 1) ^ k : ℕ) : ℝ) ≤ ((2 ^ p * m ^ k : ℕ) : ℝ) :=
        Nat.cast_le.mpr hmin_ineq
      rw [Nat.cast_pow, Nat.cast_sub (by omega)] at hcast
      push_cast at hcast; exact hcast
    have hdiv_le : (3 : ℝ) ^ k / (2 : ℝ) ^ p ≤ ((3 * (m : ℝ)) / (3 * (m : ℝ) - 1)) ^ k := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (pow_pos h3m1_pos k)]
      rw [mul_pow]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) k]
    have hlog := Real.log_le_log (by positivity) hdiv_le
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    have hratio : (3 * (m : ℝ)) / (3 * (m : ℝ) - 1) = 1 + 1 / (3 * (m : ℝ) - 1) := by
      field_simp [h3m1_pos.ne']; ring
    have hlog_lt : Real.log ((3 * (m : ℝ)) / (3 * (m : ℝ) - 1)) < 1 / (3 * (m : ℝ) - 1) := by
      rw [hratio]
      have hlt := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + 1 / (3 * (m : ℝ) - 1))
        (by
          intro h1
          have : (0 : ℝ) < 1 / (3 * (m : ℝ) - 1) := by positivity
          linarith)
      linarith
    have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge1
    have hmul := mul_lt_mul_of_pos_left hlog_lt hkR_pos
    rw [mul_one_div] at hmul
    linarith
  exact ⟨hk_ge1, hm_ge1, hpow_lt, hpos_gap, hgap_lt⟩

private theorem collatzMinus_period_of_rhin {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hRhin : ∀ K S : ℕ, 1 ≤ K → c * (K : ℝ) ^ (-κ) ≤ |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|)
    {p n : ℕ} (hp : 0 < p) (hn : 0 < n) (hcyc : compIterMinus p n = n)
    (hm2 : 2 ≤ compMinusCycleMin n p) :
    ((5 / 2 : ℝ) * c) ^ (1 / (κ + 1)) * (compMinusCycleMin n p : ℝ) ^ (1 / (κ + 1)) <
      (compMinusOddCount p n : ℝ) := by
  obtain ⟨hk_ge1, _, _, hpos_gap, hgap_lt⟩ := compIterMinus_cycle_log_gap hp hn hcyc
  set k := compMinusOddCount p n
  set m := compMinusCycleMin n p
  have hlow := hRhin k p hk_ge1
  rw [abs_sub_comm, abs_of_pos hpos_gap] at hlow
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have h3m1 : (5 / 2 : ℝ) * (m : ℝ) ≤ 3 * (m : ℝ) - 1 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge1
  have hcomb : c * (k : ℝ) ^ (-κ) < (k : ℝ) / ((5 / 2 : ℝ) * (m : ℝ)) :=
    lt_of_le_of_lt hlow (lt_of_lt_of_le hgap_lt
      (div_le_div_of_nonneg_left hk_pos.le (by positivity) h3m1))
  have hmul : ((5 / 2 : ℝ) * c) * (m : ℝ) < (k : ℝ) ^ (κ + 1) := by
    have h1 : ((5 / 2 : ℝ) * (m : ℝ)) * (c * (k : ℝ) ^ (-κ)) < (k : ℝ) := by
      rwa [lt_div_iff₀' (by positivity)] at hcomb
    have h2 := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hk_pos κ)
    rw [mul_assoc, mul_assoc, mul_assoc c, ← Real.rpow_add hk_pos, neg_add_cancel,
      Real.rpow_zero, mul_one] at h2
    have h3 : (k : ℝ) * (k : ℝ) ^ κ = (k : ℝ) ^ (κ + 1) := by
      rw [Real.rpow_add hk_pos, Real.rpow_one, mul_comm]
    linarith
  have hpow := Real.rpow_lt_rpow (by positivity) hmul (by positivity : (0 : ℝ) < 1 / (κ + 1))
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hk_pos.le,
    mul_one_div_cancel (by positivity : κ + 1 ≠ 0), Real.rpow_one] at hpow
  exact hpow

/-- **Unconditional Zero-PNT `3x - 1` Cycle-Length Lower Bound (Family A, ALL `n_min ≥ 1`)**:
every positive `3x - 1` compressed cycle (`compIterMinus p n = n`, `p > 0`, `n > 0`) satisfies
`(1 / 6 : ℝ) * (compMinusCycleMin n p : ℝ) ^ (50 / 493 : ℝ) < (compMinusOddCount p n : ℝ)`. -/
theorem collatzMinus_cycle_odd_count_lower_familyA {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (hcyc : compIterMinus p n = n) :
    (1 / 6 : ℝ) * (compMinusCycleMin n p : ℝ) ^ ((50 : ℝ) / 493) <
      (compMinusOddCount p n : ℝ) := by
  obtain ⟨hk_ge1, hm_ge1, _, _, _⟩ := compIterMinus_cycle_log_gap hp hn hcyc
  by_cases hm1 : compMinusCycleMin n p = 1
  · rw [hm1]; norm_num
    have : (1 : ℝ) ≤ (compMinusOddCount p n : ℝ) := by exact_mod_cast hk_ge1
    linarith
  · have h := collatzMinus_period_of_rhin (c := (10 : ℝ) ^ (-8 : ℤ)) (κ := 886 / 100)
      (by positivity) (by norm_num) substepped_rhin_log2_log3_familyA_nat hp hn hcyc (by omega)
    have hexp : (1 : ℝ) / ((886 : ℝ) / 100 + 1) = 50 / 493 := by norm_num
    rw [hexp] at h
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right cycle_const_familyA_five_halves (by positivity)) h

/-- **Sharpest Unconditional Zero-PNT `3x - 1` Cycle-Length Lower Bound (Family B, ALL `n_min ≥ 1`)**:
every positive `3x - 1` compressed cycle (`compIterMinus p n = n`, `p > 0`, `n > 0`) satisfies
`(1 / 10 : ℝ) * (compMinusCycleMin n p : ℝ) ^ (10 / 97 : ℝ) < (compMinusOddCount p n : ℝ)`. -/
theorem collatzMinus_cycle_odd_count_lower_familyB {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (hcyc : compIterMinus p n = n) :
    (1 / 10 : ℝ) * (compMinusCycleMin n p : ℝ) ^ ((10 : ℝ) / 97) <
      (compMinusOddCount p n : ℝ) := by
  obtain ⟨hk_ge1, hm_ge1, _, _, _⟩ := compIterMinus_cycle_log_gap hp hn hcyc
  by_cases hm1 : compMinusCycleMin n p = 1
  · rw [hm1]; norm_num
    have : (1 : ℝ) ≤ (compMinusOddCount p n : ℝ) := by exact_mod_cast hk_ge1
    linarith
  · have h := collatzMinus_period_of_rhin (c := (10 : ℝ) ^ (-10 : ℤ)) (κ := 87 / 10)
      (by positivity) (by norm_num) substepped_rhin_log2_log3_familyB_nat hp hn hcyc (by omega)
    have hexp : (1 : ℝ) / ((87 : ℝ) / 10 + 1) = 10 / 97 := by norm_num
    rw [hexp] at h
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right cycle_const_familyB_five_halves (by positivity)) h

/-- **Negative Integer Collatz Cycle-Length Lower Bound (`compIterZ`, Family A)**:
every negative integer cycle `compIterZ p (-(n : ℤ)) = -(n : ℤ)` (`p > 0, n > 0`) satisfies
`(1 / 6 : ℝ) * (compMinusCycleMin n p : ℝ) ^ (50 / 493 : ℝ) < (compMinusOddCount p n : ℝ)`. -/
theorem neg_collatz_cycle_odd_count_lower_familyA {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (hcyc : compIterZ p (-(n : ℤ)) = -(n : ℤ)) :
    (1 / 6 : ℝ) * (compMinusCycleMin n p : ℝ) ^ ((50 : ℝ) / 493) <
      (compMinusOddCount p n : ℝ) := by
  rw [compIterZ_neg_natCast] at hcyc
  have hnat : compIterMinus p n = n := by omega
  exact collatzMinus_cycle_odd_count_lower_familyA hp hn hnat

/-- **Negative Integer Collatz Cycle-Length Lower Bound (`compIterZ`, Family B)**:
every negative integer cycle `compIterZ p (-(n : ℤ)) = -(n : ℤ)` (`p > 0, n > 0`) satisfies
`(1 / 10 : ℝ) * (compMinusCycleMin n p : ℝ) ^ (10 / 97 : ℝ) < (compMinusOddCount p n : ℝ)`. -/
theorem neg_collatz_cycle_odd_count_lower_familyB {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (hcyc : compIterZ p (-(n : ℤ)) = -(n : ℤ)) :
    (1 / 10 : ℝ) * (compMinusCycleMin n p : ℝ) ^ ((10 : ℝ) / 97) <
      (compMinusOddCount p n : ℝ) := by
  rw [compIterZ_neg_natCast] at hcyc
  have hnat : compIterMinus p n = n := by omega
  exact collatzMinus_cycle_odd_count_lower_familyB hp hn hnat

end CycleLengthLowerBounds

/-!
## Part 5. Master Capstone Theorem (`substepped_six_factor_rhin_log23_master`)
-/

/-- **Master Capstone — Unconditional Zero-PNT Sub-Stepped 6-Factor Smooth Rhin Linear-Form
Measures and Universal Collatz Cycle-Length Lower Bounds (`3x + 1` and `3x - 1`)**:
1. Family A (`D₀ = 40`): `10⁻⁸ · K^(-886/100) ≤ |S log 2 - K log 3|` for all `S : ℤ`, `K ≥ 1`.
2. Family B (`D₀ = 48`): `10⁻¹⁰ · K^(-87/10) ≤ |S log 2 - K log 3|` for all `S : ℤ`, `K ≥ 1`.
3. Positive `3x + 1` Syracuse cycles:
   `(1 / 6) · n_min^(50/493) < k` (Family A) and `(1 / 10) · n_min^(10/97) < k` (Family B).
4. Negative Collatz / `3x - 1` cycles (`compIterMinus` and `compIterZ`):
   `(1 / 6) · n_min^(50/493) < k` (Family A) and `(1 / 10) · n_min^(10/97) < k` (Family B). -/
theorem substepped_six_factor_rhin_log23_master :
    (∀ (S : ℤ) (K : ℕ), 1 ≤ K →
      (10 : ℝ) ^ (-8 : ℤ) * (K : ℝ) ^ (-(886 / 100 : ℝ)) ≤
        |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|) ∧
    (∀ (S : ℤ) (K : ℕ), 1 ≤ K →
      (10 : ℝ) ^ (-10 : ℤ) * (K : ℝ) ^ (-(87 / 10 : ℝ)) ≤
        |(S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3|) ∧
    (∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (1 / 6 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((50 : ℝ) / 493) < (k : ℝ) ∧
      (1 / 10 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((10 : ℝ) / 97) < (k : ℝ)) ∧
    (∀ {p n : ℕ}, 0 < p → 0 < n → compIterMinus p n = n →
      (1 / 6 : ℝ) * (compMinusCycleMin n p : ℝ) ^ ((50 : ℝ) / 493) < (compMinusOddCount p n : ℝ) ∧
      (1 / 10 : ℝ) * (compMinusCycleMin n p : ℝ) ^ ((10 : ℝ) / 97) < (compMinusOddCount p n : ℝ)) ∧
    (∀ {p n : ℕ}, 0 < p → 0 < n → compIterZ p (-(n : ℤ)) = -(n : ℤ) →
      (1 / 6 : ℝ) * (compMinusCycleMin n p : ℝ) ^ ((50 : ℝ) / 493) < (compMinusOddCount p n : ℝ) ∧
      (1 / 10 : ℝ) * (compMinusCycleMin n p : ℝ) ^ ((10 : ℝ) / 97) < (compMinusOddCount p n : ℝ)) :=
  ⟨substepped_rhin_log2_log3_familyA,
   substepped_rhin_log2_log3_familyB,
   fun hn hodd hk hcyc => ⟨syracuse_cycle_period_lower_familyA hn hodd hk hcyc,
     syracuse_cycle_period_lower_familyB hn hodd hk hcyc⟩,
   fun hp hn hcyc => ⟨collatzMinus_cycle_odd_count_lower_familyA hp hn hcyc,
     collatzMinus_cycle_odd_count_lower_familyB hp hn hcyc⟩,
   fun hp hn hcyc => ⟨neg_collatz_cycle_odd_count_lower_familyA hp hn hcyc,
     neg_collatz_cycle_odd_count_lower_familyB hp hn hcyc⟩⟩

end SubsteppedSixFactorRhinLog23

end
