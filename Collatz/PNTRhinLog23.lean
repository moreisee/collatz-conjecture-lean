module

public import Collatz.PrimeBandPNT
public import Collatz.SmoothChebyshevLcm
public import Collatz.CycleAmplitudeComplexity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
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
# Beating Rhin (1987) (`κ = 749 / 100 = 7.49 < 7.616`) via Möbius-Dual `(3, 4, 6)` Real Integrals & Mathlib `WeakPNT`

This module formalizes our zero-`Φ_n`, zero-complex-analysis, zero-`MeasureTheory` real-variable
simultaneous approximation engine on the Möbius-dual `(3, 4, 6)` integral using the concrete 7-factor
all-even squared base polynomial `B(z) = B₀(z)^2` (`D₀ = 150, D₁ = 300, deg(B) = 598`), where:
`B₀(z) = (z-3)^68 (z-4)^104 (z-6)^77 (z-5)^22 (z^2-9z+19)^4 (4z^2-35z+72)^5 (2z^2-17z+34)^5`.

Every exponent is `≤ 208 < 256` (zero `set_option`, strictly `{propext, Classical.choice, Quot.sound}`).

## Main Results
1. **Track A — Zero-PNT Explicit Linear-Form Measures (`κ = 831 / 100 = 8.31`, via `SmoothChebyshevLcm`)**:
   - `explicit_rhin_log2_log3_831`:
     `10^(-526) * k^(-(831/100)) ≤ |S * log 2 - k * log 3|` for all `k, S ≥ 1`.
   - `explicit_rhin_1_log2_log3_831`:
     `10^(-532) * (max |u1| |u2|)^(-(831/100)) ≤ |u0 + u1 * log 2 + u2 * log 3|` for `(u1, u2) ≠ (0, 0)`.
   - `explicit_syracuse_cycle_period_poly_lower_831`:
     `10^(-57) * (syrCycleMin n₀ k)^(100/931) < k` for every nontrivial odd Syracuse cycle.
2. **Track B — Mathlib `WeakPNT` Linear-Form Measures (`κ = 749 / 100 = 7.49 < 7.616`, Beating Rhin 1987!)**:
   - `pnt_rhin_linear_form_log2_log3_749`:
     `∃ c > 0, ∀ k S ≥ 1, c * k^(-(749/100)) ≤ |S * log 2 - k * log 3|`.
   - `pnt_rhin_linear_independence_1_log2_log3_749`:
     `∃ c > 0, ∀ u0 u1 u2, u1 ≠ 0 ∨ u2 ≠ 0 → c * (max |u1| |u2|)^(-(749/100)) ≤ |u0 + u1 * log 2 + u2 * log 3|`.
   - `pnt_syracuse_cycle_period_poly_lower_749` (`100 / 849 ≈ 0.11778`) and
     `pnt_syracuse_cycle_period_poly_lower_2_17` (`2 / 17 ≈ 0.11765`).
-/

@[expose] public section

open scoped BigOperators
open Polynomial

/-!
## 1. The `(3, 4, 6)` 7-Factor Base Polynomial `B₀`, All-Even `B = B₀^2`, and 4-Quadrant Shifts
-/

section BasePolynomials

/-- Linear and quadratic atomic factors of `B₀(z) ∈ ℤ[X]`. -/
private noncomputable def facF1 : ℤ[X] := X - C 3
private noncomputable def facF2 : ℤ[X] := X - C 4
private noncomputable def facF3 : ℤ[X] := X - C 6
private noncomputable def facF4 : ℤ[X] := X - C 5
private noncomputable def facF5 : ℤ[X] := X ^ 2 - C 9 * X + C 19
private noncomputable def facF6 : ℤ[X] := C 4 * X ^ 2 - C 35 * X + C 72
private noncomputable def facF7 : ℤ[X] := C 2 * X ^ 2 - C 17 * X + C 34

/-- Base polynomial `B₀(z) ∈ ℤ[X]` (`D₀ = 150`, `deg(B₀) = 299 = 2 * D₀ - 1`). -/
private noncomputable def basePolyB0 : ℤ[X] :=
  facF1 ^ 68 * facF2 ^ 104 * facF3 ^ 77 * facF4 ^ 22 *
    facF5 ^ 4 * facF6 ^ 5 * facF7 ^ 5

/-- All-even squared base polynomial `B(z) = B₀(z)^2` (`D₁ = 300`, `deg(B) = 598`). -/
private noncomputable def basePolyB : ℤ[X] := basePolyB0 ^ 2

/-- The four quadrant shift factors `S_j(z) ∈ {1, z - 3, z - 4, (z - 3)(z - 4)}`. -/
private noncomputable def shiftPoly : Fin 4 → ℤ[X]
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => X - C 3
  | ⟨2, _⟩ => X - C 4
  | ⟨3, _⟩ => (X - C 3) * (X - C 4)

/-- Shifted polynomial family `P_n^{(j)}(z) = S_j(z) * B(z)^n` (`D_n = 300 * n`, `deg ≤ 600 * n`). -/
private noncomputable def polyP (j : Fin 4) (n : ℕ) : ℤ[X] :=
  shiftPoly j * basePolyB ^ n

/-- Real evaluation helper for `B₀(z)`. -/
private def evalB0 (z : ℝ) : ℝ :=
  (z - 3) ^ 68 * (z - 4) ^ 104 * (z - 6) ^ 77 * (z - 5) ^ 22 *
    (z ^ 2 - 9 * z + 19) ^ 4 * (4 * z ^ 2 - 35 * z + 72) ^ 5 * (2 * z ^ 2 - 17 * z + 34) ^ 5

/-- Real evaluation helper for `S_j(z)`. -/
private def evalShift : Fin 4 → ℝ → ℝ
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, z => z - 3
  | ⟨2, _⟩, z => z - 4
  | ⟨3, _⟩, z => (z - 3) * (z - 4)

private theorem aeval_basePolyB0 (z : ℝ) :
    Polynomial.aeval z basePolyB0 = evalB0 z := by
  simp only [basePolyB0, facF1, facF2, facF3, facF4, facF5, facF6, facF7, evalB0,
    map_mul, map_pow, map_add, map_sub, aeval_X, map_ofNat]

private theorem aeval_shiftPoly (j : Fin 4) (z : ℝ) :
    Polynomial.aeval z (shiftPoly j) = evalShift j z := by
  fin_cases j <;>
    simp [shiftPoly, evalShift, map_mul, map_sub, aeval_X, map_ofNat]

private theorem aeval_polyP (j : Fin 4) (n : ℕ) (z : ℝ) :
    Polynomial.aeval z (polyP j n) = evalShift j z * (evalB0 z ^ 2) ^ n := by
  simp only [polyP, basePolyB, map_mul, map_pow, aeval_shiftPoly, aeval_basePolyB0]

private theorem natDegree_facF1 : facF1.natDegree ≤ 1 := by
  unfold facF1; compute_degree!
private theorem natDegree_facF2 : facF2.natDegree ≤ 1 := by
  unfold facF2; compute_degree!
private theorem natDegree_facF3 : facF3.natDegree ≤ 1 := by
  unfold facF3; compute_degree!
private theorem natDegree_facF4 : facF4.natDegree ≤ 1 := by
  unfold facF4; compute_degree!
private theorem natDegree_facF5 : facF5.natDegree ≤ 2 := by
  unfold facF5; compute_degree!
private theorem natDegree_facF6 : facF6.natDegree ≤ 2 := by
  unfold facF6; compute_degree!
private theorem natDegree_facF7 : facF7.natDegree ≤ 2 := by
  unfold facF7; compute_degree!

private theorem natDegree_basePolyB0_le : basePolyB0.natDegree ≤ 299 := by
  unfold basePolyB0
  have h1 := Polynomial.natDegree_pow_le (p := facF1) (n := 68)
  have h2 := Polynomial.natDegree_pow_le (p := facF2) (n := 104)
  have h3 := Polynomial.natDegree_pow_le (p := facF3) (n := 77)
  have h4 := Polynomial.natDegree_pow_le (p := facF4) (n := 22)
  have h5 := Polynomial.natDegree_pow_le (p := facF5) (n := 4)
  have h6 := Polynomial.natDegree_pow_le (p := facF6) (n := 5)
  have h7 := Polynomial.natDegree_pow_le (p := facF7) (n := 5)
  have m1 := Polynomial.natDegree_mul_le (p := facF1 ^ 68) (q := facF2 ^ 104)
  have m2 := Polynomial.natDegree_mul_le (p := facF1 ^ 68 * facF2 ^ 104) (q := facF3 ^ 77)
  have m3 := Polynomial.natDegree_mul_le (p := facF1 ^ 68 * facF2 ^ 104 * facF3 ^ 77) (q := facF4 ^ 22)
  have m4 := Polynomial.natDegree_mul_le (p := facF1 ^ 68 * facF2 ^ 104 * facF3 ^ 77 * facF4 ^ 22) (q := facF5 ^ 4)
  have m5 := Polynomial.natDegree_mul_le (p := facF1 ^ 68 * facF2 ^ 104 * facF3 ^ 77 * facF4 ^ 22 * facF5 ^ 4) (q := facF6 ^ 5)
  have m6 := Polynomial.natDegree_mul_le (p := facF1 ^ 68 * facF2 ^ 104 * facF3 ^ 77 * facF4 ^ 22 * facF5 ^ 4 * facF6 ^ 5) (q := facF7 ^ 5)
  have d1 := natDegree_facF1; have d2 := natDegree_facF2; have d3 := natDegree_facF3
  have d4 := natDegree_facF4; have d5 := natDegree_facF5; have d6 := natDegree_facF6
  have d7 := natDegree_facF7
  omega

private theorem natDegree_shiftPoly_le (j : Fin 4) : (shiftPoly j).natDegree ≤ 2 := by
  fin_cases j <;> simp only [shiftPoly] <;> compute_degree!

/-- Exact degree cap: for ALL `n ≥ 1` and ALL `j : Fin 4`, `deg(P_n^{(j)}) ≤ 600 * n = 2 * D_n`! -/
private theorem natDegree_polyP_le (j : Fin 4) {n : ℕ} (hn : 1 ≤ n) :
    (polyP j n).natDegree ≤ 600 * n := by
  unfold polyP basePolyB
  have h1 := Polynomial.natDegree_mul_le (p := shiftPoly j) (q := (basePolyB0 ^ 2) ^ n)
  have h2 := Polynomial.natDegree_pow_le (p := basePolyB0 ^ 2) (n := n)
  have h3 := Polynomial.natDegree_pow_le (p := basePolyB0) (n := 2)
  have h4 := natDegree_basePolyB0_le
  have h5 := natDegree_shiftPoly_le j
  have h3' : (basePolyB0 ^ 2).natDegree ≤ 598 := by omega
  have h2' : ((basePolyB0 ^ 2) ^ n).natDegree ≤ 598 * n := by
    calc ((basePolyB0 ^ 2) ^ n).natDegree ≤ n * (basePolyB0 ^ 2).natDegree := h2
      _ ≤ n * 598 := Nat.mul_le_mul_left n h3'
      _ = 598 * n := Nat.mul_comm _ _
  omega

/-- Common integer residue `q_n^{(j)} = [z^{300 n}] P_n^{(j)}(z)`. -/
private noncomputable def coeffQ (j : Fin 4) (n : ℕ) : ℤ :=
  (polyP j n).coeff (300 * n)

/-- Exact rational part `P₁` in `∫_3^4 P(z) / z^(D+1) dz = q * log(4/3) + P₁`. -/
private noncomputable def ratP1 (j : Fin 4) (n : ℕ) : ℚ :=
  ∑ m ∈ (Finset.range (600 * n + 1)).erase (300 * n),
    ((polyP j n).coeff m : ℚ) *
      ((4 : ℚ) ^ ((m : ℤ) - (300 * n : ℤ)) - (3 : ℚ) ^ ((m : ℤ) - (300 * n : ℤ))) /
      (((m : ℤ) - (300 * n : ℤ) : ℤ) : ℚ)

/-- Exact rational part `P₂` in `∫_4^6 P(z) / z^(D+1) dz = q * log(3/2) + P₂`. -/
private noncomputable def ratP2 (j : Fin 4) (n : ℕ) : ℚ :=
  ∑ m ∈ (Finset.range (600 * n + 1)).erase (300 * n),
    ((polyP j n).coeff m : ℚ) *
      ((6 : ℚ) ^ ((m : ℤ) - (300 * n : ℤ)) - (4 : ℚ) ^ ((m : ℤ) - (300 * n : ℤ))) /
      (((m : ℤ) - (300 * n : ℤ) : ℤ) : ℚ)

/-- The exact antiderivative `F_n^{(j)}(z)` of `P_n^{(j)}(z) / z^(300 n + 1)` on `(0, ∞)`. -/
private noncomputable def antiDerivF (j : Fin 4) (n : ℕ) (z : ℝ) : ℝ :=
  (coeffQ j n : ℝ) * Real.log z +
    ∑ m ∈ (Finset.range (600 * n + 1)).erase (300 * n),
      ((polyP j n).coeff m : ℝ) * z ^ ((m : ℤ) - (300 * n : ℤ)) /
        (((m : ℤ) - (300 * n : ℤ) : ℤ) : ℝ)

private theorem hasDerivAt_zpow_div (k : ℤ) (hk : k ≠ 0) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun x : ℝ => x ^ k / (k : ℝ)) (z ^ (k - 1)) z := by
  have hd := (hasDerivAt_zpow k z (Or.inl hz)).div_const (k : ℝ)
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have heq : (k : ℝ) * z ^ (k - 1) / (k : ℝ) = z ^ (k - 1) := by field_simp [hkR]
  rwa [heq] at hd

/-- Derivative of `antiDerivF j n` at every `z > 0` equals `P_n^{(j)}(z) / z^(300 n + 1)`. -/
private theorem hasDerivAt_antiDerivF (j : Fin 4) {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (antiDerivF j n) (evalShift j z * (evalB0 z ^ 2) ^ n / z ^ (300 * n + 1)) z := by
  have hz_ne : z ≠ 0 := ne_of_gt hz
  have hlog : HasDerivAt (fun x : ℝ => (coeffQ j n : ℝ) * Real.log x)
      ((coeffQ j n : ℝ) * z⁻¹) z := (Real.hasDerivAt_log hz_ne).const_mul _
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ m ∈ (Finset.range (600 * n + 1)).erase (300 * n),
        ((polyP j n).coeff m : ℝ) * x ^ ((m : ℤ) - (300 * n : ℤ)) /
          (((m : ℤ) - (300 * n : ℤ) : ℤ) : ℝ))
      (∑ m ∈ (Finset.range (600 * n + 1)).erase (300 * n),
        ((polyP j n).coeff m : ℝ) * z ^ (((m : ℤ) - (300 * n : ℤ)) - 1)) z := by
    have h1 := HasDerivAt.fun_sum
      (u := (Finset.range (600 * n + 1)).erase (300 * n))
      (A := fun m x => ((polyP j n).coeff m : ℝ) * (x ^ ((m : ℤ) - (300 * n : ℤ)) /
          (((m : ℤ) - (300 * n : ℤ) : ℤ) : ℝ)))
      (A' := fun m => ((polyP j n).coeff m : ℝ) * z ^ (((m : ℤ) - (300 * n : ℤ)) - 1))
      (fun m hm => by
        have hne : (m : ℤ) - (300 * n : ℤ) ≠ 0 := by
          have hm' := (Finset.mem_erase.mp hm).1
          omega
        exact (hasDerivAt_zpow_div _ hne hz_ne).const_mul _)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have htot := hlog.add hsum
  have hval : (coeffQ j n : ℝ) * z⁻¹ +
      ∑ m ∈ (Finset.range (600 * n + 1)).erase (300 * n),
        ((polyP j n).coeff m : ℝ) * z ^ (((m : ℤ) - (300 * n : ℤ)) - 1) =
      evalShift j z * (evalB0 z ^ 2) ^ n / z ^ (300 * n + 1) := by
    have hmem : 300 * n ∈ Finset.range (600 * n + 1) := Finset.mem_range.mpr (by omega)
    have hD_term : (coeffQ j n : ℝ) * z⁻¹ =
        ((polyP j n).coeff (300 * n) : ℝ) * z ^ ((((300 * n : ℕ) : ℤ) - (300 * n : ℤ)) - 1) := by
      simp [coeffQ]
    rw [hD_term, Finset.add_sum_erase (Finset.range (600 * n + 1))
      (fun m => ((polyP j n).coeff m : ℝ) * z ^ (((m : ℤ) - (300 * n : ℤ)) - 1)) hmem]
    have hpoly : evalShift j z * (evalB0 z ^ 2) ^ n =
        ∑ m ∈ Finset.range (600 * n + 1), ((polyP j n).coeff m : ℝ) * z ^ m := by
      rw [← aeval_polyP j n z, Polynomial.aeval_eq_sum_range' (n := 600 * n + 1)
        (Nat.lt_succ_of_le (natDegree_polyP_le j hn))]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [Algebra.smul_def]
    rw [hpoly, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_div_assoc]
    congr 1
    have hsub : ((m : ℤ) - (300 * n : ℤ)) - 1 = (m : ℤ) - ((300 * n + 1 : ℕ) : ℤ) := by omega
    rw [hsub, zpow_sub₀ hz_ne, zpow_natCast, zpow_natCast]
  rwa [hval] at htot

/-- Exact rational evaluation of `antiDerivF j n 4 - antiDerivF j n 3`. -/
private theorem antiDerivF_sub_34 (j : Fin 4) (n : ℕ) :
    antiDerivF j n 4 - antiDerivF j n 3 =
      (coeffQ j n : ℝ) * Real.log ((4 : ℝ) / 3) + (ratP1 j n : ℝ) := by
  unfold antiDerivF ratP1
  rw [Real.log_div (by norm_num) (by norm_num), mul_sub]
  push_cast
  have hsum :
      (∑ m ∈ (Finset.range (600 * n + 1)).erase (300 * n),
        ((polyP j n).coeff m : ℝ) * (4 : ℝ) ^ ((m : ℤ) - 300 * (n : ℤ)) / ((m : ℝ) - 300 * n)) -
      (∑ m ∈ (Finset.range (600 * n + 1)).erase (300 * n),
        ((polyP j n).coeff m : ℝ) * (3 : ℝ) ^ ((m : ℤ) - 300 * (n : ℤ)) / ((m : ℝ) - 300 * n)) =
      ∑ m ∈ (Finset.range (600 * n + 1)).erase (300 * n),
        ((polyP j n).coeff m : ℝ) *
          ((4 : ℝ) ^ ((m : ℤ) - 300 * (n : ℤ)) - (3 : ℝ) ^ ((m : ℤ) - 300 * (n : ℤ))) /
          ((m : ℝ) - 300 * n) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  linarith

/-- Exact rational evaluation of `antiDerivF j n 6 - antiDerivF j n 4`. -/
private theorem antiDerivF_sub_46 (j : Fin 4) (n : ℕ) :
    antiDerivF j n 6 - antiDerivF j n 4 =
      (coeffQ j n : ℝ) * Real.log ((3 : ℝ) / 2) + (ratP2 j n : ℝ) := by
  unfold antiDerivF ratP2
  have hlog : Real.log ((3 : ℝ) / 2) = Real.log 6 - Real.log 4 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    congr 1; norm_num
  rw [hlog, mul_sub]
  push_cast
  have hsum :
      (∑ m ∈ (Finset.range (600 * n + 1)).erase (300 * n),
        ((polyP j n).coeff m : ℝ) * (6 : ℝ) ^ ((m : ℤ) - 300 * (n : ℤ)) / ((m : ℝ) - 300 * n)) -
      (∑ m ∈ (Finset.range (600 * n + 1)).erase (300 * n),
        ((polyP j n).coeff m : ℝ) * (4 : ℝ) ^ ((m : ℤ) - 300 * (n : ℤ)) / ((m : ℝ) - 300 * n)) =
      ∑ m ∈ (Finset.range (600 * n + 1)).erase (300 * n),
        ((polyP j n).coeff m : ℝ) *
          ((6 : ℝ) ^ ((m : ℤ) - 300 * (n : ℤ)) - (4 : ℝ) ^ ((m : ℤ) - 300 * (n : ℤ))) /
          ((m : ℝ) - 300 * n) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  linarith

end BasePolynomials

/-!
## 2. Exact `2`-Adic & `3`-Adic Divisibility and Universal `lcmUpTo(300 n)` Integrality
-/

section Integrality

private theorem coeff_comp_C_mul_X (p : ℤ[X]) (a : ℤ) (m : ℕ) :
    (p.comp (C a * X)).coeff m = p.coeff m * a ^ m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, add_mul]
  | monomial k c =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases h : k = m
    · subst h; simp
    · simp [Ne.symm h]

private theorem dvd_coeff_of_C_dvd_comp {p : ℤ[X]} {a : ℤ} {D m : ℕ}
    (ha : a ≠ 0) (hm : m ≤ D) (hdvd : C (a ^ D) ∣ p.comp (C a * X)) :
    a ^ (D - m) ∣ p.coeff m := by
  rcases hdvd with ⟨q, hq⟩
  have hc := congrArg (fun f => f.coeff m) hq
  rw [coeff_comp_C_mul_X, Polynomial.coeff_C_mul] at hc
  have hsplit : a ^ D = a ^ (D - m) * a ^ m := by rw [← pow_add, Nat.sub_add_cancel hm]
  rw [hsplit] at hc
  have hmul : (p.coeff m) * a ^ m = (a ^ (D - m) * q.coeff m) * a ^ m := by linarith
  have hcancel : p.coeff m = a ^ (D - m) * q.coeff m := mul_right_cancel₀ (pow_ne_zero m ha) hmul
  exact ⟨q.coeff m, hcancel⟩

private theorem basePolyB0_comp_3_dvd : C ((3 : ℤ) ^ 150) ∣ basePolyB0.comp (C 3 * X) := by
  have h1 : C (3 : ℤ) ∣ facF1.comp (C 3 * X) :=
    ⟨X - 1, by simp [facF1, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h3 : C (3 : ℤ) ∣ facF3.comp (C 3 * X) :=
    ⟨X - C 2, by simp [facF3, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h6 : C (3 : ℤ) ∣ facF6.comp (C 3 * X) :=
    ⟨C 12 * X ^ 2 - C 35 * X + C 24, by
      simp [facF6, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, map_ofNat]; ring⟩
  have hp1 : C (3 : ℤ) ^ 68 ∣ (facF1.comp (C 3 * X)) ^ 68 := pow_dvd_pow_of_dvd h1 68
  have hp3 : C (3 : ℤ) ^ 77 ∣ (facF3.comp (C 3 * X)) ^ 77 := pow_dvd_pow_of_dvd h3 77
  have hp6 : C (3 : ℤ) ^ 5 ∣ (facF6.comp (C 3 * X)) ^ 5 := pow_dvd_pow_of_dvd h6 5
  have hprod : C (3 : ℤ) ^ 68 * C (3 : ℤ) ^ 77 * C (3 : ℤ) ^ 5 ∣
      (facF1.comp (C 3 * X)) ^ 68 * (facF3.comp (C 3 * X)) ^ 77 * (facF6.comp (C 3 * X)) ^ 5 :=
    mul_dvd_mul (mul_dvd_mul hp1 hp3) hp6
  have hpow : C ((3 : ℤ) ^ 150) = C (3 : ℤ) ^ 68 * C (3 : ℤ) ^ 77 * C (3 : ℤ) ^ 5 := by
    rw [← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← pow_add, ← pow_add]
  rw [hpow]
  have hexp : basePolyB0.comp (C 3 * X) =
      ((facF1.comp (C 3 * X)) ^ 68 * (facF3.comp (C 3 * X)) ^ 77 * (facF6.comp (C 3 * X)) ^ 5) *
        ((facF2.comp (C 3 * X)) ^ 104 * (facF4.comp (C 3 * X)) ^ 22 *
          (facF5.comp (C 3 * X)) ^ 4 * (facF7.comp (C 3 * X)) ^ 5) := by
    simp only [basePolyB0, Polynomial.mul_comp, Polynomial.pow_comp]; ring
  rw [hexp]
  exact dvd_mul_of_dvd_left hprod _

private theorem basePolyB0_comp_4_dvd : C ((4 : ℤ) ^ 150) ∣ basePolyB0.comp (C 4 * X) := by
  have h2 : C (4 : ℤ) ∣ facF2.comp (C 4 * X) :=
    ⟨X - 1, by simp [facF2, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h3 : C (2 : ℤ) ∣ facF3.comp (C 4 * X) :=
    ⟨C 2 * X - C 3, by simp [facF3, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h6 : C (4 : ℤ) ∣ facF6.comp (C 4 * X) :=
    ⟨C 16 * X ^ 2 - C 35 * X + C 18, by
      simp [facF6, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, map_ofNat]; ring⟩
  have h7 : C (2 : ℤ) ∣ facF7.comp (C 4 * X) :=
    ⟨C 16 * X ^ 2 - C 34 * X + C 17, by
      simp [facF7, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, map_ofNat]; ring⟩
  have hp2 : C (4 : ℤ) ^ 104 ∣ (facF2.comp (C 4 * X)) ^ 104 := pow_dvd_pow_of_dvd h2 104
  have hp3 : C (2 : ℤ) ^ 77 ∣ (facF3.comp (C 4 * X)) ^ 77 := pow_dvd_pow_of_dvd h3 77
  have hp6 : C (4 : ℤ) ^ 5 ∣ (facF6.comp (C 4 * X)) ^ 5 := pow_dvd_pow_of_dvd h6 5
  have hp7 : C (2 : ℤ) ^ 5 ∣ (facF7.comp (C 4 * X)) ^ 5 := pow_dvd_pow_of_dvd h7 5
  have hprod : C (4 : ℤ) ^ 104 * C (2 : ℤ) ^ 77 * C (4 : ℤ) ^ 5 * C (2 : ℤ) ^ 5 ∣
      (facF2.comp (C 4 * X)) ^ 104 * (facF3.comp (C 4 * X)) ^ 77 *
        (facF6.comp (C 4 * X)) ^ 5 * (facF7.comp (C 4 * X)) ^ 5 :=
    mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hp2 hp3) hp6) hp7
  have hpow : C ((4 : ℤ) ^ 150) =
      C (4 : ℤ) ^ 104 * C (2 : ℤ) ^ 77 * C (4 : ℤ) ^ 5 * C (2 : ℤ) ^ 5 := by
    rw [← map_pow, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul]
    congr 1
  rw [hpow]
  have hexp : basePolyB0.comp (C 4 * X) =
      ((facF2.comp (C 4 * X)) ^ 104 * (facF3.comp (C 4 * X)) ^ 77 *
        (facF6.comp (C 4 * X)) ^ 5 * (facF7.comp (C 4 * X)) ^ 5) *
        ((facF1.comp (C 4 * X)) ^ 68 * (facF4.comp (C 4 * X)) ^ 22 *
          (facF5.comp (C 4 * X)) ^ 4) := by
    simp only [basePolyB0, Polynomial.mul_comp, Polynomial.pow_comp]; ring
  rw [hexp]
  exact dvd_mul_of_dvd_left hprod _

private theorem basePolyB0_comp_6_dvd : C ((6 : ℤ) ^ 150) ∣ basePolyB0.comp (C 6 * X) := by
  have h1 : C (3 : ℤ) ∣ facF1.comp (C 6 * X) :=
    ⟨C 2 * X - 1, by simp [facF1, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h2 : C (2 : ℤ) ∣ facF2.comp (C 6 * X) :=
    ⟨C 3 * X - C 2, by simp [facF2, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h3 : C (6 : ℤ) ∣ facF3.comp (C 6 * X) :=
    ⟨X - 1, by simp [facF3, Polynomial.sub_comp, map_ofNat]; ring⟩
  have h6 : C (6 : ℤ) ∣ facF6.comp (C 6 * X) :=
    ⟨C 24 * X ^ 2 - C 35 * X + C 12, by
      simp [facF6, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
        Polynomial.pow_comp, map_ofNat]; ring⟩
  have hp1 : C (3 : ℤ) ^ 68 ∣ (facF1.comp (C 6 * X)) ^ 68 := pow_dvd_pow_of_dvd h1 68
  have hp2 : C (2 : ℤ) ^ 104 ∣ (facF2.comp (C 6 * X)) ^ 104 := pow_dvd_pow_of_dvd h2 104
  have hp3 : C (6 : ℤ) ^ 77 ∣ (facF3.comp (C 6 * X)) ^ 77 := pow_dvd_pow_of_dvd h3 77
  have hp6 : C (6 : ℤ) ^ 5 ∣ (facF6.comp (C 6 * X)) ^ 5 := pow_dvd_pow_of_dvd h6 5
  have hprod : C (3 : ℤ) ^ 68 * C (2 : ℤ) ^ 104 * C (6 : ℤ) ^ 77 * C (6 : ℤ) ^ 5 ∣
      (facF1.comp (C 6 * X)) ^ 68 * (facF2.comp (C 6 * X)) ^ 104 *
        (facF3.comp (C 6 * X)) ^ 77 * (facF6.comp (C 6 * X)) ^ 5 :=
    mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hp1 hp2) hp3) hp6
  have hpow : C ((6 : ℤ) ^ 150) ∣
      C (3 : ℤ) ^ 68 * C (2 : ℤ) ^ 104 * C (6 : ℤ) ^ 77 * C (6 : ℤ) ^ 5 := by
    refine ⟨C ((2 : ℤ) ^ 36), ?_⟩
    rw [← map_pow, ← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    congr 1
  have hexp : basePolyB0.comp (C 6 * X) =
      ((facF1.comp (C 6 * X)) ^ 68 * (facF2.comp (C 6 * X)) ^ 104 *
        (facF3.comp (C 6 * X)) ^ 77 * (facF6.comp (C 6 * X)) ^ 5) *
        ((facF4.comp (C 6 * X)) ^ 22 * (facF5.comp (C 6 * X)) ^ 4 *
          (facF7.comp (C 6 * X)) ^ 5) := by
    simp only [basePolyB0, Polynomial.mul_comp, Polynomial.pow_comp]; ring
  rw [hexp]
  exact dvd_trans hpow (dvd_mul_of_dvd_left hprod _)

private theorem polyP_comp_dvd {a : ℤ} (hB0 : C (a ^ 150) ∣ basePolyB0.comp (C a * X))
    (j : Fin 4) (n : ℕ) :
    C (a ^ (300 * n)) ∣ (polyP j n).comp (C a * X) := by
  have hB : C (a ^ 300) ∣ basePolyB.comp (C a * X) := by
    have hsq := pow_dvd_pow_of_dvd hB0 2
    rw [← map_pow, ← pow_mul] at hsq
    simpa only [basePolyB, Polynomial.pow_comp] using hsq
  have hBn := pow_dvd_pow_of_dvd hB n
  rw [← map_pow, ← pow_mul] at hBn
  simpa only [polyP, Polynomial.mul_comp, Polynomial.pow_comp] using dvd_mul_of_dvd_right hBn _

private theorem term_mul_lcm_int {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) {D m M : ℕ}
    {c : ℤ} (hm_ne : m ≠ D) (hdist : (m - D : ℤ).natAbs ≤ M)
    (hda : m < D → a ^ (D - m) ∣ c) (hdb : m < D → b ^ (D - m) ∣ c) :
    ∃ z : ℤ, ((lcmUpTo M : ℕ) : ℚ) *
      ((c : ℚ) * ((b : ℚ) ^ ((m : ℤ) - (D : ℤ)) - (a : ℚ) ^ ((m : ℤ) - (D : ℤ))) /
        (((m : ℤ) - (D : ℤ) : ℤ) : ℚ)) = (z : ℚ) := by
  set k : ℤ := (m : ℤ) - (D : ℤ)
  have hk_ne : k ≠ 0 := by omega
  have hpos_abs : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk_ne
  have hdvd_nat : k.natAbs ∣ lcmUpTo M :=
    Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hpos_abs, hdist⟩)
  have hdvd_int : k ∣ (lcmUpTo M : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs]
    simpa [Int.natAbs_natCast] using hdvd_nat
  rcases hdvd_int with ⟨qL, hqL⟩
  have hqL_Q : ((lcmUpTo M : ℕ) : ℚ) / (k : ℚ) = (qL : ℚ) := by
    have hkQ : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk_ne
    rw [div_eq_iff hkQ]
    exact_mod_cast hqL.trans (mul_comm k qL)
  have hrew : ((lcmUpTo M : ℕ) : ℚ) *
      ((c : ℚ) * ((b : ℚ) ^ k - (a : ℚ) ^ k) / (k : ℚ)) =
      (qL : ℚ) * ((c : ℚ) * ((b : ℚ) ^ k - (a : ℚ) ^ k)) := by
    rw [← hqL_Q]; ring
  rw [hrew]
  by_cases hlt : m < D
  · rcases hda hlt with ⟨qa, hqa⟩
    rcases hdb hlt with ⟨qb, hqb⟩
    refine ⟨qL * (qb - qa), ?_⟩
    have hk_eq : k = -((D - m : ℕ) : ℤ) := by dsimp only [k]; omega
    rw [hk_eq, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have haQ : (a : ℚ) ^ (D - m) ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.mpr ha)
    have hbQ : (b : ℚ) ^ (D - m) ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.mpr hb)
    have hca : (c : ℚ) * ((a : ℚ) ^ (D - m))⁻¹ = (qa : ℚ) := by
      have : (c : ℚ) = (a : ℚ) ^ (D - m) * (qa : ℚ) := by exact_mod_cast hqa
      rw [this]; field_simp [haQ]
    have hcb : (c : ℚ) * ((b : ℚ) ^ (D - m))⁻¹ = (qb : ℚ) := by
      have : (c : ℚ) = (b : ℚ) ^ (D - m) * (qb : ℚ) := by exact_mod_cast hqb
      rw [this]; field_simp [hbQ]
    rw [mul_sub, hcb, hca]; push_cast; ring
  · have hge : D ≤ m := by omega
    refine ⟨qL * (c * (b ^ (m - D) - a ^ (m - D))), ?_⟩
    have hk_eq : k = ((m - D : ℕ) : ℤ) := by dsimp only [k]; omega
    rw [hk_eq, zpow_natCast, zpow_natCast]
    push_cast; ring

/-- **Universal Integrality of `lcmUpTo(300 n) * ratP1 j n`** for ALL `n ≥ 1`, `j : Fin 4`. -/
private theorem lcmUpTo_mul_ratP1_int (j : Fin 4) (n : ℕ) :
    ∃ z : ℤ, ((lcmUpTo (300 * n) : ℕ) : ℚ) * ratP1 j n = (z : ℚ) := by
  unfold ratP1
  rw [Finset.mul_sum]
  have hterm : ∀ m ∈ (Finset.range (600 * n + 1)).erase (300 * n),
      ∃ z : ℤ, ((lcmUpTo (300 * n) : ℕ) : ℚ) *
        (((polyP j n).coeff m : ℚ) *
          ((4 : ℚ) ^ ((m : ℤ) - (300 * n : ℤ)) - (3 : ℚ) ^ ((m : ℤ) - (300 * n : ℤ))) /
          (((m : ℤ) - (300 * n : ℤ) : ℤ) : ℚ)) = (z : ℚ) := by
    intro m hm
    have hm_ne : m ≠ 300 * n := (Finset.mem_erase.mp hm).1
    have hm_lt : m < 600 * n + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hm).2
    have hdist : ((m : ℤ) - ((300 * n : ℕ) : ℤ)).natAbs ≤ 300 * n := by push_cast; omega
    have hres := term_mul_lcm_int (a := 3) (b := 4) (by decide) (by decide) hm_ne hdist
      (fun hlt => dvd_coeff_of_C_dvd_comp (by decide) (le_of_lt hlt)
        (polyP_comp_dvd basePolyB0_comp_3_dvd j n))
      (fun hlt => dvd_coeff_of_C_dvd_comp (by decide) (le_of_lt hlt)
        (polyP_comp_dvd basePolyB0_comp_4_dvd j n))
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hres
  choose f hf using hterm
  refine ⟨∑ m ∈ (Finset.range (600 * n + 1)).erase (300 * n),
      if hm : m ∈ (Finset.range (600 * n + 1)).erase (300 * n) then f m hm else 0, ?_⟩
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [hm, ↓reduceDIte, hf m hm]

/-- **Universal Integrality of `lcmUpTo(300 n) * ratP2 j n`** for ALL `n ≥ 1`, `j : Fin 4`. -/
private theorem lcmUpTo_mul_ratP2_int (j : Fin 4) (n : ℕ) :
    ∃ z : ℤ, ((lcmUpTo (300 * n) : ℕ) : ℚ) * ratP2 j n = (z : ℚ) := by
  unfold ratP2
  rw [Finset.mul_sum]
  have hterm : ∀ m ∈ (Finset.range (600 * n + 1)).erase (300 * n),
      ∃ z : ℤ, ((lcmUpTo (300 * n) : ℕ) : ℚ) *
        (((polyP j n).coeff m : ℚ) *
          ((6 : ℚ) ^ ((m : ℤ) - (300 * n : ℤ)) - (4 : ℚ) ^ ((m : ℤ) - (300 * n : ℤ))) /
          (((m : ℤ) - (300 * n : ℤ) : ℤ) : ℚ)) = (z : ℚ) := by
    intro m hm
    have hm_ne : m ≠ 300 * n := (Finset.mem_erase.mp hm).1
    have hm_lt : m < 600 * n + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hm).2
    have hdist : ((m : ℤ) - ((300 * n : ℕ) : ℤ)).natAbs ≤ 300 * n := by push_cast; omega
    have hres := term_mul_lcm_int (a := 4) (b := 6) (by decide) (by decide) hm_ne hdist
      (fun hlt => dvd_coeff_of_C_dvd_comp (by decide) (le_of_lt hlt)
        (polyP_comp_dvd basePolyB0_comp_4_dvd j n))
      (fun hlt => dvd_coeff_of_C_dvd_comp (by decide) (le_of_lt hlt)
        (polyP_comp_dvd basePolyB0_comp_6_dvd j n))
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hres
  choose f hf using hterm
  refine ⟨∑ m ∈ (Finset.range (600 * n + 1)).erase (300 * n),
      if hm : m ∈ (Finset.range (600 * n + 1)).erase (300 * n) then f m hm else 0, ?_⟩
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [hm, ↓reduceDIte, hf m hm]

end Integrality

/-!
## 3. Positive-Coefficient Sign & 3-Line Elementary Saddle Bound (`r₀ = 17 / 4`)
-/

section PositiveCoeffsAndSaddle

/-- Predicate: `p ∈ ℤ[X]` has strictly positive coefficients on `0, ..., d` and vanishes above `d`. -/
private def AllPosUpTo (p : ℤ[X]) (d : ℕ) : Prop :=
  (∀ m ≤ d, 0 < p.coeff m) ∧ (∀ m, d < m → p.coeff m = 0)

private theorem allPosUpTo_one : AllPosUpTo (1 : ℤ[X]) 0 := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · have : m = 0 := by omega
    subst this; simp
  · simp [Polynomial.coeff_one, Ne.symm (Nat.ne_of_lt hm)]

private theorem allPosUpTo_mul {p q : ℤ[X]} {d₁ d₂ : ℕ}
    (hp : AllPosUpTo p d₁) (hq : AllPosUpTo q d₂) :
    AllPosUpTo (p * q) (d₁ + d₂) := by
  constructor
  · intro m hm
    rw [Polynomial.coeff_mul]
    have hnn : ∀ x ∈ Finset.antidiagonal m, 0 ≤ p.coeff x.1 * q.coeff x.2 := by
      intro x _
      have h1 : 0 ≤ p.coeff x.1 := by
        by_cases hx : x.1 ≤ d₁
        · exact le_of_lt (hp.1 x.1 hx)
        · rw [hp.2 x.1 (by omega)]
      have h2 : 0 ≤ q.coeff x.2 := by
        by_cases hx : x.2 ≤ d₂
        · exact le_of_lt (hq.1 x.2 hx)
        · rw [hq.2 x.2 (by omega)]
      exact mul_nonneg h1 h2
    set i := min m d₁
    have hi1 : i ≤ d₁ := Nat.min_le_right m d₁
    have hi2 : m - i ≤ d₂ := by dsimp only [i]; omega
    have hmem : (i, m - i) ∈ Finset.antidiagonal m := by
      rw [Finset.mem_antidiagonal]; dsimp only [i]; omega
    have hpos : 0 < p.coeff i * q.coeff (m - i) := mul_pos (hp.1 i hi1) (hq.1 (m - i) hi2)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum hnn hmem)
  · intro m hm
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    by_cases h1 : d₁ < x.1
    · rw [hp.2 x.1 h1, zero_mul]
    · rw [hq.2 x.2 (by omega), mul_zero]

private theorem allPosUpTo_pow {p : ℤ[X]} {d : ℕ} (hp : AllPosUpTo p d) (k : ℕ) :
    AllPosUpTo (p ^ k) (k * d) := by
  induction k with
  | zero => simpa using allPosUpTo_one
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact allPosUpTo_mul ih hp

private theorem allPosUpTo_X_add_C {c : ℤ} (hc : 0 < c) : AllPosUpTo (X + C c) 1 := by
  constructor
  · intro m hm
    rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    interval_cases m
    · simp [hc]
    · simp
  · intro m hm
    rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    simp [show 1 ≠ m by omega, show m ≠ 0 by omega]

private theorem allPosUpTo_quad {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    AllPosUpTo (C a * X ^ 2 + C b * X + C c) 2 := by
  constructor
  · intro m hm
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    interval_cases m
    · simp [hc]
    · simp [hb]
    · simp [ha]
  · intro m hm
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    simp [show m ≠ 2 by omega, show 1 ≠ m by omega, show m ≠ 0 by omega]

/-- Sign-flipped positive-coefficient partner of `B₀(z)`. -/
private noncomputable def posPolyB0 : ℤ[X] :=
  (X + C 3) ^ 68 * (X + C 4) ^ 104 * (X + C 6) ^ 77 * (X + C 5) ^ 22 *
    (X ^ 2 + C 9 * X + C 19) ^ 4 * (C 4 * X ^ 2 + C 35 * X + C 72) ^ 5 *
    (C 2 * X ^ 2 + C 17 * X + C 34) ^ 5

private noncomputable def posShiftPoly : Fin 4 → ℤ[X]
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => X + C 3
  | ⟨2, _⟩ => X + C 4
  | ⟨3, _⟩ => (X + C 3) * (X + C 4)

private def shiftDeg : Fin 4 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2

private noncomputable def posPolyP (j : Fin 4) (n : ℕ) : ℤ[X] :=
  posShiftPoly j * (posPolyB0 ^ 2) ^ n

private theorem allPosUpTo_posPolyB0 : AllPosUpTo posPolyB0 299 := by
  have h1 := allPosUpTo_pow (allPosUpTo_X_add_C (by decide : (0 : ℤ) < 3)) 68
  have h2 := allPosUpTo_pow (allPosUpTo_X_add_C (by decide : (0 : ℤ) < 4)) 104
  have h3 := allPosUpTo_pow (allPosUpTo_X_add_C (by decide : (0 : ℤ) < 6)) 77
  have h4 := allPosUpTo_pow (allPosUpTo_X_add_C (by decide : (0 : ℤ) < 5)) 22
  have h5 : AllPosUpTo ((X ^ 2 + C 9 * X + C 19) ^ 4) (4 * 2) := by
    have hq := allPosUpTo_quad (a := 1) (b := 9) (c := 19) (by decide) (by decide) (by decide)
    simpa using allPosUpTo_pow hq 4
  have h6 := allPosUpTo_pow (allPosUpTo_quad (a := 4) (b := 35) (c := 72)
    (by decide) (by decide) (by decide)) 5
  have h7 := allPosUpTo_pow (allPosUpTo_quad (a := 2) (b := 17) (c := 34)
    (by decide) (by decide) (by decide)) 5
  have htot := allPosUpTo_mul (allPosUpTo_mul (allPosUpTo_mul (allPosUpTo_mul
    (allPosUpTo_mul (allPosUpTo_mul h1 h2) h3) h4) h5) h6) h7
  exact htot

private theorem allPosUpTo_posShiftPoly (j : Fin 4) :
    AllPosUpTo (posShiftPoly j) (shiftDeg j) := by
  fin_cases j
  · exact allPosUpTo_one
  · exact allPosUpTo_X_add_C (by decide)
  · exact allPosUpTo_X_add_C (by decide)
  · exact allPosUpTo_mul (allPosUpTo_X_add_C (by decide)) (allPosUpTo_X_add_C (by decide))

private theorem allPosUpTo_posPolyP (j : Fin 4) (n : ℕ) :
    AllPosUpTo (posPolyP j n) (shiftDeg j + 598 * n) := by
  have hB : AllPosUpTo (posPolyB0 ^ 2) 598 := allPosUpTo_pow allPosUpTo_posPolyB0 2
  have hBn : AllPosUpTo ((posPolyB0 ^ 2) ^ n) (598 * n) := by
    simpa [Nat.mul_comm] using allPosUpTo_pow hB n
  exact allPosUpTo_mul (allPosUpTo_posShiftPoly j) hBn

private theorem basePolyB0_comp_neg_X :
    basePolyB0.comp (-X) = -posPolyB0 := by
  have c1 : facF1.comp (-X) = -(X + C 3) := by
    simp [facF1, Polynomial.sub_comp]; ring
  have c2 : facF2.comp (-X) = -(X + C 4) := by
    simp [facF2, Polynomial.sub_comp]; ring
  have c3 : facF3.comp (-X) = -(X + C 6) := by
    simp [facF3, Polynomial.sub_comp]; ring
  have c4 : facF4.comp (-X) = -(X + C 5) := by
    simp [facF4, Polynomial.sub_comp]; ring
  have c5 : facF5.comp (-X) = X ^ 2 + C 9 * X + C 19 := by
    simp [facF5, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.pow_comp]
  have c6 : facF6.comp (-X) = C 4 * X ^ 2 + C 35 * X + C 72 := by
    simp [facF6, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.pow_comp]
  have c7 : facF7.comp (-X) = C 2 * X ^ 2 + C 17 * X + C 34 := by
    simp [facF7, Polynomial.add_comp, Polynomial.sub_comp, Polynomial.mul_comp,
      Polynomial.pow_comp]
  have e1 : (-(X + C (3 : ℤ))) ^ 68 = (X + C 3) ^ 68 := (by decide : Even 68).neg_pow _
  have e2 : (-(X + C (4 : ℤ))) ^ 104 = (X + C 4) ^ 104 := (by decide : Even 104).neg_pow _
  have e3 : (-(X + C (6 : ℤ))) ^ 77 = -((X + C 6) ^ 77) := (by decide : Odd 77).neg_pow _
  have e4 : (-(X + C (5 : ℤ))) ^ 22 = (X + C 5) ^ 22 := (by decide : Even 22).neg_pow _
  simp only [basePolyB0, posPolyB0, Polynomial.mul_comp, Polynomial.pow_comp,
    c1, c2, c3, c4, c5, c6, c7, e1, e2, e3, e4, mul_neg, neg_mul]

private theorem shiftPoly_comp_neg_X (j : Fin 4) :
    (shiftPoly j).comp (-X) = (-1 : ℤ[X]) ^ shiftDeg j * posShiftPoly j := by
  fin_cases j <;> simp [shiftPoly, posShiftPoly, shiftDeg, Polynomial.sub_comp,
    Polynomial.mul_comp] <;> ring

private theorem polyP_comp_neg_X (j : Fin 4) (n : ℕ) :
    (polyP j n).comp (-X) = (-1 : ℤ[X]) ^ shiftDeg j * posPolyP j n := by
  have hB : basePolyB.comp (-X) = posPolyB0 ^ 2 := by
    simp [basePolyB, Polynomial.pow_comp, basePolyB0_comp_neg_X]
  simp only [polyP, posPolyP, Polynomial.mul_comp, Polynomial.pow_comp,
    shiftPoly_comp_neg_X, hB, mul_assoc]

/-- Exact sign and strict positivity of `coeffQ j n` for ALL `n ≥ 1`, `j : Fin 4`. -/
private theorem coeffQ_eq_sign_mul_pos (j : Fin 4) (n : ℕ) :
    coeffQ j n = (-1 : ℤ) ^ shiftDeg j * (posPolyP j n).coeff (300 * n) := by
  have hcomp := congrArg (fun f => f.coeff (300 * n)) (polyP_comp_neg_X j n)
  have hlhs : ((polyP j n).comp (-X)).coeff (300 * n) = (polyP j n).coeff (300 * n) := by
    have h1 : (-X : ℤ[X]) = C (-1 : ℤ) * X := by simp
    rw [h1, coeff_comp_C_mul_X]
    have hev : (-1 : ℤ) ^ (300 * n) = 1 := by
      rw [show 300 * n = 2 * (150 * n) by omega, pow_mul]; norm_num
    rw [hev, mul_one]
  have hrhs : ((-1 : ℤ[X]) ^ shiftDeg j * posPolyP j n).coeff (300 * n) =
      (-1 : ℤ) ^ shiftDeg j * (posPolyP j n).coeff (300 * n) := by
    rw [show (-1 : ℤ[X]) ^ shiftDeg j = C ((-1 : ℤ) ^ shiftDeg j) by simp, Polynomial.coeff_C_mul]
  rw [hlhs, hrhs] at hcomp
  exact hcomp

private theorem posPolyP_coeff_300n_pos (j : Fin 4) (n : ℕ) :
    0 < (posPolyP j n).coeff (300 * n) :=
  (allPosUpTo_posPolyP j n).1 (300 * n) (by omega)

/-- Exact signs of `q_n^{(j)}` across the 4 quadrant shifts: `+, -, -, +`. -/
private theorem coeffQ_sign_0 (n : ℕ) : 0 < coeffQ ⟨0, by decide⟩ n := by
  rw [coeffQ_eq_sign_mul_pos]; simpa [shiftDeg] using posPolyP_coeff_300n_pos ⟨0, by decide⟩ n
private theorem coeffQ_sign_1 (n : ℕ) : coeffQ ⟨1, by decide⟩ n < 0 := by
  rw [coeffQ_eq_sign_mul_pos]
  have h := posPolyP_coeff_300n_pos ⟨1, by decide⟩ n
  simp only [shiftDeg, pow_one, neg_mul, one_mul]; linarith
private theorem coeffQ_sign_2 (n : ℕ) : coeffQ ⟨2, by decide⟩ n < 0 := by
  rw [coeffQ_eq_sign_mul_pos]
  have h := posPolyP_coeff_300n_pos ⟨2, by decide⟩ n
  simp only [shiftDeg, pow_one, neg_mul, one_mul]; linarith
private theorem coeffQ_sign_3 (n : ℕ) : 0 < coeffQ ⟨3, by decide⟩ n := by
  rw [coeffQ_eq_sign_mul_pos]
  have h := posPolyP_coeff_300n_pos ⟨3, by decide⟩ n
  simp only [shiftDeg]; norm_num; exact h

/-- Real evaluation of `posPolyB0` at `r = 17/4`. -/
private theorem aeval_posPolyB0 (r : ℝ) :
    Polynomial.aeval r posPolyB0 =
      (r + 3) ^ 68 * (r + 4) ^ 104 * (r + 6) ^ 77 * (r + 5) ^ 22 *
        (r ^ 2 + 9 * r + 19) ^ 4 * (4 * r ^ 2 + 35 * r + 72) ^ 5 *
        (2 * r ^ 2 + 17 * r + 34) ^ 5 := by
  simp only [posPolyB0, map_mul, map_pow, map_add, aeval_X, map_ofNat]

/-- Pure-`ℕ` kernel verification of `posPolyB0(17/4) / (17/4)^150 ≤ (9133 / 500)^150`. -/
private def qSaddleLHS : ℕ :=
  29 ^ 68 * 33 ^ 104 * 41 ^ 77 * 37 ^ 22 * 1205 ^ 4 * 293 ^ 5 * 1139 ^ 5 * 500 ^ 150

private def qSaddleRHS : ℕ :=
  9133 ^ 150 * 17 ^ 150 * 4 ^ 121 * 16 ^ 4 * 8 ^ 5

private theorem qSaddle_nat_le : qSaddleLHS ≤ qSaddleRHS :=
  Nat.le_of_ble_eq_true rfl

private theorem posPolyB0_at_17_4_le :
    Polynomial.aeval ((17 : ℝ) / 4) posPolyB0 / ((17 : ℝ) / 4) ^ 150 ≤
      ((9133 : ℝ) / 500) ^ 150 := by
  rw [aeval_posPolyB0]
  have h1 : (17 : ℝ) / 4 + 3 = 29 / 4 := by norm_num
  have h2 : (17 : ℝ) / 4 + 4 = 33 / 4 := by norm_num
  have h3 : (17 : ℝ) / 4 + 6 = 41 / 4 := by norm_num
  have h4 : (17 : ℝ) / 4 + 5 = 37 / 4 := by norm_num
  have h5 : ((17 : ℝ) / 4) ^ 2 + 9 * (17 / 4) + 19 = 1205 / 16 := by norm_num
  have h6 : 4 * ((17 : ℝ) / 4) ^ 2 + 35 * (17 / 4) + 72 = 293 := by norm_num
  have h7 : 2 * ((17 : ℝ) / 4) ^ 2 + 17 * (17 / 4) + 34 = 1139 / 8 := by norm_num
  rw [h1, h2, h3, h4, h5, h6, h7]
  have hnatR : (qSaddleLHS : ℝ) ≤ (qSaddleRHS : ℝ) := Nat.cast_le.mpr qSaddle_nat_le
  simp only [qSaddleLHS, qSaddleRHS, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnatR
  have h4pow : (4 : ℝ) ^ 68 * (4 : ℝ) ^ 104 * (4 : ℝ) ^ 77 * (4 : ℝ) ^ 22 =
      (4 : ℝ) ^ 150 * (4 : ℝ) ^ 121 := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
  have hpos_den : (0 : ℝ) < (17 : ℝ) ^ 150 * (4 : ℝ) ^ 121 * (16 : ℝ) ^ 4 * (8 : ℝ) ^ 5 := by
    positivity
  have hpos_500 : (0 : ℝ) < (500 : ℝ) ^ 150 := by positivity
  rw [div_pow, div_pow, div_pow, div_pow, div_pow, div_pow, div_pow, div_pow]
  have hlhs_eq :
      (29 : ℝ) ^ 68 / 4 ^ 68 * (33 ^ 104 / 4 ^ 104) * (41 ^ 77 / 4 ^ 77) * (37 ^ 22 / 4 ^ 22) *
        (1205 ^ 4 / 16 ^ 4) * 293 ^ 5 * (1139 ^ 5 / 8 ^ 5) / (17 ^ 150 / 4 ^ 150) =
      ((29 : ℝ) ^ 68 * 33 ^ 104 * 41 ^ 77 * 37 ^ 22 * 1205 ^ 4 * 293 ^ 5 * 1139 ^ 5) /
        ((17 : ℝ) ^ 150 * 4 ^ 121 * 16 ^ 4 * 8 ^ 5) := by
    have h4_150 : (4 : ℝ) ^ 150 ≠ 0 := by positivity
    have h17_150 : (17 : ℝ) ^ 150 ≠ 0 := by positivity
    have h4_121 : (4 : ℝ) ^ 121 ≠ 0 := by positivity
    have h16_4 : (16 : ℝ) ^ 4 ≠ 0 := by positivity
    have h8_5 : (8 : ℝ) ^ 5 ≠ 0 := by positivity
    have h4_68 : (4 : ℝ) ^ 68 ≠ 0 := by positivity
    have h4_104 : (4 : ℝ) ^ 104 ≠ 0 := by positivity
    have h4_77 : (4 : ℝ) ^ 77 ≠ 0 := by positivity
    have h4_22 : (4 : ℝ) ^ 22 ≠ 0 := by positivity
    generalize (29 : ℝ) ^ 68 = n1, (33 : ℝ) ^ 104 = n2, (41 : ℝ) ^ 77 = n3, (37 : ℝ) ^ 22 = n4,
      (1205 : ℝ) ^ 4 = n5, (293 : ℝ) ^ 5 = n6, (1139 : ℝ) ^ 5 = n7
    generalize (17 : ℝ) ^ 150 = d17, (16 : ℝ) ^ 4 = d16, (8 : ℝ) ^ 5 = d8 at *
    generalize (4 : ℝ) ^ 68 = c1, (4 : ℝ) ^ 104 = c2, (4 : ℝ) ^ 77 = c3, (4 : ℝ) ^ 22 = c4,
      (4 : ℝ) ^ 150 = c150, (4 : ℝ) ^ 121 = c121 at h4pow h4_150 h4_121 h4_68 h4_104 h4_77 h4_22 ⊢
    field_simp
    calc n1 * n2 * n3 * n4 * n5 * n6 * n7 * c150 * c121
        = n1 * n2 * n3 * n4 * n5 * n6 * n7 * (c150 * c121) := by ring
      _ = n1 * n2 * n3 * n4 * n5 * n6 * n7 * (c1 * c2 * c3 * c4) := by rw [← h4pow]
      _ = n1 * c1 * n2 * c2 * n3 * c3 * n4 * c4 * n5 * n6 * n7 := by ring
  rw [hlhs_eq, div_le_div_iff₀ hpos_den hpos_500]
  linarith

/-- **3-Line Elementary Real Saddle Bound on `|q_n^{(j)}|`** (zero complex analysis!):
for ALL `n ≥ 1` and `j : Fin 4`, `|(coeffQ j n : ℝ)| ≤ 60 * ((9133 / 500) ^ 150) ^ (2 * n)`. -/
private theorem abs_coeffQ_le (j : Fin 4) {n : ℕ} (hn : 1 ≤ n) :
    |(coeffQ j n : ℝ)| ≤ 60 * (((9133 : ℝ) / 500) ^ 150) ^ (2 * n) := by
  have habs : |(coeffQ j n : ℝ)| = ((posPolyP j n).coeff (300 * n) : ℝ) := by
    rw [coeffQ_eq_sign_mul_pos]
    push_cast
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Int.cast_pos.mpr (posPolyP_coeff_300n_pos j n))]
  rw [habs]
  set r : ℝ := 17 / 4
  have hr_pos : 0 < r := by dsimp only [r]; norm_num
  have hdeg : (posPolyP j n).natDegree < 600 * n + 1 := by
    have hle : (posPolyP j n).natDegree ≤ shiftDeg j + 598 * n :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => (allPosUpTo_posPolyP j n).2 m hm
    have hs : shiftDeg j ≤ 2 := by fin_cases j <;> decide
    omega
  have hsingle : ((posPolyP j n).coeff (300 * n) : ℝ) * r ^ (300 * n) ≤
      Polynomial.aeval r (posPolyP j n) := by
    rw [Polynomial.aeval_eq_sum_range' hdeg]
    have hnn : ∀ m ∈ Finset.range (600 * n + 1),
        0 ≤ ((posPolyP j n).coeff m : ℝ) * r ^ m := by
      intro m _
      have hc : 0 ≤ ((posPolyP j n).coeff m : ℝ) := by
        by_cases hm : m ≤ shiftDeg j + 598 * n
        · exact le_of_lt (Int.cast_pos.mpr ((allPosUpTo_posPolyP j n).1 m hm))
        · rw [(allPosUpTo_posPolyP j n).2 m (by omega)]; simp
      exact mul_nonneg hc (pow_nonneg hr_pos.le m)
    have hmem : 300 * n ∈ Finset.range (600 * n + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum hnn hmem
    simpa [Algebra.smul_def] using hle
  have hsh : Polynomial.aeval r (posShiftPoly j) ≤ 60 := by
    fin_cases j <;> simp [posShiftPoly, r, map_ofNat] <;> norm_num
  have hsh_nn : 0 ≤ Polynomial.aeval r (posShiftPoly j) := by
    fin_cases j <;> simp [posShiftPoly, r, map_ofNat] <;> norm_num
  have hB0_nn : 0 ≤ Polynomial.aeval r posPolyB0 := by
    rw [aeval_posPolyB0]; dsimp only [r]; positivity
  have hdiv : ((posPolyP j n).coeff (300 * n) : ℝ) ≤
      Polynomial.aeval r (posShiftPoly j) *
        (Polynomial.aeval r posPolyB0 / r ^ 150) ^ (2 * n) := by
    have hrpow : (r ^ 150) ^ (2 * n) = r ^ (300 * n) := by
      rw [← pow_mul]; congr 1; omega
    have haev : Polynomial.aeval r (posPolyP j n) =
        Polynomial.aeval r (posShiftPoly j) * (Polynomial.aeval r posPolyB0) ^ (2 * n) := by
      simp only [posPolyP, map_mul, map_pow, ← pow_mul]
    rw [div_pow, hrpow, mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith [hsingle, haev]
  have hpow := pow_le_pow_left₀ (by positivity) posPolyB0_at_17_4_le (2 * n)
  exact le_trans hdiv (mul_le_mul hsh hpow (by positivity) (by norm_num))

end PositiveCoeffsAndSaddle

/-!
## 4. Strict Concavity on All 9 Lobes & Pure-`ℕ` Rational Tangent-Bracket Bound on `|B₀(z)| / z^150`
-/

section NineLobeConcavity

/-- Logarithmic derivative `g'(z) = B₀'(z) / B₀(z) - 150 / z`. -/
private noncomputable def logDerivB0 (z : ℝ) : ℝ :=
  68 / (z - 3) + 104 / (z - 4) + 77 / (z - 6) + 22 / (z - 5) +
    4 * (2 * z - 9) / (z ^ 2 - 9 * z + 19) +
    5 * (8 * z - 35) / (4 * z ^ 2 - 35 * z + 72) +
    5 * (4 * z - 17) / (2 * z ^ 2 - 17 * z + 34) - 150 / z

/-- Second logarithmic derivative `g''(z)`. -/
private noncomputable def logDeriv2B0 (z : ℝ) : ℝ :=
  -(68 / (z - 3) ^ 2) - 104 / (z - 4) ^ 2 - 77 / (z - 6) ^ 2 - 22 / (z - 5) ^ 2 +
    4 * (2 * (z ^ 2 - 9 * z + 19) - (2 * z - 9) ^ 2) / (z ^ 2 - 9 * z + 19) ^ 2 +
    5 * (8 * (4 * z ^ 2 - 35 * z + 72) - (8 * z - 35) ^ 2) / (4 * z ^ 2 - 35 * z + 72) ^ 2 +
    5 * (4 * (2 * z ^ 2 - 17 * z + 34) - (4 * z - 17) ^ 2) / (2 * z ^ 2 - 17 * z + 34) ^ 2 +
    150 / z ^ 2

private theorem hasDerivAt_log_abs_comp {f : ℝ → ℝ} {f' z : ℝ}
    (hf : HasDerivAt f f' z) (hne : f z ≠ 0) :
    HasDerivAt (fun x => Real.log |f x|) (f' / f z) z := by
  have h1 := (Real.hasDerivAt_log hne).comp z hf
  have h2 : (Real.log ∘ f) = (fun x => Real.log |f x|) := by
    ext x; exact (Real.log_abs (f x)).symm
  rw [h2] at h1
  simpa [div_eq_mul_inv, mul_comm] using h1

private theorem hasDerivAt_log_B0_over_z150 {z : ℝ} (hz : 0 < z)
    (h1 : z - 3 ≠ 0) (h2 : z - 4 ≠ 0) (h3 : z - 6 ≠ 0) (h4 : z - 5 ≠ 0)
    (h5 : z ^ 2 - 9 * z + 19 ≠ 0) (h6 : 4 * z ^ 2 - 35 * z + 72 ≠ 0)
    (h7 : 2 * z ^ 2 - 17 * z + 34 ≠ 0) :
    HasDerivAt (fun x => Real.log (|evalB0 x| / x ^ 150)) (logDerivB0 z) z := by
  -- Use logarithmic expansion valid on a neighborhood of `z` where all 7 factors & `x` are nonzero.
  have hq5 : HasDerivAt (fun x : ℝ => x ^ 2 - 9 * x + 19) (2 * z - 9) z := by
    have := (((hasDerivAt_pow 2 z).sub ((hasDerivAt_id z).const_mul 9)).add_const 19)
    simpa [mul_one] using this
  have hq6 : HasDerivAt (fun x : ℝ => 4 * x ^ 2 - 35 * x + 72) (8 * z - 35) z := by
    have h := ((((hasDerivAt_pow 2 z).const_mul 4).sub ((hasDerivAt_id z).const_mul 35)).add_const 72)
    convert h using 1
    · ext x; simp
    · norm_num; ring
  have hq7 : HasDerivAt (fun x : ℝ => 2 * x ^ 2 - 17 * x + 34) (4 * z - 17) z := by
    have h := ((((hasDerivAt_pow 2 z).const_mul 2).sub ((hasDerivAt_id z).const_mul 17)).add_const 34)
    convert h using 1
    · ext x; simp
    · norm_num; ring
  have hd1 := (hasDerivAt_log_abs_comp ((hasDerivAt_id z).sub_const 3) h1).const_mul 68
  have hd2 := (hasDerivAt_log_abs_comp ((hasDerivAt_id z).sub_const 4) h2).const_mul 104
  have hd3 := (hasDerivAt_log_abs_comp ((hasDerivAt_id z).sub_const 6) h3).const_mul 77
  have hd4 := (hasDerivAt_log_abs_comp ((hasDerivAt_id z).sub_const 5) h4).const_mul 22
  have hd5 := (hasDerivAt_log_abs_comp hq5 h5).const_mul 4
  have hd6 := (hasDerivAt_log_abs_comp hq6 h6).const_mul 5
  have hd7 := (hasDerivAt_log_abs_comp hq7 h7).const_mul 5
  have hdz := (Real.hasDerivAt_log (ne_of_gt hz)).const_mul 150
  have hsum := ((((((hd1.add hd2).add hd3).add hd4).add hd5).add hd6).add hd7).sub hdz
  simp only [id_eq] at hsum
  have hval : 68 * (1 / (z - 3)) + 104 * (1 / (z - 4)) + 77 * (1 / (z - 6)) +
      22 * (1 / (z - 5)) + 4 * ((2 * z - 9) / (z ^ 2 - 9 * z + 19)) +
      5 * ((8 * z - 35) / (4 * z ^ 2 - 35 * z + 72)) +
      5 * ((4 * z - 17) / (2 * z ^ 2 - 17 * z + 34)) - 150 * z⁻¹ = logDerivB0 z := by
    unfold logDerivB0; ring
  rw [hval] at hsum
  refine hsum.congr_of_eventuallyEq ?_
  have hev_pos : ∀ᶠ x in nhds z, 0 < x := IsOpen.eventually_mem isOpen_Ioi hz
  have hev1 : ∀ᶠ x in nhds z, x - 3 ≠ 0 :=
    (continuous_id.sub continuous_const).continuousAt.eventually_ne h1
  have hev2 : ∀ᶠ x in nhds z, x - 4 ≠ 0 :=
    (continuous_id.sub continuous_const).continuousAt.eventually_ne h2
  have hev3 : ∀ᶠ x in nhds z, x - 6 ≠ 0 :=
    (continuous_id.sub continuous_const).continuousAt.eventually_ne h3
  have hev4 : ∀ᶠ x in nhds z, x - 5 ≠ 0 :=
    (continuous_id.sub continuous_const).continuousAt.eventually_ne h4
  have hev5 : ∀ᶠ x in nhds z, x ^ 2 - 9 * x + 19 ≠ 0 :=
    (((continuous_pow 2).sub (continuous_const.mul continuous_id)).add continuous_const).continuousAt.eventually_ne h5
  have hev6 : ∀ᶠ x in nhds z, 4 * x ^ 2 - 35 * x + 72 ≠ 0 :=
    (((continuous_const.mul (continuous_pow 2)).sub (continuous_const.mul continuous_id)).add continuous_const).continuousAt.eventually_ne h6
  have hev7 : ∀ᶠ x in nhds z, 2 * x ^ 2 - 17 * x + 34 ≠ 0 :=
    (((continuous_const.mul (continuous_pow 2)).sub (continuous_const.mul continuous_id)).add continuous_const).continuousAt.eventually_ne h7
  filter_upwards [hev_pos, hev1, hev2, hev3, hev4, hev5, hev6, hev7] with x hx hx1 hx2 hx3 hx4 hx5 hx6 hx7
  have ha1 : |x - 3| ≠ 0 := abs_ne_zero.mpr hx1
  have ha2 : |x - 4| ≠ 0 := abs_ne_zero.mpr hx2
  have ha3 : |x - 6| ≠ 0 := abs_ne_zero.mpr hx3
  have ha4 : |x - 5| ≠ 0 := abs_ne_zero.mpr hx4
  have ha5 : |x ^ 2 - 9 * x + 19| ≠ 0 := abs_ne_zero.mpr hx5
  have ha6 : |4 * x ^ 2 - 35 * x + 72| ≠ 0 := abs_ne_zero.mpr hx6
  have ha7 : |2 * x ^ 2 - 17 * x + 34| ≠ 0 := abs_ne_zero.mpr hx7
  have hB_ne : |evalB0 x| ≠ 0 := by
    unfold evalB0
    simp only [abs_mul, abs_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ ha1) (pow_ne_zero _ ha2)) (pow_ne_zero _ ha3)) (pow_ne_zero _ ha4))
      (pow_ne_zero _ ha5)) (pow_ne_zero _ ha6)) (pow_ne_zero _ ha7)
  rw [Real.log_div hB_ne (pow_ne_zero 150 (ne_of_gt hx)), Real.log_pow]
  unfold evalB0
  simp only [abs_mul, abs_pow]
  rw [Real.log_mul (by positivity) (pow_ne_zero _ ha7),
      Real.log_mul (by positivity) (pow_ne_zero _ ha6),
      Real.log_mul (by positivity) (pow_ne_zero _ ha5),
      Real.log_mul (by positivity) (pow_ne_zero _ ha4),
      Real.log_mul (by positivity) (pow_ne_zero _ ha3),
      Real.log_mul (pow_ne_zero _ ha1) (pow_ne_zero _ ha2),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_pow, Real.log_pow]
  simp only [Pi.add_apply, Pi.sub_apply]
  push_cast; ring

private theorem hasDerivAt_logDerivB0 {z : ℝ} (hz : z ≠ 0)
    (h1 : z - 3 ≠ 0) (h2 : z - 4 ≠ 0) (h3 : z - 6 ≠ 0) (h4 : z - 5 ≠ 0)
    (h5 : z ^ 2 - 9 * z + 19 ≠ 0) (h6 : 4 * z ^ 2 - 35 * z + 72 ≠ 0)
    (h7 : 2 * z ^ 2 - 17 * z + 34 ≠ 0) :
    HasDerivAt logDerivB0 (logDeriv2B0 z) z := by
  have hd_lin : ∀ (c a : ℝ), z - a ≠ 0 →
      HasDerivAt (fun x : ℝ => c / (x - a)) (-(c / (z - a) ^ 2)) z := by
    intro c a hne
    have h := (hasDerivAt_const z c).div ((hasDerivAt_id z).sub_const a) hne
    convert h using 1
    · ext x; simp
    · simp; ring
  have hd_q : ∀ (k A B C : ℝ), A * z ^ 2 + B * z + C ≠ 0 →
      HasDerivAt (fun x : ℝ => k * (2 * A * x + B) / (A * x ^ 2 + B * x + C))
        (k * (2 * A * (A * z ^ 2 + B * z + C) - (2 * A * z + B) ^ 2) /
          (A * z ^ 2 + B * z + C) ^ 2) z := by
    intro k A B C hne
    have hnum : HasDerivAt (fun x : ℝ => k * (2 * A * x + B)) (k * (2 * A)) z := by
      have h := (((hasDerivAt_id z).const_mul (2 * A)).add_const B).const_mul k
      convert h using 1
      · ext x; simp
      · ring
    have hden : HasDerivAt (fun x : ℝ => A * x ^ 2 + B * x + C) (2 * A * z + B) z := by
      have h := ((((hasDerivAt_pow 2 z).const_mul A).add ((hasDerivAt_id z).const_mul B)).add_const C)
      convert h using 1
      · ext x; simp
      · norm_num; ring
    have h := hnum.div hden hne
    convert h using 1; ring
  have d1 := hd_lin 68 3 h1
  have d2 := hd_lin 104 4 h2
  have d3 := hd_lin 77 6 h3
  have d4 := hd_lin 22 5 h4
  have d5 : HasDerivAt (fun x : ℝ => 4 * (2 * x - 9) / (x ^ 2 - 9 * x + 19))
      (4 * (2 * (z ^ 2 - 9 * z + 19) - (2 * z - 9) ^ 2) / (z ^ 2 - 9 * z + 19) ^ 2) z := by
    have h := hd_q 4 1 (-9) 19 (by convert h5 using 1; ring)
    convert h using 1 <;> [ext x; skip] <;> ring
  have d6 : HasDerivAt (fun x : ℝ => 5 * (8 * x - 35) / (4 * x ^ 2 - 35 * x + 72))
      (5 * (8 * (4 * z ^ 2 - 35 * z + 72) - (8 * z - 35) ^ 2) /
        (4 * z ^ 2 - 35 * z + 72) ^ 2) z := by
    have h := hd_q 5 4 (-35) 72 (by convert h6 using 1; ring)
    convert h using 1 <;> [ext x; skip] <;> ring
  have d7 : HasDerivAt (fun x : ℝ => 5 * (4 * x - 17) / (2 * x ^ 2 - 17 * x + 34))
      (5 * (4 * (2 * z ^ 2 - 17 * z + 34) - (4 * z - 17) ^ 2) /
        (2 * z ^ 2 - 17 * z + 34) ^ 2) z := by
    have h := hd_q 5 2 (-17) 34 (by convert h7 using 1; ring)
    convert h using 1 <;> [ext x; skip] <;> ring
  have dz : HasDerivAt (fun x : ℝ => 150 / x) (-(150 / z ^ 2)) z := by
    have h := (hasDerivAt_const z (150 : ℝ)).div (hasDerivAt_id z) hz
    convert h using 1
    · ext x; simp
    · simp [neg_div]
  have htot := ((((((d1.add d2).add d3).add d4).add d5).add d6).add d7).sub dz
  convert htot using 1
  · ext x; unfold logDerivB0; rfl
  · unfold logDeriv2B0; ring

/-- **Universal Strict Concavity (`g''(z) < 0`)** on EVERY non-root point of `(3, 4) ∪ (4, 6)`!
Uses the pure algebraic quadratic identity `2 A q - (q')^2 = -2(A z + B/2)^2 - Δ/2 < 0`
(zero irrational roots needed!). -/
private theorem logDeriv2B0_neg {z : ℝ} (h3 : 3 < z) (h6 : z < 6) (h4 : z ≠ 4) :
    logDeriv2B0 z < 0 := by
  unfold logDeriv2B0
  have hq5 : 4 * (2 * (z ^ 2 - 9 * z + 19) - (2 * z - 9) ^ 2) / (z ^ 2 - 9 * z + 19) ^ 2 ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    nlinarith [sq_nonneg (z - 9 / 2)]
  have hq6 : 5 * (8 * (4 * z ^ 2 - 35 * z + 72) - (8 * z - 35) ^ 2) /
      (4 * z ^ 2 - 35 * z + 72) ^ 2 ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    nlinarith [sq_nonneg (4 * z - 35 / 2)]
  have hq7 : 5 * (4 * (2 * z ^ 2 - 17 * z + 34) - (4 * z - 17) ^ 2) /
      (2 * z ^ 2 - 17 * z + 34) ^ 2 ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    nlinarith [sq_nonneg (2 * z - 17 / 2)]
  have h5_nn : 0 ≤ 22 / (z - 5) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  have h3_nn : 0 ≤ 68 / (z - 3) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  have h6_nn : 0 ≤ 77 / (z - 6) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  have hdom : 150 / z ^ 2 < 68 / (z - 3) ^ 2 + 104 / (z - 4) ^ 2 + 77 / (z - 6) ^ 2 := by
    by_cases hlt4 : z < 4
    · have hz2 : (9 : ℝ) < z ^ 2 := by nlinarith
      have h150 : 150 / z ^ 2 < 17 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
      have hsq1 : (z - 3) ^ 2 < 1 := by nlinarith
      have h68 : (68 : ℝ) < 68 / (z - 3) ^ 2 := by
        rw [lt_div_iff₀ (by positivity)]; nlinarith
      have h4_nn : 0 ≤ 104 / (z - 4) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
      linarith
    · have hgt4 : 4 < z := lt_of_le_of_ne (le_of_not_gt hlt4) (Ne.symm h4)
      have hz2 : (16 : ℝ) < z ^ 2 := by nlinarith
      have h150 : 150 / z ^ 2 < 10 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
      have hsq2 : (z - 4) ^ 2 < 4 := by nlinarith
      have h104 : (26 : ℝ) < 104 / (z - 4) ^ 2 := by
        rw [lt_div_iff₀ (by positivity)]; nlinarith
      linarith
  linarith

/-- **Single-Lobe Concavity Tangent-Bracket Lemma**: on any root-free open subinterval `(a, b)`
inside `(3, 4)` or `(4, 6)`, one rational bracket `a < u < v < b` with `g'(u) > 0, g'(v) < 0`
certifies `|B₀(z)| / z^150 ≤ (|B₀(u)| / u^150) / (1 - g'(u) * (v - u))` for ALL `z ∈ (a, b)`. -/
private theorem lobe_bound_of_concave {a b u v M : ℝ}
    (ha3 : 3 ≤ a) (hb6 : b ≤ 6) (hno4 : ∀ z, a < z → z < b → z ≠ 4)
    (hu_lo : a < u) (huv : u < v) (hv_hi : v < b)
    (hno5 : ∀ z, a < z → z < b → z - 5 ≠ 0)
    (hnoF5 : ∀ z, a < z → z < b → z ^ 2 - 9 * z + 19 ≠ 0)
    (hnoF6 : ∀ z, a < z → z < b → 4 * z ^ 2 - 35 * z + 72 ≠ 0)
    (hnoF7 : ∀ z, a < z → z < b → 2 * z ^ 2 - 17 * z + 34 ≠ 0)
    (hgpu : 0 < logDerivB0 u) (hgpv : logDerivB0 v < 0)
    (ht : logDerivB0 u * (v - u) < 1)
    (hM : |evalB0 u| / u ^ 150 / (1 - logDerivB0 u * (v - u)) ≤ M) :
    ∀ z, a < z → z < b → |evalB0 z| / z ^ 150 ≤ M := by
  let g : ℝ → ℝ := fun x => Real.log (|evalB0 x| / x ^ 150)
  have hg_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt g (logDerivB0 x) x := by
    intro x hx
    have hx3 : 3 < x := lt_of_le_of_lt ha3 hx.1
    have hx6 : x < 6 := lt_of_lt_of_le hx.2 hb6
    exact hasDerivAt_log_B0_over_z150 (by linarith) (by linarith)
      (sub_ne_zero.mpr (hno4 x hx.1 hx.2)) (by linarith) (hno5 x hx.1 hx.2)
      (hnoF5 x hx.1 hx.2) (hnoF6 x hx.1 hx.2) (hnoF7 x hx.1 hx.2)
  have hgp_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt logDerivB0 (logDeriv2B0 x) x := by
    intro x hx
    have hx3 : 3 < x := lt_of_le_of_lt ha3 hx.1
    have hx6 : x < 6 := lt_of_lt_of_le hx.2 hb6
    exact hasDerivAt_logDerivB0 (by linarith) (by linarith)
      (sub_ne_zero.mpr (hno4 x hx.1 hx.2)) (by linarith) (hno5 x hx.1 hx.2)
      (hnoF5 x hx.1 hx.2) (hnoF6 x hx.1 hx.2) (hnoF7 x hx.1 hx.2)
  have hgp_anti : StrictAntiOn logDerivB0 (Set.Ioo a b) :=
    strictAntiOn_of_deriv_neg (convex_Ioo a b)
      (fun x hx => (hgp_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Ioo] at hx
        rw [(hgp_deriv x hx).deriv]
        exact logDeriv2B0_neg (lt_of_le_of_lt ha3 hx.1) (lt_of_lt_of_le hx.2 hb6)
          (hno4 x hx.1 hx.2))
  have hg_le : ∀ z, a < z → z < b → g z ≤ g u + logDerivB0 u * (v - u) := by
    intro z hza hzb
    have hu_mem : u ∈ Set.Ioo a b := ⟨hu_lo, lt_trans huv hv_hi⟩
    have hv_mem : v ∈ Set.Ioo a b := ⟨lt_trans hu_lo huv, hv_hi⟩
    have hzu_le : ∀ w, u < w → w < b → w ≤ v → g w ≤ g u + logDerivB0 u * (v - u) := by
      intro w huw hwb hwv
      have hsub : Set.Icc u w ⊆ Set.Ioo a b := fun x hx =>
        ⟨lt_of_lt_of_le hu_lo hx.1, lt_of_le_of_lt hx.2 hwb⟩
      have hcont : ContinuousOn g (Set.Icc u w) :=
        fun x hx => (hg_deriv x (hsub hx)).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Set.Ioo u w, HasDerivAt g (logDerivB0 x) x :=
        fun x hx => hg_deriv x (hsub (Set.Ioo_subset_Icc_self hx))
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g logDerivB0 huw hcont hdiff
      have hgp_c : logDerivB0 c ≤ logDerivB0 u :=
        le_of_lt (hgp_anti hu_mem (hsub (Set.Ioo_subset_Icc_self hc)) hc.1)
      have hdiff_eq : g w - g u = logDerivB0 c * (w - u) := by
        have hne : w - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt huw)
        field_simp [hne] at hslope; linarith
      have hwu_pos : 0 < w - u := sub_pos.mpr huw
      nlinarith
    by_cases h1 : z < u
    · have hsub : Set.Icc z u ⊆ Set.Ioo a b := fun x hx =>
        ⟨lt_of_lt_of_le hza hx.1, lt_of_le_of_lt hx.2 (lt_trans huv hv_hi)⟩
      have hcont : ContinuousOn g (Set.Icc z u) :=
        fun x hx => (hg_deriv x (hsub hx)).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Set.Ioo z u, HasDerivAt g (logDerivB0 x) x :=
        fun x hx => hg_deriv x (hsub (Set.Ioo_subset_Icc_self hx))
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g logDerivB0 h1 hcont hdiff
      have hgp_c : 0 < logDerivB0 c :=
        lt_trans hgpu (hgp_anti (hsub (Set.Ioo_subset_Icc_self hc)) hu_mem hc.2)
      have hdiff_eq : g u - g z = logDerivB0 c * (u - z) := by
        have hne : u - z ≠ 0 := sub_ne_zero.mpr (ne_of_gt h1)
        field_simp [hne] at hslope; linarith
      have hpos : 0 < logDerivB0 u * (v - u) := mul_pos hgpu (sub_pos.mpr huv)
      nlinarith
    · by_cases h2 : z = u
      · subst h2; linarith [mul_pos hgpu (sub_pos.mpr huv)]
      · have huz : u < z := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
        by_cases h3 : z ≤ v
        · exact hzu_le z huz hzb h3
        · have hvz : v < z := lt_of_not_ge h3
          have hsub : Set.Icc v z ⊆ Set.Ioo a b := fun x hx =>
            ⟨lt_of_lt_of_le (lt_trans hu_lo huv) hx.1, lt_of_le_of_lt hx.2 hzb⟩
          have hcont : ContinuousOn g (Set.Icc v z) :=
            fun x hx => (hg_deriv x (hsub hx)).continuousAt.continuousWithinAt
          have hdiff : ∀ x ∈ Set.Ioo v z, HasDerivAt g (logDerivB0 x) x :=
            fun x hx => hg_deriv x (hsub (Set.Ioo_subset_Icc_self hx))
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g logDerivB0 hvz hcont hdiff
          have hgp_c : logDerivB0 c < 0 :=
            lt_trans (hgp_anti hv_mem (hsub (Set.Ioo_subset_Icc_self hc)) hc.1) hgpv
          have hdiff_eq : g z - g v = logDerivB0 c * (z - v) := by
            have hne : z - v ≠ 0 := sub_ne_zero.mpr (ne_of_gt hvz)
            field_simp [hne] at hslope; linarith
          have hgv := hzu_le v huv hv_hi le_rfl
          nlinarith
  intro z hza hzb
  have hz_pos : 0 < z := by linarith
  have hu_pos : 0 < u := by linarith
  have hBz_pos : 0 < |evalB0 z| / z ^ 150 := by
    have hne : evalB0 z ≠ 0 := by
      unfold evalB0
      have hz3 : z - 3 ≠ 0 := by linarith
      have hz4 : z - 4 ≠ 0 := sub_ne_zero.mpr (hno4 z hza hzb)
      have hz6 : z - 6 ≠ 0 := by linarith
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero _ hz3) (pow_ne_zero _ hz4)) (pow_ne_zero _ hz6))
        (pow_ne_zero _ (hno5 z hza hzb))) (pow_ne_zero _ (hnoF5 z hza hzb)))
        (pow_ne_zero _ (hnoF6 z hza hzb))) (pow_ne_zero _ (hnoF7 z hza hzb))
    exact div_pos (abs_pos.mpr hne) (pow_pos hz_pos 150)
  have hBu_pos : 0 < |evalB0 u| / u ^ 150 := by
    have hu_b : u < b := lt_trans huv hv_hi
    have hne : evalB0 u ≠ 0 := by
      unfold evalB0
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero _ (by linarith)) (pow_ne_zero _ (sub_ne_zero.mpr (hno4 u hu_lo hu_b))))
        (pow_ne_zero _ (by linarith))) (pow_ne_zero _ (hno5 u hu_lo hu_b)))
        (pow_ne_zero _ (hnoF5 u hu_lo hu_b))) (pow_ne_zero _ (hnoF6 u hu_lo hu_b)))
        (pow_ne_zero _ (hnoF7 u hu_lo hu_b))
    exact div_pos (abs_pos.mpr hne) (pow_pos hu_pos 150)
  have hexp := Real.exp_le_exp.mpr (hg_le z hza hzb)
  rw [Real.exp_log hBz_pos, Real.exp_add, Real.exp_log hBu_pos] at hexp
  have ht_pos : 0 < 1 - logDerivB0 u * (v - u) := by linarith
  have hexp_t : Real.exp (logDerivB0 u * (v - u)) ≤ 1 / (1 - logDerivB0 u * (v - u)) := by
    have h1 := Real.add_one_le_exp (-(logDerivB0 u * (v - u)))
    have h2 : (1 - logDerivB0 u * (v - u)) * Real.exp (logDerivB0 u * (v - u)) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (logDerivB0 u * (v - u))))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
      linarith
    rw [le_div_iff₀' ht_pos]; exact h2
  calc |evalB0 z| / z ^ 150
      ≤ |evalB0 u| / u ^ 150 * Real.exp (logDerivB0 u * (v - u)) := hexp
    _ ≤ |evalB0 u| / u ^ 150 * (1 / (1 - logDerivB0 u * (v - u))) :=
        mul_le_mul_of_nonneg_left hexp_t hBu_pos.le
    _ = |evalB0 u| / u ^ 150 / (1 - logDerivB0 u * (v - u)) := by ring
    _ ≤ M := hM

/-- Pure-`ℕ` evaluator for the integer numerator `N(p, q)` of `|B₀(p/q)| = N(p, q) / q^299`. -/
private def evalB0NatNum (p q : ℕ) : ℕ :=
  ((p : ℤ) - 3 * q).natAbs ^ 68 *
  ((p : ℤ) - 4 * q).natAbs ^ 104 *
  ((p : ℤ) - 6 * q).natAbs ^ 77 *
  ((p : ℤ) - 5 * q).natAbs ^ 22 *
  ((p : ℤ) ^ 2 - 9 * p * q + 19 * q ^ 2).natAbs ^ 4 *
  (4 * (p : ℤ) ^ 2 - 35 * p * q + 72 * q ^ 2).natAbs ^ 5 *
  (2 * (p : ℤ) ^ 2 - 17 * p * q + 34 * q ^ 2).natAbs ^ 5

/-- Pure-`ℕ` kernel verifier lifting `evalB0NatNum p q * tDen * 12500^150 ≤ 2729^150 * p^150 * q^149 * (tDen - tNum)`
to the real inequality `|evalB0 (p/q)| / (p/q)^150 / (1 - tNum/tDen) ≤ (2729 / 12500)^150`. -/
private theorem evalB0_ratio_le_of_nat (p q tNum tDen : ℕ)
    (hp : 0 < p) (hq : 0 < q) (ht : tNum < tDen)
    (hnat : evalB0NatNum p q * tDen * 12500 ^ 150 ≤
      2729 ^ 150 * p ^ 150 * q ^ 149 * (tDen - tNum)) :
    |evalB0 ((p : ℝ) / q)| / ((p : ℝ) / q) ^ 150 / (1 - (tNum : ℝ) / tDen) ≤
      ((2729 : ℝ) / 12500) ^ 150 := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have htR : (0 : ℝ) < (tDen : ℝ) - (tNum : ℝ) := by
    have : (tNum : ℝ) < (tDen : ℝ) := Nat.cast_lt.mpr ht
    linarith
  have htDenR : (0 : ℝ) < tDen := by linarith [Nat.cast_nonneg (α := ℝ) tNum]
  have hf1 : |(p : ℝ) / q - 3| = (((p : ℤ) - 3 * q).natAbs : ℝ) / q := by
    rw [show (p : ℝ) / q - 3 = ((p : ℝ) - 3 * q) / q by field_simp [hqR.ne'], abs_div,
      abs_of_pos hqR]
    congr 1; rw [Nat.cast_natAbs]; push_cast; rfl
  have hf2 : |(p : ℝ) / q - 4| = (((p : ℤ) - 4 * q).natAbs : ℝ) / q := by
    rw [show (p : ℝ) / q - 4 = ((p : ℝ) - 4 * q) / q by field_simp [hqR.ne'], abs_div,
      abs_of_pos hqR]
    congr 1; rw [Nat.cast_natAbs]; push_cast; rfl
  have hf3 : |(p : ℝ) / q - 6| = (((p : ℤ) - 6 * q).natAbs : ℝ) / q := by
    rw [show (p : ℝ) / q - 6 = ((p : ℝ) - 6 * q) / q by field_simp [hqR.ne'], abs_div,
      abs_of_pos hqR]
    congr 1; rw [Nat.cast_natAbs]; push_cast; rfl
  have hf4 : |(p : ℝ) / q - 5| = (((p : ℤ) - 5 * q).natAbs : ℝ) / q := by
    rw [show (p : ℝ) / q - 5 = ((p : ℝ) - 5 * q) / q by field_simp [hqR.ne'], abs_div,
      abs_of_pos hqR]
    congr 1; rw [Nat.cast_natAbs]; push_cast; rfl
  have hf5 : |((p : ℝ) / q) ^ 2 - 9 * ((p : ℝ) / q) + 19| =
      (((p : ℤ) ^ 2 - 9 * p * q + 19 * q ^ 2).natAbs : ℝ) / q ^ 2 := by
    rw [show ((p : ℝ) / q) ^ 2 - 9 * ((p : ℝ) / q) + 19 =
        ((p : ℝ) ^ 2 - 9 * p * q + 19 * q ^ 2) / q ^ 2 by field_simp [hqR.ne'],
      abs_div, abs_of_pos (pow_pos hqR 2)]
    congr 1; rw [Nat.cast_natAbs]; push_cast; rfl
  have hf6 : |4 * ((p : ℝ) / q) ^ 2 - 35 * ((p : ℝ) / q) + 72| =
      ((4 * (p : ℤ) ^ 2 - 35 * p * q + 72 * q ^ 2).natAbs : ℝ) / q ^ 2 := by
    rw [show 4 * ((p : ℝ) / q) ^ 2 - 35 * ((p : ℝ) / q) + 72 =
        (4 * (p : ℝ) ^ 2 - 35 * p * q + 72 * q ^ 2) / q ^ 2 by field_simp [hqR.ne'],
      abs_div, abs_of_pos (pow_pos hqR 2)]
    congr 1; rw [Nat.cast_natAbs]; push_cast; rfl
  have hf7 : |2 * ((p : ℝ) / q) ^ 2 - 17 * ((p : ℝ) / q) + 34| =
      ((2 * (p : ℤ) ^ 2 - 17 * p * q + 34 * q ^ 2).natAbs : ℝ) / q ^ 2 := by
    rw [show 2 * ((p : ℝ) / q) ^ 2 - 17 * ((p : ℝ) / q) + 34 =
        (2 * (p : ℝ) ^ 2 - 17 * p * q + 34 * q ^ 2) / q ^ 2 by field_simp [hqR.ne'],
      abs_div, abs_of_pos (pow_pos hqR 2)]
    congr 1; rw [Nat.cast_natAbs]; push_cast; rfl
  have hB_eq : |evalB0 ((p : ℝ) / q)| / ((p : ℝ) / q) ^ 150 =
      (evalB0NatNum p q : ℝ) / ((p : ℝ) ^ 150 * (q : ℝ) ^ 149) := by
    unfold evalB0 evalB0NatNum
    simp only [abs_mul, abs_pow]
    rw [hf1, hf2, hf3, hf4, hf5, hf6, hf7]
    simp only [div_pow, Nat.cast_mul, Nat.cast_pow]
    have hq_exp : (q : ℝ) ^ 68 * q ^ 104 * q ^ 77 * q ^ 22 * (q ^ 2) ^ 4 * (q ^ 2) ^ 5 * (q ^ 2) ^ 5 =
        (q : ℝ) ^ 150 * q ^ 149 := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add,
        ← pow_add, ← pow_add, ← pow_add]
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm,
      div_mul_div_comm, div_mul_div_comm, hq_exp, div_div_div_eq]
    have hq150 : (q : ℝ) ^ 150 ≠ 0 := pow_ne_zero 150 hqR.ne'
    have hq149 : (q : ℝ) ^ 149 ≠ 0 := pow_ne_zero 149 hqR.ne'
    have hp150 : (p : ℝ) ^ 150 ≠ 0 := pow_ne_zero 150 hpR.ne'
    field_simp [hq150, hq149, hp150]
  rw [hB_eq, show 1 - (tNum : ℝ) / tDen = ((tDen : ℝ) - tNum) / tDen by field_simp [htDenR.ne'],
    div_div_div_eq, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hnatR : ((evalB0NatNum p q * tDen * 12500 ^ 150 : ℕ) : ℝ) ≤
      ((2729 ^ 150 * p ^ 150 * q ^ 149 * (tDen - tNum) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (le_of_lt ht), Nat.cast_ofNat] at hnatR
  linarith

-- Pure-`ℕ` kernel certificates for all 9 lobes (`t_k < 1/10000` for lobes 1,3,4,5,6,7,8,9 and `t_2 < 1/10000`?
-- Specifically: `t_k = g'(u_k) * 10^-4`, bounded cleanly by `1/10000` except lobe 2 `1/10000` -> check `t_2 = 4.89e-5 < 1/10000`!)
private theorem lobe1_nat_le :
    evalB0NatNum 31749 10000 * 10000 * 12500 ^ 150 ≤ 2729 ^ 150 * 31749 ^ 150 * 10000 ^ 149 * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe2_nat_le :
    evalB0NatNum 32616 10000 * 10000 * 12500 ^ 150 ≤ 2729 ^ 150 * 32616 ^ 150 * 10000 ^ 149 * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe3_nat_le :
    evalB0NatNum 33460 10000 * 10000 * 12500 ^ 150 ≤ 2729 ^ 150 * 33460 ^ 150 * 10000 ^ 149 * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe4_nat_le :
    evalB0NatNum 34414 10000 * 10000 * 12500 ^ 150 ≤ 2729 ^ 150 * 34414 ^ 150 * 10000 ^ 149 * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe5_nat_le :
    evalB0NatNum 47251 10000 * 10000 * 12500 ^ 150 ≤ 2729 ^ 150 * 47251 ^ 150 * 10000 ^ 149 * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe6_nat_le :
    evalB0NatNum 52103 10000 * 10000 * 12500 ^ 150 ≤ 2729 ^ 150 * 52103 ^ 150 * 10000 ^ 149 * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe7_nat_le :
    evalB0NatNum 53661 10000 * 10000 * 12500 ^ 150 ≤ 2729 ^ 150 * 53661 ^ 150 * 10000 ^ 149 * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe8_nat_le :
    evalB0NatNum 55208 10000 * 10000 * 12500 ^ 150 ≤ 2729 ^ 150 * 55208 ^ 150 * 10000 ^ 149 * 9999 :=
  Nat.le_of_ble_eq_true rfl
private theorem lobe9_nat_le :
    evalB0NatNum 56619 10000 * 10000 * 12500 ^ 150 ≤ 2729 ^ 150 * 56619 ^ 150 * 10000 ^ 149 * 9999 :=
  Nat.le_of_ble_eq_true rfl

private theorem lobe_step_bound {u v : ℝ} (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hu_eq : u = (p : ℝ) / q) (hgp_le : logDerivB0 u * (v - u) ≤ 1 / 10000)
    (hnat : evalB0NatNum p q * 10000 * 12500 ^ 150 ≤
      2729 ^ 150 * p ^ 150 * q ^ 149 * 9999) :
    |evalB0 u| / u ^ 150 / (1 - logDerivB0 u * (v - u)) ≤ ((2729 : ℝ) / 12500) ^ 150 := by
  have h1 := evalB0_ratio_le_of_nat p q 1 10000 hp hq (by decide) hnat
  rw [← hu_eq] at h1
  push_cast at h1
  have hden1 : (0 : ℝ) < 1 - (1 : ℝ) / 10000 := by norm_num
  have hden2 : 1 - (1 : ℝ) / 10000 ≤ 1 - logDerivB0 u * (v - u) := by linarith
  have hnum_nn : 0 ≤ |evalB0 u| / u ^ 150 := by
    have hu_pos : 0 < u := by rw [hu_eq]; positivity
    exact div_nonneg (abs_nonneg _) (pow_nonneg hu_pos.le 150)
  have hle : |evalB0 u| / u ^ 150 / (1 - logDerivB0 u * (v - u)) ≤
      |evalB0 u| / u ^ 150 / (1 - (1 : ℝ) / 10000) :=
    div_le_div_of_nonneg_left hnum_nn hden1 hden2
  simpa using le_trans hle h1

-- Explicit roots of the 3 quadratics in `[3, 6]` and elementary `Real.sqrt` brackets.
private noncomputable def r7m : ℝ := (17 - Real.sqrt 17) / 4
private noncomputable def r6m : ℝ := (35 - Real.sqrt 73) / 8
private noncomputable def r5m : ℝ := (9 - Real.sqrt 5) / 2
private noncomputable def r7p : ℝ := (17 + Real.sqrt 17) / 4
private noncomputable def r6p : ℝ := (35 + Real.sqrt 73) / 8
private noncomputable def r5p : ℝ := (9 + Real.sqrt 5) / 2

private theorem sqrt17_bounds : (4123 : ℝ) / 1000 < Real.sqrt 17 ∧ Real.sqrt 17 < 4124 / 1000 := by
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg 17
  constructor <;> nlinarith

private theorem sqrt73_bounds : (8544 : ℝ) / 1000 < Real.sqrt 73 ∧ Real.sqrt 73 < 8545 / 1000 := by
  have hsq : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 73 := Real.sqrt_nonneg 73
  constructor <;> nlinarith

private theorem sqrt5_bounds : (2236 : ℝ) / 1000 < Real.sqrt 5 ∧ Real.sqrt 5 < 2237 / 1000 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

private theorem quad5_factor (z : ℝ) : z ^ 2 - 9 * z + 19 = (z - r5m) * (z - r5p) := by
  unfold r5m r5p; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

private theorem quad6_factor (z : ℝ) : 4 * z ^ 2 - 35 * z + 72 = 4 * (z - r6m) * (z - r6p) := by
  unfold r6m r6p; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

private theorem quad7_factor (z : ℝ) : 2 * z ^ 2 - 17 * z + 34 = 2 * (z - r7m) * (z - r7p) := by
  unfold r7m r7p; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

private theorem roots_ord :
    3 < r7m ∧ r7m < r6m ∧ r6m < r5m ∧ r5m < 4 ∧
      (5 : ℝ) < r7p ∧ r7p < r6p ∧ r6p < r5p ∧ r5p < 6 := by
  have h17 := sqrt17_bounds; have h73 := sqrt73_bounds; have h5 := sqrt5_bounds
  unfold r7m r6m r5m r7p r6p r5p; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private theorem quad5_ne_zero {x : ℝ} (h1 : x ≠ r5m) (h2 : x ≠ r5p) :
    x ^ 2 - 9 * x + 19 ≠ 0 := by
  rw [quad5_factor]; exact mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)

private theorem quad6_ne_zero {x : ℝ} (h1 : x ≠ r6m) (h2 : x ≠ r6p) :
    4 * x ^ 2 - 35 * x + 72 ≠ 0 := by
  rw [quad6_factor]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h1)) (sub_ne_zero.mpr h2)

private theorem quad7_ne_zero {x : ℝ} (h1 : x ≠ r7m) (h2 : x ≠ r7p) :
    2 * x ^ 2 - 17 * x + 34 ≠ 0 := by
  rw [quad7_factor]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h1)) (sub_ne_zero.mpr h2)

private theorem lobe1_bound {z : ℝ} (hlo : 3 < z) (hhi : z < r7m) :
    |evalB0 z| / z ^ 150 ≤ ((2729 : ℝ) / 12500) ^ 150 := by
  have hr := roots_ord; have h17 := sqrt17_bounds
  have hgu : 0 < logDerivB0 (31749 / 10000) := by unfold logDerivB0; norm_num
  have hgv : logDerivB0 (31750 / 10000) < 0 := by unfold logDerivB0; norm_num
  have hgp_le : logDerivB0 (31749 / 10000) * (31750 / 10000 - 31749 / 10000) ≤ 1 / 10000 := by
    unfold logDerivB0; norm_num
  exact lobe_bound_of_concave (a := 3) (b := r7m) (u := 31749 / 10000) (v := 31750 / 10000)
    le_rfl (by linarith) (fun x _ hx => by linarith)
    (by norm_num) (by norm_num) (by unfold r7m; linarith)
    (fun x _ hx => by linarith)
    (fun x _ hx => quad5_ne_zero (by linarith) (by linarith))
    (fun x _ hx => quad6_ne_zero (by linarith) (by linarith))
    (fun x _ hx => quad7_ne_zero (by linarith) (by linarith))
    hgu hgv (by linarith)
    (lobe_step_bound 31749 10000 (by decide) (by decide) (by norm_num) hgp_le lobe1_nat_le) z hlo hhi

private theorem lobe2_bound {z : ℝ} (hlo : r7m < z) (hhi : z < r6m) :
    |evalB0 z| / z ^ 150 ≤ ((2729 : ℝ) / 12500) ^ 150 := by
  have hr := roots_ord; have h17 := sqrt17_bounds; have h73 := sqrt73_bounds
  have hgu : 0 < logDerivB0 (32616 / 10000) := by unfold logDerivB0; norm_num
  have hgv : logDerivB0 (32617 / 10000) < 0 := by unfold logDerivB0; norm_num
  have hgp_le : logDerivB0 (32616 / 10000) * (32617 / 10000 - 32616 / 10000) ≤ 1 / 10000 := by
    unfold logDerivB0; norm_num
  exact lobe_bound_of_concave (a := r7m) (b := r6m) (u := 32616 / 10000) (v := 32617 / 10000)
    (by linarith) (by linarith) (fun x _ hx => by linarith)
    (by unfold r7m; linarith) (by norm_num) (by unfold r6m; linarith)
    (fun x _ hx => by linarith)
    (fun x _ hx => quad5_ne_zero (by linarith) (by linarith))
    (fun x _ hx => quad6_ne_zero (by linarith) (by linarith))
    (fun x hx _ => quad7_ne_zero (by linarith) (by linarith))
    hgu hgv (by linarith)
    (lobe_step_bound 32616 10000 (by decide) (by decide) (by norm_num) hgp_le lobe2_nat_le) z hlo hhi

private theorem lobe3_bound {z : ℝ} (hlo : r6m < z) (hhi : z < r5m) :
    |evalB0 z| / z ^ 150 ≤ ((2729 : ℝ) / 12500) ^ 150 := by
  have hr := roots_ord; have h73 := sqrt73_bounds; have h5 := sqrt5_bounds
  have hgu : 0 < logDerivB0 (33460 / 10000) := by unfold logDerivB0; norm_num
  have hgv : logDerivB0 (33461 / 10000) < 0 := by unfold logDerivB0; norm_num
  have hgp_le : logDerivB0 (33460 / 10000) * (33461 / 10000 - 33460 / 10000) ≤ 1 / 10000 := by
    unfold logDerivB0; norm_num
  exact lobe_bound_of_concave (a := r6m) (b := r5m) (u := 33460 / 10000) (v := 33461 / 10000)
    (by linarith) (by linarith) (fun x _ hx => by linarith)
    (by unfold r6m; linarith) (by norm_num) (by unfold r5m; linarith)
    (fun x _ hx => by linarith)
    (fun x _ hx => quad5_ne_zero (by linarith) (by linarith))
    (fun x hx _ => quad6_ne_zero (by linarith) (by linarith))
    (fun x hx _ => quad7_ne_zero (by linarith) (by linarith))
    hgu hgv (by linarith)
    (lobe_step_bound 33460 10000 (by decide) (by decide) (by norm_num) hgp_le lobe3_nat_le) z hlo hhi

private theorem lobe4_bound {z : ℝ} (hlo : r5m < z) (hhi : z < 4) :
    |evalB0 z| / z ^ 150 ≤ ((2729 : ℝ) / 12500) ^ 150 := by
  have hr := roots_ord; have h5 := sqrt5_bounds
  have hgu : 0 < logDerivB0 (34414 / 10000) := by unfold logDerivB0; norm_num
  have hgv : logDerivB0 (34415 / 10000) < 0 := by unfold logDerivB0; norm_num
  have hgp_le : logDerivB0 (34414 / 10000) * (34415 / 10000 - 34414 / 10000) ≤ 1 / 10000 := by
    unfold logDerivB0; norm_num
  exact lobe_bound_of_concave (a := r5m) (b := 4) (u := 34414 / 10000) (v := 34415 / 10000)
    (by linarith) (by norm_num) (fun x _ hx => by linarith)
    (by unfold r5m; linarith) (by norm_num) (by norm_num)
    (fun x _ hx => by linarith)
    (fun x hx _ => quad5_ne_zero (by linarith) (by linarith))
    (fun x hx _ => quad6_ne_zero (by linarith) (by linarith))
    (fun x hx _ => quad7_ne_zero (by linarith) (by linarith))
    hgu hgv (by linarith)
    (lobe_step_bound 34414 10000 (by decide) (by decide) (by norm_num) hgp_le lobe4_nat_le) z hlo hhi

private theorem lobe5_bound {z : ℝ} (hlo : 4 < z) (hhi : z < 5) :
    |evalB0 z| / z ^ 150 ≤ ((2729 : ℝ) / 12500) ^ 150 := by
  have hr := roots_ord
  have hgu : 0 < logDerivB0 (47251 / 10000) := by unfold logDerivB0; norm_num
  have hgv : logDerivB0 (47252 / 10000) < 0 := by unfold logDerivB0; norm_num
  have hgp_le : logDerivB0 (47251 / 10000) * (47252 / 10000 - 47251 / 10000) ≤ 1 / 10000 := by
    unfold logDerivB0; norm_num
  exact lobe_bound_of_concave (a := 4) (b := 5) (u := 47251 / 10000) (v := 47252 / 10000)
    (by norm_num) (by norm_num) (fun x hx _ => by linarith)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x _ hx => by linarith)
    (fun x hx hx' => quad5_ne_zero (by linarith) (by linarith))
    (fun x hx hx' => quad6_ne_zero (by linarith) (by linarith))
    (fun x hx hx' => quad7_ne_zero (by linarith) (by linarith))
    hgu hgv (by linarith)
    (lobe_step_bound 47251 10000 (by decide) (by decide) (by norm_num) hgp_le lobe5_nat_le) z hlo hhi

private theorem lobe6_bound {z : ℝ} (hlo : 5 < z) (hhi : z < r7p) :
    |evalB0 z| / z ^ 150 ≤ ((2729 : ℝ) / 12500) ^ 150 := by
  have hr := roots_ord; have h17 := sqrt17_bounds
  have hgu : 0 < logDerivB0 (52103 / 10000) := by unfold logDerivB0; norm_num
  have hgv : logDerivB0 (52104 / 10000) < 0 := by unfold logDerivB0; norm_num
  have hgp_le : logDerivB0 (52103 / 10000) * (52104 / 10000 - 52103 / 10000) ≤ 1 / 10000 := by
    unfold logDerivB0; norm_num
  exact lobe_bound_of_concave (a := 5) (b := r7p) (u := 52103 / 10000) (v := 52104 / 10000)
    (by norm_num) (by linarith) (fun x hx _ => by linarith)
    (by norm_num) (by norm_num) (by unfold r7p; linarith)
    (fun x hx _ => by linarith)
    (fun x hx hx' => quad5_ne_zero (by linarith) (by linarith))
    (fun x hx hx' => quad6_ne_zero (by linarith) (by linarith))
    (fun x hx hx' => quad7_ne_zero (by linarith) (by linarith))
    hgu hgv (by linarith)
    (lobe_step_bound 52103 10000 (by decide) (by decide) (by norm_num) hgp_le lobe6_nat_le) z hlo hhi

private theorem lobe7_bound {z : ℝ} (hlo : r7p < z) (hhi : z < r6p) :
    |evalB0 z| / z ^ 150 ≤ ((2729 : ℝ) / 12500) ^ 150 := by
  have hr := roots_ord; have h17 := sqrt17_bounds; have h73 := sqrt73_bounds
  have hgu : 0 < logDerivB0 (53661 / 10000) := by unfold logDerivB0; norm_num
  have hgv : logDerivB0 (53662 / 10000) < 0 := by unfold logDerivB0; norm_num
  have hgp_le : logDerivB0 (53661 / 10000) * (53662 / 10000 - 53661 / 10000) ≤ 1 / 10000 := by
    unfold logDerivB0; norm_num
  exact lobe_bound_of_concave (a := r7p) (b := r6p) (u := 53661 / 10000) (v := 53662 / 10000)
    (by linarith) (by linarith) (fun x hx _ => by linarith)
    (by unfold r7p; linarith) (by norm_num) (by unfold r6p; linarith)
    (fun x hx _ => by linarith)
    (fun x hx hx' => quad5_ne_zero (by linarith) (by linarith))
    (fun x hx hx' => quad6_ne_zero (by linarith) (by linarith))
    (fun x hx _ => quad7_ne_zero (by linarith) (by linarith))
    hgu hgv (by linarith)
    (lobe_step_bound 53661 10000 (by decide) (by decide) (by norm_num) hgp_le lobe7_nat_le) z hlo hhi

private theorem lobe8_bound {z : ℝ} (hlo : r6p < z) (hhi : z < r5p) :
    |evalB0 z| / z ^ 150 ≤ ((2729 : ℝ) / 12500) ^ 150 := by
  have hr := roots_ord; have h73 := sqrt73_bounds; have h5 := sqrt5_bounds
  have hgu : 0 < logDerivB0 (55208 / 10000) := by unfold logDerivB0; norm_num
  have hgv : logDerivB0 (55209 / 10000) < 0 := by unfold logDerivB0; norm_num
  have hgp_le : logDerivB0 (55208 / 10000) * (55209 / 10000 - 55208 / 10000) ≤ 1 / 10000 := by
    unfold logDerivB0; norm_num
  exact lobe_bound_of_concave (a := r6p) (b := r5p) (u := 55208 / 10000) (v := 55209 / 10000)
    (by linarith) (by linarith) (fun x hx _ => by linarith)
    (by unfold r6p; linarith) (by norm_num) (by unfold r5p; linarith)
    (fun x hx _ => by linarith)
    (fun x hx hx' => quad5_ne_zero (by linarith) (by linarith))
    (fun x hx _ => quad6_ne_zero (by linarith) (by linarith))
    (fun x hx _ => quad7_ne_zero (by linarith) (by linarith))
    hgu hgv (by linarith)
    (lobe_step_bound 55208 10000 (by decide) (by decide) (by norm_num) hgp_le lobe8_nat_le) z hlo hhi

private theorem lobe9_bound {z : ℝ} (hlo : r5p < z) (hhi : z < 6) :
    |evalB0 z| / z ^ 150 ≤ ((2729 : ℝ) / 12500) ^ 150 := by
  have hr := roots_ord; have h5 := sqrt5_bounds
  have hgu : 0 < logDerivB0 (56619 / 10000) := by unfold logDerivB0; norm_num
  have hgv : logDerivB0 (56620 / 10000) < 0 := by unfold logDerivB0; norm_num
  have hgp_le : logDerivB0 (56619 / 10000) * (56620 / 10000 - 56619 / 10000) ≤ 1 / 10000 := by
    unfold logDerivB0; norm_num
  exact lobe_bound_of_concave (a := r5p) (b := 6) (u := 56619 / 10000) (v := 56620 / 10000)
    (by linarith) le_rfl (fun x hx _ => by linarith)
    (by unfold r5p; linarith) (by norm_num) (by norm_num)
    (fun x hx _ => by linarith)
    (fun x hx _ => quad5_ne_zero (by linarith) (by linarith))
    (fun x hx _ => quad6_ne_zero (by linarith) (by linarith))
    (fun x hx _ => quad7_ne_zero (by linarith) (by linarith))
    hgu hgv (by linarith)
    (lobe_step_bound 56619 10000 (by decide) (by decide) (by norm_num) hgp_le lobe9_nat_le) z hlo hhi

/-- **Master Global Supremum Bound on `[3, 6]`**:
for ALL `z ∈ [3, 6]`, `|B₀(z)| / z^150 ≤ (2729 / 12500)^150`. -/
private theorem abs_evalB0_div_z150_le {z : ℝ} (hz3 : 3 ≤ z) (hz6 : z ≤ 6) :
    |evalB0 z| / z ^ 150 ≤ ((2729 : ℝ) / 12500) ^ 150 := by
  have hzero : ∀ w : ℝ, evalB0 w = 0 → |evalB0 w| / w ^ 150 ≤ ((2729 : ℝ) / 12500) ^ 150 := by
    intro w hw; rw [hw, abs_zero, zero_div]; positivity
  by_cases e0 : z = 3; · exact hzero z (by subst e0; unfold evalB0; simp)
  by_cases e1 : z = r7m; · exact hzero z (by subst e1; unfold evalB0; rw [quad7_factor]; simp)
  by_cases e2 : z = r6m; · exact hzero z (by subst e2; unfold evalB0; rw [quad6_factor]; simp)
  by_cases e3 : z = r5m; · exact hzero z (by subst e3; unfold evalB0; rw [quad5_factor]; simp)
  by_cases e4 : z = 4; · exact hzero z (by subst e4; unfold evalB0; simp)
  by_cases e5 : z = 5; · exact hzero z (by subst e5; unfold evalB0; simp)
  by_cases e6 : z = r7p; · exact hzero z (by subst e6; unfold evalB0; rw [quad7_factor]; simp)
  by_cases e7 : z = r6p; · exact hzero z (by subst e7; unfold evalB0; rw [quad6_factor]; simp)
  by_cases e8 : z = r5p; · exact hzero z (by subst e8; unfold evalB0; rw [quad5_factor]; simp)
  by_cases e9 : z = 6; · exact hzero z (by subst e9; unfold evalB0; simp)
  rcases lt_or_gt_of_ne e1 with h1 | h1
  · exact lobe1_bound (lt_of_le_of_ne hz3 (Ne.symm e0)) h1
  rcases lt_or_gt_of_ne e2 with h2 | h2
  · exact lobe2_bound h1 h2
  rcases lt_or_gt_of_ne e3 with h3 | h3
  · exact lobe3_bound h2 h3
  rcases lt_or_gt_of_ne e4 with h4 | h4
  · exact lobe4_bound h3 h4
  rcases lt_or_gt_of_ne e5 with h5 | h5
  · exact lobe5_bound h4 h5
  rcases lt_or_gt_of_ne e6 with h6 | h6
  · exact lobe6_bound h5 h6
  rcases lt_or_gt_of_ne e7 with h7 | h7
  · exact lobe7_bound h6 h7
  rcases lt_or_gt_of_ne e8 with h8 | h8
  · exact lobe8_bound h7 h8
  exact lobe9_bound h8 (lt_of_le_of_ne hz6 e9)

end NineLobeConcavity

/-!
## 5. Integral Magnitude Bounds, Exact Signs, and 8-Line 4-Quadrant Non-Degeneracy
-/

section FourQuadrants

/-- Magnitude bound on `I₁ = F(4) - F(3)`: `|I₁| ≤ ((2729/12500)^150)^(2*n)`. -/
private theorem abs_I1_le (j : Fin 4) {n : ℕ} (hn : 1 ≤ n) :
    |antiDerivF j n 4 - antiDerivF j n 3| ≤ (((2729 : ℝ) / 12500) ^ 150) ^ (2 * n) := by
  have hcont : ContinuousOn (antiDerivF j n) (Set.Icc 3 4) := fun x hx =>
    (hasDerivAt_antiDerivF j hn (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (3 : ℝ) 4, HasDerivAt (antiDerivF j n)
      (evalShift j x * (evalB0 x ^ 2) ^ n / x ^ (300 * n + 1)) x :=
    fun x hx => hasDerivAt_antiDerivF j hn (by linarith [hx.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (antiDerivF j n) _ (by norm_num) hcont hdiff
  have heq : antiDerivF j n 4 - antiDerivF j n 3 =
      evalShift j c * (evalB0 c ^ 2) ^ n / c ^ (300 * n + 1) := by linarith
  rw [heq]
  have hc_pos : 0 < c := by linarith [hc.1]
  have hsh : |evalShift j c| / c ≤ 1 := by
    fin_cases j
    · simp only [evalShift, abs_one]; rw [div_le_one hc_pos]; linarith [hc.1]
    · simp only [evalShift]; rw [abs_of_pos (by linarith [hc.1]), div_le_one hc_pos]; linarith [hc.2]
    · simp only [evalShift]; rw [abs_of_neg (by linarith [hc.2]), div_le_one hc_pos]; linarith [hc.1]
    · simp only [evalShift, abs_mul]
      rw [abs_of_pos (by linarith [hc.1]), abs_of_neg (by linarith [hc.2]), div_le_one hc_pos]
      nlinarith [hc.1, hc.2]
  have hB := abs_evalB0_div_z150_le (z := c) (le_of_lt hc.1) (by linarith [hc.2])
  have hBpow : (|evalB0 c| / c ^ 150) ^ (2 * n) ≤ (((2729 : ℝ) / 12500) ^ 150) ^ (2 * n) :=
    pow_le_pow_left₀ (by positivity) hB (2 * n)
  have hrew : |evalShift j c * (evalB0 c ^ 2) ^ n / c ^ (300 * n + 1)| =
      (|evalShift j c| / c) * (|evalB0 c| / c ^ 150) ^ (2 * n) := by
    rw [abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos (pow_pos hc_pos _), div_pow, ← pow_mul,
      ← pow_mul, pow_succ]
    have h300 : 150 * (2 * n) = 300 * n := by omega
    rw [h300]; ring
  rw [hrew]
  calc (|evalShift j c| / c) * (|evalB0 c| / c ^ 150) ^ (2 * n)
      ≤ 1 * (((2729 : ℝ) / 12500) ^ 150) ^ (2 * n) :=
        mul_le_mul hsh hBpow (by positivity) (by norm_num)
    _ = (((2729 : ℝ) / 12500) ^ 150) ^ (2 * n) := one_mul _

/-- Magnitude bound on `I₂ = F(6) - F(4)`: `|I₂| ≤ 3 * ((2729/12500)^150)^(2*n)`. -/
private theorem abs_I2_le (j : Fin 4) {n : ℕ} (hn : 1 ≤ n) :
    |antiDerivF j n 6 - antiDerivF j n 4| ≤ 3 * (((2729 : ℝ) / 12500) ^ 150) ^ (2 * n) := by
  have hcont : ContinuousOn (antiDerivF j n) (Set.Icc 4 6) := fun x hx =>
    (hasDerivAt_antiDerivF j hn (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (4 : ℝ) 6, HasDerivAt (antiDerivF j n)
      (evalShift j x * (evalB0 x ^ 2) ^ n / x ^ (300 * n + 1)) x :=
    fun x hx => hasDerivAt_antiDerivF j hn (by linarith [hx.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (antiDerivF j n) _ (by norm_num) hcont hdiff
  have heq : antiDerivF j n 6 - antiDerivF j n 4 =
      2 * (evalShift j c * (evalB0 c ^ 2) ^ n / c ^ (300 * n + 1)) := by linarith
  rw [heq]
  have hc_pos : 0 < c := by linarith [hc.1]
  have hsh : 2 * (|evalShift j c| / c) ≤ 3 := by
    fin_cases j
    · simp only [evalShift, abs_one]; rw [mul_div_assoc', div_le_iff₀ hc_pos]; linarith [hc.1]
    · simp only [evalShift]; rw [abs_of_pos (by linarith [hc.1]), mul_div_assoc', div_le_iff₀ hc_pos]
      linarith [hc.2]
    · simp only [evalShift]; rw [abs_of_pos (by linarith [hc.1]), mul_div_assoc', div_le_iff₀ hc_pos]
      linarith [hc.2]
    · simp only [evalShift, abs_mul]
      rw [abs_of_pos (by linarith [hc.1]), abs_of_pos (by linarith [hc.1]),
        mul_div_assoc', div_le_iff₀ hc_pos]
      nlinarith [hc.1, hc.2]
  have hB := abs_evalB0_div_z150_le (z := c) (by linarith [hc.1]) (le_of_lt hc.2)
  have hBpow : (|evalB0 c| / c ^ 150) ^ (2 * n) ≤ (((2729 : ℝ) / 12500) ^ 150) ^ (2 * n) :=
    pow_le_pow_left₀ (by positivity) hB (2 * n)
  have hrew : |2 * (evalShift j c * (evalB0 c ^ 2) ^ n / c ^ (300 * n + 1))| =
      (2 * (|evalShift j c| / c)) * (|evalB0 c| / c ^ 150) ^ (2 * n) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_div, abs_mul, abs_pow, abs_pow,
      abs_of_pos (pow_pos hc_pos _), div_pow, ← pow_mul, ← pow_mul, pow_succ]
    have h300 : 150 * (2 * n) = 300 * n := by omega
    rw [h300]; ring
  rw [hrew]
  exact mul_le_mul hsh hBpow (by positivity) (by norm_num)

private theorem evalB0_ne_zero_on_35_36 {x : ℝ} (hlo : 35 / 10 ≤ x) (hhi : x ≤ 36 / 10) :
    evalB0 x ≠ 0 := by
  unfold evalB0
  have h5 : x ^ 2 - 9 * x + 19 < 0 := by nlinarith
  have h6 : 4 * x ^ 2 - 35 * x + 72 < 0 := by nlinarith
  have h7 : 2 * x ^ 2 - 17 * x + 34 < 0 := by nlinarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (by linarith)) (pow_ne_zero _ (by linarith))) (pow_ne_zero _ (by linarith)))
    (pow_ne_zero _ (by linarith))) (pow_ne_zero _ (ne_of_lt h5)))
    (pow_ne_zero _ (ne_of_lt h6))) (pow_ne_zero _ (ne_of_lt h7))

private theorem evalB0_ne_zero_on_45_46 {x : ℝ} (hlo : 45 / 10 ≤ x) (hhi : x ≤ 46 / 10) :
    evalB0 x ≠ 0 := by
  unfold evalB0
  have h5 : x ^ 2 - 9 * x + 19 < 0 := by nlinarith
  have h6 : 4 * x ^ 2 - 35 * x + 72 < 0 := by nlinarith
  have h7 : 2 * x ^ 2 - 17 * x + 34 < 0 := by nlinarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (by linarith)) (pow_ne_zero _ (by linarith))) (pow_ne_zero _ (by linarith)))
    (pow_ne_zero _ (by linarith))) (pow_ne_zero _ (ne_of_lt h5)))
    (pow_ne_zero _ (ne_of_lt h6))) (pow_ne_zero _ (ne_of_lt h7))

private theorem antiDerivF_strict_pos_of_deriv_nonneg {F F' : ℝ → ℝ} {a u v b : ℝ}
    (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt F (F' x) x)
    (hnn : ∀ x ∈ Set.Ioo a b, 0 ≤ F' x)
    (hpos : ∀ x ∈ Set.Ioo u v, 0 < F' x) :
    0 < F b - F a := by
  have hmono : MonotoneOn F (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(hderiv x (Set.Ioo_subset_Icc_self hx)).deriv]; exact hnn x hx)
  have h1 : F a ≤ F u := hmono ⟨le_rfl, by linarith⟩ ⟨hau, by linarith⟩ hau
  have h2 : F v ≤ F b := hmono ⟨by linarith, hvb⟩ ⟨by linarith, le_rfl⟩ hvb
  have hsub : Set.Icc u v ⊆ Set.Icc a b := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' huv
    (fun x hx => (hderiv x (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx => hderiv x (hsub (Set.Ioo_subset_Icc_self hx)))
  have h3 : 0 < F v - F u := by
    have hne : v - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt huv)
    have hdiff : F v - F u = F' c * (v - u) := by field_simp [hne] at hslope; linarith
    rw [hdiff]; exact mul_pos (hpos c hc) (sub_pos.mpr huv)
  linarith

private theorem I1_pos_01 (j : Fin 4) (hj : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩)
    {n : ℕ} (hn : 1 ≤ n) : 0 < antiDerivF j n 4 - antiDerivF j n 3 := by
  refine antiDerivF_strict_pos_of_deriv_nonneg (u := 35 / 10) (v := 36 / 10)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx => hasDerivAt_antiDerivF j hn (by linarith [hx.1])) ?_ ?_
  · intro x hx
    have hsh : 0 ≤ evalShift j x := by
      rcases hj with rfl | rfl <;> simp [evalShift]
      linarith [hx.1]
    exact div_nonneg (mul_nonneg hsh (pow_nonneg (sq_nonneg _) n)) (pow_nonneg (by linarith [hx.1]) _)
  · intro x hx
    have hsh : 0 < evalShift j x := by
      rcases hj with rfl | rfl <;> simp [evalShift]
      linarith [hx.1]
    have hB : 0 < evalB0 x ^ 2 := sq_pos_of_ne_zero (evalB0_ne_zero_on_35_36 hx.1.le hx.2.le)
    exact div_pos (mul_pos hsh (pow_pos hB n)) (pow_pos (by linarith [hx.1]) _)

private theorem I1_neg_23 (j : Fin 4) (hj : j = ⟨2, by decide⟩ ∨ j = ⟨3, by decide⟩)
    {n : ℕ} (hn : 1 ≤ n) : antiDerivF j n 4 - antiDerivF j n 3 < 0 := by
  have h := antiDerivF_strict_pos_of_deriv_nonneg (F := fun x => -antiDerivF j n x)
    (F' := fun x => -(evalShift j x * (evalB0 x ^ 2) ^ n / x ^ (300 * n + 1)))
    (a := 3) (u := 35 / 10) (v := 36 / 10) (b := 4)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx => (hasDerivAt_antiDerivF j hn (by linarith [hx.1])).neg) ?_ ?_
  · linarith
  · intro x hx
    have hsh : evalShift j x ≤ 0 := by
      rcases hj with rfl | rfl <;> simp [evalShift]
      · linarith [hx.2]
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith [hx.2])
    have : evalShift j x * (evalB0 x ^ 2) ^ n / x ^ (300 * n + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hsh (pow_nonneg (sq_nonneg _) n))
        (pow_nonneg (by linarith [hx.1]) _)
    linarith
  · intro x hx
    have hsh : evalShift j x < 0 := by
      rcases hj with rfl | rfl <;> simp [evalShift]
      · linarith [hx.2]
      · exact mul_neg_of_pos_of_neg (by linarith [hx.1]) (by linarith [hx.2])
    have hB : 0 < evalB0 x ^ 2 := sq_pos_of_ne_zero (evalB0_ne_zero_on_35_36 hx.1.le hx.2.le)
    have : evalShift j x * (evalB0 x ^ 2) ^ n / x ^ (300 * n + 1) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hsh (pow_pos hB n)) (pow_pos (by linarith [hx.1]) _)
    linarith

private theorem I2_pos_all (j : Fin 4) {n : ℕ} (hn : 1 ≤ n) :
    0 < antiDerivF j n 6 - antiDerivF j n 4 := by
  refine antiDerivF_strict_pos_of_deriv_nonneg (u := 45 / 10) (v := 46 / 10)
    (by norm_num) (by norm_num) (by norm_num)
    (fun x hx => hasDerivAt_antiDerivF j hn (by linarith [hx.1])) ?_ ?_
  · intro x hx
    have hsh : 0 ≤ evalShift j x := by
      fin_cases j <;> simp [evalShift]
      · linarith [hx.1]
      · linarith [hx.1]
      · exact mul_nonneg (by linarith [hx.1]) (by linarith [hx.1])
    exact div_nonneg (mul_nonneg hsh (pow_nonneg (sq_nonneg _) n)) (pow_nonneg (by linarith [hx.1]) _)
  · intro x hx
    have hsh : 0 < evalShift j x := by
      fin_cases j <;> simp [evalShift]
      · linarith [hx.1]
      · linarith [hx.1]
      · exact mul_pos (by linarith [hx.1]) (by linarith [hx.1])
    have hB : 0 < evalB0 x ^ 2 := sq_pos_of_ne_zero (evalB0_ne_zero_on_45_46 hx.1.le hx.2.le)
    exact div_pos (mul_pos hsh (pow_pos hB n)) (pow_pos (by linarith [hx.1]) _)

/-- **8-Line 4-Quadrant Non-Degeneracy Theorem** (ZERO `3×3` determinants, ZERO Wronskians!):
for EVERY `n ≥ 1` and EVERY `(w0, w1, w2) ∈ ℤ^3` with `(w0, w1, w2) ≠ (0, 0, 0)`,
there exists `j : Fin 4` such that `w0 * q_n^{(j)} - w1 * ratP1_n^{(j)} - w2 * ratP2_n^{(j)} ≠ 0`! -/
private theorem exists_quadrant_nonzero {n : ℕ} (hn : 1 ≤ n) (w0 w1 w2 : ℤ)
    (hne : w0 ≠ 0 ∨ w1 ≠ 0 ∨ w2 ≠ 0) :
    ∃ j : Fin 4,
      (w0 : ℚ) * (coeffQ j n : ℚ) - (w1 : ℚ) * ratP1 j n - (w2 : ℚ) * ratP2 j n ≠ 0 := by
  by_contra hall
  push Not at hall
  by_cases hw : w1 = 0 ∧ w2 = 0
  · rcases hw with ⟨rfl, rfl⟩
    have hw0 : w0 ≠ 0 := by tauto
    have h0 := hall ⟨0, by decide⟩
    simp only [Int.cast_zero, zero_mul, sub_zero, mul_eq_zero, Int.cast_eq_zero] at h0
    rcases h0 with h0 | hq0
    · exact hw0 h0
    · linarith [coeffQ_sign_0 n]
  · -- `(w1, w2) ≠ (0, 0)`. Let `L := w0 + w1 * log(4/3) + w2 * log(3/2)`.
    -- For every `j : Fin 4`, `L = w1 * (I₁^{(j)} / q^{(j)}) + w2 * (I₂^{(j)} / q^{(j)})`!
    let L : ℝ := (w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)
    have hL_eq : ∀ j : Fin 4,
        L = (w1 : ℝ) * ((antiDerivF j n 4 - antiDerivF j n 3) / (coeffQ j n : ℝ)) +
            (w2 : ℝ) * ((antiDerivF j n 6 - antiDerivF j n 4) / (coeffQ j n : ℝ)) := by
      intro j
      have hq_ne : (coeffQ j n : ℝ) ≠ 0 := by
        fin_cases j
        · exact ne_of_gt (Int.cast_pos.mpr (coeffQ_sign_0 n))
        · exact ne_of_lt (Int.cast_lt_zero.mpr (coeffQ_sign_1 n))
        · exact ne_of_lt (Int.cast_lt_zero.mpr (coeffQ_sign_2 n))
        · exact ne_of_gt (Int.cast_pos.mpr (coeffQ_sign_3 n))
      have h0R : (w0 : ℝ) * (coeffQ j n : ℝ) - (w1 : ℝ) * (ratP1 j n : ℝ) -
          (w2 : ℝ) * (ratP2 j n : ℝ) = 0 := by
        have := congrArg (fun x : ℚ => (x : ℝ)) (hall j)
        simpa using this
      rw [antiDerivF_sub_34, antiDerivF_sub_46]
      dsimp only [L]
      field_simp [hq_ne]
      linarith
    -- Quadrant signs of `(x_j, y_j) = (I₁^{(j)}/q^{(j)}, I₂^{(j)}/q^{(j)})`:
    -- j=0: (+, +), j=1: (-, -), j=2: (+, -), j=3: (-, +)!
    have q0p : 0 < (antiDerivF ⟨0, by decide⟩ n 4 - antiDerivF ⟨0, by decide⟩ n 3) /
        (coeffQ ⟨0, by decide⟩ n : ℝ) ∧
        0 < (antiDerivF ⟨0, by decide⟩ n 6 - antiDerivF ⟨0, by decide⟩ n 4) /
        (coeffQ ⟨0, by decide⟩ n : ℝ) :=
      ⟨div_pos (I1_pos_01 _ (Or.inl rfl) hn) (Int.cast_pos.mpr (coeffQ_sign_0 n)),
       div_pos (I2_pos_all _ hn) (Int.cast_pos.mpr (coeffQ_sign_0 n))⟩
    have q1p : (antiDerivF ⟨1, by decide⟩ n 4 - antiDerivF ⟨1, by decide⟩ n 3) /
        (coeffQ ⟨1, by decide⟩ n : ℝ) < 0 ∧
        (antiDerivF ⟨1, by decide⟩ n 6 - antiDerivF ⟨1, by decide⟩ n 4) /
        (coeffQ ⟨1, by decide⟩ n : ℝ) < 0 :=
      ⟨div_neg_of_pos_of_neg (I1_pos_01 _ (Or.inr rfl) hn) (Int.cast_lt_zero.mpr (coeffQ_sign_1 n)),
       div_neg_of_pos_of_neg (I2_pos_all _ hn) (Int.cast_lt_zero.mpr (coeffQ_sign_1 n))⟩
    have q2p : 0 < (antiDerivF ⟨2, by decide⟩ n 4 - antiDerivF ⟨2, by decide⟩ n 3) /
        (coeffQ ⟨2, by decide⟩ n : ℝ) ∧
        (antiDerivF ⟨2, by decide⟩ n 6 - antiDerivF ⟨2, by decide⟩ n 4) /
        (coeffQ ⟨2, by decide⟩ n : ℝ) < 0 :=
      ⟨div_pos_of_neg_of_neg (I1_neg_23 _ (Or.inl rfl) hn) (Int.cast_lt_zero.mpr (coeffQ_sign_2 n)),
       div_neg_of_pos_of_neg (I2_pos_all _ hn) (Int.cast_lt_zero.mpr (coeffQ_sign_2 n))⟩
    have q3p : (antiDerivF ⟨3, by decide⟩ n 4 - antiDerivF ⟨3, by decide⟩ n 3) /
        (coeffQ ⟨3, by decide⟩ n : ℝ) < 0 ∧
        0 < (antiDerivF ⟨3, by decide⟩ n 6 - antiDerivF ⟨3, by decide⟩ n 4) /
        (coeffQ ⟨3, by decide⟩ n : ℝ) :=
      ⟨div_neg_of_neg_of_pos (I1_neg_23 _ (Or.inr rfl) hn) (Int.cast_pos.mpr (coeffQ_sign_3 n)),
       div_pos (I2_pos_all _ hn) (Int.cast_pos.mpr (coeffQ_sign_3 n))⟩
    have h0 := hL_eq ⟨0, by decide⟩
    have h1 := hL_eq ⟨1, by decide⟩
    have h2 := hL_eq ⟨2, by decide⟩
    have h3 := hL_eq ⟨3, by decide⟩
    -- Pick matching quadrant (`L > 0`) and opposite quadrant (`L < 0`) → contradiction!
    rcases lt_trichotomy (w1 : ℝ) 0 with h1n | h1z | h1p
    · rcases lt_trichotomy (w2 : ℝ) 0 with h2n | h2z | h2p
      · nlinarith [q0p.1, q0p.2, q1p.1, q1p.2]
      · nlinarith [q0p.1, q1p.1]
      · nlinarith [q2p.1, q2p.2, q3p.1, q3p.2]
    · have hw2 : (w2 : ℝ) ≠ 0 := by
        have h1' : w1 = 0 := Int.cast_eq_zero.mp h1z
        exact Int.cast_ne_zero.mpr (fun h2' => hw ⟨h1', h2'⟩)
      rcases lt_or_gt_of_ne hw2 with h2n | h2p
      · nlinarith [q0p.2, q1p.2]
      · nlinarith [q0p.2, q1p.2]
    · rcases lt_trichotomy (w2 : ℝ) 0 with h2n | h2z | h2p
      · nlinarith [q2p.1, q2p.2, q3p.1, q3p.2]
      · nlinarith [q0p.1, q1p.1]
      · nlinarith [q0p.1, q0p.2, q1p.1, q1p.2]

end FourQuadrants

/-!
## 6. Master Simultaneous-Approximation Reduction & Exponential Rational Inequalities
-/

section MasterReduction

/-- General step inequality: for ANY `n ≥ 1`, `A_lcm` upper-bounding `lcmUpTo (300 * n)`,
and integer form `L = w0 + w1 * log(4/3) + w2 * log(3/2)` with `(w0, w1, w2) ≠ (0, 0, 0)`:
`1 ≤ 60 * A_lcm * ((9133/500)^150)^(2*n) * |L| + (|w1| + 3*|w2|) * A_lcm * ((2729/12500)^150)^(2*n)`. -/
private theorem master_step_ineq {n : ℕ} (hn : 1 ≤ n) {A_lcm : ℝ}
    (hA : (lcmUpTo (300 * n) : ℝ) ≤ A_lcm) (w0 w1 w2 : ℤ)
    (hne : w0 ≠ 0 ∨ w1 ≠ 0 ∨ w2 ≠ 0) :
    (1 : ℝ) ≤
      60 * A_lcm * (((9133 : ℝ) / 500) ^ 150) ^ (2 * n) *
        |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| +
      (|(w1 : ℝ)| + 3 * |(w2 : ℝ)|) * A_lcm * (((2729 : ℝ) / 12500) ^ 150) ^ (2 * n) := by
  obtain ⟨j, hj_ne⟩ := exists_quadrant_nonzero hn w0 w1 w2 hne
  obtain ⟨z1, hz1⟩ := lcmUpTo_mul_ratP1_int j n
  obtain ⟨z2, hz2⟩ := lcmUpTo_mul_ratP2_int j n
  set L_nat : ℕ := lcmUpTo (300 * n)
  have hL_pos : (0 : ℝ) < (L_nat : ℝ) := Nat.cast_pos.mpr (lcmUpTo_pos _)
  have hA_nn : 0 ≤ A_lcm := le_trans hL_pos.le hA
  set N_int : ℤ := w0 * (L_nat : ℤ) * coeffQ j n - w1 * z1 - w2 * z2
  have hN_cast : (N_int : ℚ) = (L_nat : ℚ) *
      ((w0 : ℚ) * (coeffQ j n : ℚ) - (w1 : ℚ) * ratP1 j n - (w2 : ℚ) * ratP2 j n) := by
    dsimp only [N_int]
    push_cast
    rw [mul_sub, mul_sub, show (L_nat : ℚ) * ((w1 : ℚ) * ratP1 j n) =
        (w1 : ℚ) * ((L_nat : ℚ) * ratP1 j n) by ring,
      show (L_nat : ℚ) * ((w2 : ℚ) * ratP2 j n) =
        (w2 : ℚ) * ((L_nat : ℚ) * ratP2 j n) by ring, hz1, hz2]
    ring
  have hN_ne : N_int ≠ 0 := by
    intro h0
    have hq0 : (N_int : ℚ) = 0 := by exact_mod_cast h0
    rw [hN_cast, mul_eq_zero] at hq0
    rcases hq0 with hL0 | hzero
    · exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lcmUpTo_pos _))) hL0
    · exact hj_ne hzero
  have hN_abs_ge1 : (1 : ℝ) ≤ |(N_int : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |N_int| := Int.one_le_abs hN_ne
    have h1R : (1 : ℝ) ≤ ((|N_int| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h1R
  have hN_eq : (N_int : ℝ) = (L_nat : ℝ) * (coeffQ j n : ℝ) *
      ((w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)) -
      (L_nat : ℝ) * ((w1 : ℝ) * (antiDerivF j n 4 - antiDerivF j n 3) +
        (w2 : ℝ) * (antiDerivF j n 6 - antiDerivF j n 4)) := by
    have hNR : (N_int : ℝ) = (L_nat : ℝ) *
        ((w0 : ℝ) * (coeffQ j n : ℝ) - (w1 : ℝ) * (ratP1 j n : ℝ) - (w2 : ℝ) * (ratP2 j n : ℝ)) := by
      have := congrArg (fun x : ℚ => (x : ℝ)) hN_cast
      simpa using this
    rw [hNR, antiDerivF_sub_34, antiDerivF_sub_46]; ring
  have htri : |(N_int : ℝ)| ≤
      (L_nat : ℝ) * |(coeffQ j n : ℝ)| *
        |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| +
      (L_nat : ℝ) * (|(w1 : ℝ)| * |antiDerivF j n 4 - antiDerivF j n 3| +
        |(w2 : ℝ)| * |antiDerivF j n 6 - antiDerivF j n 4|) := by
    rw [hN_eq]
    calc |(L_nat : ℝ) * (coeffQ j n : ℝ) *
            ((w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)) -
          (L_nat : ℝ) * ((w1 : ℝ) * (antiDerivF j n 4 - antiDerivF j n 3) +
            (w2 : ℝ) * (antiDerivF j n 6 - antiDerivF j n 4))|
        ≤ |(L_nat : ℝ) * (coeffQ j n : ℝ) *
            ((w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2))| +
          |(L_nat : ℝ) * ((w1 : ℝ) * (antiDerivF j n 4 - antiDerivF j n 3) +
            (w2 : ℝ) * (antiDerivF j n 6 - antiDerivF j n 4))| := abs_sub _ _
      _ = (L_nat : ℝ) * |(coeffQ j n : ℝ)| *
            |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| +
          (L_nat : ℝ) * |(w1 : ℝ) * (antiDerivF j n 4 - antiDerivF j n 3) +
            (w2 : ℝ) * (antiDerivF j n 6 - antiDerivF j n 4)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hL_pos]
      _ ≤ (L_nat : ℝ) * |(coeffQ j n : ℝ)| *
            |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| +
          (L_nat : ℝ) * (|(w1 : ℝ)| * |antiDerivF j n 4 - antiDerivF j n 3| +
            |(w2 : ℝ)| * |antiDerivF j n 6 - antiDerivF j n 4|) := by
          gcongr
          calc |(w1 : ℝ) * (antiDerivF j n 4 - antiDerivF j n 3) +
                (w2 : ℝ) * (antiDerivF j n 6 - antiDerivF j n 4)|
              ≤ |(w1 : ℝ) * (antiDerivF j n 4 - antiDerivF j n 3)| +
                |(w2 : ℝ) * (antiDerivF j n 6 - antiDerivF j n 4)| := abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_mul]
  have hQ := abs_coeffQ_le j hn
  have hI1 := abs_I1_le j hn
  have hI2 := abs_I2_le j hn
  have hterm1 : (L_nat : ℝ) * |(coeffQ j n : ℝ)| *
      |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| ≤
      60 * A_lcm * (((9133 : ℝ) / 500) ^ 150) ^ (2 * n) *
        |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| := by
    have hmul : (L_nat : ℝ) * |(coeffQ j n : ℝ)| ≤
        A_lcm * (60 * (((9133 : ℝ) / 500) ^ 150) ^ (2 * n)) :=
      mul_le_mul hA hQ (abs_nonneg _) hA_nn
    have hmul' : (L_nat : ℝ) * |(coeffQ j n : ℝ)| ≤
        60 * A_lcm * (((9133 : ℝ) / 500) ^ 150) ^ (2 * n) := by linarith
    exact mul_le_mul_of_nonneg_right hmul' (abs_nonneg _)
  have hterm2 : (L_nat : ℝ) * (|(w1 : ℝ)| * |antiDerivF j n 4 - antiDerivF j n 3| +
      |(w2 : ℝ)| * |antiDerivF j n 6 - antiDerivF j n 4|) ≤
      (|(w1 : ℝ)| + 3 * |(w2 : ℝ)|) * A_lcm * (((2729 : ℝ) / 12500) ^ 150) ^ (2 * n) := by
    have hsum : |(w1 : ℝ)| * |antiDerivF j n 4 - antiDerivF j n 3| +
        |(w2 : ℝ)| * |antiDerivF j n 6 - antiDerivF j n 4| ≤
        (|(w1 : ℝ)| + 3 * |(w2 : ℝ)|) * (((2729 : ℝ) / 12500) ^ 150) ^ (2 * n) := by
      have s1 := mul_le_mul_of_nonneg_left hI1 (abs_nonneg (w1 : ℝ))
      have s2 := mul_le_mul_of_nonneg_left hI2 (abs_nonneg (w2 : ℝ))
      linarith
    have hmul := mul_le_mul hA hsum (by positivity) hA_nn
    linarith
  linarith

/-- Elementary 8-term Taylor upper bound on `Real.exp y` for `0 ≤ y ≤ 1` via `Real.exp_bound`. -/
private theorem exp_le_taylor8 {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp y ≤ (∑ m ∈ Finset.range 8, y ^ m / (m.factorial : ℝ)) +
      y ^ 8 * (9 / (Nat.factorial 8 * 8 : ℝ)) := by
  have hb := Real.exp_bound (x := y) (n := 8) (by rw [abs_of_nonneg hy0]; exact hy1) (by decide)
  rw [abs_le] at hb
  have h1 := hb.2
  rw [abs_of_nonneg hy0] at h1
  have h9 : ((8 : ℕ).succ : ℝ) / ((Nat.factorial 8 : ℝ) * (8 : ℕ)) =
      9 / (Nat.factorial 8 * 8 : ℝ) := by norm_num
  rw [h9] at h1
  linarith

/-- Certified rational bound `Real.exp (10001 / 10000) ≤ 271856 / 100000`. -/
private theorem exp_10001_le : Real.exp ((10001 : ℝ) / 10000) ≤ 271856 / 100000 := by
  have hhalf := exp_le_taylor8 (y := 10001 / 20000) (by norm_num) (by norm_num)
  have hnum : (∑ m ∈ Finset.range 8, ((10001 : ℝ) / 20000) ^ m / (m.factorial : ℝ)) +
      ((10001 : ℝ) / 20000) ^ 8 * (9 / (Nat.factorial 8 * 8 : ℝ)) ≤ 1648804 / 1000000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have hle : Real.exp ((10001 : ℝ) / 20000) ≤ 1648804 / 1000000 := le_trans hhalf hnum
  have hsplit : Real.exp ((10001 : ℝ) / 10000) =
      Real.exp ((10001 : ℝ) / 20000) * Real.exp ((10001 : ℝ) / 20000) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [hsplit]
  calc Real.exp ((10001 : ℝ) / 20000) * Real.exp ((10001 : ℝ) / 20000)
      ≤ (1648804 / 1000000 : ℝ) * (1648804 / 1000000) :=
        mul_le_mul hle hle (Real.exp_pos _).le (by norm_num)
    _ ≤ 271856 / 100000 := by norm_num

/-- Certified rational bound `Real.exp (1046 / 1000) ≤ 28463 / 10000`. -/
private theorem exp_1046_le : Real.exp ((1046 : ℝ) / 1000) ≤ 28463 / 10000 := by
  have hhalf := exp_le_taylor8 (y := 1046 / 2000) (by norm_num) (by norm_num)
  have hnum : (∑ m ∈ Finset.range 8, ((1046 : ℝ) / 2000) ^ m / (m.factorial : ℝ)) +
      ((1046 : ℝ) / 2000) ^ 8 * (9 / (Nat.factorial 8 * 8 : ℝ)) ≤ 1687082 / 1000000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have hle : Real.exp ((1046 : ℝ) / 2000) ≤ 1687082 / 1000000 := le_trans hhalf hnum
  have hsplit : Real.exp ((1046 : ℝ) / 1000) =
      Real.exp ((1046 : ℝ) / 2000) * Real.exp ((1046 : ℝ) / 2000) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [hsplit]
  calc Real.exp ((1046 : ℝ) / 2000) * Real.exp ((1046 : ℝ) / 2000)
      ≤ (1687082 / 1000000 : ℝ) * (1687082 / 1000000) :=
        mul_le_mul hle hle (Real.exp_pos _).le (by norm_num)
    _ ≤ 28463 / 10000 := by norm_num

/-- Master parameter-choice lemma: given `rQ > 1`, `0 < rE < 1`, `κ = κNum / 100`,
`rQ ^ 100 * rE ^ κNum ≤ 1`, and an `lcm` bound `∀ n ≥ N₀, lcmUpTo (300*n) ≤ aLcm^(300*n)`
with `rQ = aLcm * (9133/500)` and `rE = aLcm * (2729/12500)`, any form `L = w0 + w1 log(4/3) + w2 log(3/2)`
with `(|w1| + 3|w2|) ≤ B * H` (`B > 0`, `H ≥ 1`) satisfies:
`1 / (120 * rQ^(300 * N₀) * (2 * B)^(κNum/100)) * H^(-κNum/100) ≤ |L|`! -/
private theorem linear_form_lower_of_lcm_bound {aLcm : ℝ} (ha : 0 < aLcm)
    {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    (hlcm : ∀ n : ℕ, N₀ ≤ n → (lcmUpTo (300 * n) : ℝ) ≤ aLcm ^ (300 * n))
    {κNum : ℕ} (hκ : (aLcm * (9133 / 500 : ℝ)) ^ 100 * (aLcm * (2729 / 12500 : ℝ)) ^ κNum ≤ 1)
    (hrE_lt1 : aLcm * (2729 / 12500 : ℝ) < 1)
    (hrQ_ge1 : 1 ≤ aLcm * (9133 / 500 : ℝ))
    {B H : ℝ} (hB : 1 ≤ B) (hH : 1 ≤ H)
    {w0 w1 w2 : ℤ} (hne : w0 ≠ 0 ∨ w1 ≠ 0 ∨ w2 ≠ 0)
    (hw_le : |(w1 : ℝ)| + 3 * |(w2 : ℝ)| ≤ B * H) :
    (1 / (120 * (aLcm * (9133 / 500 : ℝ)) ^ (300 * N₀) *
        (2 * B) ^ ((κNum : ℝ) / 100))) * H ^ (-((κNum : ℝ) / 100)) ≤
      |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| := by
  set rQ : ℝ := aLcm * (9133 / 500 : ℝ)
  set rE : ℝ := aLcm * (2729 / 12500 : ℝ)
  set rE300 : ℝ := (rE ^ 150) ^ 2
  set κ : ℝ := (κNum : ℝ) / 100
  have hrQ_pos : 0 < rQ := by positivity
  have hrE_pos : 0 < rE := by positivity
  have hrE300_pos : 0 < rE300 := pow_pos (pow_pos hrE_pos 150) 2
  have hrE300_lt1 : rE300 < 1 :=
    pow_lt_one₀ (pow_nonneg hrE_pos.le 150) (pow_lt_one₀ hrE_pos.le hrE_lt1 (by decide)) (by decide)
  have hrE300_eq : rE300 = rE ^ 300 := by dsimp only [rE300]; rw [← pow_mul]
  have hQ_le_E : ∀ m : ℕ, rQ ^ m ≤ (rE ^ m) ^ (-κ) := by
    intro m
    have hpow100 : (rQ ^ m) ^ (100 : ℕ) * (rE ^ m) ^ κNum ≤ 1 := by
      calc (rQ ^ m) ^ 100 * (rE ^ m) ^ κNum
          = (rQ ^ 100) ^ m * (rE ^ κNum) ^ m := by
              rw [← pow_mul, ← pow_mul, mul_comm m 100, mul_comm m κNum, pow_mul, pow_mul]
        _ = (rQ ^ 100 * rE ^ κNum) ^ m := (mul_pow _ _ _).symm
        _ ≤ 1 ^ m := pow_le_pow_left₀ (by positivity) hκ m
        _ = 1 := one_pow m
    have hrE_m_pos : 0 < rE ^ m := pow_pos hrE_pos m
    have hle1 : (rQ ^ m) ^ (100 : ℝ) * (rE ^ m) ^ (κNum : ℝ) ≤ 1 := by
      rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      exact hpow100
    have hle2 : rQ ^ m ≤ ((rE ^ m) ^ (-(κNum : ℝ))) ^ ((1 : ℝ) / 100) := by
      have h1 : (rQ ^ m) ^ (100 : ℝ) ≤ (rE ^ m) ^ (-(κNum : ℝ)) := by
        rw [Real.rpow_neg hrE_m_pos.le, ← one_div, le_div_iff₀ (by positivity)]
        exact hle1
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
      rw [← Real.rpow_mul (by positivity)] at h2
      simpa using h2
    rw [← Real.rpow_mul hrE_m_pos.le] at hle2
    have hexp : -(κNum : ℝ) * (1 / 100 : ℝ) = -κ := by dsimp only [κ]; ring
    rwa [hexp] at hle2
  -- Find minimal `n ≥ N₀` with `2 * B * H * rE300 ^ n ≤ 1`.
  have hex : ∃ n : ℕ, N₀ ≤ n ∧ 2 * B * H * rE300 ^ n ≤ 1 := by
    have htend : Filter.Tendsto (fun n : ℕ => 2 * B * H * rE300 ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrE300_pos.le hrE300_lt1).const_mul (2 * B * H)
    have hev := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
      (Filter.eventually_ge_atTop N₀)
    rcases hev.exists with ⟨n, hn1, hn2⟩
    exact ⟨n, hn2, le_of_lt hn1⟩
  classical
  set n := Nat.find hex
  have hn_spec : N₀ ≤ n ∧ 2 * B * H * rE300 ^ n ≤ 1 := Nat.find_spec hex
  have hn1 : 1 ≤ n := le_trans hN₀ hn_spec.1
  have hstep := master_step_ineq hn1 (hlcm n hn_spec.1) w0 w1 w2 hne
  have hrewQ : aLcm ^ (300 * n) * (((9133 : ℝ) / 500) ^ 150) ^ (2 * n) = rQ ^ (300 * n) := by
    rw [← pow_mul, show 150 * (2 * n) = 300 * n by omega, ← mul_pow]
  have hrewE : aLcm ^ (300 * n) * (((2729 : ℝ) / 12500) ^ 150) ^ (2 * n) = rE300 ^ n := by
    rw [hrE300_eq, ← pow_mul, show 150 * (2 * n) = 300 * n by omega, ← mul_pow, ← pow_mul]
  rw [mul_assoc 60, hrewQ, mul_assoc _ (aLcm ^ (300 * n)), hrewE] at hstep
  have herr_le : (|(w1 : ℝ)| + 3 * |(w2 : ℝ)|) * rE300 ^ n ≤ 1 / 2 := by
    calc (|(w1 : ℝ)| + 3 * |(w2 : ℝ)|) * rE300 ^ n
        ≤ (B * H) * rE300 ^ n := mul_le_mul_of_nonneg_right hw_le (pow_nonneg hrE300_pos.le n)
      _ = (2 * B * H * rE300 ^ n) / 2 := by
          rw [mul_assoc 2, mul_assoc 2, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      _ ≤ 1 / 2 := div_le_div_of_nonneg_right hn_spec.2 (by norm_num)
  have hL_ge : 1 / 2 ≤ 60 * rQ ^ (300 * n) *
      |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| := by
    linarith
  -- Bound `rQ ^ (300 * n)` in terms of `rQ ^ (300 * N₀) * (2 * B * H) ^ κ`!
  have hrQ_bound : rQ ^ (300 * n) ≤ rQ ^ (300 * N₀) * (2 * B * H) ^ κ := by
    by_cases hne_N : n = N₀
    · rw [hne_N]
      have hge1 : 1 ≤ (2 * B * H) ^ κ :=
        Real.one_le_rpow (by nlinarith) (by dsimp only [κ]; positivity)
      nlinarith [pow_pos hrQ_pos (300 * N₀)]
    · have hgt : N₀ < n := lt_of_le_of_ne hn_spec.1 (Ne.symm hne_N)
      have hmin := Nat.find_min hex (show n - 1 < n by omega)
      push Not at hmin
      have hprev : 1 < 2 * B * H * rE300 ^ (n - 1) := hmin (by omega)
      have hinv : (2 * B * H)⁻¹ < rE ^ (300 * (n - 1)) := by
        rw [hrE300_eq, ← pow_mul] at hprev
        rw [inv_lt_iff_one_lt_mul₀' (by positivity)]; exact hprev
      have hE_neg : (rE ^ (300 * (n - 1))) ^ (-κ) ≤ (2 * B * H) ^ κ := by
        have hκ_nn : 0 ≤ κ := by dsimp only [κ]; positivity
        have h1 : (rE ^ (300 * (n - 1))) ^ (-κ) ≤ ((2 * B * H)⁻¹) ^ (-κ) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hinv.le hκ_nn)
        rwa [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg] at h1
      have hQ_prev : rQ ^ (300 * (n - 1)) ≤ (2 * B * H) ^ κ :=
        le_trans (hQ_le_E (300 * (n - 1))) hE_neg
      have hsplit : 300 * n = 300 + 300 * (n - 1) := by omega
      have hN0_pow : rQ ^ 300 ≤ rQ ^ (300 * N₀) :=
        pow_le_pow_right₀ hrQ_ge1 (by omega)
      rw [hsplit, pow_add]
      exact mul_le_mul hN0_pow hQ_prev (by positivity) (by positivity)
  have hmul_pow : (2 * B * H) ^ κ = (2 * B) ^ κ * H ^ κ :=
    Real.mul_rpow (by positivity) (by positivity)
  have hden_pos : 0 < 120 * rQ ^ (300 * N₀) * (2 * B) ^ κ := by positivity
  have hL_ge2 : 1 ≤ 120 * (rQ ^ (300 * N₀) * (2 * B * H) ^ κ) *
      |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| := by
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrQ_bound (by norm_num : (0 : ℝ) ≤ 60))
      (abs_nonneg ((w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)))
    linarith
  rw [hmul_pow] at hL_ge2
  have hH_pos : 0 < H ^ κ := by positivity
  rw [Real.rpow_neg (by positivity), div_mul_eq_mul_div, one_mul,
    div_le_iff₀ hden_pos, inv_le_iff_one_le_mul₀' hH_pos]
  linarith [show H ^ κ * (|(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) +
      (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| * (120 * rQ ^ (300 * N₀) * (2 * B) ^ κ)) =
    120 * (rQ ^ (300 * N₀) * ((2 * B) ^ κ * H ^ κ)) *
      |(w0 : ℝ) + (w1 : ℝ) * Real.log ((4 : ℝ) / 3) + (w2 : ℝ) * Real.log ((3 : ℝ) / 2)| by ring]

-- Pure-`ℕ` verification of the two master exponent inequalities (ALL exponents ≤ 200 < 256!):
-- 1. PNT (`κ = 749/100`): `(271856/100000 * 9133/500)^100 * (271856/100000 * 2729/12500)^749 ≤ 1`
--    Simplify factors cleanly: `rQ_pnt = 271856 * 9133 / (5 * 10^7)`, `rE_pnt = 271856 * 2729 / (125 * 10^7)`.
--    Use rounded rationals `rQ_pnt ≤ 4966 / 100 = 2483 / 50` and `rE_pnt ≤ 59352 / 100000 = 7419 / 12500`!
--    Check: `(2483/50)^100 * (7419/12500)^749 < 1` (since `49.66^100 * 0.59352^749 = 0.798 < 1`!).
private theorem pnt_exp_nat_le :
    (2483 ^ 100) * ((7419 ^ 150) * (7419 ^ 150) * (7419 ^ 150) * (7419 ^ 150) * (7419 ^ 149)) ≤
    (50 ^ 100) * ((12500 ^ 150) * (12500 ^ 150) * (12500 ^ 150) * (12500 ^ 150) * (12500 ^ 149)) :=
  Nat.le_of_ble_eq_true rfl

private theorem pnt_rQ_rE_le_one :
    ((271856 / 100000 : ℝ) * (9133 / 500)) ^ 100 *
      ((271856 / 100000 : ℝ) * (2729 / 12500)) ^ 749 ≤ 1 := by
  have hQ : (271856 / 100000 : ℝ) * (9133 / 500) ≤ 2483 / 50 := by norm_num
  have hE : (271856 / 100000 : ℝ) * (2729 / 12500) ≤ 7419 / 12500 := by norm_num
  have h1 := pow_le_pow_left₀ (by norm_num) hQ 100
  have h2 := pow_le_pow_left₀ (by norm_num) hE 749
  refine le_trans (mul_le_mul h1 h2 (by positivity) (by positivity)) ?_
  have hsplit : (749 : ℕ) = 150 + 150 + 150 + 150 + 149 := by decide
  have hR : (((2483 ^ 100) * ((7419 ^ 150) * (7419 ^ 150) * (7419 ^ 150) *
        (7419 ^ 150) * (7419 ^ 149)) : ℕ) : ℝ) ≤
      (((50 ^ 100) * ((12500 ^ 150) * (12500 ^ 150) * (12500 ^ 150) *
        (12500 ^ 150) * (12500 ^ 149)) : ℕ) : ℝ) := Nat.cast_le.mpr pnt_exp_nat_le
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
  rw [hsplit, div_pow, div_pow, div_mul_div_comm, div_le_one (by positivity)]
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  exact hR

-- 2. Track A Explicit (`κ = 831/100`):
--    `rQ_exp = 28463/10000 * 9133/500 ≤ 52`, `rE_exp = 28463/10000 * 2729/12500 ≤ 62141 / 100000`!
--    Check: `52^100 * 0.62141^831 = 0.785 < 1`!
private theorem exp_831_nat_le :
    (52 ^ 100) * ((62141 ^ 200) * (62141 ^ 200) * (62141 ^ 200) * (62141 ^ 200) * (62141 ^ 31)) ≤
    (100000 ^ 200) * (100000 ^ 200) * (100000 ^ 200) * (100000 ^ 200) * (100000 ^ 31) :=
  Nat.le_of_ble_eq_true rfl

private theorem exp_rQ_rE_le_one :
    ((28463 / 10000 : ℝ) * (9133 / 500)) ^ 100 *
      ((28463 / 10000 : ℝ) * (2729 / 12500)) ^ 831 ≤ 1 := by
  have hQ : (28463 / 10000 : ℝ) * (9133 / 500) ≤ 52 := by norm_num
  have hE : (28463 / 10000 : ℝ) * (2729 / 12500) ≤ 62141 / 100000 := by norm_num
  have h1 := pow_le_pow_left₀ (by norm_num) hQ 100
  have h2 := pow_le_pow_left₀ (by norm_num) hE 831
  refine le_trans (mul_le_mul h1 h2 (by positivity) (by positivity)) ?_
  have hsplit : (831 : ℕ) = 200 + 200 + 200 + 200 + 31 := by decide
  have hR : (((52 ^ 100) * ((62141 ^ 200) * (62141 ^ 200) * (62141 ^ 200) *
        (62141 ^ 200) * (62141 ^ 31)) : ℕ) : ℝ) ≤
      (((100000 ^ 200) * (100000 ^ 200) * (100000 ^ 200) *
        (100000 ^ 200) * (100000 ^ 31) : ℕ) : ℝ) := Nat.cast_le.mpr exp_831_nat_le
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
  rw [hsplit, div_pow, mul_div_assoc', div_le_one (by positivity)]
  rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  exact hR

private theorem basis_change_log2_log3 (u0 u1 u2 : ℤ) :
    (u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3 =
      (u0 : ℝ) + ((u1 + u2 : ℤ) : ℝ) * Real.log ((4 : ℝ) / 3) +
        ((u1 + 2 * u2 : ℤ) : ℝ) * Real.log ((3 : ℝ) / 2) := by
  have h2 : Real.log (2 : ℝ) = Real.log ((4 : ℝ) / 3) + Real.log ((3 : ℝ) / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; congr 1; norm_num
  have h3 : Real.log (3 : ℝ) = Real.log ((4 : ℝ) / 3) + 2 * Real.log ((3 : ℝ) / 2) := by
    rw [show 2 * Real.log ((3 : ℝ) / 2) = Real.log (((3 : ℝ) / 2) ^ 2) by
        rw [Real.log_pow]; push_cast; ring,
      ← Real.log_mul (by norm_num) (by norm_num)]
    congr 1; norm_num
  rw [h2, h3]; push_cast; ring

private theorem basis_change_2term (k S : ℕ) :
    (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 =
      (0 : ℤ) + (((S : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.log ((4 : ℝ) / 3) +
        (((S : ℤ) - 2 * (k : ℤ) : ℤ) : ℝ) * Real.log ((3 : ℝ) / 2) := by
  have h := basis_change_log2_log3 0 (S : ℤ) (-(k : ℤ))
  push_cast at h ⊢
  linarith

private theorem log_4_3_gt_quarter : (1 / 4 : ℝ) < Real.log ((4 : ℝ) / 3) := by
  have h : Real.exp ((1 : ℝ) / 4) < 4 / 3 := by
    have ht := exp_le_taylor8 (y := 1 / 4) (by norm_num) (by norm_num)
    have hn : (∑ m ∈ Finset.range 8, ((1 : ℝ) / 4) ^ m / (m.factorial : ℝ)) +
        ((1 : ℝ) / 4) ^ 8 * (9 / (Nat.factorial 8 * 8 : ℝ)) < 4 / 3 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    exact lt_of_le_of_lt ht hn
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
  exact h

private theorem log_3_2_gt_quarter : (1 / 4 : ℝ) < Real.log ((3 : ℝ) / 2) := by
  exact lt_trans log_4_3_gt_quarter (Real.log_lt_log (by norm_num) (by norm_num))

private theorem two_term_easy_cases {k S : ℕ} (hk : 1 ≤ k) (h : S ≤ k ∨ 2 * k ≤ S) :
    (1 / 4 : ℝ) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rcases h with hle | hge
  · have hleR : (S : ℝ) ≤ k := by exact_mod_cast hle
    have hdiff : (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 ≥ (k : ℝ) * Real.log ((3 : ℝ) / 2) := by
      rw [Real.log_div (by norm_num) (by norm_num)]; nlinarith
    have hge14 : (1 / 4 : ℝ) ≤ (k : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by
      nlinarith [log_3_2_gt_quarter]
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact hge14
  · have hgeR : 2 * (k : ℝ) ≤ S := by exact_mod_cast hge
    have hdiff : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≥ (k : ℝ) * Real.log ((4 : ℝ) / 3) := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show Real.log (4 : ℝ) = 2 * Real.log 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring]
      nlinarith
    have hge14 : (1 / 4 : ℝ) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
      nlinarith [log_4_3_gt_quarter]
    rw [abs_of_nonneg (by linarith)]
    exact hge14

private theorem cycle_period_from_rhin {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hRhin : ∀ k S : ℕ, 1 ≤ k → 1 ≤ S → c * (k : ℝ) ^ (-κ) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|)
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (3 * c) ^ (1 / (κ + 1)) * (syrCycleMin n₀ k : ℝ) ^ (1 / (κ + 1)) < (k : ℝ) := by
  have hS_pos : 1 ≤ syracuseExpSum k n₀ := by
    have hk' : 0 < k := hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk')
    simp only [syracuseExpSum]
    have hv := syracuseVal_pos (Nat.odd_iff.mp (syracuseIter_odd hodd m))
    omega
  have hgap := syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
  have hlow := hRhin k (syracuseExpSum k n₀) hk hS_pos
  have hpos_gap : 0 < (syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    have hpow := syracuse_cycle_pow_lt hk hcyc
    have hpowR : (3 : ℝ) ^ k < (2 : ℝ) ^ syracuseExpSum k n₀ := by exact_mod_cast hpow
    have hlog := Real.log_lt_log (by positivity) hpowR
    rw [Real.log_pow, Real.log_pow] at hlog
    linarith
  rw [abs_of_pos hpos_gap] at hlow
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) := by
    rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j, _, hj⟩
    have hj_gt1 := syracuseIter_gt_one_of_cycle hn hodd hk hcyc j
    rw [hj] at hj_gt1
    exact Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcomb : c * (k : ℝ) ^ (-κ) < (k : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)) := lt_of_le_of_lt hlow hgap
  have hmul : 3 * c * (syrCycleMin n₀ k : ℝ) < (k : ℝ) ^ (κ + 1) := by
    have h1 : 3 * (syrCycleMin n₀ k : ℝ) * (c * (k : ℝ) ^ (-κ)) < (k : ℝ) := by
      rwa [lt_div_iff₀' (by positivity)] at hcomb
    have h2 := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hk_pos κ)
    rw [mul_assoc, mul_assoc, mul_assoc c, ← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero, mul_one] at h2
    have h3 : (k : ℝ) * (k : ℝ) ^ κ = (k : ℝ) ^ (κ + 1) := by
      rw [Real.rpow_add hk_pos, Real.rpow_one, mul_comm]
    linarith
  have hpow := Real.rpow_lt_rpow (by positivity) hmul (by positivity : (0 : ℝ) < 1 / (κ + 1))
  rw [Real.mul_rpow (by positivity) hnmin_pos.le, ← Real.rpow_mul hk_pos.le,
    mul_one_div_cancel (by positivity : κ + 1 ≠ 0), Real.rpow_one] at hpow
  exact hpow

end MasterReduction

/-!
## 7. Track A — Unconditional Zero-PNT Explicit Linear-Form Measures (`κ = 831 / 100`)
-/

section TrackAExplicit

private theorem pow52_60_le : 52 ^ 60 ≤ 92 * 10 ^ 101 :=
  Nat.le_of_ble_eq_true rfl

private theorem pow52_300_le : (52 : ℝ) ^ 300 ≤ (10 : ℝ) ^ 515 := by
  have h60R : (52 : ℝ) ^ 60 ≤ 92 * (10 : ℝ) ^ 101 := by
    have := Nat.cast_le (α := ℝ).mpr pow52_60_le
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
  calc (52 : ℝ) ^ 300 = ((52 : ℝ) ^ 60) ^ 5 := by rw [← pow_mul]
    _ ≤ (92 * (10 : ℝ) ^ 101) ^ 5 := pow_le_pow_left₀ (by positivity) h60R 5
    _ = (92 : ℝ) ^ 5 * (10 : ℝ) ^ 505 := by rw [mul_pow, ← pow_mul]
    _ ≤ (10 : ℝ) ^ 10 * (10 : ℝ) ^ 505 := by
        gcongr; norm_num
    _ = (10 : ℝ) ^ 515 := by rw [← pow_add]

private theorem exp_lcm_bound_300 :
    ∀ n : ℕ, 1 ≤ n → (lcmUpTo (300 * n) : ℝ) ≤ (28463 / 10000 : ℝ) ^ (300 * n) := by
  intro n hn
  have h1 := smooth27720_lcm_le_exp (300 * n) (by omega)
  change (lcmUpTo (300 * n) : ℝ) ≤ Real.exp ((1046 / 1000 : ℝ) * (300 * n : ℕ)) at h1
  rw [mul_comm (1046 / 1000 : ℝ), Real.exp_nat_mul] at h1
  exact le_trans h1 (pow_le_pow_left₀ (Real.exp_pos _).le exp_1046_le (300 * n))

/-- **Unconditional Zero-PNT Explicit Linear-Form Lower Bound (`κ = 831 / 100 = 8.31`)**:
for ALL positive integers `k ≥ 1, S ≥ 1`,
`(10 : ℝ) ^ (-526 : ℤ) * (k : ℝ) ^ (-(831 / 100 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|`. -/
theorem explicit_rhin_log2_log3_831 (k S : ℕ) (hk : 1 ≤ k) (_hS : 1 ≤ S) :
    (10 : ℝ) ^ (-526 : ℤ) * (k : ℝ) ^ (-(831 / 100 : ℝ)) ≤
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  by_cases hband : S ≤ k ∨ 2 * k ≤ S
  · have h14 := two_term_easy_cases hk hband
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hpow_le1 : (k : ℝ) ^ (-(831 / 100 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)
    have hc_le : (10 : ℝ) ^ (-526 : ℤ) ≤ 1 / 4 := by
      rw [zpow_neg, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
      exact le_trans (by norm_num : (4 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by decide))
    calc (10 : ℝ) ^ (-526 : ℤ) * (k : ℝ) ^ (-(831 / 100 : ℝ))
        ≤ (1 / 4 : ℝ) * 1 := mul_le_mul hc_le hpow_le1 (by positivity) (by norm_num)
      _ ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by linarith
  · push Not at hband
    have hw : |(((S : ℤ) - (k : ℤ) : ℤ) : ℝ)| + 3 * |(((S : ℤ) - 2 * (k : ℤ) : ℤ) : ℝ)| ≤
        4 * (k : ℝ) := by
      have h1 : (k : ℝ) < S := by exact_mod_cast hband.1
      have h2 : (S : ℝ) < 2 * k := by exact_mod_cast hband.2
      push_cast
      rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
      linarith
    have hne : (0 : ℤ) ≠ 0 ∨ (S : ℤ) - (k : ℤ) ≠ 0 ∨ (S : ℤ) - 2 * (k : ℤ) ≠ 0 :=
      Or.inr (Or.inl (by omega))
    have hmain := linear_form_lower_of_lcm_bound (aLcm := 28463 / 10000) (by norm_num)
      (N₀ := 1) le_rfl exp_lcm_bound_300 (κNum := 831) exp_rQ_rE_le_one
      (by norm_num) (by norm_num) (B := 4) (H := (k : ℝ)) (by norm_num) (by exact_mod_cast hk)
      hne hw
    rw [← basis_change_2term k S] at hmain
    have hc : (10 : ℝ) ^ (-526 : ℤ) ≤
        1 / (120 * ((28463 / 10000 : ℝ) * (9133 / 500)) ^ (300 * 1) *
          (2 * 4 : ℝ) ^ ((831 : ℝ) / 100)) := by
      rw [zpow_neg, one_div, inv_le_inv₀ (by positivity) (by positivity)]
      have hQ52 : ((28463 / 10000 : ℝ) * (9133 / 500)) ^ (300 * 1) ≤ (10 : ℝ) ^ 515 := by
        rw [mul_one]
        exact le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : _ ≤ (52 : ℝ)) 300) pow52_300_le
      have h8pow : (2 * 4 : ℝ) ^ ((831 : ℝ) / 100) ≤ (8 : ℝ) ^ 9 := by
        rw [show (2 * 4 : ℝ) = 8 by norm_num, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      calc 120 * ((28463 / 10000 : ℝ) * (9133 / 500)) ^ (300 * 1) *
            (2 * 4 : ℝ) ^ ((831 : ℝ) / 100)
          ≤ 120 * (10 : ℝ) ^ 515 * (8 : ℝ) ^ 9 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hQ52 (by norm_num)) h8pow (by positivity) (by positivity)
        _ = (120 * (8 : ℝ) ^ 9) * (10 : ℝ) ^ 515 := mul_right_comm 120 ((10 : ℝ) ^ 515) ((8 : ℝ) ^ 9)
        _ ≤ (10 : ℝ) ^ 11 * (10 : ℝ) ^ 515 := by gcongr; norm_num
        _ = (10 : ℝ) ^ 526 := by rw [← pow_add]
    have hnorm : ((831 : ℕ) : ℝ) / 100 = 831 / 100 := by norm_num
    rw [hnorm] at hmain
    exact le_trans (mul_le_mul_of_nonneg_right hc (by positivity)) hmain

/-- **Unconditional Zero-PNT Explicit Full 3-Term Linear Independence Measure (`κ = 831 / 100`)**:
for ALL integers `u0, u1, u2` with `u1 ≠ 0 ∨ u2 ≠ 0`,
`(10 : ℝ) ^ (-532 : ℤ) * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(831 / 100 : ℝ)) ≤ |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3|`. -/
theorem explicit_rhin_1_log2_log3_831 (u0 u1 u2 : ℤ) (h : u1 ≠ 0 ∨ u2 ≠ 0) :
    (10 : ℝ) ^ (-532 : ℤ) * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(831 / 100 : ℝ)) ≤
      |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| := by
  set H_nat : ℕ := max u1.natAbs u2.natAbs
  have hH_ge1 : 1 ≤ H_nat := by
    rcases h with h1 | h2
    · exact le_trans (Int.natAbs_pos.mpr h1) (le_max_left _ _)
    · exact le_trans (Int.natAbs_pos.mpr h2) (le_max_right _ _)
  have hH1 : (1 : ℝ) ≤ (H_nat : ℝ) := by exact_mod_cast hH_ge1
  have hu1 : |(u1 : ℝ)| ≤ (H_nat : ℝ) := by
    have : u1.natAbs ≤ H_nat := le_max_left _ _
    have hR : (u1.natAbs : ℝ) ≤ (H_nat : ℝ) := by exact_mod_cast this
    simpa [Nat.cast_natAbs] using hR
  have hu2 : |(u2 : ℝ)| ≤ (H_nat : ℝ) := by
    have : u2.natAbs ≤ H_nat := le_max_right _ _
    have hR : (u2.natAbs : ℝ) ≤ (H_nat : ℝ) := by exact_mod_cast this
    simpa [Nat.cast_natAbs] using hR
  have hw : |((u1 + u2 : ℤ) : ℝ)| + 3 * |((u1 + 2 * u2 : ℤ) : ℝ)| ≤ 11 * (H_nat : ℝ) := by
    push_cast
    have t1 : |(u1 : ℝ) + (u2 : ℝ)| ≤ |(u1 : ℝ)| + |(u2 : ℝ)| := abs_add_le _ _
    have t2 : |(u1 : ℝ) + 2 * (u2 : ℝ)| ≤ |(u1 : ℝ)| + 2 * |(u2 : ℝ)| := by
      calc |(u1 : ℝ) + 2 * (u2 : ℝ)| ≤ |(u1 : ℝ)| + |2 * (u2 : ℝ)| := abs_add_le _ _
        _ = |(u1 : ℝ)| + 2 * |(u2 : ℝ)| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hne : u0 ≠ 0 ∨ u1 + u2 ≠ 0 ∨ u1 + 2 * u2 ≠ 0 := by
    by_contra h0; push Not at h0; omega
  have hmain := linear_form_lower_of_lcm_bound (aLcm := 28463 / 10000) (by norm_num)
    (N₀ := 1) le_rfl exp_lcm_bound_300 (κNum := 831) exp_rQ_rE_le_one
    (by norm_num) (by norm_num) (B := 11) (H := (H_nat : ℝ)) (by norm_num) hH1
    hne hw
  rw [← basis_change_log2_log3 u0 u1 u2] at hmain
  have hc : (10 : ℝ) ^ (-532 : ℤ) ≤
      1 / (120 * ((28463 / 10000 : ℝ) * (9133 / 500)) ^ (300 * 1) *
        (2 * 11 : ℝ) ^ ((831 : ℝ) / 100)) := by
    rw [zpow_neg, one_div, inv_le_inv₀ (by positivity) (by positivity)]
    have hQ52 : ((28463 / 10000 : ℝ) * (9133 / 500)) ^ (300 * 1) ≤ (10 : ℝ) ^ 515 := by
      rw [mul_one]
      exact le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : _ ≤ (52 : ℝ)) 300) pow52_300_le
    have h22pow : (2 * 11 : ℝ) ^ ((831 : ℝ) / 100) ≤ (22 : ℝ) ^ 9 := by
      rw [show (2 * 11 : ℝ) = 22 by norm_num, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    calc 120 * ((28463 / 10000 : ℝ) * (9133 / 500)) ^ (300 * 1) *
          (2 * 11 : ℝ) ^ ((831 : ℝ) / 100)
        ≤ 120 * (10 : ℝ) ^ 515 * (22 : ℝ) ^ 9 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ52 (by norm_num)) h22pow (by positivity) (by positivity)
      _ = (120 * (22 : ℝ) ^ 9) * (10 : ℝ) ^ 515 := mul_right_comm 120 ((10 : ℝ) ^ 515) ((22 : ℝ) ^ 9)
      _ ≤ (10 : ℝ) ^ 17 * (10 : ℝ) ^ 515 := by gcongr; norm_num
      _ = (10 : ℝ) ^ 532 := by rw [← pow_add]
  have hnorm : ((831 : ℕ) : ℝ) / 100 = 831 / 100 := by norm_num
  rw [hnorm] at hmain
  exact le_trans (mul_le_mul_of_nonneg_right hc (by positivity)) hmain

/-- **Unconditional Zero-PNT Explicit Universal Polynomial Cycle-Period Lower Bound (`100 / 931 ≈ 0.1074`)**:
EVERY nontrivial positive odd Syracuse cycle satisfies
`(10 : ℝ) ^ (-57 : ℤ) * (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 931) < (k : ℝ)`. -/
theorem explicit_syracuse_cycle_period_poly_lower_831
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (10 : ℝ) ^ (-57 : ℤ) * (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 931) < (k : ℝ) := by
  have h := cycle_period_from_rhin (c := (10 : ℝ) ^ (-526 : ℤ)) (κ := 831 / 100)
    (by positivity) (by norm_num) explicit_rhin_log2_log3_831 hn hodd hk hcyc
  have hexp : (1 : ℝ) / ((831 : ℝ) / 100 + 1) = 100 / 931 := by norm_num
  rw [hexp] at h
  have hc : (10 : ℝ) ^ (-57 : ℤ) ≤ (3 * (10 : ℝ) ^ (-526 : ℤ)) ^ ((100 : ℝ) / 931) := by
    have hpow : ((10 : ℝ) ^ (-57 : ℤ)) ^ ((931 : ℝ) / 100) ≤ 3 * (10 : ℝ) ^ (-526 : ℤ) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      have hle : (10 : ℝ) ^ ((-57 : ℤ) * ((931 : ℝ) / 100)) ≤ (10 : ℝ) ^ (-526 : ℤ) := by
        rw [← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith [zpow_pos (by norm_num : (0 : ℝ) < 10) (-526 : ℤ)]
    have h1 := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 100 / 931)
    rw [← Real.rpow_mul (by positivity), show ((931 : ℝ) / 100) * (100 / 931) = 1 by norm_num,
      Real.rpow_one] at h1
    exact h1
  have hnmin_nn : 0 ≤ (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 931) := by positivity
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc hnmin_nn) h

end TrackAExplicit

/-!
## 8. Track B — Mathlib `WeakPNT` Linear-Form Measures (`κ = 749 / 100 = 7.49 < 7.616`, Beating Rhin 1987!)
-/

section TrackBPNT

private theorem pnt_exists_lcm_bound_300 :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → (lcmUpTo (300 * n) : ℝ) ≤ (271856 / 100000 : ℝ) ^ (300 * n) := by
  have hev := eventually_lcmUpTo_le_exp (α := (10001 : ℝ) / 10000) (by norm_num)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨M, hM⟩
  refine ⟨max 1 M, le_max_left 1 M, fun n hn => ?_⟩
  have hge : M ≤ 300 * n := by have := le_trans (le_max_right 1 M) hn; omega
  have h1 := hM (300 * n) hge
  rw [mul_comm (10001 / 10000 : ℝ), Real.exp_nat_mul] at h1
  exact le_trans h1 (pow_le_pow_left₀ (Real.exp_pos _).le exp_10001_le (300 * n))

/-- **Unconditional Mathlib `WeakPNT` Linear-Form Lower Bound (`κ = 749 / 100 = 7.49 < 7.616` — Beating Rhin 1987!)**:
there exists `c > 0` such that for ALL `k ≥ 1, S ≥ 1`,
`c * (k : ℝ) ^ (-(749 / 100 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|`. -/
theorem pnt_rhin_linear_form_log2_log3_749 :
    ∃ c : ℝ, 0 < c ∧ ∀ k S : ℕ, 1 ≤ k → 1 ≤ S →
      c * (k : ℝ) ^ (-(749 / 100 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  rcases pnt_exists_lcm_bound_300 with ⟨N₀, hN₀, hlcm⟩
  let c0 : ℝ := 1 / (120 * ((271856 / 100000 : ℝ) * (9133 / 500)) ^ (300 * N₀) *
    (2 * 4 : ℝ) ^ ((749 : ℝ) / 100))
  refine ⟨min c0 (1 / 4), lt_min (by positivity) (by norm_num), fun k S hk _ => ?_⟩
  by_cases hband : S ≤ k ∨ 2 * k ≤ S
  · have h14 := two_term_easy_cases hk hband
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hpow_le1 : (k : ℝ) ^ (-(749 / 100 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)
    calc min c0 (1 / 4) * (k : ℝ) ^ (-(749 / 100 : ℝ))
        ≤ (1 / 4 : ℝ) * 1 := mul_le_mul (min_le_right _ _) hpow_le1 (by positivity) (by norm_num)
      _ ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by linarith
  · push Not at hband
    have hw : |(((S : ℤ) - (k : ℤ) : ℤ) : ℝ)| + 3 * |(((S : ℤ) - 2 * (k : ℤ) : ℤ) : ℝ)| ≤
        4 * (k : ℝ) := by
      have h1 : (k : ℝ) < S := by exact_mod_cast hband.1
      have h2 : (S : ℝ) < 2 * k := by exact_mod_cast hband.2
      push_cast
      rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
      linarith
    have hne : (0 : ℤ) ≠ 0 ∨ (S : ℤ) - (k : ℤ) ≠ 0 ∨ (S : ℤ) - 2 * (k : ℤ) ≠ 0 :=
      Or.inr (Or.inl (by omega))
    have hmain := linear_form_lower_of_lcm_bound (aLcm := 271856 / 100000) (by norm_num)
      (N₀ := N₀) hN₀ hlcm (κNum := 749) pnt_rQ_rE_le_one
      (by norm_num) (by norm_num) (B := 4) (H := (k : ℝ)) (by norm_num) (by exact_mod_cast hk)
      hne hw
    rw [← basis_change_2term k S] at hmain
    have hnorm : ((749 : ℕ) : ℝ) / 100 = 749 / 100 := by norm_num
    rw [hnorm] at hmain
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) hmain

/-- **Unconditional Mathlib `WeakPNT` Full 3-Term Linear Independence Measure (`κ = 749 / 100 = 7.49 < 7.616` — Beating Rhin 1987!)**:
there exists `c > 0` such that for ALL integers `u0, u1, u2` with `u1 ≠ 0 ∨ u2 ≠ 0`,
`c * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(749 / 100 : ℝ)) ≤ |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3|`. -/
theorem pnt_rhin_linear_independence_1_log2_log3_749 :
    ∃ c : ℝ, 0 < c ∧ ∀ u0 u1 u2 : ℤ, u1 ≠ 0 ∨ u2 ≠ 0 →
      c * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(749 / 100 : ℝ)) ≤
        |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| := by
  rcases pnt_exists_lcm_bound_300 with ⟨N₀, hN₀, hlcm⟩
  let c0 : ℝ := 1 / (120 * ((271856 / 100000 : ℝ) * (9133 / 500)) ^ (300 * N₀) *
    (2 * 11 : ℝ) ^ ((749 : ℝ) / 100))
  refine ⟨c0, by positivity, fun u0 u1 u2 h => ?_⟩
  set H_nat : ℕ := max u1.natAbs u2.natAbs
  have hH_ge1 : 1 ≤ H_nat := by
    rcases h with h1 | h2
    · exact le_trans (Int.natAbs_pos.mpr h1) (le_max_left _ _)
    · exact le_trans (Int.natAbs_pos.mpr h2) (le_max_right _ _)
  have hH1 : (1 : ℝ) ≤ (H_nat : ℝ) := by exact_mod_cast hH_ge1
  have hu1 : |(u1 : ℝ)| ≤ (H_nat : ℝ) := by
    have : u1.natAbs ≤ H_nat := le_max_left _ _
    have hR : (u1.natAbs : ℝ) ≤ (H_nat : ℝ) := by exact_mod_cast this
    simpa [Nat.cast_natAbs] using hR
  have hu2 : |(u2 : ℝ)| ≤ (H_nat : ℝ) := by
    have : u2.natAbs ≤ H_nat := le_max_right _ _
    have hR : (u2.natAbs : ℝ) ≤ (H_nat : ℝ) := by exact_mod_cast this
    simpa [Nat.cast_natAbs] using hR
  have hw : |((u1 + u2 : ℤ) : ℝ)| + 3 * |((u1 + 2 * u2 : ℤ) : ℝ)| ≤ 11 * (H_nat : ℝ) := by
    push_cast
    have t1 : |(u1 : ℝ) + (u2 : ℝ)| ≤ |(u1 : ℝ)| + |(u2 : ℝ)| := abs_add_le _ _
    have t2 : |(u1 : ℝ) + 2 * (u2 : ℝ)| ≤ |(u1 : ℝ)| + 2 * |(u2 : ℝ)| := by
      calc |(u1 : ℝ) + 2 * (u2 : ℝ)| ≤ |(u1 : ℝ)| + |2 * (u2 : ℝ)| := abs_add_le _ _
        _ = |(u1 : ℝ)| + 2 * |(u2 : ℝ)| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hne : u0 ≠ 0 ∨ u1 + u2 ≠ 0 ∨ u1 + 2 * u2 ≠ 0 := by
    by_contra h0; push Not at h0; omega
  have hmain := linear_form_lower_of_lcm_bound (aLcm := 271856 / 100000) (by norm_num)
    (N₀ := N₀) hN₀ hlcm (κNum := 749) pnt_rQ_rE_le_one
    (by norm_num) (by norm_num) (B := 11) (H := (H_nat : ℝ)) (by norm_num) hH1
    hne hw
  rw [← basis_change_log2_log3 u0 u1 u2] at hmain
  have hnorm : ((749 : ℕ) : ℝ) / 100 = 749 / 100 := by norm_num
  rw [hnorm] at hmain
  exact hmain

/-- **Unconditional Mathlib `WeakPNT` Universal Polynomial Cycle-Period Lower Bound (`100 / 849 ≈ 0.11778`)**:
there exists `c > 0` such that EVERY nontrivial positive odd Syracuse cycle (arbitrary wave count,
zero amplitude restriction) satisfies `c * (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 849) ≤ (k : ℝ)`. -/
theorem pnt_syracuse_cycle_period_poly_lower_749 :
    ∃ c : ℝ, 0 < c ∧ ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      c * (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 849) ≤ (k : ℝ) := by
  rcases pnt_rhin_linear_form_log2_log3_749 with ⟨c0, hc0, hRhin⟩
  refine ⟨(3 * c0) ^ ((100 : ℝ) / 849), by positivity, fun hn hodd hk hcyc => ?_⟩
  have h := cycle_period_from_rhin hc0 (by norm_num) hRhin hn hodd hk hcyc
  have hexp : (1 : ℝ) / ((749 : ℝ) / 100 + 1) = 100 / 849 := by norm_num
  rw [hexp] at h
  exact le_of_lt h

/-- **Unconditional `2 / 17` Universal Polynomial Cycle-Period Lower Bound** (clean corollary of `100 / 849 > 2 / 17`):
there exists `c > 0` such that EVERY nontrivial positive odd Syracuse cycle satisfies
`c * (syrCycleMin n₀ k : ℝ) ^ ((2 : ℝ) / 17) ≤ (k : ℝ)`. -/
theorem pnt_syracuse_cycle_period_poly_lower_2_17 :
    ∃ c : ℝ, 0 < c ∧ ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      c * (syrCycleMin n₀ k : ℝ) ^ ((2 : ℝ) / 17) ≤ (k : ℝ) := by
  rcases pnt_syracuse_cycle_period_poly_lower_749 with ⟨c, hc, h749⟩
  refine ⟨c, hc, fun {n₀ k} hn hodd hk hcyc => ?_⟩
  have hnmin_ge1 : (1 : ℝ) ≤ (syrCycleMin n₀ k : ℝ) := by
    rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j, _, hj⟩
    have hj_gt1 := syracuseIter_gt_one_of_cycle hn hodd hk hcyc j
    rw [hj] at hj_gt1
    exact_mod_cast (by omega : 1 ≤ syrCycleMin n₀ k)
  have hpow : (syrCycleMin n₀ k : ℝ) ^ ((2 : ℝ) / 17) ≤
      (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 849) :=
    Real.rpow_le_rpow_of_exponent_le hnmin_ge1 (by norm_num)
  exact le_trans (mul_le_mul_of_nonneg_left hpow hc.le) (h749 hn hodd hk hcyc)

end TrackBPNT

end
