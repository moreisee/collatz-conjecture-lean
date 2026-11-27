module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.IntegerCollatzAnd3nPlusD
public import Collatz.ChamberlandRealDynamics

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Letherman–Schleicher–Wood (1999): Entire Holomorphic Collatz Dynamics on `ℂ`

This standalone module formalizes the complex-analytic extension of both the compressed and
standard Collatz maps to entire transcendental functions on `ℂ` (Letherman, Schleicher, & Wood,
1999, *Experimental Math.* 8), proving:

1. **§1 Entire Holomorphic Extensions `collatzComplex` (Compressed) & `collatzStdComplex` (Standard)**:
   - Closed-form derivatives (`hasDerivAt_collatzComplex`, `hasDerivAt_collatzStdComplex`),
     entire holomorphicity (`differentiable_collatzComplex`, `differentiable_collatzStdComplex`),
     exact interpolation on `ℤ` and `ℕ` (`collatzComplex_intCast`, `collatzComplexIter_intCast`,
     `collatzStdComplex_natCast`, `collatzStdComplexIter_natCast`), exact restriction to
     `ChamberlandRealDynamics.chamberlandStep` (`collatzComplex_ofReal`), and exact Schwarz
     reflection symmetry (`collatzComplex_conj`, `collatzComplexIter_conj`, `collatzStdComplex_conj`).
2. **§2 Transcendental Entire Order-`1`, Type-`π` Growth Bounds**:
   - Global growth bound **`norm_collatzComplex_le`**:
     `‖collatzComplex z‖ ≤ 2 * (1 + ‖z‖) * Real.exp (Real.pi * |z.im|)` for ALL `z : ℂ`.
   - Super-polynomial imaginary-axis growth and transcendence **`collatzComplex_transcendental`**
     (not equal to any complex polynomial `p : Polynomial ℂ`), plus the exact critical vertical
     line formula **`collatzComplex_critical_line`**:
     `collatzComplex (-1/2 + I * y) = ((2 * y * Real.sinh (Real.pi * y) - 1) / 4 : ℝ) + I * y`.
3. **§3 Exact `3^k / 2^S` Cycle-Multiplier Theorem & Fatou/Julia Sign Dichotomy for EVERY Integer Cycle**:
   - Exact derivatives at every integer (`collatzComplexDeriv_intCast`, `collatzStdComplexDeriv_intCast`).
   - Exact holomorphic cycle multiplier **`hasDerivAt_collatzComplexIter_int_cycle`**:
     `HasDerivAt (collatzComplex^[S]) ((3 : ℂ)^k / (2 : ℂ)^S) (n : ℂ)`.
   - General complex attracting periodic orbit basin theorem **`exists_open_complex_attracting_basin`**
     (uniform exponential contraction on an open ball `Metric.ball z₀ r` via convex MVT on `ℂ`).
   - **Complete Fatou/Julia Sign Dichotomy**:
     * **Positive integer cycles (`collatzComplex_pos_cycle_attracting`)**: EVERY positive integer
       cycle satisfies `3^k < 2^S`, multiplier `< 1`, and possesses an explicit open complex Fatou basin!
     * **Negative integer cycles (`collatzComplex_neg_cycle_repelling`)**: EVERY negative integer
       cycle satisfies `2^S < 3^k`, multiplier `> 1` (strictly repelling in `ℂ`!), explicitly
       certified for `{-1}` (`3/2`), `{-5, -7, -10}` (`9/8`), and `{-17}` (`2187 / 2048 > 1`)!
4. **§4 Open Conjugation-Invariant Complex Fatou Basins & Equivalence to `CollatzConjecture`**:
   - Open complex basins `complexBasin0` (`0`, multiplier `1/2`), `complexBasin12` (`{1, 2}`,
     multiplier `3/4`), and `stdComplexBasin142` (`{1, 4, 2}`, multiplier `3/4`).
   - Openness, Schwarz conjugation invariance, forward/backward invariance, and exact equivalences
     **`collatzConjecture_iff_nat_mem_complexBasin12`** and
     **`collatzConjecture_iff_nat_mem_stdComplexBasin142`**.
5. **§5 Infinitely Many Repelling Fixed Points (`f'(x_k) → +∞`), Infinitely Many Critical Points, & Complex Chaos**:
   - **`exists_repelling_fixedPoint_in_interval`**: for EVERY `k ≥ 1`, a fixed point
     `x_k ∈ (2k, 2k + 1)` with `‖collatzComplexDeriv (x_k : ℂ)‖ ≥ Real.pi * k > 1` (unbounded linear
     multiplier growth!).
   - **`exists_critical_point_in_interval`**: for EVERY `k ≥ 1`, two critical points in `(2k - 1, 2k)`.
   - Complex lifts of periodic points of every exact minimal period `p ≥ 1` and uncountably many
     escaping complex orbits `‖collatzComplex^[n] z‖ → +∞`.

All results are proved 100% unconditionally using strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`).
-/

@[expose] public section

open scoped BigOperators

/-!
## §1. Entire Holomorphic Extensions `collatzComplex` & `collatzStdComplex` on `ℂ`
-/

section EntireHolomorphicExtensions

/-- Letherman–Schleicher–Wood (1999) / Chamberland (1996) entire holomorphic extension of the
compressed Collatz map to `ℂ`:
`collatzComplex z = (1 / 4) * (1 + 4 * z - (1 + 2 * z) * cos (π * z))`. -/
noncomputable def collatzComplex (z : ℂ) : ℂ :=
  (1 / 4 : ℂ) * (1 + 4 * z - (1 + 2 * z) * Complex.cos ((Real.pi : ℂ) * z))

/-- Closed-form complex derivative of `collatzComplex`:
`collatzComplexDeriv z = 1 - (1 / 2) * cos (π * z) + (π / 4) * (1 + 2 * z) * sin (π * z)`. -/
noncomputable def collatzComplexDeriv (z : ℂ) : ℂ :=
  1 - (1 / 2 : ℂ) * Complex.cos ((Real.pi : ℂ) * z) +
    ((Real.pi : ℂ) / 4) * (1 + 2 * z) * Complex.sin ((Real.pi : ℂ) * z)

/-- Entire holomorphic extension of the **standard** Collatz map (`n/2` vs `3n + 1`) to `ℂ`:
`collatzStdComplex z = (1 / 4) * (2 + 7 * z - (2 + 5 * z) * cos (π * z))`. -/
noncomputable def collatzStdComplex (z : ℂ) : ℂ :=
  (1 / 4 : ℂ) * (2 + 7 * z - (2 + 5 * z) * Complex.cos ((Real.pi : ℂ) * z))

/-- Closed-form complex derivative of `collatzStdComplex`:
`collatzStdComplexDeriv z = (1 / 4) * (7 - 5 * cos (π * z) + π * (2 + 5 * z) * sin (π * z))`. -/
noncomputable def collatzStdComplexDeriv (z : ℂ) : ℂ :=
  (1 / 4 : ℂ) * (7 - 5 * Complex.cos ((Real.pi : ℂ) * z) +
    (Real.pi : ℂ) * (2 + 5 * z) * Complex.sin ((Real.pi : ℂ) * z))

/-- Exact complex derivative of `collatzComplex` at every `z : ℂ`. -/
theorem hasDerivAt_collatzComplex (z : ℂ) :
    HasDerivAt collatzComplex (collatzComplexDeriv z) z := by
  have h1 : HasDerivAt (fun w : ℂ => 1 + 4 * w) 4 z := by
    simpa using ((hasDerivAt_id z).const_mul (4 : ℂ)).const_add (1 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => 1 + 2 * w) 2 z := by
    simpa using ((hasDerivAt_id z).const_mul (2 : ℂ)).const_add (1 : ℂ)
  have hpi : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w) (Real.pi : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (Real.pi : ℂ)
  have hcos : HasDerivAt (fun w : ℂ => Complex.cos ((Real.pi : ℂ) * w))
      (-Complex.sin ((Real.pi : ℂ) * z) * (Real.pi : ℂ)) z :=
    (Complex.hasDerivAt_cos ((Real.pi : ℂ) * z)).comp z hpi
  have hfull : HasDerivAt
      (fun w : ℂ => (1 / 4 : ℂ) * (1 + 4 * w - (1 + 2 * w) * Complex.cos ((Real.pi : ℂ) * w)))
      ((1 / 4 : ℂ) * (4 - (2 * Complex.cos ((Real.pi : ℂ) * z) +
        (1 + 2 * z) * (-Complex.sin ((Real.pi : ℂ) * z) * (Real.pi : ℂ))))) z :=
    (h1.sub (h2.mul hcos)).const_mul (1 / 4 : ℂ)
  have hder : collatzComplexDeriv z =
      (1 / 4 : ℂ) * (4 - (2 * Complex.cos ((Real.pi : ℂ) * z) +
        (1 + 2 * z) * (-Complex.sin ((Real.pi : ℂ) * z) * (Real.pi : ℂ)))) := by
    unfold collatzComplexDeriv; ring
  rw [hder]
  exact hfull

theorem differentiable_collatzComplex : Differentiable ℂ collatzComplex :=
  fun z => (hasDerivAt_collatzComplex z).differentiableAt

theorem continuous_collatzComplex : Continuous collatzComplex :=
  differentiable_collatzComplex.continuous

theorem continuous_collatzComplexDeriv : Continuous collatzComplexDeriv := by
  unfold collatzComplexDeriv
  fun_prop

theorem differentiable_collatzComplexIter (k : ℕ) : Differentiable ℂ (collatzComplex^[k]) := by
  induction k with
  | zero => exact differentiable_id
  | succ k ih =>
    have hfun : (collatzComplex^[k + 1]) = collatzComplex ∘ (collatzComplex^[k]) := by
      funext z; exact Function.iterate_succ_apply' collatzComplex k z
    rw [hfun]
    exact differentiable_collatzComplex.comp ih

theorem continuous_collatzComplexIter (k : ℕ) : Continuous (collatzComplex^[k]) :=
  (differentiable_collatzComplexIter k).continuous

/-- Exact complex derivative of `collatzStdComplex` at every `z : ℂ`. -/
theorem hasDerivAt_collatzStdComplex (z : ℂ) :
    HasDerivAt collatzStdComplex (collatzStdComplexDeriv z) z := by
  have h1 : HasDerivAt (fun w : ℂ => 2 + 7 * w) 7 z := by
    simpa using ((hasDerivAt_id z).const_mul (7 : ℂ)).const_add (2 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => 2 + 5 * w) 5 z := by
    simpa using ((hasDerivAt_id z).const_mul (5 : ℂ)).const_add (2 : ℂ)
  have hpi : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * w) (Real.pi : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (Real.pi : ℂ)
  have hcos : HasDerivAt (fun w : ℂ => Complex.cos ((Real.pi : ℂ) * w))
      (-Complex.sin ((Real.pi : ℂ) * z) * (Real.pi : ℂ)) z :=
    (Complex.hasDerivAt_cos ((Real.pi : ℂ) * z)).comp z hpi
  have hfull : HasDerivAt
      (fun w : ℂ => (1 / 4 : ℂ) * (2 + 7 * w - (2 + 5 * w) * Complex.cos ((Real.pi : ℂ) * w)))
      ((1 / 4 : ℂ) * (7 - (5 * Complex.cos ((Real.pi : ℂ) * z) +
        (2 + 5 * z) * (-Complex.sin ((Real.pi : ℂ) * z) * (Real.pi : ℂ))))) z :=
    (h1.sub (h2.mul hcos)).const_mul (1 / 4 : ℂ)
  have hder : collatzStdComplexDeriv z =
      (1 / 4 : ℂ) * (7 - (5 * Complex.cos ((Real.pi : ℂ) * z) +
        (2 + 5 * z) * (-Complex.sin ((Real.pi : ℂ) * z) * (Real.pi : ℂ)))) := by
    unfold collatzStdComplexDeriv; ring
  rw [hder]
  exact hfull

theorem differentiable_collatzStdComplex : Differentiable ℂ collatzStdComplex :=
  fun z => (hasDerivAt_collatzStdComplex z).differentiableAt

theorem continuous_collatzStdComplex : Continuous collatzStdComplex :=
  differentiable_collatzStdComplex.continuous

theorem continuous_collatzStdComplexDeriv : Continuous collatzStdComplexDeriv := by
  unfold collatzStdComplexDeriv
  fun_prop

theorem differentiable_collatzStdComplexIter (k : ℕ) : Differentiable ℂ (collatzStdComplex^[k]) := by
  induction k with
  | zero => exact differentiable_id
  | succ k ih =>
    have hfun : (collatzStdComplex^[k + 1]) = collatzStdComplex ∘ (collatzStdComplex^[k]) := by
      funext z; exact Function.iterate_succ_apply' collatzStdComplex k z
    rw [hfun]
    exact differentiable_collatzStdComplex.comp ih

theorem continuous_collatzStdComplexIter (k : ℕ) : Continuous (collatzStdComplex^[k]) :=
  (differentiable_collatzStdComplexIter k).continuous

/-- Exact restriction of `collatzComplex` to `ℝ` equals `ChamberlandRealDynamics.chamberlandStep`. -/
theorem collatzComplex_ofReal (x : ℝ) :
    collatzComplex (x : ℂ) = (chamberlandStep x : ℂ) := by
  unfold collatzComplex chamberlandStep
  rw [← Complex.ofReal_mul, ← Complex.ofReal_cos]
  push_cast
  ring

/-- Exact restriction of `collatzComplexDeriv` to `ℝ` equals `ChamberlandRealDynamics.chamberlandDeriv`. -/
theorem collatzComplexDeriv_ofReal (x : ℝ) :
    collatzComplexDeriv (x : ℂ) = (chamberlandDeriv x : ℂ) := by
  unfold collatzComplexDeriv chamberlandDeriv
  rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

/-- Iterated real-line restriction: `(collatzComplex^[k]) (x : ℂ) = (chamberlandIter k x : ℂ)`. -/
theorem collatzComplexIter_ofReal (k : ℕ) (x : ℝ) :
    (collatzComplex^[k]) (x : ℂ) = (chamberlandIter k x : ℂ) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, collatzComplex_ofReal, ih, chamberlandIter_succ']

/-- Exact integer interpolation: `collatzComplex (n : ℂ) = (compStepInt n : ℂ)` for ALL `n : ℤ`. -/
theorem collatzComplex_intCast (n : ℤ) :
    collatzComplex (n : ℂ) = (compStepInt n : ℂ) := by
  have h1 := collatzComplex_ofReal (n : ℝ)
  rw [chamberlandStep_int] at h1
  simpa using h1

/-- Iterated integer interpolation: `(collatzComplex^[k]) (n : ℂ) = (compIterInt k n : ℂ)`. -/
theorem collatzComplexIter_intCast (k : ℕ) (n : ℤ) :
    (collatzComplex^[k]) (n : ℂ) = (compIterInt k n : ℂ) := by
  have h1 := collatzComplexIter_ofReal k (n : ℝ)
  rw [chamberlandIter_int] at h1
  simpa using h1

/-- Exact natural-number interpolation: `collatzComplex (n : ℂ) = (compStep n : ℂ)`. -/
theorem collatzComplex_natCast (n : ℕ) :
    collatzComplex (n : ℂ) = (compStep n : ℂ) := by
  have h := collatzComplex_intCast (n : ℤ)
  rw [compStepInt_ofNat] at h
  simpa using h

/-- Iterated natural-number interpolation: `(collatzComplex^[k]) (n : ℂ) = (compIter k n : ℂ)`. -/
theorem collatzComplexIter_natCast (k n : ℕ) :
    (collatzComplex^[k]) (n : ℂ) = (compIter k n : ℂ) := by
  have h := collatzComplexIter_intCast k (n : ℤ)
  rw [compIterInt_ofNat] at h
  simpa using h

/-- Helper: `Complex.cos (π * n) = (-1)^n` (as `1` for even `n : ℤ`, `-1` for odd `n : ℤ`). -/
private theorem complex_cos_pi_mul_int (n : ℤ) :
    Complex.cos ((Real.pi : ℂ) * (n : ℂ)) = if n % 2 = 0 then (1 : ℂ) else (-1 : ℂ) := by
  have hreal : Complex.cos ((Real.pi : ℂ) * (n : ℂ)) = (Real.cos ((n : ℝ) * Real.pi) : ℂ) := by
    rw [mul_comm, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_cos]
  rw [hreal, Real.cos_int_mul_pi]
  split_ifs with hev
  · have h2 : Even n := Int.even_iff.mpr hev
    rw [h2.neg_one_zpow]; norm_num
  · have hodd : Odd n := Int.odd_iff.mpr (by omega)
    rw [hodd.neg_one_zpow]; norm_num

/-- Helper: `Complex.sin (π * n) = 0` for every `n : ℤ`. -/
private theorem complex_sin_pi_mul_int (n : ℤ) :
    Complex.sin ((Real.pi : ℂ) * (n : ℂ)) = 0 := by
  have hreal : Complex.sin ((Real.pi : ℂ) * (n : ℂ)) = (Real.sin ((n : ℝ) * Real.pi) : ℂ) := by
    rw [mul_comm, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_sin]
  rw [hreal, Real.sin_int_mul_pi, Complex.ofReal_zero]

/-- Exact standard Collatz interpolation on `ℕ`: `collatzStdComplex (n : ℂ) = (collatzStep n : ℂ)`. -/
theorem collatzStdComplex_natCast (n : ℕ) :
    collatzStdComplex (n : ℂ) = (collatzStep n : ℂ) := by
  unfold collatzStdComplex collatzStep
  have hcos := complex_cos_pi_mul_int (n : ℤ)
  simp only [Int.cast_natCast] at hcos
  rw [hcos]
  by_cases hev : n % 2 = 0
  · have hevz : (n : ℤ) % 2 = 0 := by omega
    simp only [hevz, hev, ↓reduceIte]
    have hmul : (n : ℂ) = 2 * ((n / 2 : ℕ) : ℂ) := by
      have : n = 2 * (n / 2) := by omega
      exact_mod_cast this
    rw [hmul]; ring
  · have hnevz : ¬ (n : ℤ) % 2 = 0 := by omega
    simp only [hnevz, hev, ↓reduceIte]
    push_cast; ring

/-- Iterated standard Collatz interpolation: `(collatzStdComplex^[k]) (n : ℂ) = (collatzIter k n : ℂ)`. -/
theorem collatzStdComplexIter_natCast (k n : ℕ) :
    (collatzStdComplex^[k]) (n : ℂ) = (collatzIter k n : ℂ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, collatzStdComplex_natCast, ih]
    rfl

/-- **Theorem 1.1 (Exact Schwarz Reflection Symmetry)**:
`collatzComplex (conj z) = conj (collatzComplex z)` for ALL `z : ℂ`. -/
theorem collatzComplex_conj (z : ℂ) :
    collatzComplex (starRingEnd ℂ z) = starRingEnd ℂ (collatzComplex z) := by
  unfold collatzComplex
  have hcos : Complex.cos ((Real.pi : ℂ) * starRingEnd ℂ z) =
      starRingEnd ℂ (Complex.cos ((Real.pi : ℂ) * z)) := by
    rw [← Complex.cos_conj, map_mul, Complex.conj_ofReal]
  simp only [map_mul, map_sub, map_add, map_div₀, map_one, map_ofNat, hcos]

/-- Iterated Schwarz reflection symmetry for `collatzComplex`. -/
theorem collatzComplexIter_conj (k : ℕ) (z : ℂ) :
    (collatzComplex^[k]) (starRingEnd ℂ z) = starRingEnd ℂ ((collatzComplex^[k]) z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, collatzComplex_conj, ih, Function.iterate_succ_apply]

/-- Exact Schwarz reflection symmetry for `collatzStdComplex`. -/
theorem collatzStdComplex_conj (z : ℂ) :
    collatzStdComplex (starRingEnd ℂ z) = starRingEnd ℂ (collatzStdComplex z) := by
  unfold collatzStdComplex
  have hcos : Complex.cos ((Real.pi : ℂ) * starRingEnd ℂ z) =
      starRingEnd ℂ (Complex.cos ((Real.pi : ℂ) * z)) := by
    rw [← Complex.cos_conj, map_mul, Complex.conj_ofReal]
  simp only [map_mul, map_sub, map_add, map_div₀, map_one, map_ofNat, hcos]

/-- Iterated Schwarz reflection symmetry for `collatzStdComplex`. -/
theorem collatzStdComplexIter_conj (k : ℕ) (z : ℂ) :
    (collatzStdComplex^[k]) (starRingEnd ℂ z) = starRingEnd ℂ ((collatzStdComplex^[k]) z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, collatzStdComplex_conj, ih, Function.iterate_succ_apply]

end EntireHolomorphicExtensions

/-!
## §2. Transcendental Entire Order-`1`, Type-`π` Growth Bounds
-/

section TranscendentalOrderOneGrowth

/-- Elementary complex cosine growth bound: `‖Complex.cos w‖ ≤ Real.cosh w.im ≤ Real.exp |w.im|`. -/
theorem norm_complex_cos_le_exp (w : ℂ) :
    ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos]
  have htri : ‖(Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2‖ ≤
      (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-w * Complex.I)‖) / 2 := by
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
  have hre1 : (w * Complex.I).re = -w.im := by simp
  have hre2 : (-w * Complex.I).re = w.im := by simp
  rw [Complex.norm_exp, Complex.norm_exp, hre1, hre2] at htri
  have hle1 : Real.exp (-w.im) ≤ Real.exp |w.im| :=
    Real.exp_le_exp.mpr (neg_le_abs w.im)
  have hle2 : Real.exp w.im ≤ Real.exp |w.im| :=
    Real.exp_le_exp.mpr (le_abs_self w.im)
  linarith

/-- **Theorem 2.1 (Global Entire Order-`1`, Type-`π` Growth Bound)**:
for EVERY `z : ℂ`,
`‖collatzComplex z‖ ≤ 2 * (1 + ‖z‖) * Real.exp (Real.pi * |z.im|)`. -/
theorem norm_collatzComplex_le (z : ℂ) :
    ‖collatzComplex z‖ ≤ 2 * (1 + ‖z‖) * Real.exp (Real.pi * |z.im|) := by
  unfold collatzComplex
  rw [norm_mul, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num]
  have h1 : ‖1 + 4 * z‖ ≤ 1 + 4 * ‖z‖ := by
    calc ‖1 + 4 * z‖ ≤ ‖(1 : ℂ)‖ + ‖4 * z‖ := norm_add_le _ _
      _ = 1 + 4 * ‖z‖ := by rw [norm_one, norm_mul, Complex.norm_ofNat]
  have h2 : ‖(1 + 2 * z) * Complex.cos ((Real.pi : ℂ) * z)‖ ≤
      (1 + 2 * ‖z‖) * Real.exp (Real.pi * |z.im|) := by
    rw [norm_mul]
    have hlin : ‖1 + 2 * z‖ ≤ 1 + 2 * ‖z‖ := by
      calc ‖1 + 2 * z‖ ≤ ‖(1 : ℂ)‖ + ‖2 * z‖ := norm_add_le _ _
        _ = 1 + 2 * ‖z‖ := by rw [norm_one, norm_mul, Complex.norm_ofNat]
    have hcos := norm_complex_cos_le_exp ((Real.pi : ℂ) * z)
    have him : |((Real.pi : ℂ) * z).im| = Real.pi * |z.im| := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          abs_mul, abs_of_pos Real.pi_pos]
    rw [him] at hcos
    exact mul_le_mul hlin hcos (norm_nonneg _) (by positivity)
  have htri : ‖1 + 4 * z - (1 + 2 * z) * Complex.cos ((Real.pi : ℂ) * z)‖ ≤
      ‖1 + 4 * z‖ + ‖(1 + 2 * z) * Complex.cos ((Real.pi : ℂ) * z)‖ := norm_sub_le _ _
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (Real.pi * |z.im|) :=
    Real.one_le_exp (mul_nonneg (le_of_lt Real.pi_pos) (abs_nonneg _))
  have hnz : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith

/-- **Theorem 2.2 (Exact Critical Vertical Line Formula `z = -1/2 + I * y`)**:
for EVERY `y : ℝ`,
`collatzComplex (-1/2 + I * y) = ((2 * y * Real.sinh (Real.pi * y) - 1) / 4 : ℝ) + (y : ℂ) * Complex.I`. -/
theorem collatzComplex_critical_line (y : ℝ) :
    collatzComplex (-(1 / 2 : ℂ) + Complex.I * (y : ℂ)) =
      (((2 * y * Real.sinh (Real.pi * y) - 1) / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
  unfold collatzComplex
  have harg : (Real.pi : ℂ) * (-(1 / 2 : ℂ) + Complex.I * (y : ℂ)) =
      ((Real.pi * y : ℝ) : ℂ) * Complex.I - (Real.pi : ℂ) / 2 := by
    push_cast; ring
  rw [harg, Complex.cos_sub_pi_div_two, Complex.sin_mul_I]
  have hsinh : Complex.sinh ((Real.pi * y : ℝ) : ℂ) = (Real.sinh (Real.pi * y) : ℂ) :=
    (Complex.ofReal_sinh (Real.pi * y)).symm
  rw [hsinh]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_one]
  linear_combination -(1 / 2 : ℂ) * (y : ℂ) * (Real.sinh (Real.pi * y) : ℂ) * hI2

/-- Elementary exponential-over-polynomial lower bound on the imaginary axis:
for EVERY `y ≥ 1`, `‖collatzComplex (Complex.I * y)‖ ≥ (1 / 4) * y * Real.exp (Real.pi * y) - 2 * y`. -/
theorem norm_collatzComplex_imag_axis_lower {y : ℝ} (hy : 1 ≤ y) :
    (1 / 4 : ℝ) * y * Real.exp (Real.pi * y) - 2 * y ≤ ‖collatzComplex (Complex.I * (y : ℂ))‖ := by
  unfold collatzComplex
  have harg : (Real.pi : ℂ) * (Complex.I * (y : ℂ)) = ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  set c : ℝ := Real.cosh (Real.pi * y)
  have hre : ((1 / 4 : ℂ) * (1 + 4 * (Complex.I * (y : ℂ)) -
      (1 + 2 * (Complex.I * (y : ℂ))) * (c : ℂ))).im =
      y - (1 / 2) * y * c := by
    simp [Complex.mul_im, Complex.add_im, Complex.sub_im]; ring
  have hle : |y - (1 / 2) * y * c| ≤
      ‖(1 / 4 : ℂ) * (1 + 4 * (Complex.I * (y : ℂ)) -
        (1 + 2 * (Complex.I * (y : ℂ))) * (c : ℂ))‖ := by
    rw [← hre]; exact Complex.abs_im_le_norm _
  have hcosh : (1 / 2 : ℝ) * Real.exp (Real.pi * y) ≤ c := by
    dsimp only [c]
    rw [Real.cosh_eq]
    have : 0 < Real.exp (-(Real.pi * y)) := Real.exp_pos _
    linarith
  have habs : (1 / 2) * y * c - y ≤ |y - (1 / 2) * y * c| := by
    have := neg_le_abs (y - (1 / 2) * y * c)
    linarith
  nlinarith

/-- Helper: elementary factorial lower bound `x ^ (d + 1) / (d + 1)! ≤ Real.exp x` for `x ≥ 0`. -/
private theorem pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (Nat.factorial n : ℝ) ≤ Real.exp x :=
  Real.pow_div_factorial_le_exp x hx n

/-- **Theorem 2.3 (Transcendence of `collatzComplex`)**:
`collatzComplex` is a transcendental entire function: for EVERY complex polynomial
`p : Polynomial ℂ`, there exists `z : ℂ` with `collatzComplex z ≠ p.eval z`. -/
theorem collatzComplex_transcendental (p : Polynomial ℂ) :
    ∃ z : ℂ, collatzComplex z ≠ p.eval z := by
  let d : ℕ := p.natDegree
  let C : ℝ := ∑ i ∈ Finset.range (d + 1), ‖p.coeff i‖
  have hC_nn : 0 ≤ C := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hpoly_le : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖p.eval z‖ ≤ C * ‖z‖ ^ d := by
    intro z hz
    rw [Polynomial.eval_eq_sum_range]
    calc ‖∑ i ∈ Finset.range (d + 1), p.coeff i * z ^ i‖
        ≤ ∑ i ∈ Finset.range (d + 1), ‖p.coeff i * z ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (d + 1), ‖p.coeff i‖ * ‖z‖ ^ d := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          rw [norm_mul, norm_pow]
          have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hid) (norm_nonneg _)
      _ = C * ‖z‖ ^ d := (Finset.sum_mul _ _ _).symm
  let y : ℝ := max 1 (4 * (Nat.factorial (d + 1) : ℝ) * (C + 3))
  have hy1 : 1 ≤ y := le_max_left _ _
  have hy_big : 4 * (Nat.factorial (d + 1) : ℝ) * (C + 3) ≤ y := le_max_right _ _
  refine ⟨Complex.I * (y : ℂ), ?_⟩
  intro heq
  have hnorm_z : ‖Complex.I * (y : ℂ)‖ = y := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
  have hup : ‖collatzComplex (Complex.I * (y : ℂ))‖ ≤ C * y ^ d := by
    rw [heq]
    have := hpoly_le (Complex.I * (y : ℂ)) (by rw [hnorm_z]; exact hy1)
    rwa [hnorm_z] at this
  have hlow := norm_collatzComplex_imag_axis_lower hy1
  have hexp : y ^ (d + 1) / (Nat.factorial (d + 1) : ℝ) ≤ Real.exp (Real.pi * y) := by
    have h1 := pow_div_factorial_le_exp (show 0 ≤ y by linarith) (d + 1)
    have h2 : Real.exp y ≤ Real.exp (Real.pi * y) := by
      apply Real.exp_le_exp.mpr
      have hpi : (1 : ℝ) ≤ Real.pi := le_of_lt (lt_trans (by norm_num : (1 : ℝ) < 3) Real.pi_gt_three)
      nlinarith
    linarith
  have hfac_pos : (0 : ℝ) < (Nat.factorial (d + 1) : ℝ) := by positivity
  have hyd1_pos : (0 : ℝ) < y ^ (d + 1) := by positivity
  have hprod : (C + 3) * y ^ (d + 1) ≤ (1 / 4 : ℝ) * y * (y ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)) := by
    have hmul : 4 * (Nat.factorial (d + 1) : ℝ) * (C + 3) * y ^ (d + 1) ≤ y * y ^ (d + 1) :=
      mul_le_mul_of_nonneg_right hy_big (le_of_lt hyd1_pos)
    have hrew : (1 / 4 : ℝ) * y * (y ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)) =
        (y * y ^ (d + 1)) / (4 * (Nat.factorial (d + 1) : ℝ)) := by ring
    rw [hrew, le_div_iff₀ (by positivity)]
    linarith
  have hprod2 : (1 / 4 : ℝ) * y * (y ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)) ≤
      (1 / 4 : ℝ) * y * Real.exp (Real.pi * y) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  have hyd_ge1 : (1 : ℝ) ≤ y ^ d := one_le_pow₀ hy1
  have hpow : y ^ (d + 1) = y ^ d * y := pow_succ y d
  rw [hpow] at hprod hprod2
  have hcmul : C * y ^ d ≤ C * (y ^ d * y) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hy1) hC_nn
  have h3mul : 3 * y ≤ 3 * (y ^ d * y) := by nlinarith
  linarith

end TranscendentalOrderOneGrowth


/-!
## §3. Exact `3^k / 2^S` Cycle-Multiplier Theorem & Fatou/Julia Sign Dichotomy
-/

section CycleMultiplierAndFatouJuliaDichotomy

/-- Exact derivative of `collatzComplex` at every integer `n : ℤ`:
`1 / 2` at even integers and `3 / 2` at odd integers. -/
theorem collatzComplexDeriv_intCast (n : ℤ) :
    collatzComplexDeriv (n : ℂ) = if n % 2 = 0 then (1 / 2 : ℂ) else (3 / 2 : ℂ) := by
  unfold collatzComplexDeriv
  rw [complex_cos_pi_mul_int, complex_sin_pi_mul_int, mul_zero, add_zero]
  split_ifs <;> norm_num

theorem collatzComplexDeriv_even (k : ℤ) :
    collatzComplexDeriv ((2 * k : ℤ) : ℂ) = (1 / 2 : ℂ) := by
  rw [collatzComplexDeriv_intCast]
  have : (2 * k) % 2 = 0 := by omega
  simp [this]

theorem collatzComplexDeriv_odd (k : ℤ) :
    collatzComplexDeriv ((2 * k + 1 : ℤ) : ℂ) = (3 / 2 : ℂ) := by
  rw [collatzComplexDeriv_intCast]
  simp

/-- Exact derivative of `collatzStdComplex` at every integer `n : ℤ`:
`1 / 2` at even integers and `3` at odd integers. -/
theorem collatzStdComplexDeriv_intCast (n : ℤ) :
    collatzStdComplexDeriv (n : ℂ) = if n % 2 = 0 then (1 / 2 : ℂ) else (3 : ℂ) := by
  unfold collatzStdComplexDeriv
  rw [complex_cos_pi_mul_int, complex_sin_pi_mul_int, mul_zero, add_zero]
  split_ifs <;> norm_num

/-- Odd-step counter along the first `S` compressed Collatz steps starting at `n : ℤ`. -/
def compOddCountInt : ℕ → ℤ → ℕ
  | 0, _ => 0
  | S + 1, n => (if n % 2 = 0 then 0 else 1) + compOddCountInt S (compStepInt n)

theorem compOddCountInt_succ (S : ℕ) (n : ℤ) :
    compOddCountInt (S + 1) n = (if n % 2 = 0 then 0 else 1) + compOddCountInt S (compStepInt n) :=
  rfl

theorem compOddCountInt_ofNat (S n : ℕ) :
    compOddCountInt S (n : ℤ) = compOddCount S n := by
  induction S generalizing n with
  | zero => rfl
  | succ S ih =>
    unfold compOddCountInt compOddCount
    rw [compStepInt_ofNat, ih]
    have hiff : (n : ℤ) % 2 = 0 ↔ n % 2 = 0 := by omega
    by_cases h : n % 2 = 0
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]

/-- Helper: general iterate chain rule for any entire function `f : ℂ → ℂ` with derivative `f'`. -/
private theorem hasDerivAt_iterate_complex {f f' : ℂ → ℂ} (hf : ∀ z, HasDerivAt f (f' z) z)
    (S : ℕ) (z : ℂ) :
    HasDerivAt (f^[S]) (∏ j ∈ Finset.range S, f' ((f^[j]) z)) z := by
  induction S with
  | zero => simpa using hasDerivAt_id z
  | succ S ih =>
    have hfun : (f^[S + 1]) = f ∘ (f^[S]) := by
      funext w; exact Function.iterate_succ_apply' f S w
    rw [hfun, Finset.prod_range_succ, mul_comm]
    exact (hf ((f^[S]) z)).comp z ih

/-- **Theorem 3.1 (Exact Holomorphic `S`-Step Derivative at Every Integer `n : ℤ`)**:
for EVERY `S : ℕ` and EVERY `n : ℤ`,
`HasDerivAt (collatzComplex^[S]) ((3 : ℂ) ^ (compOddCountInt S n) / (2 : ℂ) ^ S) (n : ℂ)`. -/
theorem hasDerivAt_collatzComplexIter_int (S : ℕ) (n : ℤ) :
    HasDerivAt (collatzComplex^[S])
      ((3 : ℂ) ^ (compOddCountInt S n) / (2 : ℂ) ^ S) (n : ℂ) := by
  induction S generalizing n with
  | zero =>
    simpa [compOddCountInt] using hasDerivAt_id (n : ℂ)
  | succ S ih =>
    have hfun : (collatzComplex^[S + 1]) = (collatzComplex^[S]) ∘ collatzComplex := by
      funext w; exact Function.iterate_succ_apply collatzComplex S w
    rw [hfun]
    have h1 := hasDerivAt_collatzComplex (n : ℂ)
    rw [collatzComplexDeriv_intCast] at h1
    have h2 := ih (compStepInt n)
    rw [← collatzComplex_intCast n] at h2
    have hcomp := h2.comp (n : ℂ) h1
    convert hcomp using 1
    rw [compOddCountInt_succ]
    split_ifs with hev
    · simp only [zero_add]
      rw [pow_succ']
      ring
    · rw [pow_add, pow_one, pow_succ']
      ring

/-- Exact holomorphic cycle multiplier theorem for ANY integer cycle `compIterInt S n = n`. -/
theorem hasDerivAt_collatzComplexIter_int_cycle {S : ℕ} {n : ℤ}
    (_hper : compIterInt S n = n) :
    HasDerivAt (collatzComplex^[S])
      ((3 : ℂ) ^ (compOddCountInt S n) / (2 : ℂ) ^ S) (n : ℂ) :=
  hasDerivAt_collatzComplexIter_int S n

/-- **Theorem 3.2 (General Complex Attracting Periodic Orbit Basin Theorem)**:
for ANY continuously differentiable complex map `F : ℂ → ℂ` with fixed point `F z₀ = z₀` and
attracting multiplier `‖F' z₀‖ < 1`, there exist `r > 0` and contraction ratio `ρ ∈ (0, 1)`
such that `F` maps `Metric.ball z₀ r` strictly into itself with uniform exponential contraction
`‖(F^[m]) z - z₀‖ ≤ ρ ^ m * ‖z - z₀‖` (and hence `(F^[m]) z → z₀`) for EVERY `z ∈ Metric.ball z₀ r`! -/
theorem exists_open_complex_attracting_basin {F F' : ℂ → ℂ} {z₀ : ℂ}
    (hderiv : ∀ z, HasDerivAt F (F' z) z)
    (hcont : Continuous F')
    (hfix : F z₀ = z₀)
    (hatt : ‖F' z₀‖ < 1) :
    ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      (∀ z ∈ Metric.ball z₀ r, F z ∈ Metric.ball z₀ r ∧ ‖F z - z₀‖ ≤ ρ * ‖z - z₀‖) ∧
      (∀ z ∈ Metric.ball z₀ r, ∀ m : ℕ,
        (F^[m]) z ∈ Metric.ball z₀ r ∧ ‖(F^[m]) z - z₀‖ ≤ ρ ^ m * ‖z - z₀‖) ∧
      (∀ z ∈ Metric.ball z₀ r, Filter.Tendsto (fun m : ℕ => (F^[m]) z) Filter.atTop (nhds z₀)) := by
  let ρ : ℝ := (‖F' z₀‖ + 1) / 2
  have hρ0 : 0 < ρ := by have := norm_nonneg (F' z₀); dsimp only [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hltρ : ‖F' z₀‖ < ρ := by dsimp only [ρ]; linarith
  have hcont_at : ContinuousAt (fun z => ‖F' z‖) z₀ := hcont.norm.continuousAt
  rw [Metric.continuousAt_iff] at hcont_at
  obtain ⟨r, hr_pos, hr⟩ := hcont_at (ρ - ‖F' z₀‖) (by linarith)
  have hbd : ∀ z ∈ Metric.ball z₀ r, ‖F' z‖ ≤ ρ := by
    intro z hz
    have hlt := hr (Metric.mem_ball.mp hz)
    rw [Real.dist_eq] at hlt
    have := (abs_lt.mp hlt).2
    linarith
  have hstep : ∀ z ∈ Metric.ball z₀ r, F z ∈ Metric.ball z₀ r ∧ ‖F z - z₀‖ ≤ ρ * ‖z - z₀‖ := by
    intro z hz
    have hmvt : ‖F z - F z₀‖ ≤ ρ * ‖z - z₀‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun w _ => (hderiv w).hasDerivWithinAt)
        hbd
        (convex_ball z₀ r)
        (Metric.mem_ball_self hr_pos)
        hz
    rw [hfix] at hmvt
    refine ⟨?_, hmvt⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hz_lt : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    nlinarith [norm_nonneg (z - z₀)]
  have hiter : ∀ z ∈ Metric.ball z₀ r, ∀ m : ℕ,
      (F^[m]) z ∈ Metric.ball z₀ r ∧ ‖(F^[m]) z - z₀‖ ≤ ρ ^ m * ‖z - z₀‖ := by
    intro z hz m
    induction m with
    | zero => simpa using hz
    | succ m ih =>
      have hs := hstep ((F^[m]) z) ih.1
      rw [Function.iterate_succ_apply']
      refine ⟨hs.1, ?_⟩
      calc ‖F ((F^[m]) z) - z₀‖
          ≤ ρ * ‖(F^[m]) z - z₀‖ := hs.2
        _ ≤ ρ * (ρ ^ m * ‖z - z₀‖) := mul_le_mul_of_nonneg_left ih.2 (le_of_lt hρ0)
        _ = ρ ^ (m + 1) * ‖z - z₀‖ := by rw [pow_succ', mul_assoc]
  have htend : ∀ z ∈ Metric.ball z₀ r,
      Filter.Tendsto (fun m : ℕ => (F^[m]) z) Filter.atTop (nhds z₀) := by
    intro z hz
    have hpow : Filter.Tendsto (fun m : ℕ => ρ ^ m * ‖z - z₀‖) Filter.atTop (nhds (0 * ‖z - z₀‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hρ0) hρ1).mul_const _
    simp only [zero_mul] at hpow
    rw [Metric.tendsto_atTop] at hpow ⊢
    intro ε hε
    obtain ⟨M, hM⟩ := hpow ε hε
    refine ⟨M, fun m hm => ?_⟩
    rw [dist_eq_norm]
    have hlt := hM m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact lt_of_le_of_lt (hiter z hz m).2 hlt
  exact ⟨r, hr_pos, ρ, hρ0, hρ1, hstep, hiter, htend⟩

/-- Exact `ℤ` affine representation of `compIterInt S n`:
`2^S * compIterInt S n = 3^(compOddCountInt S n) * n + c` with `c ≥ 0` and `(c = 0 ↔ k = 0)`. -/
theorem compIterInt_affine (S : ℕ) (n : ℤ) :
    ∃ c : ℕ, (2 : ℤ) ^ S * compIterInt S n =
      (3 : ℤ) ^ (compOddCountInt S n) * n + (c : ℤ) ∧
      (c = 0 ↔ compOddCountInt S n = 0) := by
  induction S generalizing n with
  | zero =>
    exact ⟨0, by simp [compIterInt, compOddCountInt], Iff.rfl⟩
  | succ S ih =>
    obtain ⟨c, haff, hc0⟩ := ih (compStepInt n)
    have hiter : compIterInt (S + 1) n = compIterInt S (compStepInt n) := rfl
    rw [hiter]
    by_cases hev : n % 2 = 0
    · have hstep : 2 * compStepInt n = n := by
        unfold compStepInt; simp only [hev, ↓reduceIte]; omega
      refine ⟨2 * c, ?_, ?_⟩
      · calc (2 : ℤ) ^ (S + 1) * compIterInt S (compStepInt n)
            = 2 * ((2 : ℤ) ^ S * compIterInt S (compStepInt n)) := by rw [pow_succ', mul_assoc]
          _ = 2 * ((3 : ℤ) ^ compOddCountInt S (compStepInt n) * compStepInt n + (c : ℤ)) := by rw [haff]
          _ = (3 : ℤ) ^ compOddCountInt S (compStepInt n) * (2 * compStepInt n) + ((2 * c : ℕ) : ℤ) := by
              push_cast; ring
          _ = (3 : ℤ) ^ compOddCountInt (S + 1) n * n + ((2 * c : ℕ) : ℤ) := by
              rw [hstep, compOddCountInt_succ]; simp [hev]
      · rw [compOddCountInt_succ]; simp only [hev, ↓reduceIte, zero_add]
        rw [← hc0]; omega
    · have hstep : 2 * compStepInt n = 3 * n + 1 := by
        unfold compStepInt; simp only [hev, ↓reduceIte]; omega
      refine ⟨3 ^ compOddCountInt S (compStepInt n) + 2 * c, ?_, ?_⟩
      · calc (2 : ℤ) ^ (S + 1) * compIterInt S (compStepInt n)
            = 2 * ((2 : ℤ) ^ S * compIterInt S (compStepInt n)) := by rw [pow_succ', mul_assoc]
          _ = 2 * ((3 : ℤ) ^ compOddCountInt S (compStepInt n) * compStepInt n + (c : ℤ)) := by rw [haff]
          _ = (3 : ℤ) ^ compOddCountInt S (compStepInt n) * (2 * compStepInt n) + 2 * (c : ℤ) := by ring
          _ = (3 : ℤ) ^ compOddCountInt S (compStepInt n) * (3 * n + 1) + 2 * (c : ℤ) := by rw [hstep]
          _ = (3 : ℤ) ^ (1 + compOddCountInt S (compStepInt n)) * n +
                ((3 ^ compOddCountInt S (compStepInt n) + 2 * c : ℕ) : ℤ) := by
              rw [pow_add, pow_one]; push_cast; ring
          _ = (3 : ℤ) ^ compOddCountInt (S + 1) n * n +
                ((3 ^ compOddCountInt S (compStepInt n) + 2 * c : ℕ) : ℤ) := by
              rw [compOddCountInt_succ]; simp [hev]
      · rw [compOddCountInt_succ]; simp only [hev, ↓reduceIte]
        have hpos : 0 < 3 ^ compOddCountInt S (compStepInt n) := Nat.pow_pos (by decide)
        constructor <;> omega

/-- Helper: exact norm of `(3 : ℂ)^k / (2 : ℂ)^S` equals `(3 : ℝ)^k / (2 : ℝ)^S`. -/
private theorem norm_three_pow_div_two_pow (k S : ℕ) :
    ‖(3 : ℂ) ^ k / (2 : ℂ) ^ S‖ = (3 : ℝ) ^ k / (2 : ℝ) ^ S := by
  rw [norm_div, norm_pow, norm_pow, Complex.norm_ofNat, Complex.norm_ofNat]

/-- Helper: continuous complex derivative of `collatzComplex^[S]`. -/
private theorem continuous_iter_deriv_collatzComplex (S : ℕ) :
    ∃ F' : ℂ → ℂ, Continuous F' ∧
      (∀ z : ℂ, HasDerivAt (collatzComplex^[S]) (F' z) z) := by
  refine ⟨fun z => ∏ j ∈ Finset.range S, collatzComplexDeriv ((collatzComplex^[j]) z), ?_, ?_⟩
  · induction S with
    | zero => simpa using continuous_const
    | succ S ih =>
      simp_rw [Finset.prod_range_succ]
      exact ih.mul (continuous_collatzComplexDeriv.comp (continuous_collatzComplexIter S))
  · intro z
    exact hasDerivAt_iterate_complex hasDerivAt_collatzComplex S z

/-- **Theorem 3.3 (Fatou/Julia Sign Dichotomy — Positive Side: EVERY Positive Integer Cycle Is Attracting in `ℂ` with Open Fatou Basin)**:
for EVERY `S ≥ 1` and `n ≥ 1` with `compIter S n = n`,
`3^(compOddCount S n) < 2^S`, the holomorphic cycle multiplier `(3 : ℂ)^k / (2 : ℂ)^S` satisfies
`0 < ‖·‖ < 1`, AND `n : ℂ` possesses an open complex Fatou basin `Metric.ball (n : ℂ) r` with
uniform exponential contraction to the cycle! -/
theorem collatzComplex_pos_cycle_attracting {S n : ℕ} (hS : 1 ≤ S) (hn : 1 ≤ n)
    (hper : compIter S n = n) :
    3 ^ compOddCount S n < 2 ^ S ∧
    HasDerivAt (collatzComplex^[S]) ((3 : ℂ) ^ compOddCount S n / (2 : ℂ) ^ S) (n : ℂ) ∧
    0 < ‖(3 : ℂ) ^ compOddCount S n / (2 : ℂ) ^ S‖ ∧
    ‖(3 : ℂ) ^ compOddCount S n / (2 : ℂ) ^ S‖ < 1 ∧
    ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ z ∈ Metric.ball (n : ℂ) r, ∀ m : ℕ,
        ‖(((collatzComplex^[S])^[m]) z) - (n : ℂ)‖ ≤ ρ ^ m * ‖z - (n : ℂ)‖ := by
  have hperZ : compIterInt S (n : ℤ) = (n : ℤ) := by rw [compIterInt_ofNat, hper]
  obtain ⟨c, haff, hc0⟩ := compIterInt_affine S (n : ℤ)
  rw [hperZ] at haff
  rw [compOddCountInt_ofNat] at haff hc0
  have hk_pos : 1 ≤ compOddCount S n := by
    by_contra hk0
    have hkz : compOddCount S n = 0 := by omega
    have hcz : c = 0 := hc0.mpr hkz
    rw [hkz, hcz, pow_zero, one_mul, Nat.cast_zero, add_zero] at haff
    have h2gt1 : (1 : ℤ) < (2 : ℤ) ^ S := by
      have : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ S := pow_le_pow_right₀ (by norm_num) hS
      linarith
    have : ((2 : ℤ) ^ S - 1) * (n : ℤ) = 0 := by linarith
    nlinarith
  have hc_pos : 1 ≤ c := by
    by_contra hc'
    have hcz : c = 0 := by omega
    have hkz := hc0.mp hcz
    omega
  have hlt : 3 ^ compOddCount S n < 2 ^ S := by
    have hdiff : ((2 : ℤ) ^ S - (3 : ℤ) ^ compOddCount S n) * (n : ℤ) = (c : ℤ) := by linarith
    have hgt0 : (0 : ℤ) < (2 : ℤ) ^ S - (3 : ℤ) ^ compOddCount S n := by nlinarith
    have hltZ : (3 : ℤ) ^ compOddCount S n < (2 : ℤ) ^ S := by linarith
    exact_mod_cast hltZ
  have hder : HasDerivAt (collatzComplex^[S]) ((3 : ℂ) ^ compOddCount S n / (2 : ℂ) ^ S) (n : ℂ) := by
    have h := hasDerivAt_collatzComplexIter_int S (n : ℤ)
    rw [compOddCountInt_ofNat] at h
    simpa using h
  have hnorm_pos : 0 < ‖(3 : ℂ) ^ compOddCount S n / (2 : ℂ) ^ S‖ := by
    rw [norm_three_pow_div_two_pow]; positivity
  have hnorm_lt : ‖(3 : ℂ) ^ compOddCount S n / (2 : ℂ) ^ S‖ < 1 := by
    rw [norm_three_pow_div_two_pow, div_lt_one (by positivity)]
    exact_mod_cast hlt
  obtain ⟨F', hF'cont, hF'der⟩ := continuous_iter_deriv_collatzComplex S
  have hF'eq : F' (n : ℂ) = (3 : ℂ) ^ compOddCount S n / (2 : ℂ) ^ S :=
    (hF'der (n : ℂ)).unique hder
  have hfix : (collatzComplex^[S]) (n : ℂ) = (n : ℂ) := by
    rw [collatzComplexIter_natCast, hper]
  obtain ⟨r, hr_pos, ρ, hρ0, hρ1, _, hiter, _⟩ :=
    exists_open_complex_attracting_basin hF'der hF'cont hfix (by rw [hF'eq]; exact hnorm_lt)
  exact ⟨hlt, hder, hnorm_pos, hnorm_lt, r, hr_pos, ρ, hρ0, hρ1, fun z hz m => (hiter z hz m).2⟩

/-- **Theorem 3.4 (Fatou/Julia Sign Dichotomy — Negative Side: EVERY Negative Integer Cycle Is Repelling in `ℂ`!)**:
for EVERY `S ≥ 1` and `n : ℤ` with `n ≤ -1` and `compIterInt S n = n`,
`2^S < 3^(compOddCountInt S n)` and the holomorphic cycle multiplier satisfies
`1 < ‖(3 : ℂ)^k / (2 : ℂ)^S‖` (strictly repelling in `ℂ`, hence in the Julia set!). -/
theorem collatzComplex_neg_cycle_repelling {S : ℕ} {n : ℤ} (hS : 1 ≤ S) (hn : n ≤ -1)
    (hper : compIterInt S n = n) :
    2 ^ S < 3 ^ compOddCountInt S n ∧
    HasDerivAt (collatzComplex^[S]) ((3 : ℂ) ^ compOddCountInt S n / (2 : ℂ) ^ S) (n : ℂ) ∧
    1 < ‖(3 : ℂ) ^ compOddCountInt S n / (2 : ℂ) ^ S‖ := by
  obtain ⟨c, haff, hc0⟩ := compIterInt_affine S n
  rw [hper] at haff
  have hk_pos : 1 ≤ compOddCountInt S n := by
    by_contra hk0
    have hkz : compOddCountInt S n = 0 := by omega
    have hcz : c = 0 := hc0.mpr hkz
    rw [hkz, hcz] at haff
    have h2gt1 : (1 : ℤ) < (2 : ℤ) ^ S := by
      have : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ S := pow_le_pow_right₀ (by norm_num) hS
      linarith
    nlinarith
  have hc_pos : 1 ≤ c := by
    by_contra hc'
    have hcz : c = 0 := by omega
    have hkz := hc0.mp hcz
    omega
  have hgt : 2 ^ S < 3 ^ compOddCountInt S n := by
    have hdiff : ((3 : ℤ) ^ compOddCountInt S n - (2 : ℤ) ^ S) * (-n) = (c : ℤ) := by linarith
    have hgt0 : (0 : ℤ) < (3 : ℤ) ^ compOddCountInt S n - (2 : ℤ) ^ S := by nlinarith
    have hgtZ : (2 : ℤ) ^ S < (3 : ℤ) ^ compOddCountInt S n := by linarith
    exact_mod_cast hgtZ
  have hder := hasDerivAt_collatzComplexIter_int S n
  have hnorm_gt : 1 < ‖(3 : ℂ) ^ compOddCountInt S n / (2 : ℂ) ^ S‖ := by
    rw [norm_three_pow_div_two_pow, one_lt_div (by positivity)]
    exact_mod_cast hgt
  exact ⟨hgt, hder, hnorm_gt⟩

/-- **Theorem 3.5 (Certified Holomorphic Multipliers of All 5 Known `ℤ` Cycles + Standard `{1, 4, 2}`)**:
- `{0}` (`S = 1`): multiplier `1 / 2 < 1` (attracting),
- `{1, 2}` (`S = 2`): multiplier `3 / 4 < 1` (attracting),
- `{-1}` (`S = 1`): multiplier `3 / 2 > 1` (repelling),
- `{-5, -7, -10}` (`S = 3`): multiplier `9 / 8 > 1` (repelling),
- `{-17}` (`S = 11`): multiplier `2187 / 2048 > 1` (repelling),
- Standard `{1, 4, 2}` under `collatzStdComplex` (`S = 3`): multiplier `3 / 4 < 1` (attracting). -/
theorem collatzComplex_known_cycles_multipliers :
    HasDerivAt (collatzComplex^[1]) (1 / 2 : ℂ) (0 : ℂ) ∧
    HasDerivAt (collatzComplex^[2]) (3 / 4 : ℂ) (1 : ℂ) ∧
    HasDerivAt (collatzComplex^[1]) (3 / 2 : ℂ) (-1 : ℂ) ∧
    HasDerivAt (collatzComplex^[3]) (9 / 8 : ℂ) (-5 : ℂ) ∧
    HasDerivAt (collatzComplex^[11]) (2187 / 2048 : ℂ) (-17 : ℂ) ∧
    HasDerivAt (collatzStdComplex^[3]) (3 / 4 : ℂ) (1 : ℂ) := by
  have h0 : HasDerivAt (collatzComplex^[1]) (1 / 2 : ℂ) (0 : ℂ) := by
    have h := hasDerivAt_collatzComplexIter_int 1 0
    have hc : compOddCountInt 1 0 = 0 := by decide
    rw [hc] at h; convert h using 1 <;> norm_num
  have h1 : HasDerivAt (collatzComplex^[2]) (3 / 4 : ℂ) (1 : ℂ) := by
    have h := hasDerivAt_collatzComplexIter_int 2 1
    have hc : compOddCountInt 2 1 = 1 := by decide
    rw [hc] at h; convert h using 1 <;> norm_num
  have hm1 : HasDerivAt (collatzComplex^[1]) (3 / 2 : ℂ) (-1 : ℂ) := by
    have h := hasDerivAt_collatzComplexIter_int 1 (-1)
    have hc : compOddCountInt 1 (-1) = 1 := by decide
    rw [hc] at h; convert h using 1 <;> norm_num
  have hm5 : HasDerivAt (collatzComplex^[3]) (9 / 8 : ℂ) (-5 : ℂ) := by
    have h := hasDerivAt_collatzComplexIter_int 3 (-5)
    have hc : compOddCountInt 3 (-5) = 2 := by decide
    rw [hc] at h; convert h using 1 <;> norm_num
  have hm17 : HasDerivAt (collatzComplex^[11]) (2187 / 2048 : ℂ) (-17 : ℂ) := by
    have h := hasDerivAt_collatzComplexIter_int 11 (-17)
    have hc : compOddCountInt 11 (-17) = 7 := by decide
    rw [hc] at h; convert h using 1 <;> norm_num
  have hstd : HasDerivAt (collatzStdComplex^[3]) (3 / 4 : ℂ) (1 : ℂ) := by
    have h := hasDerivAt_iterate_complex hasDerivAt_collatzStdComplex 3 (1 : ℂ)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at h
    have hi0 : (collatzStdComplex^[0]) (1 : ℂ) = ((1 : ℤ) : ℂ) := by norm_num
    have hi1 : (collatzStdComplex^[1]) (1 : ℂ) = ((4 : ℤ) : ℂ) := by
      have := collatzStdComplexIter_natCast 1 1
      have hc : collatzIter 1 1 = 4 := by decide
      rw [hc] at this; simpa using this
    have hi2 : (collatzStdComplex^[2]) (1 : ℂ) = ((2 : ℤ) : ℂ) := by
      have := collatzStdComplexIter_natCast 2 1
      have hc : collatzIter 2 1 = 2 := by decide
      rw [hc] at this; simpa using this
    rw [hi0, hi1, hi2, collatzStdComplexDeriv_intCast, collatzStdComplexDeriv_intCast,
        collatzStdComplexDeriv_intCast] at h
    convert h using 1; norm_num
  exact ⟨h0, h1, hm1, hm5, hm17, hstd⟩

end CycleMultiplierAndFatouJuliaDichotomy


/-!
## §4. Open Conjugation-Invariant Complex Fatou Basins & Equivalence to `CollatzConjecture`
-/

section OpenComplexFatouBasins

/-- Complex Fatou basin of the attracting fixed point `0` (multiplier `1 / 2`) of `collatzComplex`. -/
def complexBasin0 : Set ℂ :=
  {z : ℂ | Filter.Tendsto (fun m : ℕ => (collatzComplex^[m]) z) Filter.atTop (nhds (0 : ℂ))}

/-- Complex Fatou basin of the attracting `2`-cycle `{1, 2}` (multiplier `3 / 4`) of `collatzComplex`. -/
def complexBasin12 : Set ℂ :=
  {z : ℂ | ∃ k : ℕ,
    Filter.Tendsto (fun m : ℕ => (collatzComplex^[2 * m + k]) z) Filter.atTop (nhds (1 : ℂ))}

/-- Complex Fatou basin of the attracting `3`-cycle `{1, 4, 2}` (multiplier `3 / 4`) of
`collatzStdComplex`. -/
def stdComplexBasin142 : Set ℂ :=
  {z : ℂ | ∃ k : ℕ,
    Filter.Tendsto (fun m : ℕ => (collatzStdComplex^[3 * m + k]) z) Filter.atTop (nhds (1 : ℂ))}

/-- `0` has an open complex Fatou ball inside `complexBasin0`. -/
theorem exists_ball_subset_complexBasin0 :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : ℂ) r ⊆ complexBasin0 := by
  have hfix : collatzComplex 0 = 0 := by
    have := collatzComplex_natCast 0
    have hc : compStep 0 = 0 := by decide
    rw [hc] at this; simpa using this
  have hatt : ‖collatzComplexDeriv 0‖ < 1 := by
    have h0 := collatzComplexDeriv_intCast 0
    simp only [Int.cast_zero, Int.zero_emod, ↓reduceIte] at h0
    rw [h0]; norm_num
  obtain ⟨r, hr_pos, _, _, _, _, _, htend⟩ :=
    exists_open_complex_attracting_basin hasDerivAt_collatzComplex continuous_collatzComplexDeriv
      hfix hatt
  exact ⟨r, hr_pos, fun z hz => htend z hz⟩

/-- **Theorem 4.1 (`complexBasin0` Is Open, Conjugation-Invariant, and `collatzComplex`-Invariant)**. -/
theorem isOpen_complexBasin0 : IsOpen complexBasin0 := by
  obtain ⟨r, hr_pos, hball⟩ := exists_ball_subset_complexBasin0
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  have htend : Filter.Tendsto (fun m : ℕ => (collatzComplex^[m]) z) Filter.atTop (nhds (0 : ℂ)) := hz
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨M, hM⟩ := htend r hr_pos
  refine ⟨(collatzComplex^[M]) ⁻¹' Metric.ball (0 : ℂ) r, ?_,
    Metric.isOpen_ball.preimage (continuous_collatzComplexIter M), Metric.mem_ball.mpr (hM M le_rfl)⟩
  intro w hw
  have hball_w : (collatzComplex^[M]) w ∈ complexBasin0 := hball hw
  show Filter.Tendsto (fun m : ℕ => (collatzComplex^[m]) w) Filter.atTop (nhds (0 : ℂ))
  rw [← Filter.tendsto_add_atTop_iff_nat M]
  have heq : (fun m : ℕ => (collatzComplex^[m + M]) w) =
      fun m : ℕ => (collatzComplex^[m]) ((collatzComplex^[M]) w) := by
    funext m; exact Function.iterate_add_apply collatzComplex m M w
  rw [heq]
  exact hball_w

theorem complexBasin0_conj (z : ℂ) :
    starRingEnd ℂ z ∈ complexBasin0 ↔ z ∈ complexBasin0 := by
  have hdir : ∀ w : ℂ, w ∈ complexBasin0 → starRingEnd ℂ w ∈ complexBasin0 := by
    intro w hw
    show Filter.Tendsto (fun m : ℕ => (collatzComplex^[m]) (starRingEnd ℂ w)) Filter.atTop (nhds (0 : ℂ))
    simp_rw [collatzComplexIter_conj]
    have h0 : starRingEnd ℂ (0 : ℂ) = 0 := map_zero _
    rw [← h0]
    exact (Complex.continuous_conj.continuousAt.tendsto).comp hw
  exact ⟨fun h => by simpa using hdir (starRingEnd ℂ z) h, hdir z⟩

theorem complexBasin0_step_iff (z : ℂ) :
    collatzComplex z ∈ complexBasin0 ↔ z ∈ complexBasin0 := by
  show Filter.Tendsto (fun m : ℕ => (collatzComplex^[m]) (collatzComplex z)) Filter.atTop (nhds (0 : ℂ)) ↔
    Filter.Tendsto (fun m : ℕ => (collatzComplex^[m]) z) Filter.atTop (nhds (0 : ℂ))
  have heq : (fun m : ℕ => (collatzComplex^[m]) (collatzComplex z)) =
      fun m : ℕ => (collatzComplex^[m + 1]) z := by
    funext m; exact (Function.iterate_succ_apply collatzComplex m z).symm
  rw [heq]
  exact Filter.tendsto_add_atTop_iff_nat (f := fun m : ℕ => (collatzComplex^[m]) z) 1

/-- `1` has an open complex Fatou ball inside `complexBasin12`. -/
theorem exists_ball_subset_complexBasin12 :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball (1 : ℂ) r,
      Filter.Tendsto (fun m : ℕ => (collatzComplex^[2 * m]) z) Filter.atTop (nhds (1 : ℂ)) := by
  obtain ⟨F', hF'cont, hF'der⟩ := continuous_iter_deriv_collatzComplex 2
  have hder2 := collatzComplex_known_cycles_multipliers.2.1
  have hF'1 : F' (1 : ℂ) = (3 / 4 : ℂ) := (hF'der (1 : ℂ)).unique hder2
  have hfix : (collatzComplex^[2]) (1 : ℂ) = (1 : ℂ) := by
    have := collatzComplexIter_natCast 2 1
    have hc : compIter 2 1 = 1 := by decide
    rw [hc] at this; simpa using this
  have hatt : ‖F' (1 : ℂ)‖ < 1 := by rw [hF'1]; norm_num
  obtain ⟨r, hr_pos, _, _, _, _, _, htend⟩ :=
    exists_open_complex_attracting_basin hF'der hF'cont hfix hatt
  refine ⟨r, hr_pos, fun z hz => ?_⟩
  have heq : (fun m : ℕ => (collatzComplex^[2 * m]) z) =
      fun m : ℕ => ((collatzComplex^[2])^[m]) z := by
    funext m; exact Function.iterate_mul collatzComplex 2 m ▸ rfl
  rw [heq]
  exact htend z hz

/-- **Theorem 4.2 (`complexBasin12` Is Open, Conjugation-Invariant, and `collatzComplex`-Invariant)**. -/
theorem isOpen_complexBasin12 : IsOpen complexBasin12 := by
  obtain ⟨r, hr_pos, hball⟩ := exists_ball_subset_complexBasin12
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  rcases hz with ⟨k, hk⟩
  rw [Metric.tendsto_atTop] at hk
  obtain ⟨M, hM⟩ := hk r hr_pos
  refine ⟨(collatzComplex^[2 * M + k]) ⁻¹' Metric.ball (1 : ℂ) r, ?_,
    Metric.isOpen_ball.preimage (continuous_collatzComplexIter (2 * M + k)),
    Metric.mem_ball.mpr (hM M le_rfl)⟩
  intro w hw
  refine ⟨2 * M + k, ?_⟩
  have heq : (fun m : ℕ => (collatzComplex^[2 * m + (2 * M + k)]) w) =
      fun m : ℕ => (collatzComplex^[2 * m]) ((collatzComplex^[2 * M + k]) w) := by
    funext m; exact Function.iterate_add_apply collatzComplex (2 * m) (2 * M + k) w
  rw [heq]
  exact hball _ hw

theorem complexBasin12_conj (z : ℂ) :
    starRingEnd ℂ z ∈ complexBasin12 ↔ z ∈ complexBasin12 := by
  have hdir : ∀ w : ℂ, w ∈ complexBasin12 → starRingEnd ℂ w ∈ complexBasin12 := by
    rintro w ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simp_rw [collatzComplexIter_conj]
    have h1 : starRingEnd ℂ (1 : ℂ) = 1 := map_one _
    rw [← h1]
    exact (Complex.continuous_conj.continuousAt.tendsto).comp hk
  exact ⟨fun h => by simpa using hdir (starRingEnd ℂ z) h, hdir z⟩

theorem complexBasin12_step_iff (z : ℂ) :
    collatzComplex z ∈ complexBasin12 ↔ z ∈ complexBasin12 := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    have heq : (fun m : ℕ => (collatzComplex^[2 * m + (k + 1)]) z) =
        fun m : ℕ => (collatzComplex^[2 * m + k]) (collatzComplex z) := by
      funext m
      rw [show 2 * m + (k + 1) = (2 * m + k) + 1 by omega, Function.iterate_succ_apply]
    rw [heq]; exact hk
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      refine ⟨1, ?_⟩
      have hshift : Filter.Tendsto (fun m : ℕ => (collatzComplex^[2 * (m + 1) + 0]) z)
          Filter.atTop (nhds (1 : ℂ)) := (Filter.tendsto_add_atTop_iff_nat 1).mpr hk
      have heq : (fun m : ℕ => (collatzComplex^[2 * m + 1]) (collatzComplex z)) =
          fun m : ℕ => (collatzComplex^[2 * (m + 1) + 0]) z := by
        funext m
        rw [← Function.iterate_succ_apply]
        exact congrArg (fun t => (collatzComplex^[t]) z) (by omega)
      rw [heq]; exact hshift
    | succ k =>
      refine ⟨k, ?_⟩
      have heq : (fun m : ℕ => (collatzComplex^[2 * m + k]) (collatzComplex z)) =
          fun m : ℕ => (collatzComplex^[2 * m + (k + 1)]) z := by
        funext m
        rw [← Function.iterate_succ_apply]
        exact congrArg (fun t => (collatzComplex^[t]) z) (by omega)
      rw [heq]; exact hk

/-- Helper: continuous complex derivative of `collatzStdComplex^[S]`. -/
private theorem continuous_iter_deriv_collatzStdComplex (S : ℕ) :
    ∃ F' : ℂ → ℂ, Continuous F' ∧
      (∀ z : ℂ, HasDerivAt (collatzStdComplex^[S]) (F' z) z) := by
  refine ⟨fun z => ∏ j ∈ Finset.range S, collatzStdComplexDeriv ((collatzStdComplex^[j]) z), ?_, ?_⟩
  · induction S with
    | zero => simpa using continuous_const
    | succ S ih =>
      simp_rw [Finset.prod_range_succ]
      exact ih.mul (continuous_collatzStdComplexDeriv.comp (continuous_collatzStdComplexIter S))
  · intro z
    exact hasDerivAt_iterate_complex hasDerivAt_collatzStdComplex S z

/-- `1` has an open complex Fatou ball inside `stdComplexBasin142`. -/
theorem exists_ball_subset_stdComplexBasin142 :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball (1 : ℂ) r,
      Filter.Tendsto (fun m : ℕ => (collatzStdComplex^[3 * m]) z) Filter.atTop (nhds (1 : ℂ)) := by
  obtain ⟨F', hF'cont, hF'der⟩ := continuous_iter_deriv_collatzStdComplex 3
  have hder3 := collatzComplex_known_cycles_multipliers.2.2.2.2.2
  have hF'1 : F' (1 : ℂ) = (3 / 4 : ℂ) := (hF'der (1 : ℂ)).unique hder3
  have hfix : (collatzStdComplex^[3]) (1 : ℂ) = (1 : ℂ) := by
    have := collatzStdComplexIter_natCast 3 1
    have hc : collatzIter 3 1 = 1 := by decide
    rw [hc] at this; simpa using this
  have hatt : ‖F' (1 : ℂ)‖ < 1 := by rw [hF'1]; norm_num
  obtain ⟨r, hr_pos, _, _, _, _, _, htend⟩ :=
    exists_open_complex_attracting_basin hF'der hF'cont hfix hatt
  refine ⟨r, hr_pos, fun z hz => ?_⟩
  have heq : (fun m : ℕ => (collatzStdComplex^[3 * m]) z) =
      fun m : ℕ => ((collatzStdComplex^[3])^[m]) z := by
    funext m; exact Function.iterate_mul collatzStdComplex 3 m ▸ rfl
  rw [heq]
  exact htend z hz

/-- **Theorem 4.3 (`stdComplexBasin142` Is Open, Conjugation-Invariant, and `collatzStdComplex`-Invariant)**. -/
theorem isOpen_stdComplexBasin142 : IsOpen stdComplexBasin142 := by
  obtain ⟨r, hr_pos, hball⟩ := exists_ball_subset_stdComplexBasin142
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  rcases hz with ⟨k, hk⟩
  rw [Metric.tendsto_atTop] at hk
  obtain ⟨M, hM⟩ := hk r hr_pos
  refine ⟨(collatzStdComplex^[3 * M + k]) ⁻¹' Metric.ball (1 : ℂ) r, ?_,
    Metric.isOpen_ball.preimage (continuous_collatzStdComplexIter (3 * M + k)),
    Metric.mem_ball.mpr (hM M le_rfl)⟩
  intro w hw
  refine ⟨3 * M + k, ?_⟩
  have heq : (fun m : ℕ => (collatzStdComplex^[3 * m + (3 * M + k)]) w) =
      fun m : ℕ => (collatzStdComplex^[3 * m]) ((collatzStdComplex^[3 * M + k]) w) := by
    funext m; exact Function.iterate_add_apply collatzStdComplex (3 * m) (3 * M + k) w
  rw [heq]
  exact hball _ hw

theorem stdComplexBasin142_conj (z : ℂ) :
    starRingEnd ℂ z ∈ stdComplexBasin142 ↔ z ∈ stdComplexBasin142 := by
  have hdir : ∀ w : ℂ, w ∈ stdComplexBasin142 → starRingEnd ℂ w ∈ stdComplexBasin142 := by
    rintro w ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simp_rw [collatzStdComplexIter_conj]
    have h1 : starRingEnd ℂ (1 : ℂ) = 1 := map_one _
    rw [← h1]
    exact (Complex.continuous_conj.continuousAt.tendsto).comp hk
  exact ⟨fun h => by simpa using hdir (starRingEnd ℂ z) h, hdir z⟩

theorem stdComplexBasin142_step_iff (z : ℂ) :
    collatzStdComplex z ∈ stdComplexBasin142 ↔ z ∈ stdComplexBasin142 := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    have heq : (fun m : ℕ => (collatzStdComplex^[3 * m + (k + 1)]) z) =
        fun m : ℕ => (collatzStdComplex^[3 * m + k]) (collatzStdComplex z) := by
      funext m
      rw [show 3 * m + (k + 1) = (3 * m + k) + 1 by omega, Function.iterate_succ_apply]
    rw [heq]; exact hk
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      refine ⟨2, ?_⟩
      have hshift : Filter.Tendsto (fun m : ℕ => (collatzStdComplex^[3 * (m + 1) + 0]) z)
          Filter.atTop (nhds (1 : ℂ)) := (Filter.tendsto_add_atTop_iff_nat 1).mpr hk
      have heq : (fun m : ℕ => (collatzStdComplex^[3 * m + 2]) (collatzStdComplex z)) =
          fun m : ℕ => (collatzStdComplex^[3 * (m + 1) + 0]) z := by
        funext m
        rw [← Function.iterate_succ_apply]
        exact congrArg (fun t => (collatzStdComplex^[t]) z) (by omega)
      rw [heq]; exact hshift
    | succ k =>
      refine ⟨k, ?_⟩
      have heq : (fun m : ℕ => (collatzStdComplex^[3 * m + k]) (collatzStdComplex z)) =
          fun m : ℕ => (collatzStdComplex^[3 * m + (k + 1)]) z := by
        funext m
        rw [← Function.iterate_succ_apply]
        exact congrArg (fun t => (collatzStdComplex^[t]) z) (by omega)
      rw [heq]; exact hk

/-- **Theorem 4.4 (Complex Fatou-Basin Reformulation of `CollatzConjecture` — Compressed Map)**:
`CollatzConjecture ↔ ∀ n : ℕ, 0 < n → (n : ℂ) ∈ complexBasin12`. -/
theorem collatzConjecture_iff_nat_mem_complexBasin12 :
    CollatzConjecture ↔ ∀ n : ℕ, 0 < n → (n : ℂ) ∈ complexBasin12 := by
  rw [collatzConjecture_iff_compConjecture]
  constructor
  · intro h n hn
    rcases h n hn with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hconst : ∀ m : ℕ, (collatzComplex^[2 * m + k]) (n : ℂ) = 1 := by
      intro m
      rw [collatzComplexIter_natCast]
      have hper1 : ∀ t : ℕ, compIter (2 * t) 1 = 1 := by
        intro t
        induction t with
        | zero => rfl
        | succ t iht =>
          have h2 : compIter 2 1 = 1 := by decide
          rw [show 2 * (t + 1) = 2 * t + 2 by omega, compIter_add, h2, iht]
      rw [compIter_add, hk, hper1 m]; norm_num
    simp_rw [hconst]
    exact tendsto_const_nhds
  · intro h n hn
    rcases h n hn with ⟨k, hk⟩
    rw [Metric.tendsto_atTop] at hk
    obtain ⟨M, hM⟩ := hk (1 / 2 : ℝ) (by norm_num)
    have hlt := hM M le_rfl
    rw [collatzComplexIter_natCast, dist_eq_norm] at hlt
    have hreal : ‖((compIter (2 * M + k) n : ℕ) : ℂ) - 1‖ =
        |((compIter (2 * M + k) n : ℕ) : ℝ) - 1| := by
      have hcast : ((compIter (2 * M + k) n : ℕ) : ℂ) - 1 =
          ((((compIter (2 * M + k) n : ℕ) : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [hreal, abs_lt] at hlt
    have hnat : compIter (2 * M + k) n = 1 := by
      have h1 : (0 : ℝ) < (compIter (2 * M + k) n : ℝ) := by linarith
      have h2 : (compIter (2 * M + k) n : ℝ) < 2 := by linarith
      have h1' : 0 < compIter (2 * M + k) n := by exact_mod_cast h1
      have h2' : compIter (2 * M + k) n < 2 := by exact_mod_cast h2
      omega
    exact ⟨2 * M + k, hnat⟩

/-- **Theorem 4.5 (Complex Fatou-Basin Reformulation of `CollatzConjecture` — Standard Map)**:
`CollatzConjecture ↔ ∀ n : ℕ, 0 < n → (n : ℂ) ∈ stdComplexBasin142`. -/
theorem collatzConjecture_iff_nat_mem_stdComplexBasin142 :
    CollatzConjecture ↔ ∀ n : ℕ, 0 < n → (n : ℂ) ∈ stdComplexBasin142 := by
  constructor
  · intro h n hn
    rcases h n hn with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hconst : ∀ m : ℕ, (collatzStdComplex^[3 * m + k]) (n : ℂ) = 1 := by
      intro m
      rw [collatzStdComplexIter_natCast]
      have hper1 : ∀ t : ℕ, collatzIter (3 * t) 1 = 1 := by
        intro t
        induction t with
        | zero => rfl
        | succ t iht =>
          have h3 : collatzIter 3 1 = 1 := by decide
          have hadd : collatzIter (3 * t + 3) 1 = collatzIter (3 * t) (collatzIter 3 1) :=
            Function.iterate_add_apply collatzStep (3 * t) 3 1
          rw [show 3 * (t + 1) = 3 * t + 3 by omega, hadd, h3, iht]
      have hadd : collatzIter (3 * m + k) n = collatzIter (3 * m) (collatzIter k n) :=
        Function.iterate_add_apply collatzStep (3 * m) k n
      rw [hadd, hk, hper1 m]; norm_num
    simp_rw [hconst]
    exact tendsto_const_nhds
  · intro h n hn
    rcases h n hn with ⟨k, hk⟩
    rw [Metric.tendsto_atTop] at hk
    obtain ⟨M, hM⟩ := hk (1 / 2 : ℝ) (by norm_num)
    have hlt := hM M le_rfl
    rw [collatzStdComplexIter_natCast, dist_eq_norm] at hlt
    have hreal : ‖((collatzIter (3 * M + k) n : ℕ) : ℂ) - 1‖ =
        |((collatzIter (3 * M + k) n : ℕ) : ℝ) - 1| := by
      have hcast : ((collatzIter (3 * M + k) n : ℕ) : ℂ) - 1 =
          ((((collatzIter (3 * M + k) n : ℕ) : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    rw [hreal, abs_lt] at hlt
    have hnat : collatzIter (3 * M + k) n = 1 := by
      have h1 : (0 : ℝ) < (collatzIter (3 * M + k) n : ℝ) := by linarith
      have h2 : (collatzIter (3 * M + k) n : ℝ) < 2 := by linarith
      have h1' : 0 < collatzIter (3 * M + k) n := by exact_mod_cast h1
      have h2' : collatzIter (3 * M + k) n < 2 := by exact_mod_cast h2
      omega
    exact ⟨3 * M + k, hnat⟩

end OpenComplexFatouBasins

/-!
## §5. Infinitely Many Repelling Fixed Points (`f'(x_k) → +∞`), Infinitely Many Critical Points, & Complex Chaos
-/

section RepellingFixedPointsAndComplexChaos

/-- **Theorem 5.1 (Infinitely Many Repelling Fixed Points with Linearly Growing Multipliers)**:
for EVERY `k ≥ 1`, there exists a real fixed point `x_k ∈ (2 * k, 2 * k + 1)` of `collatzComplex`
whose derivative satisfies **`‖collatzComplexDeriv (x_k : ℂ)‖ ≥ Real.pi * k > 1`**! -/
theorem exists_repelling_fixedPoint_in_interval {k : ℕ} (hk : 1 ≤ k) :
    ∃ x : ℝ, x ∈ Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1) ∧
      collatzComplex (x : ℂ) = (x : ℂ) ∧
      Real.pi * (k : ℝ) ≤ ‖collatzComplexDeriv (x : ℂ)‖ ∧
      1 < ‖collatzComplexDeriv (x : ℂ)‖ := by
  let g : ℝ → ℝ := fun x => chamberlandStep x - x
  have hg_cont : Continuous g := by
    unfold g chamberlandStep; fun_prop
  have ha_val : g (2 * (k : ℝ)) = -(k : ℝ) := by
    dsimp only [g]
    rw [chamberlandStep_two_mul_nat k]
    ring
  have hb_val : g (2 * (k : ℝ) + 1 / 2) = 1 / 4 := by
    dsimp only [g]
    unfold chamberlandStep
    have hcos : Real.cos (Real.pi * (2 * (k : ℝ) + 1 / 2)) = 0 := by
      have harg : Real.pi * (2 * (k : ℝ) + 1 / 2) = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by ring
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
    rw [hcos]; ring
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hab : 2 * (k : ℝ) ≤ 2 * (k : ℝ) + 1 / 2 := by linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g (2 * (k : ℝ))) (g (2 * (k : ℝ) + 1 / 2)) := by
    rw [ha_val, hb_val]; constructor <;> linarith
  obtain ⟨x, hx_Icc, hgx⟩ :=
    intermediate_value_Icc hab hg_cont.continuousOn h0_mem
  have hx_gt : 2 * (k : ℝ) < x := by
    rcases eq_or_lt_of_le hx_Icc.1 with rfl | hlt
    · rw [ha_val] at hgx; linarith
    · exact hlt
  have hx_lt_half : x < 2 * (k : ℝ) + 1 / 2 := by
    rcases eq_or_lt_of_le hx_Icc.2 with rfl | hlt
    · rw [hb_val] at hgx; norm_num at hgx
    · exact hlt
  have hfixR : chamberlandStep x = x := sub_eq_zero.mp hgx
  have hfixC : collatzComplex (x : ℂ) = (x : ℂ) := by
    rw [collatzComplex_ofReal, hfixR]
  have hcos_eq : (1 + 2 * x) * Real.cos (Real.pi * x) = 1 := by
    unfold chamberlandStep at hfixR
    linarith
  have hsin_pos : 0 < Real.sin (Real.pi * x) := by
    have harg : Real.pi * x = Real.pi * (x - 2 * (k : ℝ)) + (k : ℝ) * (2 * Real.pi) := by ring
    rw [harg, Real.sin_add_nat_mul_two_pi]
    have hθ_pos : 0 < Real.pi * (x - 2 * (k : ℝ)) := mul_pos Real.pi_pos (by linarith)
    have hθ_lt : Real.pi * (x - 2 * (k : ℝ)) < Real.pi := by
      have : x - 2 * (k : ℝ) < 1 := by linarith
      nlinarith [Real.pi_pos]
    exact Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hlin_gt : 4 * (k : ℝ) + 1 < 1 + 2 * x := by linarith
  have hprod_ge : 4 * (k : ℝ) ≤ (1 + 2 * x) * Real.sin (Real.pi * x) := by
    have hsq : (4 * (k : ℝ)) ^ 2 ≤ ((1 + 2 * x) * Real.sin (Real.pi * x)) ^ 2 := by
      have hpyth : ((1 + 2 * x) * Real.sin (Real.pi * x)) ^ 2 = (1 + 2 * x) ^ 2 - 1 := by
        have hsc := Real.sin_sq_add_cos_sq (Real.pi * x)
        have hcsq : ((1 + 2 * x) * Real.cos (Real.pi * x)) ^ 2 = 1 := by rw [hcos_eq]; norm_num
        nlinarith
      rw [hpyth]
      nlinarith
    have hnn : 0 ≤ (1 + 2 * x) * Real.sin (Real.pi * x) :=
      mul_nonneg (by linarith) (le_of_lt hsin_pos)
    nlinarith
  have hcos_le1 : Real.cos (Real.pi * x) ≤ 1 := Real.cos_le_one _
  have hderR : Real.pi * (k : ℝ) ≤ chamberlandDeriv x := by
    unfold chamberlandDeriv
    have h1 : (1 / 2 : ℝ) ≤ 1 - (1 / 2) * Real.cos (Real.pi * x) := by linarith
    have h2 : Real.pi * (k : ℝ) ≤ (Real.pi / 4) * ((1 + 2 * x) * Real.sin (Real.pi * x)) := by
      have := mul_le_mul_of_nonneg_left hprod_ge (show (0 : ℝ) ≤ Real.pi / 4 by positivity)
      linarith
    have heq : (Real.pi / 4) * (1 + 2 * x) * Real.sin (Real.pi * x) =
        (Real.pi / 4) * ((1 + 2 * x) * Real.sin (Real.pi * x)) := by ring
    linarith
  have hnorm_eq : ‖collatzComplexDeriv (x : ℂ)‖ = |chamberlandDeriv x| := by
    rw [collatzComplexDeriv_ofReal, Complex.norm_real, Real.norm_eq_abs]
  have hpi_k_gt1 : 1 < Real.pi * (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    nlinarith [Real.pi_gt_three]
  have hnorm_ge : Real.pi * (k : ℝ) ≤ ‖collatzComplexDeriv (x : ℂ)‖ := by
    rw [hnorm_eq, abs_of_nonneg (by linarith)]
    exact hderR
  exact ⟨x, ⟨hx_gt, by linarith⟩, hfixC, hnorm_ge, lt_of_lt_of_le hpi_k_gt1 hnorm_ge⟩

/-- Unboundedly large repelling fixed points with unboundedly large multipliers in `ℂ`. -/
theorem repelling_fixedPoints_unbounded (B : ℝ) :
    ∃ x : ℝ, B < x ∧ collatzComplex (x : ℂ) = (x : ℂ) ∧ B < ‖collatzComplexDeriv (x : ℂ)‖ := by
  let k : ℕ := max 1 (Nat.floor (max 0 B) + 1)
  have hk : 1 ≤ k := le_max_left _ _
  have hk_gt : B < (k : ℝ) := by
    have h1 : max 0 B < (Nat.floor (max 0 B) + 1 : ℕ) := by
      push_cast; exact Nat.lt_floor_add_one (max 0 B)
    have h2 : (Nat.floor (max 0 B) + 1 : ℕ) ≤ k := le_max_right _ _
    have h3 : ((Nat.floor (max 0 B) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr h2
    linarith [le_max_right (0 : ℝ) B]
  obtain ⟨x, hx, hfix, hge, _⟩ := exists_repelling_fixedPoint_in_interval hk
  have hx_gt : B < x := by
    have : 2 * (k : ℝ) < x := hx.1
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hder_gt : B < ‖collatzComplexDeriv (x : ℂ)‖ := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    nlinarith [Real.pi_gt_three]
  exact ⟨x, hx_gt, hfix, hder_gt⟩

/-- **Theorem 5.2 (Infinitely Many Complex Critical Points — Two in Every Interval `(2k - 1, 2k)`)**:
for EVERY `k ≥ 1`, `collatzComplexDeriv` vanishes at two distinct real critical points inside
`(2k - 1, 2k)`. -/
theorem exists_critical_point_in_interval {k : ℕ} (hk : 1 ≤ k) :
    (∃ c₁ : ℝ, c₁ ∈ Set.Ioo (2 * (k : ℝ) - 1) (2 * (k : ℝ) - 1 / 2) ∧
      collatzComplexDeriv (c₁ : ℂ) = 0) ∧
    (∃ c₂ : ℝ, c₂ ∈ Set.Ioo (2 * (k : ℝ) - 1 / 2) (2 * (k : ℝ)) ∧
      collatzComplexDeriv (c₂ : ℂ) = 0) := by
  obtain ⟨⟨c₁, hc₁, hd₁⟩, ⟨c₂, hc₂, hd₂⟩⟩ := chamberland_bimodal_critical_points k hk
  refine ⟨⟨c₁, hc₁, ?_⟩, ⟨c₂, hc₂, ?_⟩⟩
  · rw [collatzComplexDeriv_ofReal, hd₁, Complex.ofReal_zero]
  · rw [collatzComplexDeriv_ofReal, hd₂, Complex.ofReal_zero]

/-- **Theorem 5.3 (Complex Periodic Points of Every Exact Minimal Period `p ≥ 1`)**:
lifting `chamberland_periodic_all_periods` directly to `ℂ`. -/
theorem collatzComplex_periodic_all_periods {p : ℕ} (hp : 1 ≤ p) :
    ∃ z : ℂ, (collatzComplex^[p]) z = z ∧
      ∀ j : ℕ, 0 < j → j < p → (collatzComplex^[j]) z ≠ z := by
  obtain ⟨x, _, hper, hmin⟩ := chamberland_periodic_all_periods p hp
  refine ⟨(x : ℂ), ?_, ?_⟩
  · rw [collatzComplexIter_ofReal, hper]
  · intro j hj0 hjp heq
    rw [collatzComplexIter_ofReal] at heq
    exact hmin j hj0 hjp (Complex.ofReal_injective heq)

/-- **Theorem 5.4 (Uncountably Many Escaping Orbits in `ℂ`)**:
`{z : ℂ | ‖(collatzComplex^[n]) z‖ → +∞}` is uncountable! -/
theorem collatzComplex_escaping_orbits_uncountable :
    ¬ {z : ℂ | Filter.Tendsto (fun n : ℕ => ‖(collatzComplex^[n]) z‖)
        Filter.atTop Filter.atTop}.Countable := by
  intro hcnt
  apply chamberland_divergent_orbits_uncountable
  have hsub : {x : ℝ | x ∈ Set.Icc (2 : ℝ) 3 ∧
      Filter.Tendsto (fun n : ℕ => chamberlandIter n x) Filter.atTop Filter.atTop} ⊆
      (fun x : ℝ => (x : ℂ)) ⁻¹' {z : ℂ | Filter.Tendsto (fun n : ℕ => ‖(collatzComplex^[n]) z‖)
        Filter.atTop Filter.atTop} := by
    intro x ⟨_, hdiv⟩
    show Filter.Tendsto (fun n : ℕ => ‖(collatzComplex^[n]) (x : ℂ)‖) Filter.atTop Filter.atTop
    have heq : (fun n : ℕ => ‖(collatzComplex^[n]) (x : ℂ)‖) =
        fun n : ℕ => |chamberlandIter n x| := by
      funext n; rw [collatzComplexIter_ofReal, Complex.norm_real, Real.norm_eq_abs]
    rw [heq]
    exact Filter.tendsto_atTop_mono (fun n => le_abs_self (chamberlandIter n x)) hdiv
  exact (hcnt.preimage Complex.ofReal_injective).mono hsub

/-- Explicit exponentially escaping complex orbit `8 * (4/3)^n ≤ ‖(collatzComplex^[n]) z‖`. -/
theorem collatzComplex_exponential_escaping_orbit :
    ∃ z : ℂ, ∀ n : ℕ, 8 * (4 / 3 : ℝ) ^ n ≤ ‖(collatzComplex^[n]) z‖ := by
  obtain ⟨x, _, hexp⟩ := chamberland_exponential_divergent_orbit
  refine ⟨(x : ℂ), fun n => ?_⟩
  rw [collatzComplexIter_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact le_trans (hexp n) (le_abs_self _)

/-- **Master Summary Theorem (`Letherman–Schleicher–Wood 1999`)**:
unifies entire holomorphicity, exact `ℤ`/`ℕ` interpolation & Schwarz symmetry, order-`1` growth &
transcendence, the Fatou/Julia sign dichotomy for EVERY positive vs negative integer cycle, open
complex Fatou basin equivalences to `CollatzConjecture`, infinitely many repelling fixed points
and critical points, and complex chaos. -/
theorem letherman_schleicher_wood_master_summary :
    Differentiable ℂ collatzComplex ∧
    Differentiable ℂ collatzStdComplex ∧
    (∀ z : ℂ, ‖collatzComplex z‖ ≤ 2 * (1 + ‖z‖) * Real.exp (Real.pi * |z.im|)) ∧
    (∀ p : Polynomial ℂ, ∃ z : ℂ, collatzComplex z ≠ p.eval z) ∧
    (∀ {S n : ℕ}, 1 ≤ S → 1 ≤ n → compIter S n = n →
      3 ^ compOddCount S n < 2 ^ S ∧
      HasDerivAt (collatzComplex^[S]) ((3 : ℂ) ^ compOddCount S n / (2 : ℂ) ^ S) (n : ℂ) ∧
      ‖(3 : ℂ) ^ compOddCount S n / (2 : ℂ) ^ S‖ < 1) ∧
    (∀ {S : ℕ} {n : ℤ}, 1 ≤ S → n ≤ -1 → compIterInt S n = n →
      2 ^ S < 3 ^ compOddCountInt S n ∧
      HasDerivAt (collatzComplex^[S]) ((3 : ℂ) ^ compOddCountInt S n / (2 : ℂ) ^ S) (n : ℂ) ∧
      1 < ‖(3 : ℂ) ^ compOddCountInt S n / (2 : ℂ) ^ S‖) ∧
    (IsOpen complexBasin12 ∧ (CollatzConjecture ↔ ∀ n : ℕ, 0 < n → (n : ℂ) ∈ complexBasin12)) ∧
    (IsOpen stdComplexBasin142 ∧ (CollatzConjecture ↔ ∀ n : ℕ, 0 < n → (n : ℂ) ∈ stdComplexBasin142)) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ x : ℝ, x ∈ Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1) ∧
      collatzComplex (x : ℂ) = (x : ℂ) ∧ 1 < ‖collatzComplexDeriv (x : ℂ)‖) :=
  ⟨differentiable_collatzComplex,
   differentiable_collatzStdComplex,
   norm_collatzComplex_le,
   collatzComplex_transcendental,
   fun hS hn hper =>
     let h := collatzComplex_pos_cycle_attracting hS hn hper
     ⟨h.1, h.2.1, h.2.2.2.1⟩,
   fun hS hn hper => collatzComplex_neg_cycle_repelling hS hn hper,
   ⟨isOpen_complexBasin12, collatzConjecture_iff_nat_mem_complexBasin12⟩,
   ⟨isOpen_stdComplexBasin142, collatzConjecture_iff_nat_mem_stdComplexBasin142⟩,
   fun _ hk =>
     let ⟨x, hx, hfix, _, hgt⟩ := exists_repelling_fixedPoint_in_interval hk
     ⟨x, hx, hfix, hgt⟩⟩

end RepellingFixedPointsAndComplexChaos
