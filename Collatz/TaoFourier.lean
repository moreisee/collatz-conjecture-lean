module

public import Collatz.LogDensity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.PowModTotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 3-Adic Discrete Fourier Analysis and Unconditional Fourier Decay of Tao's Syracuse Measure

Building on `Collatz.LogDensity` (which proves exact finite-time nilpotent mixing of Tao's
`3`-adic Syracuse Markov chain to `syrMeasure m` on `ZMod (3^m)`), this file formalizes the
harmonic-analytic core of Tao (2019), Section 6:

1. **Additive Characters & Discrete Fourier Analysis on `ZMod (3^m)`**:
   - `e3 (m : ℕ) (x : ZMod (3^m)) : ℂ := exp (2 * π * I * x.val / 3^m)`.
   - Exact additive homomorphism (`e3_add`, `e3_zero`, `e3_neg`, `e3_norm`, `e3_conj`),
     exact scale compatibility (`e3_three_mul`), orthogonality (`sum_e3_eq`),
     Fourier inversion (`dft3_inversion`), and Plancherel/Parseval (`dft3_plancherel`).
2. **Characteristic Function `syrCharFun` & Exact Projection Compatibility**:
   - `syrMeasure_proj_eq`: exact pushforward compatibility of `syrMeasure (m + 1)` onto
     `syrMeasure m` under `ZMod.castHom`.
   - `syrCharFun_three_mul`: `syrCharFun (m + 1) (3 * ξ) = syrCharFun m (castHom ξ)`.
3. **Exact Markov & Two-Term Functional Equations**:
   - `inv2ModThreePow_pow_syrPeriod`: `(inv2ModThreePow m) ^ (syrPeriod m) = 1` via Euler's theorem.
   - `syrCharFun_functional_eq`: exact finite geometric average recurrence on `Fin (syrPeriod m)`.
   - `syrCharFun_two_mul`: **exact two-term functional equation**
     `syrCharFun m (2 * ξ) = (1 / 2) * syrCharFun m ξ + (1 / 2) * e3 m ξ * syrCharFun m (3 * ξ)`.
   - `syrCharFun_four_mul` & `norm_syrCharFun_four_mul_le`: **exact two-step cosine contraction**
     `‖F_m(4ξ)‖ ≤ (1/4) ‖F_m(ξ)‖ + (1/2) |cos(π ξ.val / 3^m)| ‖F_m(3ξ)‖ + (1/4) ‖F_m(9ξ)‖`.
4. **Exact `m = 1` Spectrum & Uniform Contraction**:
   - `norm_syrCharFun_one`: `∀ ξ : ZMod 3, ξ ≠ 0 → ‖syrCharFun 1 ξ‖ = 1 / √3`.
   - `syrMaxPrim_antitone`: monotonicity of `syrMaxPrim m := max_{3 ∤ ξ} ‖syrCharFun m ξ‖`.
   - `norm_syrCharFun_le_inv_sqrt_three` & `norm_syrCharFun_lt_one`:
     for ALL `m ≥ 1` and ALL `ξ ≠ 0` in `ZMod (3^m)`, `‖syrCharFun m ξ‖ ≤ 1 / √3 < 1`.
5. **Unconditional Quantitative Fourier Decay (`syrMaxPrim m → 0` and Polynomial Decay)**:
   - Exact integer small-angle rigidity (`smallAngle_rigidity_step`: `u = 4 * u'`),
     good-angle cosine contraction (`norm_syrCharFun_good_angle`), and pure-rational Chernoff
     bound on the stopping-tree binomial tail `badProb`.
   - `syrMaxPrim_block_contraction`: `syrMaxPrim (10 * m) ≤ gamma20 * syrMaxPrim m + (11/10) * (93/100)^m`.
   - `syrMaxPrim_tendsto_zero`: `Filter.Tendsto syrMaxPrim Filter.atTop (nhds 0)`.
   - `syrMaxPrim_poly_decay`: `∃ C > 0, ∃ c > 0, ∀ m ≥ 1, ∀ ξ, ¬ (3 ∣ ξ) → ‖syrCharFun m ξ‖ ≤ C * m^(-c)`.
-/

@[expose] public section

/-!
## 1. Additive Characters and Discrete Fourier Analysis on `ZMod (3^m)`
-/

/-- Canonical additive character `e_m(x) = exp(2πi · x.val / 3^m)` on `ZMod (3^m)`. -/
noncomputable def e3 (m : ℕ) (x : ZMod (3 ^ m)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / ((3 ^ m : ℕ) : ℂ))

/-- Discrete Fourier transform on `ZMod (3^m)`: `f̂(ξ) = ∑ x, f(x) · e_m(ξ · x)`. -/
noncomputable def dft3 (m : ℕ) (f : ZMod (3 ^ m) → ℂ) (ξ : ZMod (3 ^ m)) : ℂ :=
  ∑ x : ZMod (3 ^ m), f x * e3 m (ξ * x)

/-- Characteristic function (discrete Fourier transform) of Tao's `3`-adic Syracuse measure
`syrMeasure m` on `ZMod (3^m)`. -/
noncomputable def syrCharFun (m : ℕ) (ξ : ZMod (3 ^ m)) : ℂ :=
  ∑ x : ZMod (3 ^ m), (syrMeasure m x : ℂ) * e3 m (ξ * x)

/-- Canonical ring projection `ZMod (3^(m + 1)) →+* ZMod (3^m)`. -/
def projThree (m : ℕ) : ZMod (3 ^ (m + 1)) →+* ZMod (3 ^ m) :=
  ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ m)) (ZMod (3 ^ m))

section DiscreteFourier

private theorem three_pow_pos (m : ℕ) : 0 < 3 ^ m := Nat.pow_pos (by decide)

private theorem three_pow_ne_zero_C (m : ℕ) : ((3 ^ m : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (ne_of_gt (three_pow_pos m))

private theorem three_pow_ne_zero_R (m : ℕ) : ((3 ^ m : ℕ) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (ne_of_gt (three_pow_pos m))

theorem e3_eq_exp_ofReal (m : ℕ) (x : ZMod (3 ^ m)) :
    e3 m x = Complex.exp (↑(2 * Real.pi * (x.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) * Complex.I) := by
  unfold e3
  congr 1
  push_cast
  ring

@[simp] theorem e3_zero (m : ℕ) : e3 m 0 = 1 := by
  unfold e3
  simp

theorem e3_norm (m : ℕ) (x : ZMod (3 ^ m)) : ‖e3 m x‖ = 1 := by
  rw [e3_eq_exp_ofReal]
  exact Complex.norm_exp_ofReal_mul_I _

theorem e3_natCast (m n : ℕ) :
    e3 m (n : ZMod (3 ^ m)) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / ((3 ^ m : ℕ) : ℂ)) := by
  unfold e3
  have hval : ((n : ZMod (3 ^ m)).val) = n % 3 ^ m := ZMod.val_natCast (n := 3 ^ m) n
  have hdiv : n = 3 ^ m * (n / 3 ^ m) + n % 3 ^ m := (Nat.div_add_mod n (3 ^ m)).symm
  have hcast : (n : ℂ) = ((3 ^ m : ℕ) : ℂ) * ((n / 3 ^ m : ℕ) : ℂ) + ((n % 3 ^ m : ℕ) : ℂ) := by
    exact_mod_cast hdiv
  have hne := three_pow_ne_zero_C m
  have hexp :
      2 * Real.pi * Complex.I * (n : ℂ) / ((3 ^ m : ℕ) : ℂ) =
        2 * Real.pi * Complex.I * ((n % 3 ^ m : ℕ) : ℂ) / ((3 ^ m : ℕ) : ℂ) +
          ((n / 3 ^ m : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hcast]
    field_simp [hne]
    ring
  rw [hval, hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

theorem e3_add (m : ℕ) (x y : ZMod (3 ^ m)) : e3 m (x + y) = e3 m x * e3 m y := by
  have hx : ((x.val : ℕ) : ZMod (3 ^ m)) = x := ZMod.natCast_zmod_val x
  have hy : ((y.val : ℕ) : ZMod (3 ^ m)) = y := ZMod.natCast_zmod_val y
  have hxy : (((x.val + y.val : ℕ) : ZMod (3 ^ m))) = x + y := by push_cast; rw [hx, hy]
  rw [← hxy, e3_natCast]
  unfold e3
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e3_neg (m : ℕ) (x : ZMod (3 ^ m)) : e3 m (-x) = (e3 m x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← e3_add, neg_add_cancel, e3_zero]

theorem e3_conj (m : ℕ) (x : ZMod (3 ^ m)) : starRingEnd ℂ (e3 m x) = e3 m (-x) := by
  rw [e3_eq_exp_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, Complex.exp_neg, ← e3_eq_exp_ofReal, e3_neg]

theorem e3_sub (m : ℕ) (x y : ZMod (3 ^ m)) : e3 m (x - y) = e3 m x * e3 m (-y) := by
  rw [sub_eq_add_neg, e3_add]

theorem e3_three_mul (m : ℕ) (x : ZMod (3 ^ (m + 1))) :
    e3 (m + 1) (3 * x) = e3 m (projThree m x) := by
  have hx : ((x.val : ℕ) : ZMod (3 ^ (m + 1))) = x := ZMod.natCast_zmod_val x
  have h3x : (((3 * x.val : ℕ) : ZMod (3 ^ (m + 1)))) = 3 * x := by push_cast; rw [hx]
  have hproj : projThree m x = ((x.val : ℕ) : ZMod (3 ^ m)) := by
    conv_lhs => rw [← hx]
    simp [projThree]
  rw [← h3x, e3_natCast, hproj, e3_natCast]
  congr 1
  have hpow : ((3 ^ (m + 1) : ℕ) : ℂ) = 3 * ((3 ^ m : ℕ) : ℂ) := by
    push_cast [pow_succ]; ring
  have hne := three_pow_ne_zero_C m
  rw [hpow]
  push_cast
  field_simp [hne]

theorem e3_ne_one_of_ne_zero {m : ℕ} {ξ : ZMod (3 ^ m)} (hξ : ξ ≠ 0) : e3 m ξ ≠ 1 := by
  intro h1
  unfold e3 at h1
  have hpos : 0 < ξ.val := by
    by_contra h0
    have hv : ξ.val = 0 := by omega
    apply hξ
    rw [← ZMod.natCast_zmod_val ξ, hv, Nat.cast_zero]
  have hlt : ξ.val < 3 ^ m := ZMod.val_lt ξ
  have harg_pos : 0 < 2 * Real.pi * (ξ.val : ℝ) / ((3 ^ m : ℕ) : ℝ) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hv : (0 : ℝ) < (ξ.val : ℝ) := Nat.cast_pos.mpr hpos
    have h3 : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (three_pow_pos m)
    positivity
  have harg_lt : 2 * Real.pi * (ξ.val : ℝ) / ((3 ^ m : ℕ) : ℝ) < 2 * Real.pi := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h3 : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (three_pow_pos m)
    rw [div_lt_iff₀ h3]
    have hltR : (ξ.val : ℝ) < ((3 ^ m : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    nlinarith
  have h1' : Complex.exp (↑(2 * Real.pi * (ξ.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) * Complex.I) = 1 := by
    rw [← e3_eq_exp_ofReal]; exact h1
  rw [Complex.exp_eq_one_iff] at h1'
  obtain ⟨k, hk⟩ := h1'
  have hEq : 2 * Real.pi * (ξ.val : ℝ) / ((3 ^ m : ℕ) : ℝ) = (k : ℝ) * (2 * Real.pi) := by
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hk' : ((2 * Real.pi * (ξ.val : ℝ) / ((3 ^ m : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hk]; push_cast; ring
    exact Complex.ofReal_injective (mul_right_cancel₀ hI hk')
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith
  have hk_lt : (k : ℝ) < 1 := by nlinarith
  have hk_gt0 : (0 : ℤ) < k := by exact_mod_cast hk_pos
  have hk_lt1 : k < (1 : ℤ) := by exact_mod_cast hk_lt
  omega

/-- **Exact Character Orthogonality on `ZMod (3^m)`**:
`∑ x : ZMod (3^m), e3 m (ξ * x) = if ξ = 0 then 3^m else 0`. -/
theorem sum_e3_eq (m : ℕ) (ξ : ZMod (3 ^ m)) :
    ∑ x : ZMod (3 ^ m), e3 m (ξ * x) = if ξ = 0 then ((3 ^ m : ℕ) : ℂ) else 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [zero_mul, e3_zero, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · simp only [hξ, ↓reduceIte]
    have hshift :
        e3 m ξ * ∑ x : ZMod (3 ^ m), e3 m (ξ * x) = ∑ x : ZMod (3 ^ m), e3 m (ξ * x) := by
      rw [Finset.mul_sum]
      have hterm : ∀ x : ZMod (3 ^ m), e3 m ξ * e3 m (ξ * x) = e3 m (ξ * (x + 1)) := by
        intro x
        rw [← e3_add]
        congr 1
        ring
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod (3 ^ m))) _ _ (fun _ => rfl)
    have hmul0 : (e3 m ξ - 1) * ∑ x : ZMod (3 ^ m), e3 m (ξ * x) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr (e3_ne_one_of_ne_zero hξ))

/-- **Exact Fourier Inversion on `ZMod (3^m)`**. -/
theorem dft3_inversion (m : ℕ) (f : ZMod (3 ^ m) → ℂ) (x : ZMod (3 ^ m)) :
    f x = (((3 ^ m : ℕ) : ℂ)⁻¹) * ∑ ξ : ZMod (3 ^ m), dft3 m f ξ * e3 m (-(ξ * x)) := by
  have hsum :
      ∑ ξ : ZMod (3 ^ m), dft3 m f ξ * e3 m (-(ξ * x)) = ((3 ^ m : ℕ) : ℂ) * f x := by
    unfold dft3
    calc
      ∑ ξ : ZMod (3 ^ m), (∑ y : ZMod (3 ^ m), f y * e3 m (ξ * y)) * e3 m (-(ξ * x))
          = ∑ ξ : ZMod (3 ^ m), ∑ y : ZMod (3 ^ m), f y * e3 m ((y - x) * ξ) := by
            apply Finset.sum_congr rfl; intro ξ _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro y _
            rw [mul_assoc, ← e3_add]
            congr 2; ring
      _ = ∑ y : ZMod (3 ^ m), ∑ ξ : ZMod (3 ^ m), f y * e3 m ((y - x) * ξ) := Finset.sum_comm
      _ = ∑ y : ZMod (3 ^ m), f y * ∑ ξ : ZMod (3 ^ m), e3 m ((y - x) * ξ) := by
            apply Finset.sum_congr rfl; intro y _; rw [← Finset.mul_sum]
      _ = ∑ y : ZMod (3 ^ m), f y * (if y - x = 0 then ((3 ^ m : ℕ) : ℂ) else 0) := by
            apply Finset.sum_congr rfl; intro y _; rw [sum_e3_eq]
      _ = ((3 ^ m : ℕ) : ℂ) * f x := by
            rw [Finset.sum_eq_single x]
            · simp [mul_comm]
            · intro y _ hyx
              have hne : y - x ≠ 0 := sub_ne_zero.mpr hyx
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ x) h
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (three_pow_ne_zero_C m), one_mul]

/-- **Exact Plancherel / Parseval Identity on `ZMod (3^m)`**:
`∑ ξ, ‖dft3 m f ξ‖^2 = 3^m * ∑ x, ‖f x‖^2`. -/
theorem dft3_plancherel (m : ℕ) (f : ZMod (3 ^ m) → ℂ) :
    ∑ ξ : ZMod (3 ^ m), ‖dft3 m f ξ‖ ^ 2 =
      ((3 ^ m : ℕ) : ℝ) * ∑ x : ZMod (3 ^ m), ‖f x‖ ^ 2 := by
  have hC :
      ((∑ ξ : ZMod (3 ^ m), ‖dft3 m f ξ‖ ^ 2 : ℝ) : ℂ) =
        ((((3 ^ m : ℕ) : ℝ) * ∑ x : ZMod (3 ^ m), ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
      intro z
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    push_cast
    simp_rw [hnorm_sq]
    unfold dft3
    calc
      ∑ ξ : ZMod (3 ^ m),
          (∑ x : ZMod (3 ^ m), f x * e3 m (ξ * x)) *
            starRingEnd ℂ (∑ y : ZMod (3 ^ m), f y * e3 m (ξ * y))
          = ∑ ξ : ZMod (3 ^ m), ∑ x : ZMod (3 ^ m), ∑ y : ZMod (3 ^ m),
              f x * starRingEnd ℂ (f y) * e3 m ((x - y) * ξ) := by
            apply Finset.sum_congr rfl; intro ξ _
            rw [map_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro y _
            rw [map_mul, e3_conj]
            calc
              f x * e3 m (ξ * x) * (starRingEnd ℂ (f y) * e3 m (-(ξ * y)))
                  = f x * starRingEnd ℂ (f y) * (e3 m (ξ * x) * e3 m (-(ξ * y))) := by ring
              _ = f x * starRingEnd ℂ (f y) * e3 m ((x - y) * ξ) := by
                  rw [← e3_add]; congr 2; ring
      _ = ∑ x : ZMod (3 ^ m), ∑ y : ZMod (3 ^ m),
            f x * starRingEnd ℂ (f y) * ∑ ξ : ZMod (3 ^ m), e3 m ((x - y) * ξ) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro y _
            rw [← Finset.mul_sum]
      _ = ∑ x : ZMod (3 ^ m), ∑ y : ZMod (3 ^ m),
            f x * starRingEnd ℂ (f y) * (if x - y = 0 then ((3 ^ m : ℕ) : ℂ) else 0) := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro y _
            rw [sum_e3_eq]
      _ = ((3 ^ m : ℕ) : ℂ) * ∑ x : ZMod (3 ^ m), f x * starRingEnd ℂ (f x) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_eq_single x]
            · simp [mul_comm]
            · intro y _ hyx
              have hne : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ x) h
      _ = (3 : ℂ) ^ m * ∑ x : ZMod (3 ^ m), f x * starRingEnd ℂ (f x) := by push_cast; rfl
  exact Complex.ofReal_injective hC

end DiscreteFourier

/-!
## 2. Exact Projection Compatibility, Euler Periodicity, and Two-Term Recurrence
-/

section FunctionalEquations

theorem two_pow_syrPeriod (m : ℕ) : (2 : ZMod (3 ^ m)) ^ syrPeriod m = 1 := by
  cases m with
  | zero =>
    change (2 : ZMod 1) ^ syrPeriod 0 = 1
    exact Subsingleton.elim _ _
  | succ n =>
    have hgt : 1 < 3 ^ (n + 1) := by
      calc 1 < 3 := by decide
      _ = 3 ^ 1 := rfl
      _ ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hcop : Nat.Coprime 2 (3 ^ (n + 1)) := (by decide : Nat.Coprime 2 3).pow_right (n + 1)
    have htot : Nat.totient (3 ^ (n + 1)) = syrPeriod (n + 1) := by
      rw [Nat.totient_prime_pow_succ Nat.prime_three n]
      unfold syrPeriod
      simp only [Nat.add_sub_cancel]
      ring
    have hmod : 2 ^ syrPeriod (n + 1) % 3 ^ (n + 1) = 1 := by
      rw [← htot]
      exact Nat.pow_totient_mod_eq_one hgt hcop
    have hcast : ((2 ^ syrPeriod (n + 1) : ℕ) : ZMod (3 ^ (n + 1))) = 1 := by
      rw [← ZMod.natCast_mod, hmod, Nat.cast_one]
    simpa using hcast

/-- Euler periodicity of `inv2ModThreePow m`: `(inv2ModThreePow m) ^ syrPeriod m = 1`. -/
theorem inv2ModThreePow_pow_syrPeriod_eq_one (m : ℕ) :
    inv2ModThreePow m ^ syrPeriod m = 1 := by
  calc
    inv2ModThreePow m ^ syrPeriod m
        = 1 * inv2ModThreePow m ^ syrPeriod m := (one_mul _).symm
    _ = (2 : ZMod (3 ^ m)) ^ syrPeriod m * inv2ModThreePow m ^ syrPeriod m := by
          rw [two_pow_syrPeriod]
    _ = ((2 : ZMod (3 ^ m)) * inv2ModThreePow m) ^ syrPeriod m := (mul_pow _ _ _).symm
    _ = 1 := by rw [two_mul_inv2ModThreePow, one_pow]

theorem projThree_inv2 (m : ℕ) :
    projThree m (inv2ModThreePow (m + 1)) = inv2ModThreePow m := by
  have h1 : (2 : ZMod (3 ^ m)) * projThree m (inv2ModThreePow (m + 1)) = 1 := by
    have h := congrArg (projThree m) (two_mul_inv2ModThreePow (m + 1))
    simpa [map_mul, map_ofNat, map_one] using h
  calc
    projThree m (inv2ModThreePow (m + 1))
        = (inv2ModThreePow m * 2) * projThree m (inv2ModThreePow (m + 1)) := by
          rw [mul_comm (inv2ModThreePow m), two_mul_inv2ModThreePow, one_mul]
    _ = inv2ModThreePow m * (2 * projThree m (inv2ModThreePow (m + 1))) := by ring
    _ = inv2ModThreePow m := by rw [h1, mul_one]

theorem projThree_syrMod (m a : ℕ) (x : ZMod (3 ^ (m + 1))) :
    projThree m (syrMod (m + 1) a x) = syrMod m a (projThree m x) := by
  unfold syrMod
  simp [map_mul, map_pow, map_add, map_one, map_ofNat, projThree_inv2]

private theorem syrMod_add_period (m a q : ℕ) (x : ZMod (3 ^ m)) :
    syrMod m (a + q * syrPeriod m) x = syrMod m a x := by
  unfold syrMod
  rw [pow_add, pow_mul', inv2ModThreePow_pow_syrPeriod_eq_one, one_pow, mul_one]

private theorem geomWeight_triple_collapse {P : ℕ} (hP : 0 < P) (r : Fin P) :
    ∑ q : Fin 3,
      geomWeight (3 * P) ⟨q.val * P + r.val, by have := q.isLt; have := r.isLt; nlinarith⟩ =
    geomWeight P r := by
  rw [Fin.sum_univ_three]
  unfold geomWeight
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, zero_add, one_mul]
  have h2P_ge2 : 2 ≤ 2 ^ P := by
    calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) hP
  have h2_3P_ge2 : 2 ≤ 2 ^ (3 * P) := by
    calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ (3 * P) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsub0 : 3 * P - 1 - r.val = (P - 1 - r.val) + 2 * P := by have := r.isLt; omega
  have hsub1 : 3 * P - 1 - (P + r.val) = (P - 1 - r.val) + P := by have := r.isLt; omega
  have hsub2 : 3 * P - 1 - (2 * P + r.val) = P - 1 - r.val := by have := r.isLt; omega
  rw [hsub0, hsub1, hsub2]
  have hne1 : ((2 ^ P - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne3 : ((2 ^ (3 * P) - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast1 : ((2 ^ P - 1 : ℕ) : ℝ) = (2 : ℝ) ^ P - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hcast3 : ((2 ^ (3 * P) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (3 * P) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hpow3 : (2 : ℝ) ^ (3 * P) = ((2 : ℝ) ^ P) ^ 3 := by rw [pow_mul']
  have hpow2 : (2 : ℝ) ^ (2 * P) = ((2 : ℝ) ^ P) ^ 2 := by rw [pow_mul']
  field_simp [hne1, hne3]
  rw [hcast1, hcast3]
  push_cast [pow_add]
  rw [hpow3, hpow2]
  ring

private theorem sum_syrKernel_fiber (m k : ℕ) (x : ZMod (3 ^ (m + 1))) (y : ZMod (3 ^ m)) :
    ∑ z ∈ Finset.univ.filter (fun z : ZMod (3 ^ (m + 1)) => projThree m z = y),
      syrKernel (m + 1) k x z = syrKernel m k (projThree m x) y := by
  induction k generalizing x with
  | zero =>
    unfold syrKernel
    by_cases hxy : projThree m x = y
    · simp only [hxy, ↓reduceIte]
      rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hzx; simp [Ne.symm hzx]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩) hnot
    · simp only [hxy, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro z hz
      have hzx : x ≠ z := by
        intro heq; subst heq; exact hxy (Finset.mem_filter.mp hz).2
      simp [hzx]
  | succ k ih =>
    unfold syrKernel
    rw [Finset.sum_comm]
    have hstep :
        ∑ r : Fin (syrPeriod (m + 1)),
          ∑ z ∈ Finset.univ.filter (fun z : ZMod (3 ^ (m + 1)) => projThree m z = y),
            geomWeight (syrPeriod (m + 1)) r * syrKernel (m + 1) k (syrMod (m + 1) (r.val + 1) x) z =
        ∑ r : Fin (syrPeriod (m + 1)),
          geomWeight (syrPeriod (m + 1)) r * syrKernel m k (syrMod m (r.val + 1) (projThree m x)) y := by
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.mul_sum, ih, projThree_syrMod]
    rw [hstep]
    cases m with
    | zero =>
      apply Finset.sum_congr rfl
      intro r _
      congr 1
    | succ n =>
      let P := syrPeriod (n + 1)
      have hP_pos : 0 < P := by unfold P syrPeriod; positivity
      have hP3 : syrPeriod (n + 2) = 3 * P := by
        unfold P syrPeriod
        have hs1 : n + 2 - 1 = n + 1 := by omega
        have hs0 : n + 1 - 1 = n := by omega
        rw [hs1, hs0, pow_succ]; ring
      let e : Fin 3 × Fin P ≃ Fin (syrPeriod (n + 2)) :=
        { toFun := fun p => ⟨p.1.val * P + p.2.val, by rw [hP3]; have := p.1.isLt; have := p.2.isLt; nlinarith⟩
          invFun := fun r =>
            (⟨r.val / P, (Nat.div_lt_iff_lt_mul hP_pos).mpr (by rw [← hP3]; exact r.isLt)⟩,
             ⟨r.val % P, Nat.mod_lt r.val hP_pos⟩)
          left_inv := fun p => by
            apply Prod.ext <;> apply Fin.ext <;> dsimp only
            · rw [mul_comm p.1.val P, Nat.mul_add_div hP_pos, Nat.div_eq_of_lt p.2.isLt, add_zero]
            · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
          right_inv := fun r => by
            apply Fin.ext; dsimp only
            have := Nat.div_add_mod r.val P
            linarith [mul_comm P (r.val / P)] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro r _
      have hmod : ∀ q : Fin 3,
          syrMod (n + 1) ((e (q, r)).val + 1) (projThree (n + 1) x) =
            syrMod (n + 1) (r.val + 1) (projThree (n + 1) x) := by
        intro q
        have hval : (e (q, r)).val + 1 = (r.val + 1) + q.val * syrPeriod (n + 1) := by
          change q.val * P + r.val + 1 = r.val + 1 + q.val * P; ring
        rw [hval, syrMod_add_period]
      simp_rw [hmod, ← Finset.sum_mul]
      congr 1
      rw [← geomWeight_triple_collapse hP_pos r]
      apply Finset.sum_congr rfl
      intro q _
      unfold geomWeight
      simp only [e, Equiv.coe_fn_mk, hP3]

/-- **Exact Projection Compatibility of `syrMeasure`**:
pushing forward `syrMeasure (m + 1)` along `projThree m : ZMod (3^(m+1)) →+* ZMod (3^m)`
recovers `syrMeasure m` identically. -/
theorem syrMeasure_proj_eq (m : ℕ) (y : ZMod (3 ^ m)) :
    ∑ z ∈ Finset.univ.filter (fun z : ZMod (3 ^ (m + 1)) => projThree m z = y),
      syrMeasure (m + 1) z = syrMeasure m y := by
  unfold syrMeasure
  rw [sum_syrKernel_fiber, map_zero]
  have h1 := syrMarkov_iter_eq_syrMeasure m (m + 1) (by omega)
    (fun x : ZMod (3 ^ m) => if x = 0 then 1 else 0) (by simp)
  have h2 := congrFun h1 y
  rw [syrMarkov_iter_eq_sum_kernel] at h2
  simpa [syrMeasure] using h2

theorem syrCharFun_zero (m : ℕ) : syrCharFun m 0 = 1 := by
  unfold syrCharFun
  simp only [zero_mul, e3_zero, mul_one]
  exact_mod_cast syrMeasure_sum_eq_one m

theorem norm_syrCharFun_le_one (m : ℕ) (ξ : ZMod (3 ^ m)) : ‖syrCharFun m ξ‖ ≤ 1 := by
  unfold syrCharFun
  calc
    ‖∑ x : ZMod (3 ^ m), (syrMeasure m x : ℂ) * e3 m (ξ * x)‖
        ≤ ∑ x : ZMod (3 ^ m), ‖(syrMeasure m x : ℂ) * e3 m (ξ * x)‖ := norm_sum_le _ _
    _ = ∑ x : ZMod (3 ^ m), syrMeasure m x := by
          apply Finset.sum_congr rfl; intro x _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (syrMeasure_nonneg m x),
            e3_norm, mul_one]
    _ = 1 := syrMeasure_sum_eq_one m

/-- **Exact Frequency Scale Compatibility**:
`syrCharFun (m + 1) (3 * ξ) = syrCharFun m (projThree m ξ)`. -/
theorem syrCharFun_three_mul (m : ℕ) (ξ : ZMod (3 ^ (m + 1))) :
    syrCharFun (m + 1) (3 * ξ) = syrCharFun m (projThree m ξ) := by
  unfold syrCharFun
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ m))))
    (g := projThree m) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro y _
  have hterm : ∀ z ∈ Finset.univ.filter (fun z : ZMod (3 ^ (m + 1)) => projThree m z = y),
      (syrMeasure (m + 1) z : ℂ) * e3 (m + 1) (3 * ξ * z) =
        (syrMeasure (m + 1) z : ℂ) * e3 m (projThree m ξ * y) := by
    intro z hz
    have hzy : projThree m z = y := (Finset.mem_filter.mp hz).2
    rw [mul_assoc, e3_three_mul, map_mul, hzy]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  exact_mod_cast syrMeasure_proj_eq m y

/-- **Exact Markov Functional Equation** for `syrCharFun m`:
`syrCharFun m ξ = ∑ r : Fin (syrPeriod m), geomWeight (syrPeriod m) r * e3 m (ξ * inv2^(r+1)) * syrCharFun m (3 * inv2^(r+1) * ξ)`. -/
theorem syrCharFun_functional_eq (m : ℕ) (ξ : ZMod (3 ^ m)) :
    syrCharFun m ξ =
      ∑ r : Fin (syrPeriod m),
        (geomWeight (syrPeriod m) r : ℂ) *
          e3 m (ξ * inv2ModThreePow m ^ (r.val + 1)) *
          syrCharFun m (3 * inv2ModThreePow m ^ (r.val + 1) * ξ) := by
  have hstat : ∀ y : ZMod (3 ^ m), syrMeasure m y = syrMarkov m (syrMeasure m) y :=
    fun y => (congrFun (syrMeasure_stationary m) y).symm
  unfold syrCharFun
  calc
    ∑ y : ZMod (3 ^ m), (syrMeasure m y : ℂ) * e3 m (ξ * y)
        = ∑ y : ZMod (3 ^ m), (syrMarkov m (syrMeasure m) y : ℂ) * e3 m (ξ * y) := by
          apply Finset.sum_congr rfl; intro y _; rw [← hstat y]
    _ = ∑ y : ZMod (3 ^ m), ∑ x : ZMod (3 ^ m),
          ((syrKernel m 1 x y * syrMeasure m x : ℝ) : ℂ) * e3 m (ξ * y) := by
          apply Finset.sum_congr rfl; intro y _
          unfold syrMarkov; push_cast; rw [Finset.sum_mul]
    _ = ∑ x : ZMod (3 ^ m), (syrMeasure m x : ℂ) *
          ∑ y : ZMod (3 ^ m), (syrKernel m 1 x y : ℂ) * e3 m (ξ * y) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro y _
          push_cast; ring
    _ = ∑ x : ZMod (3 ^ m), (syrMeasure m x : ℂ) *
          ∑ r : Fin (syrPeriod m),
            (geomWeight (syrPeriod m) r : ℂ) * e3 m (ξ * syrMod m (r.val + 1) x) := by
          apply Finset.sum_congr rfl; intro x _
          congr 1
          have hker : ∀ y : ZMod (3 ^ m),
              (syrKernel m 1 x y : ℂ) =
                ∑ r : Fin (syrPeriod m),
                  (geomWeight (syrPeriod m) r : ℂ) *
                    (if syrMod m (r.val + 1) x = y then 1 else 0) := by
            intro y
            unfold syrKernel
            simp only [syrKernel]
            push_cast
            apply Finset.sum_congr rfl; intro r _
            split_ifs <;> simp
          simp_rw [hker, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.sum_eq_single (syrMod m (r.val + 1) x)]
          · simp
          · intro y _ hy; simp [Ne.symm hy]
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ r : Fin (syrPeriod m),
          (geomWeight (syrPeriod m) r : ℂ) *
            e3 m (ξ * inv2ModThreePow m ^ (r.val + 1)) *
            ∑ x : ZMod (3 ^ m),
              (syrMeasure m x : ℂ) * e3 m (3 * inv2ModThreePow m ^ (r.val + 1) * ξ * x) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro r _
          apply Finset.sum_congr rfl; intro x _
          have harg : ξ * syrMod m (r.val + 1) x =
              ξ * inv2ModThreePow m ^ (r.val + 1) +
                3 * inv2ModThreePow m ^ (r.val + 1) * ξ * x := by
            unfold syrMod; ring
          rw [harg, e3_add]
          ring

/-- **The Exact Two-Term Functional Equation** (zero truncation error, all `m : ℕ`, all `ξ : ZMod (3^m)`):
`syrCharFun m (2 * ξ) = (1 / 2) * syrCharFun m ξ + (1 / 2) * e3 m ξ * syrCharFun m (3 * ξ)`. -/
theorem syrCharFun_two_mul (m : ℕ) (ξ : ZMod (3 ^ m)) :
    syrCharFun m (2 * ξ) =
      (1 / 2 : ℂ) * syrCharFun m ξ + (1 / 2 : ℂ) * e3 m ξ * syrCharFun m (3 * ξ) := by
  let P := syrPeriod m
  have hP_pos : 0 < P := by unfold P syrPeriod; positivity
  have hP_ge2 : 2 ≤ P := by
    unfold P syrPeriod
    have : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  let T : Fin P → ℂ := fun r =>
    e3 m (ξ * inv2ModThreePow m ^ r.val) * syrCharFun m (3 * inv2ModThreePow m ^ r.val * ξ)
  -- Express `syrCharFun m (2 * ξ)` in terms of `T r`
  have h2ξ : syrCharFun m (2 * ξ) = ∑ r : Fin P, (geomWeight P r : ℂ) * T r := by
    rw [syrCharFun_functional_eq m (2 * ξ)]
    apply Finset.sum_congr rfl; intro r _
    have hcancel : (2 * ξ) * inv2ModThreePow m ^ (r.val + 1) = ξ * inv2ModThreePow m ^ r.val := by
      calc
        (2 * ξ) * inv2ModThreePow m ^ (r.val + 1)
            = ((2 : ZMod (3 ^ m)) * inv2ModThreePow m) * (ξ * inv2ModThreePow m ^ r.val) := by
              rw [pow_succ]; ring
        _ = ξ * inv2ModThreePow m ^ r.val := by rw [two_mul_inv2ModThreePow, one_mul]
    have hcancel3 : 3 * inv2ModThreePow m ^ (r.val + 1) * (2 * ξ) =
        3 * inv2ModThreePow m ^ r.val * ξ := by
      calc
        3 * inv2ModThreePow m ^ (r.val + 1) * (2 * ξ)
            = 3 * ((2 : ZMod (3 ^ m)) * inv2ModThreePow m) * inv2ModThreePow m ^ r.val * ξ := by
              rw [pow_succ]; ring
        _ = 3 * inv2ModThreePow m ^ r.val * ξ := by rw [two_mul_inv2ModThreePow, mul_one]
    dsimp only [T]
    rw [hcancel, hcancel3, mul_assoc]
  -- Express `syrCharFun m ξ` by shifting index `r ↦ (r + 1) mod P`
  have hξ : syrCharFun m ξ =
      (geomWeight P ⟨P - 1, by omega⟩ : ℂ) * T ⟨0, hP_pos⟩ +
        ∑ j : Fin (P - 1),
          (geomWeight P ⟨j.val, by omega⟩ : ℂ) * T ⟨j.val + 1, by omega⟩ := by
    rw [syrCharFun_functional_eq m ξ]
    have hPeq : P = (P - 1) + 1 := by omega
    have hsplit :
        ∑ r : Fin P,
          (geomWeight P r : ℂ) * e3 m (ξ * inv2ModThreePow m ^ (r.val + 1)) *
            syrCharFun m (3 * inv2ModThreePow m ^ (r.val + 1) * ξ) =
        (geomWeight P ⟨P - 1, by omega⟩ : ℂ) * e3 m (ξ * inv2ModThreePow m ^ P) *
            syrCharFun m (3 * inv2ModThreePow m ^ P * ξ) +
          ∑ j : Fin (P - 1),
            (geomWeight P ⟨j.val, by omega⟩ : ℂ) * e3 m (ξ * inv2ModThreePow m ^ (j.val + 1)) *
              syrCharFun m (3 * inv2ModThreePow m ^ (j.val + 1) * ξ) := by
      have hsum_range :=
        Fin.sum_univ_castSucc (n := P - 1)
          (fun r : Fin ((P - 1) + 1) =>
            (geomWeight P ⟨r.val, by omega⟩ : ℂ) *
              e3 m (ξ * inv2ModThreePow m ^ (r.val + 1)) *
              syrCharFun m (3 * inv2ModThreePow m ^ (r.val + 1) * ξ))
      have hreidx :
          ∑ r : Fin P,
            (geomWeight P r : ℂ) * e3 m (ξ * inv2ModThreePow m ^ (r.val + 1)) *
              syrCharFun m (3 * inv2ModThreePow m ^ (r.val + 1) * ξ) =
          ∑ r : Fin ((P - 1) + 1),
            (geomWeight P ⟨r.val, by omega⟩ : ℂ) *
              e3 m (ξ * inv2ModThreePow m ^ (r.val + 1)) *
              syrCharFun m (3 * inv2ModThreePow m ^ (r.val + 1) * ξ) :=
        Fintype.sum_equiv (finCongr hPeq) _ _ (fun _ => rfl)
      rw [hreidx, hsum_range, add_comm]
      congr 1
      simp only [Fin.val_last, Nat.sub_add_cancel hP_pos]
    rw [hsplit]
    congr 1
    · dsimp only [T]
      rw [inv2ModThreePow_pow_syrPeriod_eq_one]
      simp [mul_assoc]
    · apply Finset.sum_congr rfl; intro j _
      dsimp only [T]; ring
  -- Split `h2ξ` at `r = 0` vs `r = j + 1`
  have h2ξ_split : syrCharFun m (2 * ξ) =
      (geomWeight P ⟨0, hP_pos⟩ : ℂ) * T ⟨0, hP_pos⟩ +
        ∑ j : Fin (P - 1),
          (geomWeight P ⟨j.val + 1, by omega⟩ : ℂ) * T ⟨j.val + 1, by omega⟩ := by
    rw [h2ξ]
    have hPeq : P = (P - 1) + 1 := by omega
    have hreidx :
        ∑ r : Fin P, (geomWeight P r : ℂ) * T r =
          ∑ r : Fin ((P - 1) + 1), (geomWeight P ⟨r.val, by omega⟩ : ℂ) * T ⟨r.val, by omega⟩ :=
      Fintype.sum_equiv (finCongr hPeq) _ _ (fun _ => rfl)
    rw [hreidx, Fin.sum_univ_succ]
    rfl
  -- Exact weight relations: `w_{j+1} = (1/2) * w_j` and `w_0 - (1/2) * w_{P-1} = 1/2`
  have hw_step : ∀ j : Fin (P - 1),
      geomWeight P ⟨j.val + 1, by omega⟩ = (1 / 2 : ℝ) * geomWeight P ⟨j.val, by omega⟩ := by
    intro j
    unfold geomWeight
    have hsub : P - 1 - j.val = (P - 1 - (j.val + 1)) + 1 := by have := j.isLt; omega
    rw [hsub, pow_succ]
    push_cast
    ring
  have hw_wrap :
      geomWeight P ⟨0, hP_pos⟩ =
        (1 / 2 : ℝ) * geomWeight P ⟨P - 1, by omega⟩ + (1 / 2 : ℝ) := by
    unfold geomWeight
    have hsub0 : P - 1 - 0 = P - 1 := Nat.sub_zero _
    have hsublast : P - 1 - (P - 1) = 0 := Nat.sub_self _
    rw [hsub0, hsublast, pow_zero]
    have h2P_ge2 : 2 ≤ 2 ^ P := by
      calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) hP_pos
    have hne : ((2 ^ P - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2pow : 2 * 2 ^ (P - 1) = 2 ^ P := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hP_pos]
    have hcast : ((2 ^ P - 1 : ℕ) : ℝ) = 2 * ((2 ^ (P - 1) : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), ← h2pow]; push_cast; rfl
    field_simp [hne]
    rw [hcast]
    push_cast
    ring
  have hT0 : T ⟨0, hP_pos⟩ = e3 m ξ * syrCharFun m (3 * ξ) := by
    dsimp only [T]
    simp
  rw [h2ξ_split, hξ, mul_add, Finset.mul_sum]
  have hsum_eq :
      ∑ j : Fin (P - 1), (geomWeight P ⟨j.val + 1, by omega⟩ : ℂ) * T ⟨j.val + 1, by omega⟩ =
        ∑ j : Fin (P - 1), (1 / 2 : ℂ) * ((geomWeight P ⟨j.val, by omega⟩ : ℂ) * T ⟨j.val + 1, by omega⟩) := by
    apply Finset.sum_congr rfl; intro j _
    rw [hw_step j]; push_cast; ring
  rw [hsum_eq, hw_wrap, hT0]
  push_cast
  ring

/-- **Exact Two-Step Pair-Averaging Identity**:
`F_m(4ξ) = (1/4) F_m(ξ) + (1/4) (e_m(ξ) + e_m(2ξ)) F_m(3ξ) + (1/4) e_m(2ξ) e_m(3ξ) F_m(9ξ)`. -/
theorem syrCharFun_four_mul (m : ℕ) (ξ : ZMod (3 ^ m)) :
    syrCharFun m (4 * ξ) =
      (1 / 4 : ℂ) * syrCharFun m ξ +
        (1 / 4 : ℂ) * (e3 m ξ + e3 m (2 * ξ)) * syrCharFun m (3 * ξ) +
        (1 / 4 : ℂ) * e3 m (2 * ξ) * e3 m (3 * ξ) * syrCharFun m (9 * ξ) := by
  have h4 : (4 : ZMod (3 ^ m)) * ξ = 2 * (2 * ξ) := by ring
  have h6 : 3 * (2 * ξ) = (2 : ZMod (3 ^ m)) * (3 * ξ) := by ring
  have h9 : 3 * (3 * ξ) = (9 : ZMod (3 ^ m)) * ξ := by ring
  rw [h4, syrCharFun_two_mul m (2 * ξ), syrCharFun_two_mul m ξ, h6,
    syrCharFun_two_mul m (3 * ξ), h9]
  ring

theorem norm_add_e3_two_mul (m : ℕ) (ξ : ZMod (3 ^ m)) :
    ‖e3 m ξ + e3 m (2 * ξ)‖ = 2 * |Real.cos (Real.pi * (ξ.val : ℝ) / ((3 ^ m : ℕ) : ℝ))| := by
  let θ : ℝ := Real.pi * (ξ.val : ℝ) / ((3 ^ m : ℕ) : ℝ)
  have h2 : e3 m (2 * ξ) = e3 m ξ * e3 m ξ := by
    rw [two_mul, e3_add]
  have hfactor : e3 m ξ + e3 m (2 * ξ) = e3 m ξ * (1 + e3 m ξ) := by
    rw [h2]; ring
  rw [hfactor, norm_mul, e3_norm, one_mul]
  have he : e3 m ξ = Complex.exp (↑θ * Complex.I) * Complex.exp (↑θ * Complex.I) := by
    rw [e3_eq_exp_ofReal, ← Complex.exp_add]
    congr 1
    dsimp only [θ]
    push_cast
    ring
  have hcos : 1 + e3 m ξ = Complex.exp (↑θ * Complex.I) * ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [he]
    have hcos_def : ((2 * Real.cos θ : ℝ) : ℂ) =
        Complex.exp (↑θ * Complex.I) + Complex.exp (-(↑θ * Complex.I)) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos,
        mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), neg_mul]
    rw [hcos_def, mul_add, Complex.exp_neg, mul_inv_cancel₀ (Complex.exp_ne_zero _), add_comm]
  rw [hcos, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- **Exact Two-Step Cosine Contraction Inequality**:
`‖F_m(4ξ)‖ ≤ (1/4) ‖F_m(ξ)‖ + (1/2) |cos(π ξ.val / 3^m)| ‖F_m(3ξ)‖ + (1/4) ‖F_m(9ξ)‖`. -/
theorem norm_syrCharFun_four_mul_le (m : ℕ) (ξ : ZMod (3 ^ m)) :
    ‖syrCharFun m (4 * ξ)‖ ≤
      (1 / 4 : ℝ) * ‖syrCharFun m ξ‖ +
        (1 / 2 : ℝ) * |Real.cos (Real.pi * (ξ.val : ℝ) / ((3 ^ m : ℕ) : ℝ))| *
          ‖syrCharFun m (3 * ξ)‖ +
        (1 / 4 : ℝ) * ‖syrCharFun m (9 * ξ)‖ := by
  rw [syrCharFun_four_mul]
  have h1 := norm_add_le
    ((1 / 4 : ℂ) * syrCharFun m ξ + (1 / 4 : ℂ) * (e3 m ξ + e3 m (2 * ξ)) * syrCharFun m (3 * ξ))
    ((1 / 4 : ℂ) * e3 m (2 * ξ) * e3 m (3 * ξ) * syrCharFun m (9 * ξ))
  have h2 := norm_add_le
    ((1 / 4 : ℂ) * syrCharFun m ξ)
    ((1 / 4 : ℂ) * (e3 m ξ + e3 m (2 * ξ)) * syrCharFun m (3 * ξ))
  have hq : ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) := by norm_num
  have ht1 : ‖(1 / 4 : ℂ) * syrCharFun m ξ‖ = (1 / 4 : ℝ) * ‖syrCharFun m ξ‖ := by
    rw [norm_mul, hq]
  have ht2 : ‖(1 / 4 : ℂ) * (e3 m ξ + e3 m (2 * ξ)) * syrCharFun m (3 * ξ)‖ =
      (1 / 2 : ℝ) * |Real.cos (Real.pi * (ξ.val : ℝ) / ((3 ^ m : ℕ) : ℝ))| *
        ‖syrCharFun m (3 * ξ)‖ := by
    rw [norm_mul, norm_mul, hq, norm_add_e3_two_mul]
    ring
  have ht3 : ‖(1 / 4 : ℂ) * e3 m (2 * ξ) * e3 m (3 * ξ) * syrCharFun m (9 * ξ)‖ =
      (1 / 4 : ℝ) * ‖syrCharFun m (9 * ξ)‖ := by
    rw [norm_mul, norm_mul, norm_mul, hq, e3_norm, e3_norm, mul_one, mul_one]
  linarith

end FunctionalEquations

/-!
## 3. Exact `m = 1` Spectrum, Primitive Maximum `syrMaxPrim`, and Uniform Contraction
-/

section SpectrumAndContraction

open scoped Classical

/-- Maximum of `‖syrCharFun m ξ‖` over all primitive frequencies `ξ ∈ ZMod (3^m)` (`3 ∤ ξ`). -/
noncomputable def syrMaxPrim (m : ℕ) : ℝ :=
  if h : (Finset.univ.filter (fun ξ : ZMod (3 ^ m) => ¬ ((3 : ZMod (3 ^ m)) ∣ ξ))).Nonempty then
    (Finset.univ.filter (fun ξ : ZMod (3 ^ m) => ¬ ((3 : ZMod (3 ^ m)) ∣ ξ))).sup' h
      (fun ξ => ‖syrCharFun m ξ‖)
  else 0

private theorem prim_filter_nonempty {m : ℕ} (hm : 1 ≤ m) :
    (Finset.univ.filter (fun ξ : ZMod (3 ^ m) => ¬ ((3 : ZMod (3 ^ m)) ∣ ξ))).Nonempty := by
  refine ⟨(1 : ZMod (3 ^ m)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rintro ⟨w, hw⟩
  have h3pow : (3 : ZMod (3 ^ m)) ^ m = 0 := by
    have hcast : ((3 ^ m : ℕ) : ZMod (3 ^ m)) = 0 := ZMod.natCast_self (3 ^ m)
    rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
    exact hcast
  have hzero : (3 : ZMod (3 ^ m)) ^ (m - 1) = 0 := by
    calc
      (3 : ZMod (3 ^ m)) ^ (m - 1) = (3 : ZMod (3 ^ m)) ^ (m - 1) * (3 * w) := by rw [← hw, mul_one]
      _ = (3 : ZMod (3 ^ m)) ^ ((m - 1) + 1) * w := by rw [pow_succ]; ring
      _ = (3 : ZMod (3 ^ m)) ^ m * w := by rw [Nat.sub_add_cancel hm]
      _ = 0 := by rw [h3pow, zero_mul]
  have hnat : ((3 ^ (m - 1) : ℕ) : ZMod (3 ^ m)) = 0 := by simpa using hzero
  have hdvd : 3 ^ m ∣ 3 ^ (m - 1) := (ZMod.natCast_eq_zero_iff _ _).mp hnat
  have hle : 3 ^ m ≤ 3 ^ (m - 1) := Nat.le_of_dvd (three_pow_pos _) hdvd
  have hlt : 3 ^ (m - 1) < 3 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

theorem not_three_dvd_iff {m : ℕ} (hm : 1 ≤ m) (ξ : ZMod (3 ^ m)) :
    ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) ↔ ¬ (3 ∣ ξ.val) := by
  have h3dvd_pow : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
  constructor
  · intro hndvd ⟨k, hk⟩
    apply hndvd
    refine ⟨(k : ZMod (3 ^ m)), ?_⟩
    have hcast : ((ξ.val : ℕ) : ZMod (3 ^ m)) = ξ := ZMod.natCast_zmod_val ξ
    rw [← hcast, hk]; push_cast; rfl
  · intro hndvd ⟨w, hw⟩
    apply hndvd
    have hcast : ((3 * w.val : ℕ) : ZMod (3 ^ m)) = ξ := by
      push_cast; rw [ZMod.natCast_zmod_val, hw]
    have hval : ξ.val = (3 * w.val) % 3 ^ m := by
      rw [← hcast, ZMod.val_natCast]
    have hdiv := Nat.div_add_mod (3 * w.val) (3 ^ m)
    rcases h3dvd_pow with ⟨t, ht⟩
    let q := 3 * w.val / 3 ^ m
    have hmul : 3 ^ m * q = 3 * (t * q) := by rw [ht]; ring
    have hle : t * q ≤ w.val := by change 3 ^ m * q + 3 * w.val % 3 ^ m = 3 * w.val at hdiv; omega
    refine ⟨w.val - t * q, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    change 3 ^ m * q + 3 * w.val % 3 ^ m = 3 * w.val at hdiv
    omega

theorem not_three_dvd_mul_inv2 {m : ℕ} (_hm : 1 ≤ m) {ξ : ZMod (3 ^ m)}
    (hξ : ¬ ((3 : ZMod (3 ^ m)) ∣ ξ)) :
    ¬ ((3 : ZMod (3 ^ m)) ∣ inv2ModThreePow m * ξ) := by
  rintro ⟨w, hw⟩
  apply hξ
  refine ⟨2 * w, ?_⟩
  calc
    ξ = (2 * inv2ModThreePow m) * ξ := by rw [two_mul_inv2ModThreePow, one_mul]
    _ = 2 * (inv2ModThreePow m * ξ) := by ring
    _ = 3 * (2 * w) := by rw [hw]; ring

theorem not_three_dvd_projThree {m : ℕ} (hm : 1 ≤ m) {ξ : ZMod (3 ^ (m + 1))}
    (hξ : ¬ ((3 : ZMod (3 ^ (m + 1))) ∣ ξ)) :
    ¬ ((3 : ZMod (3 ^ m)) ∣ projThree m ξ) := by
  rw [not_three_dvd_iff (by omega)] at hξ
  rw [not_three_dvd_iff hm]
  have hval : (projThree m ξ).val = ξ.val % 3 ^ m := by
    have h1 : projThree m ξ = ((ξ.val : ℕ) : ZMod (3 ^ m)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
      rw [map_natCast]
    rw [h1, ZMod.val_natCast]
  rw [hval]
  intro hdvd
  apply hξ
  have h3dvd : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
  have hdiv := Nat.div_add_mod ξ.val (3 ^ m)
  rcases h3dvd with ⟨t, ht⟩
  rcases hdvd with ⟨u, hu⟩
  have hmul : 3 ^ m * (ξ.val / 3 ^ m) = 3 * (t * (ξ.val / 3 ^ m)) := by rw [ht]; ring
  refine ⟨t * (ξ.val / 3 ^ m) + u, ?_⟩
  omega

theorem norm_syrCharFun_le_syrMaxPrim {m : ℕ} (hm : 1 ≤ m) {ξ : ZMod (3 ^ m)}
    (hξ : ¬ ((3 : ZMod (3 ^ m)) ∣ ξ)) :
    ‖syrCharFun m ξ‖ ≤ syrMaxPrim m := by
  unfold syrMaxPrim
  simp only [prim_filter_nonempty hm, ↓reduceDIte]
  exact Finset.le_sup' (f := fun η => ‖syrCharFun m η‖)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, hξ⟩)

theorem syrMaxPrim_le_iff {m : ℕ} (hm : 1 ≤ m) {B : ℝ} :
    syrMaxPrim m ≤ B ↔ ∀ ξ : ZMod (3 ^ m), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) → ‖syrCharFun m ξ‖ ≤ B := by
  unfold syrMaxPrim
  simp only [prim_filter_nonempty hm, ↓reduceDIte, Finset.sup'_le_iff]
  constructor
  · intro h ξ hξ; exact h ξ (Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, hξ⟩)
  · intro h ξ hξ; exact h ξ (Finset.mem_filter.mp hξ).2

theorem syrMaxPrim_nonneg (m : ℕ) : 0 ≤ syrMaxPrim m := by
  unfold syrMaxPrim
  split_ifs with h
  · obtain ⟨ξ, hξ⟩ := h
    exact le_trans (norm_nonneg _) (Finset.le_sup' (f := fun η => ‖syrCharFun m η‖) hξ)
  · exact le_rfl

theorem syrMaxPrim_le_one (m : ℕ) : syrMaxPrim m ≤ 1 := by
  by_cases hm : 1 ≤ m
  · rw [syrMaxPrim_le_iff hm]
    intro ξ _; exact norm_syrCharFun_le_one m ξ
  · have hm0 : m = 0 := by omega
    subst hm0
    unfold syrMaxPrim
    split_ifs with h
    · rw [Finset.sup'_le_iff]; intro ξ _; exact norm_syrCharFun_le_one 0 ξ
    · norm_num

/-- **Exact `m = 1` Fourier Norm**: for both nonzero frequencies `ξ ∈ {1, 2}` in `ZMod 3`,
`‖syrCharFun 1 ξ‖ = 1 / √3`. -/
theorem norm_syrCharFun_one (ξ : ZMod 3) (hξ : ξ ≠ 0) :
    ‖syrCharFun 1 ξ‖ = 1 / Real.sqrt 3 := by
  have heval := syrMeasure_one_eval
  have h0 : syrMeasure 1 0 = 0 := heval.1
  have h1 : syrMeasure 1 1 = 1 / 3 := heval.2.1
  have h2 : syrMeasure 1 2 = 2 / 3 := heval.2.2
  have hsum : syrCharFun 1 ξ = (1 / 3 : ℂ) * e3 1 ξ + (2 / 3 : ℂ) * e3 1 (2 * ξ) := by
    unfold syrCharFun
    have hfin : ∑ x : ZMod (3 ^ 1), (syrMeasure 1 x : ℂ) * e3 1 (ξ * x) =
        (syrMeasure 1 0 : ℂ) * e3 1 (ξ * 0) +
          (syrMeasure 1 1 : ℂ) * e3 1 (ξ * 1) +
          (syrMeasure 1 2 : ℂ) * e3 1 (ξ * 2) :=
      Fin.sum_univ_three (fun x : ZMod 3 => (syrMeasure 1 x : ℂ) * e3 1 (ξ * x))
    rw [hfin, h0, h1, h2]
    push_cast
    rw [mul_one, mul_comm ξ 2]
    ring
  have hfactor : syrCharFun 1 ξ = e3 1 ξ * ((1 / 3 : ℂ) + (2 / 3 : ℂ) * e3 1 ξ) := by
    rw [hsum, two_mul, e3_add]; ring
  rw [hfactor, norm_mul, e3_norm, one_mul]
  -- Since `ξ ∈ {1, 2}` in `ZMod 3`, `e3 1 ξ` has real part `-1/2` and imaginary part `±√3/2`
  have hcases : ξ = 1 ∨ ξ = 2 := by
    fin_cases ξ
    · exact absurd rfl hξ
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hnorm_sq : ‖(1 / 3 : ℂ) + (2 / 3 : ℂ) * e3 1 ξ‖ ^ 2 = 1 / 3 := by
    have hre : (e3 1 ξ).re = -1 / 2 := by
      rcases hcases with rfl | rfl
      · rw [e3_eq_exp_ofReal, Complex.exp_ofReal_mul_I_re]
        have hval : ((1 : ZMod 3).val : ℝ) = 1 := by norm_cast
        have h3 : ((3 ^ 1 : ℕ) : ℝ) = 3 := by norm_num
        rw [hval, h3]
        have harg : 2 * Real.pi * 1 / 3 = Real.pi - Real.pi / 3 := by ring
        rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
      · rw [e3_eq_exp_ofReal, Complex.exp_ofReal_mul_I_re]
        have hval : ((2 : ZMod 3).val : ℝ) = 2 := by norm_cast
        have h3 : ((3 ^ 1 : ℕ) : ℝ) = 3 := by norm_num
        rw [hval, h3]
        have harg : 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi := by ring
        rw [harg, Real.cos_add_pi, Real.cos_pi_div_three]; ring
    have hunit : (e3 1 ξ).re ^ 2 + (e3 1 ξ).im ^ 2 = 1 := by
      have h1' := congrArg (· ^ 2) (e3_norm 1 ξ)
      rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1'
      linarith
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre_sum : ((1 / 3 : ℂ) + (2 / 3 : ℂ) * e3 1 ξ).re = 1 / 3 + (2 / 3) * (e3 1 ξ).re := by
      simp
    have him_sum : ((1 / 3 : ℂ) + (2 / 3 : ℂ) * e3 1 ξ).im = (2 / 3) * (e3 1 ξ).im := by
      simp
    rw [hre_sum, him_sum]
    nlinarith
  have hnonneg : 0 ≤ ‖(1 / 3 : ℂ) + (2 / 3 : ℂ) * e3 1 ξ‖ := norm_nonneg _
  have hrhs_nonneg : 0 ≤ 1 / Real.sqrt 3 := by positivity
  have hsq_eq : ‖(1 / 3 : ℂ) + (2 / 3 : ℂ) * e3 1 ξ‖ ^ 2 = (1 / Real.sqrt 3) ^ 2 := by
    rw [hnorm_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  nlinarith

theorem syrMaxPrim_one : syrMaxPrim 1 = 1 / Real.sqrt 3 := by
  apply le_antisymm
  · rw [syrMaxPrim_le_iff le_rfl]
    intro ξ hξ
    have hne : ξ ≠ 0 := by intro h0; subst h0; exact hξ ⟨0, by ring⟩
    exact le_of_eq (norm_syrCharFun_one ξ hne)
  · have h1 : ¬ ((3 : ZMod 3) ∣ (1 : ZMod 3)) := by
      rintro ⟨w, hw⟩; revert w; decide
    have hle := norm_syrCharFun_le_syrMaxPrim (m := 1) le_rfl h1
    rw [norm_syrCharFun_one (1 : ZMod 3) (by decide)] at hle
    exact hle

/-- **Exact Monotonicity of `syrMaxPrim`**: `syrMaxPrim (m + 1) ≤ syrMaxPrim m` for all `m ≥ 1`. -/
theorem syrMaxPrim_succ_le {m : ℕ} (hm : 1 ≤ m) : syrMaxPrim (m + 1) ≤ syrMaxPrim m := by
  have hstep : ∀ ξ : ZMod (3 ^ (m + 1)), ¬ ((3 : ZMod (3 ^ (m + 1))) ∣ ξ) →
      ‖syrCharFun (m + 1) ξ‖ ≤ (1 / 2 : ℝ) * syrMaxPrim (m + 1) + (1 / 2 : ℝ) * syrMaxPrim m := by
    intro ξ hξ
    let η := inv2ModThreePow (m + 1) * ξ
    have h2η : 2 * η = ξ := by
      dsimp only [η]
      rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
    have hη_prim : ¬ ((3 : ZMod (3 ^ (m + 1))) ∣ η) := not_three_dvd_mul_inv2 (by omega) hξ
    have hη_proj_prim : ¬ ((3 : ZMod (3 ^ m)) ∣ projThree m η) := not_three_dvd_projThree hm hη_prim
    rw [← h2η, syrCharFun_two_mul, syrCharFun_three_mul]
    have htri := norm_add_le
      ((1 / 2 : ℂ) * syrCharFun (m + 1) η)
      ((1 / 2 : ℂ) * e3 (m + 1) η * syrCharFun m (projThree m η))
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    have ht1 : ‖(1 / 2 : ℂ) * syrCharFun (m + 1) η‖ = (1 / 2 : ℝ) * ‖syrCharFun (m + 1) η‖ := by
      rw [norm_mul, hhalf]
    have ht2 : ‖(1 / 2 : ℂ) * e3 (m + 1) η * syrCharFun m (projThree m η)‖ =
        (1 / 2 : ℝ) * ‖syrCharFun m (projThree m η)‖ := by
      rw [norm_mul, norm_mul, hhalf, e3_norm, mul_one]
    have hb1 := norm_syrCharFun_le_syrMaxPrim (by omega : 1 ≤ m + 1) hη_prim
    have hb2 := norm_syrCharFun_le_syrMaxPrim hm hη_proj_prim
    linarith
  have hle : syrMaxPrim (m + 1) ≤ (1 / 2 : ℝ) * syrMaxPrim (m + 1) + (1 / 2 : ℝ) * syrMaxPrim m :=
    (syrMaxPrim_le_iff (by omega)).mpr hstep
  linarith

theorem syrMaxPrim_antitone {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hle : m₁ ≤ m₂) :
    syrMaxPrim m₂ ≤ syrMaxPrim m₁ := by
  induction hle with
  | refl => exact le_rfl
  | @step k hk ih => exact le_trans (syrMaxPrim_succ_le (le_trans hm₁ hk)) ih

/-- **Uniform Strict Contraction on ALL Nonzero Frequencies**:
for EVERY `m ≥ 1` and EVERY nonzero `ξ : ZMod (3^m)`, `‖syrCharFun m ξ‖ ≤ 1 / √3`. -/
theorem norm_syrCharFun_le_inv_sqrt_three :
    ∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ZMod (3 ^ m), ξ ≠ 0 → ‖syrCharFun m ξ‖ ≤ 1 / Real.sqrt 3 := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ n ih =>
    intro _ ξ hξ
    by_cases h3 : (3 : ZMod (3 ^ (n + 1))) ∣ ξ
    · rcases h3 with ⟨η, rfl⟩
      rw [syrCharFun_three_mul]
      cases n with
      | zero =>
        exfalso
        apply hξ
        have : (3 : ZMod (3 ^ 1)) = 0 := by decide
        rw [this, zero_mul]
      | succ k =>
        have hη_ne : projThree (k + 1) η ≠ 0 := by
          intro h0
          apply hξ
          have hval : (projThree (k + 1) η).val = 0 := by rw [h0, ZMod.val_zero]
          have hproj_val : (projThree (k + 1) η).val = η.val % 3 ^ (k + 1) := by
            have h1 : projThree (k + 1) η = ((η.val : ℕ) : ZMod (3 ^ (k + 1))) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val η]
              rw [map_natCast]
            rw [h1, ZMod.val_natCast]
          have hdvd : 3 ^ (k + 1) ∣ η.val := Nat.dvd_of_mod_eq_zero (by omega)
          rcases hdvd with ⟨t, ht⟩
          have h3dvd : 3 ^ (k + 2) ∣ 3 * η.val := by
            refine ⟨t, ?_⟩
            rw [ht, pow_succ]; ring
          have hcast : ((3 * η.val : ℕ) : ZMod (3 ^ (k + 2))) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).mpr h3dvd
          simpa [ZMod.natCast_zmod_val] using hcast
        exact ih (by omega) (projThree (k + 1) η) hη_ne
    · calc
        ‖syrCharFun (n + 1) ξ‖ ≤ syrMaxPrim (n + 1) := norm_syrCharFun_le_syrMaxPrim (by omega) h3
        _ ≤ syrMaxPrim 1 := syrMaxPrim_antitone le_rfl (by omega)
        _ = 1 / Real.sqrt 3 := syrMaxPrim_one

theorem norm_syrCharFun_lt_one {m : ℕ} (hm : 1 ≤ m) {ξ : ZMod (3 ^ m)} (hξ : ξ ≠ 0) :
    ‖syrCharFun m ξ‖ < 1 := by
  refine lt_of_le_of_lt (norm_syrCharFun_le_inv_sqrt_three hm ξ hξ) ?_
  rw [div_lt_one (by positivity)]
  have h1 : Real.sqrt 1 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  simpa using h1

end SpectrumAndContraction

/-!
## 4. Unconditional Quantitative Fourier Decay (`syrMaxPrim m → 0` and Polynomial Decay)
-/

/-- Explicit good-angle contraction constant `γ₂₀ = (1 + cos(π / 20)) / 2 < 1`. -/
noncomputable def gamma20 : ℝ :=
  (1 + Real.cos (Real.pi / 20)) / 2

/-- Small-angle predicate on `ZMod (3^m)`: `ξ` has an integer lift `u` with `20 * |u| < 3^m`. -/
def isSmallAngle (m : ℕ) (ξ : ZMod (3 ^ m)) : Prop :=
  ∃ u : ℤ, (u : ZMod (3 ^ m)) = ξ ∧ 20 * |u| < ((3 ^ m : ℕ) : ℤ)

/-- Pure recursive binomial tail `P(∑_{i=1}^d s_i ≥ gap)` for i.i.d. `s_i ∈ {0, 1, 2}`
with weights `(1/4, 1/2, 1/4)`. -/
noncomputable def badProb : ℕ → ℕ → ℝ
  | 0, gap => if gap = 0 then 1 else 0
  | d + 1, gap =>
      (1 / 4 : ℝ) * badProb d gap +
        (1 / 2 : ℝ) * badProb d (gap - 1) +
        (1 / 4 : ℝ) * badProb d (gap - 2)

section QuantitativeDecay

theorem gamma20_pos : 0 < gamma20 := by
  unfold gamma20
  have hcos : 0 < Real.cos (Real.pi / 20) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  linarith

theorem gamma20_lt_one : gamma20 < 1 := by
  unfold gamma20
  have hcos : Real.cos (Real.pi / 20) < 1 := by
    have hlt := Real.strictAntiOn_cos
      (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 20)
    simpa using hlt
  linarith

private theorem badProb_nonneg (d g : ℕ) : 0 ≤ badProb d g := by
  induction d generalizing g with
  | zero => unfold badProb; split_ifs <;> norm_num
  | succ d ih =>
    unfold badProb
    have h0 := ih g
    have h1 := ih (g - 1)
    have h2 := ih (g - 2)
    linarith

private theorem badProb_zero (d : ℕ) : badProb d 0 = 1 := by
  induction d with
  | zero => simp [badProb]
  | succ d ih =>
    unfold badProb
    simp only [Nat.zero_sub, ih]
    ring

/-- **Pure-Rational Chernoff Bound** on `badProb d g` (tilted at `t = 11 / 10`):
`badProb d g ≤ (21 / 20)^(2 * d) * (10 / 11)^g`. -/
theorem badProb_le (d g : ℕ) :
    badProb d g ≤ (21 / 20 : ℝ) ^ (2 * d) * (10 / 11 : ℝ) ^ g := by
  have hshift : ∀ (g s : ℕ), (10 / 11 : ℝ) ^ (g - s) ≤ (11 / 10 : ℝ) ^ s * (10 / 11 : ℝ) ^ g := by
    intro g s
    by_cases hle : s ≤ g
    · have hmul : (11 / 10 : ℝ) ^ s * (10 / 11 : ℝ) ^ s = 1 := by
        rw [← mul_pow]; norm_num
      have hsplit : (10 / 11 : ℝ) ^ g = (10 / 11 : ℝ) ^ s * (10 / 11 : ℝ) ^ (g - s) := by
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hsplit, ← mul_assoc, hmul, one_mul]
    · have h0 : g - s = 0 := by omega
      rw [h0, pow_zero]
      have hsplit : (11 / 10 : ℝ) ^ s = (11 / 10 : ℝ) ^ g * (11 / 10 : ℝ) ^ (s - g) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hmul : (11 / 10 : ℝ) ^ g * (10 / 11 : ℝ) ^ g = 1 := by
        rw [← mul_pow]; norm_num
      rw [hsplit, mul_right_comm, hmul, one_mul]
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 11 / 10)
  induction d generalizing g with
  | zero =>
    unfold badProb
    split_ifs with hg
    · subst hg; simp
    · positivity
  | succ d ih =>
    unfold badProb
    have h0 := ih g
    have h1 := le_trans (ih (g - 1))
      (mul_le_mul_of_nonneg_left (hshift g 1) (by positivity))
    have h2 := le_trans (ih (g - 2))
      (mul_le_mul_of_nonneg_left (hshift g 2) (by positivity))
    have hpow : (21 / 20 : ℝ) ^ (2 * (d + 1)) = (21 / 20 : ℝ) ^ (2 * d) * (21 / 20 : ℝ) ^ 2 := by
      rw [mul_add, pow_add]
    rw [hpow]
    linarith

private theorem badProb_block_le (m : ℕ) (hm : 1 ≤ m) :
    badProb (8 * m) (9 * m - 1) ≤ (11 / 10 : ℝ) * (93 / 100 : ℝ) ^ m := by
  have h1 := badProb_le (8 * m) (9 * m - 1)
  have hsub : (10 / 11 : ℝ) ^ (9 * m - 1) = (11 / 10 : ℝ) * (10 / 11 : ℝ) ^ (9 * m) := by
    have hpos : 1 ≤ 9 * m := by omega
    have hsplit : 9 * m = (9 * m - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    conv_rhs => rw [hsplit, pow_succ]
    ring
  rw [hsub] at h1
  have hbase : (21 / 20 : ℝ) ^ 16 * (10 / 11 : ℝ) ^ 9 ≤ 93 / 100 := by norm_num
  have hpow : (21 / 20 : ℝ) ^ (2 * (8 * m)) * ((11 / 10 : ℝ) * (10 / 11 : ℝ) ^ (9 * m)) =
      (11 / 10 : ℝ) * ((21 / 20 : ℝ) ^ 16 * (10 / 11 : ℝ) ^ 9) ^ m := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    have h16 : 2 * (8 * m) = 16 * m := by ring
    rw [h16]; ring
  rw [hpow] at h1
  refine le_trans h1 ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_left₀ (by positivity) hbase m

/-- Good-angle cosine bound: if `¬ isSmallAngle r η`, then
`|cos(π η.val / 3^r)| ≤ cos(π / 20)`. -/
theorem abs_cos_le_of_not_isSmallAngle {r : ℕ} (_hr : 1 ≤ r) {η : ZMod (3 ^ r)}
    (hgood : ¬ isSmallAngle r η) :
    |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ r : ℕ) : ℝ))| ≤ Real.cos (Real.pi / 20) := by
  have h3pos : (0 : ℝ) < ((3 ^ r : ℕ) : ℝ) := Nat.cast_pos.mpr (three_pow_pos r)
  have hlt : η.val < 3 ^ r := ZMod.val_lt η
  have hlower : 3 ^ r ≤ 20 * η.val := by
    by_contra h
    apply hgood
    refine ⟨(η.val : ℤ), by simp, ?_⟩
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (by omega : 20 * η.val < 3 ^ r)
  have hupper : 3 ^ r ≤ 20 * (3 ^ r - η.val) := by
    by_contra h
    apply hgood
    refine ⟨(η.val : ℤ) - ((3 ^ r : ℕ) : ℤ), ?_, ?_⟩
    · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_self, sub_zero]
    · have hle : (η.val : ℤ) ≤ ((3 ^ r : ℕ) : ℤ) := by exact_mod_cast le_of_lt hlt
      rw [abs_of_nonpos (by omega)]
      have hcast : -((η.val : ℤ) - ((3 ^ r : ℕ) : ℤ)) = ((3 ^ r - η.val : ℕ) : ℤ) := by
        rw [Nat.cast_sub (le_of_lt hlt)]; ring
      rw [hcast]
      exact_mod_cast (by omega : 20 * (3 ^ r - η.val) < 3 ^ r)
  let θ : ℝ := Real.pi * (η.val : ℝ) / ((3 ^ r : ℕ) : ℝ)
  have hθ_lo : Real.pi / 20 ≤ θ := by
    dsimp only [θ]
    rw [div_le_div_iff₀ (by norm_num) h3pos]
    have hlowR : ((3 ^ r : ℕ) : ℝ) ≤ 20 * (η.val : ℝ) := by exact_mod_cast hlower
    nlinarith [Real.pi_pos]
  have hθ_hi : θ ≤ 19 * Real.pi / 20 := by
    dsimp only [θ]
    rw [div_le_div_iff₀ h3pos (by norm_num)]
    have hupR : ((3 ^ r : ℕ) : ℝ) ≤ 20 * (((3 ^ r : ℕ) : ℝ) - (η.val : ℝ)) := by
      have : 3 ^ r + 20 * η.val ≤ 20 * 3 ^ r := by omega
      have hR : ((3 ^ r : ℕ) : ℝ) + 20 * (η.val : ℝ) ≤ 20 * ((3 ^ r : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    nlinarith [Real.pi_pos]
  rw [abs_le]
  constructor
  · have hcos1 := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_hi
    have hsym : Real.cos (19 * Real.pi / 20) = -Real.cos (Real.pi / 20) := by
      have : 19 * Real.pi / 20 = Real.pi - Real.pi / 20 := by ring
      rw [this, Real.cos_pi_sub]
    linarith
  · exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_lo

/-- At any good-angle frequency `ξ` at level `r ≥ m + 2`, `‖syrCharFun r ξ‖ ≤ gamma20 * syrMaxPrim m`. -/
theorem norm_syrCharFun_good_angle {m r : ℕ} (hm : 1 ≤ m) (hrm : m + 2 ≤ r)
    {ξ : ZMod (3 ^ r)} (hξ : ¬ ((3 : ZMod (3 ^ r)) ∣ ξ))
    (hgood : ¬ isSmallAngle r (inv2ModThreePow r ^ 2 * ξ)) :
    ‖syrCharFun r ξ‖ ≤ gamma20 * syrMaxPrim m := by
  let η : ZMod (3 ^ r) := inv2ModThreePow r ^ 2 * ξ
  have h4η : 4 * η = ξ := by
    dsimp only [η]
    calc
      (4 : ZMod (3 ^ r)) * (inv2ModThreePow r ^ 2 * ξ)
          = (2 * inv2ModThreePow r) ^ 2 * ξ := by ring
      _ = ξ := by rw [two_mul_inv2ModThreePow, one_pow, one_mul]
  have hη_prim : ¬ ((3 : ZMod (3 ^ r)) ∣ η) := by
    dsimp only [η]
    rw [pow_two, mul_assoc]
    exact not_three_dvd_mul_inv2 (by omega) (not_three_dvd_mul_inv2 (by omega) hξ)
  have hbound := norm_syrCharFun_four_mul_le r η
  rw [h4η] at hbound
  have hcos : |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ r : ℕ) : ℝ))| ≤ Real.cos (Real.pi / 20) :=
    abs_cos_le_of_not_isSmallAngle (by omega) hgood
  have h0 : ‖syrCharFun r η‖ ≤ syrMaxPrim m :=
    le_trans (norm_syrCharFun_le_syrMaxPrim (by omega) hη_prim) (syrMaxPrim_antitone hm (by omega))
  -- Reduce `3 * η` to level `r - 1 ≥ m` and `9 * η` to level `r - 2 ≥ m`
  obtain ⟨r1, hr1⟩ : ∃ r1, r = r1 + 1 := ⟨r - 1, by omega⟩
  obtain ⟨r2, hr2⟩ : ∃ r2, r1 = r2 + 1 := ⟨r1 - 1, by omega⟩
  subst hr1; subst hr2
  have h1 : ‖syrCharFun (r2 + 1 + 1) (3 * η)‖ ≤ syrMaxPrim m := by
    rw [syrCharFun_three_mul]
    have hp1 : ¬ ((3 : ZMod (3 ^ (r2 + 1))) ∣ projThree (r2 + 1) η) :=
      not_three_dvd_projThree (by omega) hη_prim
    exact le_trans (norm_syrCharFun_le_syrMaxPrim (by omega) hp1)
      (syrMaxPrim_antitone hm (by omega))
  have h2 : ‖syrCharFun (r2 + 1 + 1) (9 * η)‖ ≤ syrMaxPrim m := by
    have h9 : (9 : ZMod (3 ^ (r2 + 1 + 1))) * η = 3 * (3 * η) := by ring
    rw [h9, syrCharFun_three_mul, map_mul, map_ofNat, syrCharFun_three_mul]
    have hp1 : ¬ ((3 : ZMod (3 ^ (r2 + 1))) ∣ projThree (r2 + 1) η) :=
      not_three_dvd_projThree (by omega) hη_prim
    have hp2 : ¬ ((3 : ZMod (3 ^ r2)) ∣ projThree r2 (projThree (r2 + 1) η)) :=
      not_three_dvd_projThree (by omega) hp1
    exact le_trans (norm_syrCharFun_le_syrMaxPrim (by omega) hp2)
      (syrMaxPrim_antitone hm (by omega))
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi / 20) :=
    le_of_lt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have hmid :
      |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ (r2 + 1 + 1) : ℕ) : ℝ))| *
          ‖syrCharFun (r2 + 1 + 1) (3 * η)‖ ≤
        Real.cos (Real.pi / 20) * syrMaxPrim m :=
    mul_le_mul hcos h1 (norm_nonneg _) hcos_nonneg
  unfold gamma20
  linarith

/-- **Exact Integer Small-Angle Rigidity**:
if `s ∈ {0, 1, 2}`, `20 * |u| < 3^(r' + s)`, `20 * |u'| < 3^r'`, and `4 * u' ≡ u (mod 3^r')`,
then `u = 4 * u'` **identically in `ℤ`**. -/
theorem smallAngle_rigidity_step {r' s : ℕ} (hs : s ≤ 2) {u u' : ℤ}
    (hu : 20 * |u| < ((3 ^ (r' + s) : ℕ) : ℤ))
    (hu' : 20 * |u'| < ((3 ^ r' : ℕ) : ℤ))
    (hcong : ((u - 4 * u' : ℤ) : ZMod (3 ^ r')) = 0) :
    u = 4 * u' := by
  have hdvd : ((3 ^ r' : ℕ) : ℤ) ∣ u - 4 * u' :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (u - 4 * u') (3 ^ r')).mp hcong
  have h3s : (3 ^ s : ℤ) ≤ 9 := by
    interval_cases s <;> norm_num
  have h3r_pos : (0 : ℤ) < ((3 ^ r' : ℕ) : ℤ) := by exact_mod_cast three_pow_pos r'
  have hpow : ((3 ^ (r' + s) : ℕ) : ℤ) = ((3 ^ r' : ℕ) : ℤ) * (3 ^ s : ℤ) := by
    push_cast [pow_add]; ring
  have hdiff_lt : |u - 4 * u'| < ((3 ^ r' : ℕ) : ℤ) := by
    have htri : |u - 4 * u'| ≤ |u| + 4 * |u'| := by
      have h1 := abs_sub u (4 * u')
      have h2 : |4 * u'| = 4 * |u'| := by rw [abs_mul]; norm_num
      linarith
    have h20 : 20 * |u - 4 * u'| < 20 * ((3 ^ r' : ℕ) : ℤ) := by nlinarith
    omega
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q = 0 := by
    by_contra hqne
    have hq1 : 1 ≤ |q| := Int.one_le_abs hqne
    have habs : |u - 4 * u'| = ((3 ^ r' : ℕ) : ℤ) * |q| := by
      rw [hq, abs_mul, abs_of_pos h3r_pos]
    nlinarith
  rw [hq0, mul_zero] at hq
  omega

/-- **Stopping-Tree Induction** (no measure theory, pure induction on `d`):
for every primitive frequency `ξ : ZMod (3^r)` whose shifted frequency `η = inv2^2 * ξ` has a
small-angle integer witness `u` with `|u| < 4^d`,
`‖syrCharFun r ξ‖ ≤ gamma20 * syrMaxPrim m + badProb d (r - (m + 1))`. -/
theorem syrCharFun_tree_bound {m : ℕ} (hm : 1 ≤ m) :
    ∀ (d r : ℕ) (ξ : ZMod (3 ^ r)),
      1 ≤ r →
      ¬ ((3 : ZMod (3 ^ r)) ∣ ξ) →
      ∀ u : ℤ,
        (u : ZMod (3 ^ r)) = inv2ModThreePow r ^ 2 * ξ →
        20 * |u| < ((3 ^ r : ℕ) : ℤ) →
        |u| < (4 : ℤ) ^ d →
      ‖syrCharFun r ξ‖ ≤ gamma20 * syrMaxPrim m + badProb d (r - (m + 1)) := by
  intro d
  induction d with
  | zero =>
    intro r ξ hr hξ u hu _ hult
    exfalso
    have hu0 : u = 0 := by
      simp only [pow_zero] at hult
      have habs_nn := abs_nonneg u
      have habs0 : |u| = 0 := by omega
      exact abs_eq_zero.mp habs0
    have hη0 : inv2ModThreePow r ^ 2 * ξ = 0 := by rw [← hu, hu0, Int.cast_zero]
    have hξ0 : ξ = 0 := by
      calc
        ξ = (2 * inv2ModThreePow r) ^ 2 * ξ := by rw [two_mul_inv2ModThreePow, one_pow, one_mul]
        _ = 4 * (inv2ModThreePow r ^ 2 * ξ) := by ring
        _ = 0 := by rw [hη0, mul_zero]
    exact hξ ⟨0, by rw [hξ0, mul_zero]⟩
  | succ d ih =>
    intro r ξ hr hξ u hu hu_small hult
    by_cases hfloor : r ≤ m + 1
    · have hgap0 : r - (m + 1) = 0 := by omega
      rw [hgap0, badProb_zero]
      have h1 : ‖syrCharFun r ξ‖ ≤ 1 := norm_syrCharFun_le_one r ξ
      have h2 : 0 ≤ gamma20 * syrMaxPrim m := mul_nonneg (le_of_lt gamma20_pos) (syrMaxPrim_nonneg m)
      linarith
    · -- `m + 2 ≤ r`, expand one 2-step pair-averaging inequality
      have hrm : m + 2 ≤ r := by omega
      let η : ZMod (3 ^ r) := inv2ModThreePow r ^ 2 * ξ
      have h4η : 4 * η = ξ := by
        dsimp only [η]
        calc
          (4 : ZMod (3 ^ r)) * (inv2ModThreePow r ^ 2 * ξ)
              = (2 * inv2ModThreePow r) ^ 2 * ξ := by ring
          _ = ξ := by rw [two_mul_inv2ModThreePow, one_pow, one_mul]
      have hη_prim : ¬ ((3 : ZMod (3 ^ r)) ∣ η) := by
        dsimp only [η]; rw [pow_two, mul_assoc]
        exact not_three_dvd_mul_inv2 hr (not_three_dvd_mul_inv2 hr hξ)
      have hexp := norm_syrCharFun_four_mul_le r η
      rw [h4η] at hexp
      have hcos_le1 : |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ r : ℕ) : ℝ))| ≤ 1 :=
        Real.abs_cos_le_one _
      have hexp1 :
          ‖syrCharFun r ξ‖ ≤
            (1 / 4 : ℝ) * ‖syrCharFun r η‖ +
              (1 / 2 : ℝ) * ‖syrCharFun r (3 * η)‖ +
              (1 / 4 : ℝ) * ‖syrCharFun r (9 * η)‖ := by
        have hmid :
            |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ r : ℕ) : ℝ))| * ‖syrCharFun r (3 * η)‖ ≤
              1 * ‖syrCharFun r (3 * η)‖ :=
          mul_le_mul_of_nonneg_right hcos_le1 (norm_nonneg _)
        linarith
      -- Generic helper to bound each child `(r', ξ')` with `r = r' + s`, `s ≤ 2`, `(u : ZMod (3^r')) = ξ'`
      have hchild : ∀ (r' s : ℕ) (ξ' : ZMod (3 ^ r')),
          r = r' + s → s ≤ 2 → 1 ≤ r' →
          ¬ ((3 : ZMod (3 ^ r')) ∣ ξ') →
          (u : ZMod (3 ^ r')) = ξ' →
          ‖syrCharFun r' ξ'‖ ≤ gamma20 * syrMaxPrim m + badProb d (r' - (m + 1)) := by
        intro r' s ξ' hr_eq hs hr' hξ' hu'
        by_cases hfl' : r' ≤ m + 1
        · have hg0 : r' - (m + 1) = 0 := by omega
          rw [hg0, badProb_zero]
          have h1 := norm_syrCharFun_le_one r' ξ'
          have h2 : 0 ≤ gamma20 * syrMaxPrim m := mul_nonneg (le_of_lt gamma20_pos) (syrMaxPrim_nonneg m)
          linarith
        · by_cases hsm : isSmallAngle r' (inv2ModThreePow r' ^ 2 * ξ')
          · rcases hsm with ⟨u', hu'_eq, hu'_small⟩
            have hcong : ((u - 4 * u' : ℤ) : ZMod (3 ^ r')) = 0 := by
              push_cast
              rw [hu', hu'_eq]
              have h4 : (4 : ZMod (3 ^ r')) * (inv2ModThreePow r' ^ 2 * ξ') = ξ' := by
                calc
                  (4 : ZMod (3 ^ r')) * (inv2ModThreePow r' ^ 2 * ξ')
                      = (2 * inv2ModThreePow r') ^ 2 * ξ' := by ring
                  _ = ξ' := by rw [two_mul_inv2ModThreePow, one_pow, one_mul]
              rw [h4, sub_self]
            have hu_small' : 20 * |u| < ((3 ^ (r' + s) : ℕ) : ℤ) := by rw [← hr_eq]; exact hu_small
            have hrig : u = 4 * u' := smallAngle_rigidity_step hs hu_small' hu'_small hcong
            have hu'_lt : |u'| < (4 : ℤ) ^ d := by
              have h1 : |u| = 4 * |u'| := by rw [hrig, abs_mul]; norm_num
              rw [h1, pow_succ] at hult
              linarith
            exact ih r' ξ' hr' hξ' u' hu'_eq hu'_small hu'_lt
          · have hgood_b := norm_syrCharFun_good_angle hm (by omega) hξ' hsm
            have hbp := badProb_nonneg d (r' - (m + 1))
            linarith
      -- Instantiate the 3 children `s = 0, 1, 2`
      obtain ⟨r2, hr2⟩ : ∃ r2, r = r2 + 1 + 1 := ⟨r - 2, by omega⟩
      have hc0 : ‖syrCharFun r η‖ ≤ gamma20 * syrMaxPrim m + badProb d (r - (m + 1)) :=
        hchild r 0 η (by omega) (by omega) hr hη_prim hu
      have hc1 : ‖syrCharFun r (3 * η)‖ ≤ gamma20 * syrMaxPrim m + badProb d (r - (m + 1) - 1) := by
        subst hr2
        rw [syrCharFun_three_mul]
        have hp1 : ¬ ((3 : ZMod (3 ^ (r2 + 1))) ∣ projThree (r2 + 1) η) :=
          not_three_dvd_projThree (by omega) hη_prim
        have hu1 : (u : ZMod (3 ^ (r2 + 1))) = projThree (r2 + 1) η := by
          have h1 := congrArg (projThree (r2 + 1)) hu
          rw [map_intCast] at h1
          exact h1
        have hb := hchild (r2 + 1) 1 (projThree (r2 + 1) η) (by omega) (by omega) (by omega) hp1 hu1
        have hsub : r2 + 1 - (m + 1) = r2 + 1 + 1 - (m + 1) - 1 := by omega
        rwa [hsub] at hb
      have hc2 : ‖syrCharFun r (9 * η)‖ ≤ gamma20 * syrMaxPrim m + badProb d (r - (m + 1) - 2) := by
        subst hr2
        have h9 : (9 : ZMod (3 ^ (r2 + 1 + 1))) * η = 3 * (3 * η) := by ring
        rw [h9, syrCharFun_three_mul, map_mul, map_ofNat, syrCharFun_three_mul]
        have hp1 : ¬ ((3 : ZMod (3 ^ (r2 + 1))) ∣ projThree (r2 + 1) η) :=
          not_three_dvd_projThree (by omega) hη_prim
        have hp2 : ¬ ((3 : ZMod (3 ^ r2)) ∣ projThree r2 (projThree (r2 + 1) η)) :=
          not_three_dvd_projThree (by omega) hp1
        have hu2 : (u : ZMod (3 ^ r2)) = projThree r2 (projThree (r2 + 1) η) := by
          have h1 := congrArg (fun z => projThree r2 (projThree (r2 + 1) z)) hu
          rw [map_intCast, map_intCast] at h1
          exact h1
        have hb := hchild r2 2 (projThree r2 (projThree (r2 + 1) η)) (by omega) (by omega) (by omega) hp2 hu2
        have hsub : r2 - (m + 1) = r2 + 1 + 1 - (m + 1) - 2 := by omega
        rwa [hsub] at hb
      unfold badProb
      linarith

/-- **Unconditional Block Contraction of Tao's `3`-adic Fourier Maximum**:
for EVERY `m ≥ 1`,
`syrMaxPrim (10 * m) ≤ gamma20 * syrMaxPrim m + (11 / 10) * (93 / 100)^m`. -/
theorem syrMaxPrim_block_contraction {m : ℕ} (hm : 1 ≤ m) :
    syrMaxPrim (10 * m) ≤ gamma20 * syrMaxPrim m + (11 / 10 : ℝ) * (93 / 100 : ℝ) ^ m := by
  rw [syrMaxPrim_le_iff (by omega)]
  intro ξ hξ
  by_cases hsm : isSmallAngle (10 * m) (inv2ModThreePow (10 * m) ^ 2 * ξ)
  · rcases hsm with ⟨u, hu_eq, hu_small⟩
    have hpow_lt : 3 ^ (10 * m) ≤ 4 ^ (8 * m) := by
      have h1 : 3 ^ (10 * m) = (3 ^ 10) ^ m := by rw [pow_mul]
      have h2 : 4 ^ (8 * m) = (4 ^ 8) ^ m := by rw [pow_mul]
      rw [h1, h2]
      exact Nat.pow_le_pow_left (by decide : 3 ^ 10 ≤ 4 ^ 8) m
    have hu_lt : |u| < (4 : ℤ) ^ (8 * m) := by
      have hpowZ : ((3 ^ (10 * m) : ℕ) : ℤ) ≤ (4 : ℤ) ^ (8 * m) := by exact_mod_cast hpow_lt
      have h20 : 20 * |u| < (4 : ℤ) ^ (8 * m) := lt_of_lt_of_le hu_small hpowZ
      have habs_nn := abs_nonneg u
      omega
    have htree := syrCharFun_tree_bound hm (8 * m) (10 * m) ξ (by omega) hξ u hu_eq hu_small hu_lt
    have hsub : 10 * m - (m + 1) = 9 * m - 1 := by omega
    rw [hsub] at htree
    have hbp := badProb_block_le m hm
    linarith
  · have hgood := norm_syrCharFun_good_angle hm (by omega) hξ hsm
    have htail : (0 : ℝ) ≤ (11 / 10 : ℝ) * (93 / 100 : ℝ) ^ m := by positivity
    linarith

/-- Auxiliary decay base `rhoDecay := (1 + max gamma20 (93 / 100)) / 2 < 1`. -/
noncomputable def rhoDecay : ℝ :=
  (1 + max gamma20 (93 / 100)) / 2

theorem rhoDecay_pos : 0 < rhoDecay := by
  unfold rhoDecay
  have : (0 : ℝ) ≤ max gamma20 (93 / 100) := le_trans (by norm_num) (le_max_right _ _)
  linarith

theorem rhoDecay_lt_one : rhoDecay < 1 := by
  unfold rhoDecay
  have hmax : max gamma20 (93 / 100) < 1 := max_lt gamma20_lt_one (by norm_num)
  linarith

theorem gamma20_lt_rhoDecay : gamma20 < rhoDecay := by
  unfold rhoDecay
  have h1 : gamma20 ≤ max gamma20 (93 / 100) := le_max_left _ _
  have h2 : max gamma20 (93 / 100) < 1 := max_lt gamma20_lt_one (by norm_num)
  linarith

theorem ninetyThree_lt_rhoDecay : (93 / 100 : ℝ) < rhoDecay := by
  unfold rhoDecay
  have h1 : (93 / 100 : ℝ) ≤ max gamma20 (93 / 100) := le_max_right _ _
  have h2 : max gamma20 (93 / 100) < 1 := max_lt gamma20_lt_one (by norm_num)
  linarith

/-- Explicit geometric decay along powers of `10`:
`syrMaxPrim (10^k) ≤ C * rhoDecay^k` for all `k : ℕ`. -/
theorem syrMaxPrim_pow_ten_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, syrMaxPrim (10 ^ k) ≤ C * rhoDecay ^ k := by
  have hgap : 0 < rhoDecay - gamma20 := sub_pos.mpr gamma20_lt_rhoDecay
  let C : ℝ := max 1 ((11 / 10 : ℝ) / (rhoDecay - gamma20))
  have hC_ge1 : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos hC_ge1
  have hC_tail : (11 / 10 : ℝ) ≤ C * (rhoDecay - gamma20) := by
    have h1 : (11 / 10 : ℝ) / (rhoDecay - gamma20) ≤ C := le_max_right _ _
    exact (div_le_iff₀ hgap).mp h1
  refine ⟨C, hC_pos, fun k => ?_⟩
  induction k with
  | zero =>
    simp only [pow_zero, mul_one]
    exact le_trans (syrMaxPrim_le_one 1) hC_ge1
  | succ k ih =>
    have h10 : 10 ^ (k + 1) = 10 * 10 ^ k := by rw [pow_succ]; ring
    rw [h10]
    have h10k_ge1 : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
    have hblk := syrMaxPrim_block_contraction h10k_ge1
    have hk_le : k ≤ 10 ^ k := by
      clear ih hblk h10k_ge1
      induction k with
      | zero => simp
      | succ k ihk =>
        have : 10 ^ (k + 1) = 10 * 10 ^ k := by rw [pow_succ]; ring
        have h1 : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
        omega
    have hpow_le : (93 / 100 : ℝ) ^ (10 ^ k) ≤ rhoDecay ^ k := by
      calc
        (93 / 100 : ℝ) ^ (10 ^ k) ≤ (93 / 100 : ℝ) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le
        _ ≤ rhoDecay ^ k :=
          pow_le_pow_left₀ (by norm_num) (le_of_lt ninetyThree_lt_rhoDecay) k
    have hrho_nonneg : 0 ≤ rhoDecay ^ k := pow_nonneg (le_of_lt rhoDecay_pos) k
    calc
      syrMaxPrim (10 * 10 ^ k)
          ≤ gamma20 * syrMaxPrim (10 ^ k) + (11 / 10 : ℝ) * (93 / 100 : ℝ) ^ (10 ^ k) := hblk
      _ ≤ gamma20 * (C * rhoDecay ^ k) + (11 / 10 : ℝ) * rhoDecay ^ k := by
            have h1 := mul_le_mul_of_nonneg_left ih (le_of_lt gamma20_pos)
            have h2 := mul_le_mul_of_nonneg_left hpow_le (by norm_num : (0 : ℝ) ≤ 11 / 10)
            linarith
      _ = (gamma20 * C + 11 / 10) * rhoDecay ^ k := by ring
      _ ≤ (gamma20 * C + C * (rhoDecay - gamma20)) * rhoDecay ^ k :=
            mul_le_mul_of_nonneg_right (by linarith) hrho_nonneg
      _ = C * rhoDecay ^ (k + 1) := by rw [pow_succ]; ring

/-- **Unconditional Uniform Fourier Vanishing (`syrMaxPrim m → 0`)**:
the maximum Fourier coefficient of Tao's `3`-adic Syracuse measure `syrMeasure m` over all
primitive frequencies `3 ∤ ξ` tends unconditionally to `0` as `m → ∞`. -/
theorem syrMaxPrim_tendsto_zero :
    Filter.Tendsto syrMaxPrim Filter.atTop (nhds 0) := by
  obtain ⟨C, hC_pos, hdec⟩ := syrMaxPrim_pow_ten_decay
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε hC_pos) rhoDecay_lt_one
  refine ⟨10 ^ k, fun m hm => ?_⟩
  have h10k_ge1 : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
  have hle : syrMaxPrim m ≤ C * rhoDecay ^ k :=
    le_trans (syrMaxPrim_antitone h10k_ge1 hm) (hdec k)
  have hlt : C * rhoDecay ^ k < ε := by
    have := (lt_div_iff₀' hC_pos).mp hk
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (syrMaxPrim_nonneg m)]
  exact lt_of_le_of_lt hle hlt

/-- **Unconditional Quantitative Polynomial Fourier Decay**:
there exist explicit constants `C > 0` and `c > 0` such that for EVERY `m ≥ 1` and EVERY
primitive frequency `ξ ∈ ZMod (3^m)` (`3 ∤ ξ`),
`‖syrCharFun m ξ‖ ≤ C * (m : ℝ) ^ (-c)`. -/
theorem syrMaxPrim_poly_decay :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ZMod (3 ^ m), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) →
        ‖syrCharFun m ξ‖ ≤ C * (m : ℝ) ^ (-c) := by
  obtain ⟨C₀, hC₀_pos, hdec⟩ := syrMaxPrim_pow_ten_decay
  let c : ℝ := -Real.log rhoDecay / Real.log 10
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlogrho : Real.log rhoDecay < 0 := Real.log_neg rhoDecay_pos rhoDecay_lt_one
  have hc_pos : 0 < c := div_pos (by linarith) hlog10
  have h10_rpow : (10 : ℝ) ^ (-c) = rhoDecay := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]
    have hexp : Real.log 10 * -c = Real.log rhoDecay := by
      dsimp only [c]
      field_simp [ne_of_gt hlog10]
    rw [hexp, Real.exp_log rhoDecay_pos]
  refine ⟨C₀ / rhoDecay, div_pos hC₀_pos rhoDecay_pos, c, hc_pos, fun {m} hm ξ hξ => ?_⟩
  let k := Nat.log 10 m
  have hk_le : 10 ^ k ≤ m := Nat.pow_log_le_self 10 (by omega)
  have hm_lt : m < 10 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 10) m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_le_R : (m : ℝ) ≤ (10 : ℝ) ^ (k + 1) := by exact_mod_cast le_of_lt hm_lt
  have hrpow_le : rhoDecay ^ (k + 1) ≤ (m : ℝ) ^ (-c) := by
    have hpow_rpow : rhoDecay ^ (k + 1) = ((10 : ℝ) ^ (k + 1)) ^ (-c) := by
      rw [← h10_rpow, ← Real.rpow_natCast (10 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num),
        mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [hpow_rpow]
    exact Real.rpow_le_rpow_of_nonpos hm_pos hm_le_R (by linarith)
  have h10k_ge1 : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
  have h1 : ‖syrCharFun m ξ‖ ≤ C₀ * rhoDecay ^ k :=
    le_trans (norm_syrCharFun_le_syrMaxPrim hm hξ)
      (le_trans (syrMaxPrim_antitone h10k_ge1 hk_le) (hdec k))
  have hrew : C₀ * rhoDecay ^ k = (C₀ / rhoDecay) * rhoDecay ^ (k + 1) := by
    rw [pow_succ]; field_simp [ne_of_gt rhoDecay_pos]
  rw [hrew] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_left hrpow_le (le_of_lt (div_pos hC₀_pos rhoDecay_pos)))

end QuantitativeDecay

end
