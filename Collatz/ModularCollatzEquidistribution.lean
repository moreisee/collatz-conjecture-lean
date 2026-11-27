module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.Terras
public import Collatz.LogDensity
public import Collatz.SUnitAndZsigmondyCycleTheory
public import Collatz.CollatzMultiBlockTV
public import Collatz.CollatzCLT

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete Modular Equidistribution & Mixing Dichotomy for Collatz Orbits `mod M = 2^a · 3^b · m`

Establishes the complete modular distribution theory of Compressed Collatz `T^k(n) mod M` and
Syracuse `S^k(n) mod M`, culminating in the exact dichotomy:
**`T^k(n) mod M` equilibrates to the uniform distribution `1 / M` on `ZMod M` if and only if
`¬ (3 ∣ M)`**.

1. **§1 (`PoincareAndTwoStepSpectralGap`) — Zero-Trig `m`-Cycle Poincaré Inequality & Universal
   2-Step `4⁻¹` Commutator Spectral Gap (`Nat.Coprime m 6`)**:
   - Doubly stochastic Compressed Markov operator `modCompMarkov m` and exact finite-`d`
     (`d = orderOf (2 : ZMod m)`) Syracuse Markov operator `modSyrMarkov m` on `ZMod m`
     (pure finite sums, zero infinite series).
   - **Exact 1-Step Unit-Norm Sharpness Obstructions** (`modCompMarkov_oneStep_unit_norm`,
     `modSyrMarkov_oneStep_unit_norm`): both operators attain `‖·|_{1^⊥}‖_2 = 1` in 1 step for
     every `m ≥ 5, Nat.Coprime m 6`.
   - **Zero-Trig 5-Line `m`-Cycle Poincaré Inequality (`odd_cycle_poincare`)**: for every odd
     `m ≥ 3`, unit `u : (ZMod m)ˣ`, and mean-zero `h : ZMod m → ℝ`,
     `(24 / (m^2 - 1)) * ∑ h^2 ≤ ∑ (h (x + u) - h x)^2`.
   - **2-Step Universal `4⁻¹` Pure-Translation Commutators & L²/TV Exponential Mixing**:
     universal bounds `‖P_m^2|_{1^⊥}‖_2^2 ≤ 1 - 3 / (2 (m^2 - 1))`,
     `‖(P_m^{syr})^2|_{1^⊥}‖_2^2 ≤ 1 - 3 / (8 (m^2 - 1))`, and
     `modCompMarkov_tv_exp_decay` / `modSyrMarkov_tv_exp_decay`.

2. **§2 (`FullPeriodAndEquidistribution`) — Exact Full-Period Identity & Unconditional Modular
   Equidistribution (`T^k mod m` & `S^k mod m`, Including `4.82×` Past Terras)**:
   - Exact full-period identity `compIter_mod_full_period_eq_markov` over `{r + t * m : t < 2^k}`.
   - Fixed-residue quantitative mixing (`compIter_mod_equidist_residue_class_quant`,
     `compIter_mod_equidist_residue_class`) from ANY starting residue `r : ZMod m`.
   - Unconditional `4.82×`-past-Terras equidistribution (`syrIter_mod_equidist_odd_Icc` for
     `0 < c < 1 / log(4/3)` with superpolynomial `O((log X)^{-A})` rate, and
     `compIter_mod_equidist_Icc` / `compIter_mod_not_dvd_three_equidist_Icc` for
     `0 < c < 2 / log(4/3)`).

3. **§3 (`ThreeAdicNonUniformity`) — Exact `3`-Adic Stationary Operator Identity & `3 ∣ M`
   Non-Uniformity Obstruction**:
   - Exact telescoping operator identity `syr3Markov_comp_even_identity`:
     `P_{3^b}^{syr} (I - (1/2) D) = (1/2) DA` on `ZMod (3^b)` for every `b ≥ 1`, proving
     `syrMeasure b` is an exact stationary measure of the Compressed `3`-adic Markov operator
     (`syrMeasure_comp3_stationary`) with `mass(3 ∣ r) = 0`.
   - Exact orbit divisibility characterization `three_dvd_compIter_iff`:
     `3 ∣ compIter k n ↔ (3 * 2^k) ∣ n`, giving `probIcc X (fun n => 3 ∣ compIter k n) ≤ 1 / (3 * 2^k)`
     and `TV ≥ 1 / 3 - ε` away from uniform whenever `3 ∣ M` (plus identical `0` for `S^k`, `k ≥ 1`).

4. **§4 (`CompleteModularDichotomy`) — Instant `2`-Adic Uniformity, CRT Independence on `2^a · m`,
   & Exact `↔ ¬ (3 ∣ M)` Master Theorem**:
   - Instant `2`-adic and coprime-to-`3` uniformity (`compIter_mod_not_dvd_three_quant`:
     `|probIcc X (fun n => (compIter k n : ZMod M) = b) - 1 / M| ≤ 2^k * M / X` for all `k ≥ 0`),
     exact CRT factorization on `2^a * m`, and the master dichotomy
     `modular_collatz_equidistribution_iff_not_dvd_three` & `modular_collatz_equidistribution_master`.
-/

@[expose] public section

/-! ## §1. Zero-Trig `m`-Cycle Poincaré Inequality & Universal 2-Step `4⁻¹` Commutator Spectral Gap -/

section PoincareAndTwoStepSpectralGap

/-! ### 1.1 Exact Modular Compressed & Syracuse Markov Operators on `ZMod m` -/

/-- Multiplicative order `d = ord_m(2)` governing the exact finite-sum Syracuse Markov operator
on `ZMod m`. -/
noncomputable def modSyrPeriod (m : ℕ) : ℕ :=
  orderOf (2 : ZMod m)

/-- One Syracuse branch `s_a(x) = 2^{-a} * (3 * x + 1)` on `ZMod m`. -/
noncomputable def modSyrBranch (m a : ℕ) (x : ZMod m) : ZMod m :=
  (2 : ZMod m)⁻¹ ^ a * (3 * x + 1)

/-- Doubly stochastic Compressed Collatz Markov operator `P_m` acting on functions `ZMod m → ℝ`:
`(modCompMarkov m f)(x) = (1/2) f(2⁻¹ x) + (1/2) f(2⁻¹ (3 x + 1))`. -/
noncomputable def modCompMarkov (m : ℕ) (f : ZMod m → ℝ) (x : ZMod m) : ℝ :=
  (1 / 2 : ℝ) * f (modStep0 m x) + (1 / 2 : ℝ) * f (modStep1 m x)

/-- Exact finite-`d` (`d = ord_m(2)`) Syracuse Markov operator `P_m^{syr}` acting on functions
`ZMod m → ℝ`: `(modSyrMarkov m f)(x) = ∑_{r < d} geomWeight d r * f(2^{-(r+1)} (3 x + 1))`. -/
noncomputable def modSyrMarkov (m : ℕ) (f : ZMod m → ℝ) (x : ZMod m) : ℝ :=
  ∑ r : Fin (modSyrPeriod m), geomWeight (modSyrPeriod m) r * f (modSyrBranch m (r.val + 1) x)

/-- One-step distribution pushforward (adjoint `(P_m)^*`) of Compressed Collatz on `ZMod m`. -/
noncomputable def modCompPush (m : ℕ) [NeZero m] (μ : ZMod m → ℝ) (y : ZMod m) : ℝ :=
  ∑ x : ZMod m, μ x *
    ((if modStep0 m x = y then (1 / 2 : ℝ) else 0) +
     (if modStep1 m x = y then (1 / 2 : ℝ) else 0))

/-- Exact `k`-step distribution `(P_m^*)^k δ_r` of Compressed Collatz starting from `r : ZMod m`. -/
noncomputable def modCompDist (m : ℕ) [NeZero m] : ℕ → ZMod m → ZMod m → ℝ
  | 0, r, y => if r = y then 1 else 0
  | k + 1, r, y => modCompPush m (modCompDist m k r) y

/-- One-step distribution pushforward (adjoint `(P_m^{syr})^*`) of Syracuse on `ZMod m`. -/
noncomputable def modSyrPush (m : ℕ) [NeZero m] (μ : ZMod m → ℝ) (y : ZMod m) : ℝ :=
  ∑ x : ZMod m, μ x *
    ∑ r : Fin (modSyrPeriod m),
      if modSyrBranch m (r.val + 1) x = y then geomWeight (modSyrPeriod m) r else 0

/-- Exact `k`-step distribution `((P_m^{syr})^*)^k δ_r` of Syracuse starting from `r : ZMod m`. -/
noncomputable def modSyrDist (m : ℕ) [NeZero m] : ℕ → ZMod m → ZMod m → ℝ
  | 0, r, y => if r = y then 1 else 0
  | k + 1, r, y => modSyrPush m (modSyrDist m k r) y

/-- Total variation distance `(1/2) ∑_y |μ y - ν y|` between distributions on `ZMod m`. -/
noncomputable def modTV (m : ℕ) [NeZero m] (μ ν : ZMod m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ y : ZMod m, |μ y - ν y|

/-- Uniform distribution `y ↦ 1 / m` on `ZMod m`. -/
noncomputable def modUnif (m : ℕ) : ZMod m → ℝ :=
  fun _ => 1 / (m : ℝ)

/-! ### 1.2 Basic Unit / Order / Bijection Properties for `Nat.Coprime m 6` -/

theorem modSyrPeriod_pos {m : ℕ} (hm : Nat.Coprime m 6) : 0 < modSyrPeriod m := by
  have : NeZero m := neZero_of_coprime_six hm
  have hu : IsUnit (2 : ZMod m) := isUnit_two_zmod_of_coprime_six hm
  rcases hu with ⟨u, hu_eq⟩
  unfold modSyrPeriod
  rw [← hu_eq, orderOf_units]
  exact orderOf_pos u

theorem modSyrPeriod_ge_three {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) :
    3 ≤ modSyrPeriod m := by
  have : NeZero m := neZero_of_coprime_six hm6
  have hpos := modSyrPeriod_pos hm6
  by_contra hlt
  have hcases : modSyrPeriod m = 1 ∨ modSyrPeriod m = 2 := by omega
  have hpow : (2 : ZMod m) ^ modSyrPeriod m = 1 := pow_orderOf_eq_one (2 : ZMod m)
  rcases hcases with h1 | h2
  · rw [h1, pow_one] at hpow
    have hzero : ((1 : ℕ) : ZMod m) = 0 := by
      have : (2 : ZMod m) - 1 = 0 := sub_eq_zero.mpr hpow
      norm_num at this
      simpa using this
    have hdvd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp hzero
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  · rw [h2] at hpow
    have hzero : ((3 : ℕ) : ZMod m) = 0 := by
      have : (2 : ZMod m) ^ 2 - 1 = 0 := sub_eq_zero.mpr hpow
      have h3 : (2 : ZMod m) ^ 2 - 1 = ((3 : ℕ) : ZMod m) := by norm_num
      rwa [← h3]
    have hdvd : m ∣ 3 := (ZMod.natCast_eq_zero_iff 3 m).mp hzero
    have := Nat.le_of_dvd (by decide) hdvd
    omega

theorem modSyrBranch_bijective {m : ℕ} (hm : Nat.Coprime m 6) (a : ℕ) :
    Function.Bijective (modSyrBranch m a) := by
  have : NeZero m := neZero_of_coprime_six hm
  have h2 := two_mul_inv_zmod hm
  have h3 := three_mul_inv_zmod hm
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · unfold modSyrBranch at hxy
    have h1 := congrArg (fun z => (2 : ZMod m) ^ a * z) hxy
    rw [← mul_assoc, ← mul_pow, h2, one_pow, one_mul,
        ← mul_assoc, ← mul_pow, h2, one_pow, one_mul] at h1
    have hsub : (3 : ZMod m) * x = 3 * y := add_right_cancel h1
    have h2' := congrArg (fun z => (3 : ZMod m)⁻¹ * z) hsub
    rwa [← mul_assoc, mul_comm (3 : ZMod m)⁻¹, h3, one_mul,
         ← mul_assoc, mul_comm (3 : ZMod m)⁻¹, h3, one_mul] at h2'
  · refine ⟨(3 : ZMod m)⁻¹ * ((2 : ZMod m) ^ a * y - 1), ?_⟩
    unfold modSyrBranch
    have h3m : (3 : ZMod m) * ((3 : ZMod m)⁻¹ * ((2 : ZMod m) ^ a * y - 1)) =
        (2 : ZMod m) ^ a * y - 1 := by
      rw [← mul_assoc, h3, one_mul]
    rw [h3m, sub_add_cancel, ← mul_assoc, ← mul_pow, mul_comm (2 : ZMod m)⁻¹, h2, one_pow, one_mul]

private theorem two_mul_inv_four_zmod {m : ℕ} (hm : Nat.Coprime m 6) :
    (2 : ZMod m) * (4 : ZMod m)⁻¹ = (2 : ZMod m)⁻¹ ∧
    (4 : ZMod m) * (4 : ZMod m)⁻¹ = 1 ∧
    (4 : ZMod m)⁻¹ = (2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹ := by
  have : NeZero m := neZero_of_coprime_six hm
  have h2 := two_mul_inv_zmod hm
  have h4eq : (4 : ZMod m) = (2 : ZMod m) * 2 := by norm_num
  have h4u : IsUnit (4 : ZMod m) := by
    rw [h4eq]; exact (isUnit_two_zmod_of_coprime_six hm).mul (isUnit_two_zmod_of_coprime_six hm)
  have h4inv : (4 : ZMod m) * (4 : ZMod m)⁻¹ = 1 := ZMod.mul_inv_of_unit _ h4u
  have hinv_eq : (4 : ZMod m)⁻¹ = (2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹ := by
    have h1 : (4 : ZMod m) * ((2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹) = 1 := by
      rw [h4eq]
      calc (2 : ZMod m) * 2 * ((2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹)
          = ((2 : ZMod m) * (2 : ZMod m)⁻¹) * ((2 : ZMod m) * (2 : ZMod m)⁻¹) := by ring
        _ = 1 * 1 := by rw [h2]
        _ = 1 := one_mul 1
    calc (4 : ZMod m)⁻¹ = (4 : ZMod m)⁻¹ * 1 := (mul_one _).symm
      _ = (4 : ZMod m)⁻¹ * ((4 : ZMod m) * ((2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹)) := by rw [h1]
      _ = ((4 : ZMod m) * (4 : ZMod m)⁻¹) * ((2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹) := by ring
      _ = (2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹ := by rw [h4inv, one_mul]
  have h24 : (2 : ZMod m) * (4 : ZMod m)⁻¹ = (2 : ZMod m)⁻¹ := by
    rw [hinv_eq, ← mul_assoc, h2, one_mul]
  exact ⟨h24, h4inv, hinv_eq⟩

/-! ### 1.3 Exact 1-Step Unit-Norm Sharpness Obstructions (`‖P_m|_{1^⊥}‖_2 = 1`, `‖P_m^{syr}|_{1^⊥}‖_2 = 1`) -/

/-- **Exact 1-Step Compressed Obstruction (`modCompMarkov_oneStep_unit_norm`)**:
For every `m ≥ 5` with `Nat.Coprime m 6`, the mean-zero witness
`f(y) = δ_{-4⁻¹}(y) - 1 / m` satisfies `P_m f = δ_{-2⁻¹} - 1 / m`, hence
`∑_x (P_m f x)^2 = ∑_y (f y)^2 = 1 - 1 / m > 0` (`‖P_m|_{1^⊥}‖_2 = 1` in 1 step). -/
theorem modCompMarkov_oneStep_unit_norm {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) :
    letI : NeZero m := neZero_of_coprime_six hm6
    ∃ f : ZMod m → ℝ,
      (∑ y : ZMod m, f y = 0) ∧
      (0 < ∑ y : ZMod m, (f y) ^ 2) ∧
      (∑ x : ZMod m, (modCompMarkov m f x) ^ 2 = ∑ y : ZMod m, (f y) ^ 2) := by
  have : NeZero m := neZero_of_coprime_six hm6
  have h2 := two_mul_inv_zmod hm6
  have h3 := three_mul_inv_zmod hm6
  have ⟨h24, h4inv, h4sq⟩ := two_mul_inv_four_zmod hm6
  set u : ZMod m := -(4 : ZMod m)⁻¹
  set v : ZMod m := -(2 : ZMod m)⁻¹
  set f : ZMod m → ℝ := fun y => (if y = u then (1 : ℝ) else 0) - 1 / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_zero : ∑ y : ZMod m, f y = 0 := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
    ring
  have hPf : ∀ x : ZMod m, modCompMarkov m f x = (if x = v then (1 : ℝ) else 0) - 1 / (m : ℝ) := by
    intro x
    have h0 : modStep0 m x = u ↔ x = v := by
      unfold modStep0
      constructor
      · intro hx
        have h := congrArg (fun z => (2 : ZMod m) * z) hx
        rw [← mul_assoc, h2, one_mul, mul_neg, h24] at h
        exact h
      · intro hx; rw [hx]; dsimp only [u, v]; rw [mul_neg, h4sq]
    have h1 : modStep1 m x = u ↔ x = v := by
      unfold modStep1
      constructor
      · intro hx
        have h := congrArg (fun z => (2 : ZMod m) * z) hx
        rw [← mul_assoc, h2, one_mul, mul_neg, h24] at h
        have h3x : (3 : ZMod m) * x = -((2 : ZMod m)⁻¹ + 1) := by
          have := eq_sub_of_add_eq h
          rw [this]; ring
        have h3v : (3 : ZMod m) * v = -((2 : ZMod m)⁻¹ + 1) := by
          dsimp only [v]
          have h21 : (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1 := h2
          calc (3 : ZMod m) * -(2 : ZMod m)⁻¹
              = -((2 : ZMod m) * (2 : ZMod m)⁻¹ + (2 : ZMod m)⁻¹) := by ring
            _ = -((2 : ZMod m)⁻¹ + 1) := by rw [h21]; ring
        have hmul3 : (3 : ZMod m) * x = (3 : ZMod m) * v := h3x.trans h3v.symm
        have hcancel := congrArg (fun z => (3 : ZMod m)⁻¹ * z) hmul3
        rwa [← mul_assoc, mul_comm (3 : ZMod m)⁻¹, h3, one_mul,
             ← mul_assoc, mul_comm (3 : ZMod m)⁻¹, h3, one_mul] at hcancel
      · intro hx
        rw [hx]
        dsimp only [u, v]
        have h3v : (3 : ZMod m) * -(2 : ZMod m)⁻¹ + 1 = -(2 : ZMod m)⁻¹ := by
          calc (3 : ZMod m) * -(2 : ZMod m)⁻¹ + 1
              = -((2 : ZMod m) * (2 : ZMod m)⁻¹) - (2 : ZMod m)⁻¹ + 1 := by ring
            _ = -(2 : ZMod m)⁻¹ := by rw [h2]; ring
        rw [h3v, mul_neg, h4sq]
    unfold modCompMarkov
    simp only [f, h0, h1]
    ring
  have hnorm : ∀ a : ZMod m,
      ∑ y : ZMod m, ((if y = a then (1 : ℝ) else 0) - 1 / (m : ℝ)) ^ 2 = 1 - 1 / (m : ℝ) := by
    intro a
    have hexp : ∀ y : ZMod m,
        ((if y = a then (1 : ℝ) else 0) - 1 / (m : ℝ)) ^ 2 =
          (if y = a then (1 : ℝ) else 0) - 2 / (m : ℝ) * (if y = a then (1 : ℝ) else 0) +
            (1 / (m : ℝ)) ^ 2 := by
      intro y; split_ifs <;> ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    field_simp
    ring
  refine ⟨f, hsum_zero, ?_, ?_⟩
  · rw [hnorm u]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    rw [sub_pos, div_lt_one hm_pos]
    linarith
  · simp only [hPf]
    rw [hnorm v, hnorm u]

/-- **Exact 1-Step Syracuse Obstruction (`modSyrMarkov_oneStep_unit_norm`)**:
For every `m ≥ 5` with `Nat.Coprime m 6`, the mean-zero witness
`f(y) = δ_0(y) - 1 / m` satisfies `P_m^{syr} f = δ_{-3⁻¹} - 1 / m`, hence
`∑_x (P_m^{syr} f x)^2 = ∑_y (f y)^2 = 1 - 1 / m > 0` (`‖P_m^{syr}|_{1^⊥}‖_2 = 1` in 1 step). -/
theorem modSyrMarkov_oneStep_unit_norm {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) :
    letI : NeZero m := neZero_of_coprime_six hm6
    ∃ f : ZMod m → ℝ,
      (∑ y : ZMod m, f y = 0) ∧
      (0 < ∑ y : ZMod m, (f y) ^ 2) ∧
      (∑ x : ZMod m, (modSyrMarkov m f x) ^ 2 = ∑ y : ZMod m, (f y) ^ 2) := by
  have : NeZero m := neZero_of_coprime_six hm6
  have h2 := two_mul_inv_zmod hm6
  have h3 := three_mul_inv_zmod hm6
  have hd_pos := modSyrPeriod_pos hm6
  set v : ZMod m := -(3 : ZMod m)⁻¹
  set f : ZMod m → ℝ := fun y => (if y = 0 then (1 : ℝ) else 0) - 1 / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_zero : ∑ y : ZMod m, f y = 0 := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
    ring
  have hPf : ∀ x : ZMod m, modSyrMarkov m f x = (if x = v then (1 : ℝ) else 0) - 1 / (m : ℝ) := by
    intro x
    have hbr : ∀ a : ℕ, modSyrBranch m a x = 0 ↔ x = v := by
      intro a
      unfold modSyrBranch
      constructor
      · intro hx
        have h := congrArg (fun z => (2 : ZMod m) ^ a * z) hx
        rw [← mul_assoc, ← mul_pow, h2, one_pow, one_mul, mul_zero] at h
        have h3x : (3 : ZMod m) * x = -1 := eq_neg_of_add_eq_zero_left h
        have hcancel := congrArg (fun z => (3 : ZMod m)⁻¹ * z) h3x
        rw [← mul_assoc, mul_comm (3 : ZMod m)⁻¹, h3, one_mul, mul_neg_one] at hcancel
        exact hcancel
      · intro hx
        rw [hx]
        dsimp only [v]
        rw [mul_neg, h3, neg_add_cancel, mul_zero]
    unfold modSyrMarkov
    simp only [f, hbr, ← Finset.sum_mul, sum_geomWeight hd_pos, one_mul]
  have hnorm : ∀ a : ZMod m,
      ∑ y : ZMod m, ((if y = a then (1 : ℝ) else 0) - 1 / (m : ℝ)) ^ 2 = 1 - 1 / (m : ℝ) := by
    intro a
    have hexp : ∀ y : ZMod m,
        ((if y = a then (1 : ℝ) else 0) - 1 / (m : ℝ)) ^ 2 =
          (if y = a then (1 : ℝ) else 0) - 2 / (m : ℝ) * (if y = a then (1 : ℝ) else 0) +
            (1 / (m : ℝ)) ^ 2 := by
      intro y; split_ifs <;> ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    field_simp
    ring
  refine ⟨f, hsum_zero, ?_, ?_⟩
  · rw [hnorm 0]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    rw [sub_pos, div_lt_one hm_pos]
    linarith
  · simp only [hPf]
    rw [hnorm v, hnorm 0]

/-! ### 1.4 Zero-Trig 5-Line `m`-Cycle Poincaré Inequality (`odd_cycle_poincare`) -/

private theorem sum_range_sq_six (K : ℕ) :
    6 * (∑ d ∈ Finset.range (K + 1), (d : ℝ) ^ 2) = (K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) a
  simpa using h

/-- **Zero-Trig 5-Line `m`-Cycle Poincaré Inequality (`odd_cycle_poincare`)**:
For every odd `m ≥ 3`, every unit `u : (ZMod m)ˣ`, and every mean-zero function
`h : ZMod m → ℝ` (`∑ x, h x = 0`),
`(24 / ((m : ℝ)^2 - 1)) * ∑ x, (h x)^2 ≤ ∑ x, (h (x + u) - h x)^2`.
Completely elementary Cauchy–Schwarz over short arcs `d ≤ (m - 1) / 2` (exact at `m = 3`). -/
theorem odd_cycle_poincare {m : ℕ} (hm3 : 3 ≤ m) (hodd : Odd m) [NeZero m]
    (u : (ZMod m)ˣ) {h : ZMod m → ℝ} (hmean : ∑ x : ZMod m, h x = 0) :
    (24 / ((m : ℝ) ^ 2 - 1)) * ∑ x : ZMod m, (h x) ^ 2 ≤
      ∑ x : ZMod m, (h (x + (u : ZMod m)) - h x) ^ 2 := by
  -- Reindex `g(j) := h(j * u)` so step `+ u` becomes `+ 1`
  let e : ZMod m ≃ ZMod m :=
    { toFun := fun j => j * (u : ZMod m)
      invFun := fun x => x * ((u⁻¹ : (ZMod m)ˣ) : ZMod m)
      left_inv := fun j => by simp [mul_assoc]
      right_inv := fun x => by simp [mul_assoc] }
  set g : ZMod m → ℝ := fun j => h (j * (u : ZMod m))
  have hg_mean : ∑ j : ZMod m, g j = 0 := by
    have : ∑ j : ZMod m, h (e j) = ∑ x : ZMod m, h x := Equiv.sum_comp e h
    simpa [g, e] using this.trans hmean
  have hg_sq : ∑ j : ZMod m, (g j) ^ 2 = ∑ x : ZMod m, (h x) ^ 2 := by
    simpa [g, e] using Equiv.sum_comp e (fun x => (h x) ^ 2)
  have hg_diff : ∑ j : ZMod m, (g (j + 1) - g j) ^ 2 =
      ∑ x : ZMod m, (h (x + (u : ZMod m)) - h x) ^ 2 := by
    have hstep : ∀ j : ZMod m, g (j + 1) - g j = h (e j + (u : ZMod m)) - h (e j) := by
      intro j; dsimp only [g, e]; rw [add_mul, one_mul]; rfl
    simp only [hstep]
    exact Equiv.sum_comp e (fun x => (h (x + (u : ZMod m)) - h x) ^ 2)
  rw [← hg_sq, ← hg_diff]
  -- Write `m = 2 * K + 1` with `1 ≤ K`
  rcases hodd with ⟨K, hmK⟩
  have hK1 : 1 ≤ K := by omega
  -- Step 1: exact pair-variance identity `2 * m * ∑ g^2 = ∑_i ∑_j (g i - g j)^2`
  have hpair : 2 * (m : ℝ) * ∑ j : ZMod m, (g j) ^ 2 =
      ∑ i : ZMod m, ∑ j : ZMod m, (g i - g j) ^ 2 := by
    have hexp : ∀ i j : ZMod m, (g i - g j) ^ 2 = (g i) ^ 2 - 2 * g i * g j + (g j) ^ 2 := by
      intro i j; ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hcross : ∑ i : ZMod m, ∑ j : ZMod m, 2 * g i * g j = 0 := by
      calc ∑ i : ZMod m, ∑ j : ZMod m, 2 * g i * g j
          = ∑ i : ZMod m, (2 * g i) * ∑ j : ZMod m, g j := by
            refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]
        _ = 0 := by simp [hg_mean]
    rw [hcross, ← Finset.mul_sum]
    ring
  -- Step 2: reindex `i = j + s` (`s : ZMod m`), split `s = 0`, `1 ≤ s ≤ K`, and `K + 1 ≤ s ≤ 2 K`
  have hshift : ∑ i : ZMod m, ∑ j : ZMod m, (g i - g j) ^ 2 =
      ∑ s : ZMod m, ∑ j : ZMod m, (g (j + s) - g j) ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ j : ZMod m, ∑ i : ZMod m, (g i - g j) ^ 2
        = ∑ j : ZMod m, ∑ s : ZMod m, (g (j + s) - g j) ^ 2 :=
          Finset.sum_congr rfl fun j _ =>
            (Equiv.sum_comp (Equiv.addLeft j) (fun i => (g i - g j) ^ 2)).symm
      _ = ∑ s : ZMod m, ∑ j : ZMod m, (g (j + s) - g j) ^ 2 := Finset.sum_comm
  -- Pair `s` with `-s`: `∑_j (g (j - s) - g j)^2 = ∑_j (g (j + s) - g j)^2`
  have hsymm : ∀ s : ZMod m,
      ∑ j : ZMod m, (g (j - s) - g j) ^ 2 = ∑ j : ZMod m, (g (j + s) - g j) ^ 2 := by
    intro s
    have h1 : ∑ j : ZMod m, (g (j - s) - g j) ^ 2 =
        ∑ j : ZMod m, (g ((j + s) - s) - g (j + s)) ^ 2 :=
      (Equiv.sum_comp (Equiv.addRight s) (fun j => (g (j - s) - g j) ^ 2)).symm
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_sub_cancel_right]
    ring
  -- Express `∑_{s : ZMod m}` as `2 * ∑_{d ∈ Icc 1 K}`
  have hsplit : ∑ s : ZMod m, ∑ j : ZMod m, (g (j + s) - g j) ^ 2 =
      2 * ∑ d ∈ Finset.range (K + 1), ∑ j : ZMod m, (g (j + (d : ZMod m)) - g j) ^ 2 := by
    -- Sum over `Finset.range m` via `ZMod.val`
    have hnat_sum : ∑ s : ZMod m, (∑ j : ZMod m, (g (j + s) - g j) ^ 2) =
        ∑ d ∈ Finset.range m, ∑ j : ZMod m, (g (j + (d : ZMod m)) - g j) ^ 2 := by
      have heq := Finset.sum_nbij (fun d : ℕ => (d : ZMod m))
        (s := Finset.range m) (t := (Finset.univ : Finset (ZMod m)))
        (f := fun d => ∑ j : ZMod m, (g (j + (d : ZMod m)) - g j) ^ 2)
        (g := fun s => ∑ j : ZMod m, (g (j + s) - g j) ^ 2)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb hab => by
          dsimp only at hab
          have ha' : a < m := Finset.mem_range.mp ha
          have hb' : b < m := Finset.mem_range.mp hb
          have h1 : ((a : ZMod m)).val = a := ZMod.val_natCast_of_lt ha'
          have h2 : ((b : ZMod m)).val = b := ZMod.val_natCast_of_lt hb'
          rw [← h1, ← h2, hab])
        (fun s _ => ⟨s.val, Finset.mem_range.mpr (ZMod.val_lt s), ZMod.natCast_zmod_val s⟩)
        (fun _ _ => rfl)
      exact heq.symm
    have hrange_eq : Finset.range m = Finset.range ((K + 1) + K) := by
      congr 1; omega
    rw [hnat_sum, hrange_eq, Finset.sum_range_add]
    have hzero_term : ∑ j : ZMod m, (g (j + ((0 : ℕ) : ZMod m)) - g j) ^ 2 = 0 := by simp
    have htop : ∑ d ∈ Finset.range K, ∑ j : ZMod m, (g (j + (((K + 1) + d : ℕ) : ZMod m)) - g j) ^ 2 =
        ∑ d ∈ Finset.range K, ∑ j : ZMod m, (g (j + ((d + 1 : ℕ) : ZMod m)) - g j) ^ 2 := by
      have hrev : ∑ d ∈ Finset.range K, ∑ j : ZMod m, (g (j + (((K + 1) + d : ℕ) : ZMod m)) - g j) ^ 2 =
          ∑ d ∈ Finset.range K, ∑ j : ZMod m, (g (j - ((K - d : ℕ) : ZMod m)) - g j) ^ 2 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdK : d < K := Finset.mem_range.mp hd
        have hmod : (((K + 1) + d : ℕ) : ZMod m) = -((K - d : ℕ) : ZMod m) := by
          apply eq_neg_of_add_eq_zero_left
          have hsum : ((K + 1) + d) + (K - d) = m := by omega
          exact_mod_cast (by rw [hsum]; exact ZMod.natCast_self m : ((((K + 1) + d) + (K - d) : ℕ) : ZMod m) = 0)
        simp only [hmod, sub_eq_add_neg]
      rw [hrev]
      have hsymm' : ∑ d ∈ Finset.range K, ∑ j : ZMod m, (g (j - ((K - d : ℕ) : ZMod m)) - g j) ^ 2 =
          ∑ d ∈ Finset.range K, ∑ j : ZMod m, (g (j + ((K - d : ℕ) : ZMod m)) - g j) ^ 2 :=
        Finset.sum_congr rfl fun d _ => hsymm _
      rw [hsymm']
      refine Finset.sum_nbij (fun d => K - 1 - d)
        (fun d hd => Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega))
        (fun a ha b hb hab => by
          dsimp only at hab
          have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
        (fun b hb => ⟨K - 1 - b, Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega),
          by dsimp only; have := Finset.mem_range.mp hb; omega⟩)
        (fun d hd => by
          have := Finset.mem_range.mp hd
          have heq : K - d = K - 1 - d + 1 := by omega
          rw [heq])
    rw [htop]
    have hbot : ∑ d ∈ Finset.range (K + 1), ∑ j : ZMod m, (g (j + (d : ZMod m)) - g j) ^ 2 =
        ∑ d ∈ Finset.range K, ∑ j : ZMod m, (g (j + ((d + 1 : ℕ) : ZMod m)) - g j) ^ 2 := by
      rw [Finset.sum_range_succ', hzero_term, add_zero]
    rw [← hbot]
    ring
  -- Step 3: Cauchy–Schwarz on each arc of length `d`: `∑_j (g(j + d) - g(j))^2 ≤ d^2 * ∑_e (g(e + 1) - g(e))^2`
  have harc : ∀ d : ℕ,
      ∑ j : ZMod m, (g (j + (d : ZMod m)) - g j) ^ 2 ≤
        (d : ℝ) ^ 2 * ∑ e : ZMod m, (g (e + 1) - g e) ^ 2 := by
    intro d
    have htele : ∀ j : ZMod m,
        g (j + (d : ZMod m)) - g j =
          ∑ r ∈ Finset.range d, (g (j + ((r + 1 : ℕ) : ZMod m)) - g (j + (r : ZMod m))) := by
      intro j
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Finset.sum_range_succ, ← ih]
        ring
    have hcs : ∀ j : ZMod m,
        (g (j + (d : ZMod m)) - g j) ^ 2 ≤
          (d : ℝ) * ∑ r ∈ Finset.range d, (g (j + ((r + 1 : ℕ) : ZMod m)) - g (j + (r : ZMod m))) ^ 2 := by
      intro j
      rw [htele j]
      have h := sq_sum_le_card_mul_sum_sq (Finset.range d)
        (fun r => g (j + ((r + 1 : ℕ) : ZMod m)) - g (j + (r : ZMod m)))
      simpa using h
    calc ∑ j : ZMod m, (g (j + (d : ZMod m)) - g j) ^ 2
        ≤ ∑ j : ZMod m, (d : ℝ) * ∑ r ∈ Finset.range d,
            (g (j + ((r + 1 : ℕ) : ZMod m)) - g (j + (r : ZMod m))) ^ 2 :=
          Finset.sum_le_sum fun j _ => hcs j
      _ = (d : ℝ) * ∑ r ∈ Finset.range d, ∑ j : ZMod m,
            (g (j + (r : ZMod m) + 1) - g (j + (r : ZMod m))) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
          push_cast; rw [add_assoc]
      _ = (d : ℝ) * ∑ _r ∈ Finset.range d, ∑ e : ZMod m, (g (e + 1) - g e) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          exact Equiv.sum_comp (Equiv.addRight (r : ZMod m)) (fun e => (g (e + 1) - g e) ^ 2)
      _ = (d : ℝ) ^ 2 * ∑ e : ZMod m, (g (e + 1) - g e) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  -- Step 4: sum over `d = 0..K` using `6 ∑ d^2 = K (K + 1) (2 K + 1) = m (m^2 - 1) / 4`
  have hsum_arc :
      ∑ d ∈ Finset.range (K + 1), ∑ j : ZMod m, (g (j + (d : ZMod m)) - g j) ^ 2 ≤
        (∑ d ∈ Finset.range (K + 1), (d : ℝ) ^ 2) * ∑ e : ZMod m, (g (e + 1) - g e) ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun d _ => harc d
  have hm_cast : (m : ℝ) = 2 * (K : ℝ) + 1 := by exact_mod_cast hmK
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm2_sub_pos : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    nlinarith
  have hsq_id : 24 * (∑ d ∈ Finset.range (K + 1), (d : ℝ) ^ 2) = (m : ℝ) * ((m : ℝ) ^ 2 - 1) := by
    have h6 := sum_range_sq_six K
    rw [hm_cast]
    nlinarith
  have hmain : (m : ℝ) * ∑ j : ZMod m, (g j) ^ 2 ≤
      ((m : ℝ) * ((m : ℝ) ^ 2 - 1) / 24) * ∑ e : ZMod m, (g (e + 1) - g e) ^ 2 := by
    have h1 : (m : ℝ) * ∑ j : ZMod m, (g j) ^ 2 =
        ∑ d ∈ Finset.range (K + 1), ∑ j : ZMod m, (g (j + (d : ZMod m)) - g j) ^ 2 := by
      linarith [hpair, hshift, hsplit]
    have h2 : ∑ d ∈ Finset.range (K + 1), (d : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) ^ 2 - 1) / 24 := by
      linarith [hsq_id]
    rw [h1, ← h2]
    exact hsum_arc
  rw [div_mul_eq_mul_div, div_le_iff₀ hm2_sub_pos]
  nlinarith

/-! ### 1.5 Generic Bijective-Mixture Commutator L² Contraction & Adjoint Duality -/

/-- Exact pair-variance identity for a finite probability distribution:
`(∑ p_i z_i^2) - (∑ p_i z_i)^2 = (1/2) ∑_i ∑_j p_i p_j (z_i - z_j)^2`. -/
private theorem prob_variance_eq_half_pair_sum {ι : Type*} [Fintype ι]
    (p z : ι → ℝ) (hp_sum : ∑ i : ι, p i = 1) :
    (∑ i : ι, p i * (z i) ^ 2) - (∑ i : ι, p i * z i) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, p i * p j * (z i - z j) ^ 2 := by
  have hexp : ∀ i j : ι,
      p i * p j * (z i - z j) ^ 2 =
        p i * (z i) ^ 2 * p j - 2 * (p i * z i) * (p j * z j) + p i * (p j * (z j) ^ 2) := by
    intro i j; ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ i : ι, ∑ j : ι, p i * (z i) ^ 2 * p j = ∑ i : ι, p i * (z i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, hp_sum, mul_one]
  have h2 : ∑ i : ι, ∑ j : ι, 2 * (p i * z i) * (p j * z j) =
      2 * (∑ i : ι, p i * z i) ^ 2 := by
    have : ∑ i : ι, ∑ j : ι, 2 * (p i * z i) * (p j * z j) =
        2 * (∑ i : ι, (p i * z i) * ∑ j : ι, p j * z j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, ← Finset.sum_mul, sq]
  have h3 : ∑ i : ι, ∑ j : ι, p i * (p j * (z j) ^ 2) = ∑ j : ι, p j * (z j) ^ 2 := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hp_sum, one_mul]
  rw [h1, h2, h3]
  ring

/-- Generic 2-branch commutator L² contraction for any convex mixture of bijections
`(K f)(x) = ∑_i p_i f(φ_i x)` on `ZMod m` (`m ≥ 3` odd) having two distinct branches
`a ≠ b` with pure-translation commutator `φ_b x = φ_a x + u` (`u : (ZMod m)ˣ`). -/
private theorem bijective_mixture_commutator_l2_contraction
    {m : ℕ} (hm3 : 3 ≤ m) (hodd : Odd m) [NeZero m]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : ι, p i = 1)
    (φ : ι → ZMod m → ZMod m) (hbij : ∀ i, Function.Bijective (φ i))
    (a b : ι) (hab : a ≠ b) (u : (ZMod m)ˣ)
    (hcomm : ∀ x : ZMod m, φ b x = φ a x + (u : ZMod m))
    {f : ZMod m → ℝ} (hf_mean : ∑ y : ZMod m, f y = 0) :
    ∑ x : ZMod m, (∑ i : ι, p i * f (φ i x)) ^ 2 ≤
      (1 - 24 * (p a * p b) / ((m : ℝ) ^ 2 - 1)) * ∑ y : ZMod m, (f y) ^ 2 := by
  -- Step 1: pointwise pair-variance drop `≥ p a * p b * (f (φ b x) - f (φ a x))^2`
  have hpt : ∀ x : ZMod m,
      (∑ i : ι, p i * f (φ i x)) ^ 2 ≤
        (∑ i : ι, p i * (f (φ i x)) ^ 2) - p a * p b * (f (φ b x) - f (φ a x)) ^ 2 := by
    intro x
    have hvar := prob_variance_eq_half_pair_sum p (fun i => f (φ i x)) hp_sum
    -- Isolate the two ordered pairs `(a, b)` and `(b, a)` in the double sum
    set g : ι × ι → ℝ := fun ij => p ij.1 * p ij.2 * (f (φ ij.1 x) - f (φ ij.2 x)) ^ 2
    have hgnn : ∀ ij : ι × ι, 0 ≤ g ij := fun ij =>
      mul_nonneg (mul_nonneg (hp_nn ij.1) (hp_nn ij.2)) (sq_nonneg _)
    have hpair_ge : 2 * (p a * p b * (f (φ b x) - f (φ a x)) ^ 2) ≤
        ∑ i : ι, ∑ j : ι, p i * p j * (f (φ i x) - f (φ j x)) ^ 2 := by
      have hprod : ∑ i : ι, ∑ j : ι, p i * p j * (f (φ i x) - f (φ j x)) ^ 2 =
          ∑ ij : ι × ι, g ij := (Fintype.sum_prod_type g).symm
      rw [hprod]
      have hsub : ({(a, b), (b, a)} : Finset (ι × ι)) ⊆ Finset.univ := Finset.subset_univ _
      have hne : (a, b) ≠ (b, a) := by intro h; exact hab (congrArg Prod.fst h)
      calc 2 * (p a * p b * (f (φ b x) - f (φ a x)) ^ 2)
          = g (a, b) + g (b, a) := by dsimp only [g]; ring
        _ = ∑ ij ∈ ({(a, b), (b, a)} : Finset (ι × ι)), g ij := by
            rw [Finset.sum_pair hne]
        _ ≤ ∑ ij : ι × ι, g ij := Finset.sum_le_sum_of_subset_of_nonneg hsub fun ij _ _ => hgnn ij
    linarith
  -- Step 2: sum over `x : ZMod m`, use bijectivity of each `φ i`, then apply `odd_cycle_poincare`
  have hsum_all : ∑ x : ZMod m, ∑ i : ι, p i * (f (φ i x)) ^ 2 = ∑ y : ZMod m, (f y) ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ i : ι, ∑ x : ZMod m, p i * (f (φ i x)) ^ 2
        = ∑ i : ι, p i * ∑ x : ZMod m, (f (φ i x)) ^ 2 :=
          Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ i : ι, p i * ∑ y : ZMod m, (f y) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by
            congr 1; exact Equiv.sum_comp (Equiv.ofBijective (φ i) (hbij i)) (fun y => (f y) ^ 2)
      _ = (∑ i : ι, p i) * ∑ y : ZMod m, (f y) ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = ∑ y : ZMod m, (f y) ^ 2 := by rw [hp_sum, one_mul]
  have hsum_comm : ∑ x : ZMod m, (f (φ b x) - f (φ a x)) ^ 2 =
      ∑ y : ZMod m, (f (y + (u : ZMod m)) - f y) ^ 2 := by
    simp only [hcomm]
    exact Equiv.sum_comp (Equiv.ofBijective (φ a) (hbij a)) (fun y => (f (y + (u : ZMod m)) - f y) ^ 2)
  have hpoinc := odd_cycle_poincare hm3 hodd u hf_mean
  have hsum_pt := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
  rw [Finset.sum_sub_distrib, hsum_all, ← Finset.mul_sum, hsum_comm] at hsum_pt
  have hmul_poinc := mul_le_mul_of_nonneg_left hpoinc (mul_nonneg (hp_nn a) (hp_nn b))
  have hrhs : (1 - 24 * (p a * p b) / ((m : ℝ) ^ 2 - 1)) * ∑ y : ZMod m, (f y) ^ 2 =
      ∑ y : ZMod m, (f y) ^ 2 - p a * p b * ((24 / ((m : ℝ) ^ 2 - 1)) * ∑ y : ZMod m, (f y) ^ 2) := by
    ring
  linarith

/-- Generic 1-step non-expansiveness in L² for any convex mixture of bijections. -/
private theorem bijective_mixture_l2_le {m : ℕ} [NeZero m]
    {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : ι, p i = 1)
    (φ : ι → ZMod m → ZMod m) (hbij : ∀ i, Function.Bijective (φ i))
    (f : ZMod m → ℝ) :
    ∑ x : ZMod m, (∑ i : ι, p i * f (φ i x)) ^ 2 ≤ ∑ y : ZMod m, (f y) ^ 2 := by
  have hpt : ∀ x : ZMod m,
      (∑ i : ι, p i * f (φ i x)) ^ 2 ≤ ∑ i : ι, p i * (f (φ i x)) ^ 2 := by
    intro x
    have hvar := prob_variance_eq_half_pair_sum p (fun i => f (φ i x)) hp_sum
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, p i * p j * (f (φ i x) - f (φ j x)) ^ 2 := by
      apply mul_nonneg (by norm_num)
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hp_nn i) (hp_nn j)) (sq_nonneg _)
    linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
  have htot : ∑ x : ZMod m, ∑ i : ι, p i * (f (φ i x)) ^ 2 = ∑ y : ZMod m, (f y) ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ i : ι, ∑ x : ZMod m, p i * (f (φ i x)) ^ 2
        = ∑ i : ι, p i * ∑ y : ZMod m, (f y) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by
            rw [← Finset.mul_sum]
            congr 1; exact Equiv.sum_comp (Equiv.ofBijective (φ i) (hbij i)) (fun y => (f y) ^ 2)
      _ = ∑ y : ZMod m, (f y) ^ 2 := by rw [← Finset.sum_mul, hp_sum, one_mul]
  linarith

/-- Elementary Cauchy–Schwarz duality: if `⟨A f, g⟩ = ⟨f, B g⟩` and `‖A f‖_2^2 ≤ C ‖f‖_2^2`
on `1^⊥` with `B (1^⊥) ⊆ 1^⊥` and `A (1^⊥) ⊆ 1^⊥`, then `‖B g‖_2^2 ≤ C ‖g‖_2^2` on `1^⊥`. -/
private theorem adjoint_l2_contraction_of_forward {m : ℕ} [NeZero m]
    (A B : (ZMod m → ℝ) → (ZMod m → ℝ)) (C : ℝ) (hC : 0 ≤ C)
    (hadj : ∀ f g : ZMod m → ℝ, ∑ x : ZMod m, A f x * g x = ∑ y : ZMod m, f y * B g y)
    (hB_mean : ∀ g : ZMod m → ℝ, ∑ y : ZMod m, g y = 0 → ∑ y : ZMod m, B g y = 0)
    (hA_bound : ∀ f : ZMod m → ℝ, ∑ y : ZMod m, f y = 0 →
      ∑ x : ZMod m, (A f x) ^ 2 ≤ C * ∑ y : ZMod m, (f y) ^ 2)
    {g : ZMod m → ℝ} (hg_mean : ∑ y : ZMod m, g y = 0) :
    ∑ y : ZMod m, (B g y) ^ 2 ≤ C * ∑ y : ZMod m, (g y) ^ 2 := by
  set nB := ∑ y : ZMod m, (B g y) ^ 2
  by_cases h0 : nB = 0
  · rw [h0]; exact mul_nonneg hC (Finset.sum_nonneg fun y _ => sq_nonneg (g y))
  · have hpos : 0 < nB := lt_of_le_of_ne (Finset.sum_nonneg fun y _ => sq_nonneg (B g y)) (Ne.symm h0)
    have hinner : nB = ∑ x : ZMod m, A (B g) x * g x := by
      have h := hadj (B g) g
      dsimp only [nB]
      rw [h]
      refine Finset.sum_congr rfl fun y _ => by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => A (B g) x) g
    have hAB := hA_bound (B g) (hB_mean g hg_mean)
    have hsq : nB ^ 2 ≤ (C * nB) * ∑ y : ZMod m, (g y) ^ 2 := by
      calc nB ^ 2 = (∑ x : ZMod m, A (B g) x * g x) ^ 2 := by rw [hinner]
        _ ≤ (∑ x : ZMod m, (A (B g) x) ^ 2) * ∑ y : ZMod m, (g y) ^ 2 := hcs
        _ ≤ (C * nB) * ∑ y : ZMod m, (g y) ^ 2 :=
          mul_le_mul_of_nonneg_right hAB (Finset.sum_nonneg fun y _ => sq_nonneg _)
    nlinarith

/-! ### 1.6 Universal 2-Step `4⁻¹` Commutator Spectral Gaps & TV Decay for `P_m` and `P_m^{syr}` -/

/-- **2-Step Compressed `4⁻¹` Pure-Translation Commutator**:
`modStep1 m (modStep0 m x) = modStep0 m (modStep1 m x) + (4 : ZMod m)⁻¹` for every `x : ZMod m`. -/
theorem modComp_twoStep_commutator {m : ℕ} (hm : Nat.Coprime m 6) (x : ZMod m) :
    modStep1 m (modStep0 m x) = modStep0 m (modStep1 m x) + (4 : ZMod m)⁻¹ := by
  have : NeZero m := neZero_of_coprime_six hm
  have h2 := two_mul_inv_zmod hm
  have ⟨_, _, h4sq⟩ := two_mul_inv_four_zmod hm
  unfold modStep0 modStep1
  rw [h4sq]
  have h1 : (2 : ZMod m)⁻¹ * (3 * ((2 : ZMod m)⁻¹ * x) + 1) =
      (2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹ * (3 * x + 2) := by
    calc (2 : ZMod m)⁻¹ * (3 * ((2 : ZMod m)⁻¹ * x) + 1)
        = (2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹ * (3 * x) + (2 : ZMod m)⁻¹ * 1 := by ring
      _ = (2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹ * (3 * x) +
            (2 : ZMod m)⁻¹ * ((2 : ZMod m) * (2 : ZMod m)⁻¹) := by rw [h2]
      _ = (2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹ * (3 * x + 2) := by ring
  rw [h1]
  ring

/-- **2-Step Syracuse `4⁻¹` Pure-Translation Commutator**:
`modSyrBranch m 1 (modSyrBranch m 2 x) = modSyrBranch m 2 (modSyrBranch m 1 x) + (4 : ZMod m)⁻¹`. -/
theorem modSyr_twoStep_commutator {m : ℕ} (hm : Nat.Coprime m 6) (x : ZMod m) :
    modSyrBranch m 1 (modSyrBranch m 2 x) =
      modSyrBranch m 2 (modSyrBranch m 1 x) + (4 : ZMod m)⁻¹ := by
  have : NeZero m := neZero_of_coprime_six hm
  have h2 := two_mul_inv_zmod hm
  have ⟨_, _, h4sq⟩ := two_mul_inv_four_zmod hm
  unfold modSyrBranch
  rw [h4sq]
  have h1 : (2 : ZMod m)⁻¹ ^ 1 * (3 * ((2 : ZMod m)⁻¹ ^ 2 * (3 * x + 1)) + 1) =
      (2 : ZMod m)⁻¹ ^ 3 * (9 * x + 7) := by
    have h22 : (2 : ZMod m)⁻¹ ^ 2 * (4 : ZMod m) = 1 := by
      calc (2 : ZMod m)⁻¹ ^ 2 * (4 : ZMod m)
          = ((2 : ZMod m) * (2 : ZMod m)⁻¹) * ((2 : ZMod m) * (2 : ZMod m)⁻¹) := by ring
        _ = 1 := by rw [h2, one_mul]
    calc (2 : ZMod m)⁻¹ ^ 1 * (3 * ((2 : ZMod m)⁻¹ ^ 2 * (3 * x + 1)) + 1)
        = (2 : ZMod m)⁻¹ ^ 3 * (9 * x + 3) + (2 : ZMod m)⁻¹ * 1 := by ring
      _ = (2 : ZMod m)⁻¹ ^ 3 * (9 * x + 3) + (2 : ZMod m)⁻¹ * ((2 : ZMod m)⁻¹ ^ 2 * 4) := by rw [h22]
      _ = (2 : ZMod m)⁻¹ ^ 3 * (9 * x + 7) := by ring
  have h2' : (2 : ZMod m)⁻¹ ^ 2 * (3 * ((2 : ZMod m)⁻¹ ^ 1 * (3 * x + 1)) + 1) =
      (2 : ZMod m)⁻¹ ^ 3 * (9 * x + 5) := by
    calc (2 : ZMod m)⁻¹ ^ 2 * (3 * ((2 : ZMod m)⁻¹ ^ 1 * (3 * x + 1)) + 1)
        = (2 : ZMod m)⁻¹ ^ 3 * (9 * x + 3) + (2 : ZMod m)⁻¹ ^ 2 * 1 := by ring
      _ = (2 : ZMod m)⁻¹ ^ 3 * (9 * x + 3) + (2 : ZMod m)⁻¹ ^ 2 * ((2 : ZMod m) * (2 : ZMod m)⁻¹) := by
            rw [h2]
      _ = (2 : ZMod m)⁻¹ ^ 3 * (9 * x + 5) := by ring
  rw [h1, h2']
  calc (2 : ZMod m)⁻¹ ^ 3 * (9 * x + 7)
      = (2 : ZMod m)⁻¹ ^ 3 * (9 * x + 5) + (2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹ * ((2 : ZMod m) * (2 : ZMod m)⁻¹) := by
          ring
    _ = (2 : ZMod m)⁻¹ ^ 3 * (9 * x + 5) + (2 : ZMod m)⁻¹ * (2 : ZMod m)⁻¹ := by rw [h2, mul_one]

/-- **Universal 2-Step L² Contraction for Compressed Collatz `P_m^2`**:
For EVERY `m ≥ 5` with `Nat.Coprime m 6` and EVERY mean-zero `f : ZMod m → ℝ`,
`‖P_m^2 f‖_2^2 ≤ (1 - 3 / (2 (m^2 - 1))) ‖f‖_2^2`. -/
theorem modCompMarkov_twoStep_l2_contraction {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6)
    [NeZero m] {f : ZMod m → ℝ} (hf_mean : ∑ y : ZMod m, f y = 0) :
    ∑ x : ZMod m, (modCompMarkov m (modCompMarkov m f) x) ^ 2 ≤
      (1 - 3 / (2 * ((m : ℝ) ^ 2 - 1))) * ∑ y : ZMod m, (f y) ^ 2 := by
  have hodd : Odd m := Nat.coprime_two_right.mp
    (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm6)
  have ⟨_, h4inv, _⟩ := two_mul_inv_four_zmod hm6
  let u4 : (ZMod m)ˣ := ⟨(4 : ZMod m)⁻¹, (4 : ZMod m), by rw [mul_comm]; exact h4inv, h4inv⟩
  let φ : Bool × Bool → ZMod m → ZMod m := fun bb x =>
    modStep m bb.2 (modStep m bb.1 x)
  have hP2 : ∀ x : ZMod m,
      modCompMarkov m (modCompMarkov m f) x = ∑ bb : Bool × Bool, (1 / 4 : ℝ) * f (φ bb x) := by
    intro x
    unfold modCompMarkov
    rw [Fintype.sum_prod_type]
    simp [φ, modStep]
    ring
  simp only [hP2]
  have hbound := bijective_mixture_commutator_l2_contraction (by omega) hodd
    (p := fun _ : Bool × Bool => (1 / 4 : ℝ))
    (fun _ => by norm_num) (by simp)
    φ (fun bb => (modStep_bijective hm6 bb.2).comp (modStep_bijective hm6 bb.1))
    (true, false) (false, true) (by decide) u4
    (fun x => by
      dsimp only [φ, u4]
      exact modComp_twoStep_commutator hm6 x)
    hf_mean
  have hm2_ne : ((m : ℝ) ^ 2 - 1) ≠ 0 := by
    have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
    nlinarith
  have hcoef : 1 - 24 * ((1 / 4 : ℝ) * (1 / 4 : ℝ)) / ((m : ℝ) ^ 2 - 1) =
      1 - 3 / (2 * ((m : ℝ) ^ 2 - 1)) := by field_simp; ring
  rwa [hcoef] at hbound

/-- **Universal 2-Step L² Contraction for Syracuse `(P_m^{syr})^2`**:
For EVERY `m ≥ 5` with `Nat.Coprime m 6` and EVERY mean-zero `f : ZMod m → ℝ`,
`‖(P_m^{syr})^2 f‖_2^2 ≤ (1 - 3 / (8 (m^2 - 1))) ‖f‖_2^2`. -/
theorem modSyrMarkov_twoStep_l2_contraction {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6)
    [NeZero m] {f : ZMod m → ℝ} (hf_mean : ∑ y : ZMod m, f y = 0) :
    ∑ x : ZMod m, (modSyrMarkov m (modSyrMarkov m f) x) ^ 2 ≤
      (1 - 3 / (8 * ((m : ℝ) ^ 2 - 1))) * ∑ y : ZMod m, (f y) ^ 2 := by
  have hodd : Odd m := Nat.coprime_two_right.mp
    (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm6)
  have hd3 : 3 ≤ modSyrPeriod m := modSyrPeriod_ge_three hm5 hm6
  have hd_pos : 0 < modSyrPeriod m := by omega
  have ⟨_, h4inv, _⟩ := two_mul_inv_four_zmod hm6
  let u4 : (ZMod m)ˣ := ⟨(4 : ZMod m)⁻¹, (4 : ZMod m), by rw [mul_comm]; exact h4inv, h4inv⟩
  set d := modSyrPeriod m
  let p : Fin d × Fin d → ℝ := fun rs => geomWeight d rs.1 * geomWeight d rs.2
  let φ : Fin d × Fin d → ZMod m → ZMod m := fun rs x =>
    modSyrBranch m (rs.2.val + 1) (modSyrBranch m (rs.1.val + 1) x)
  have hp_sum : ∑ rs : Fin d × Fin d, p rs = 1 := by
    rw [Fintype.sum_prod_type]
    calc ∑ r : Fin d, ∑ s : Fin d, geomWeight d r * geomWeight d s
        = ∑ r : Fin d, geomWeight d r * ∑ s : Fin d, geomWeight d s :=
          Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
      _ = 1 := by simp [sum_geomWeight hd_pos]
  have hP2 : ∀ x : ZMod m,
      modSyrMarkov m (modSyrMarkov m f) x = ∑ rs : Fin d × Fin d, p rs * f (φ rs x) := by
    intro x
    unfold modSyrMarkov
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by dsimp only [p, φ]; ring
  simp only [hP2]
  let idx0 : Fin d := ⟨0, by omega⟩
  let idx1 : Fin d := ⟨1, by omega⟩
  have hne : (idx0, idx1) ≠ (idx1, idx0) := by
    intro h
    have := congrArg (fun z : Fin d × Fin d => z.1.val) h
    simp [idx0, idx1] at this
  have hbound := bijective_mixture_commutator_l2_contraction (by omega) hodd
    p (fun rs => mul_nonneg (geomWeight_nonneg d rs.1) (geomWeight_nonneg d rs.2)) hp_sum
    φ (fun rs => (modSyrBranch_bijective hm6 (rs.2.val + 1)).comp (modSyrBranch_bijective hm6 (rs.1.val + 1)))
    (idx0, idx1) (idx1, idx0) hne u4
    (fun x => by
      dsimp only [φ, idx0, idx1, u4]
      exact modSyr_twoStep_commutator hm6 x)
    hf_mean
  -- Weight bound `p (idx0, idx1) * p (idx1, idx0) ≥ 1 / 64` (strictly `> 1 / 64`!)
  have hwt : (1 / 64 : ℝ) ≤ p (idx0, idx1) * p (idx1, idx0) := by
    have hden_pos : (0 : ℝ) < ((2 ^ d - 1 : ℕ) : ℝ) := by
      have : 1 < 2 ^ d := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.cast_pos.mpr (by omega)
    have hden_le : ((2 ^ d - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ d := by
      have : 2 ^ d - 1 ≤ 2 ^ d := Nat.sub_le _ _
      exact_mod_cast this
    have hw0 : (1 / 2 : ℝ) ≤ geomWeight d idx0 := by
      unfold geomWeight
      dsimp only [idx0]
      rw [div_le_div_iff₀ (by norm_num) hden_pos]
      have hpow : 2 * 2 ^ (d - 1 - 0) = 2 ^ d := by
        have h1 : d = (d - 1) + 1 := by omega
        conv_rhs => rw [h1, pow_succ, mul_comm]
        simp
      have hpowR : (2 : ℝ) * ((2 ^ (d - 1 - 0) : ℕ) : ℝ) = (2 : ℝ) ^ d := by exact_mod_cast hpow
      linarith
    have hw1 : (1 / 4 : ℝ) ≤ geomWeight d idx1 := by
      unfold geomWeight
      dsimp only [idx1]
      rw [div_le_div_iff₀ (by norm_num) hden_pos]
      have hpow : 4 * 2 ^ (d - 1 - 1) = 2 ^ d := by
        have h1 : d = (d - 2) + 2 := by omega
        conv_rhs => rw [h1, pow_add]
        have h2 : d - 1 - 1 = d - 2 := by omega
        rw [h2]; ring
      have hpowR : (4 : ℝ) * ((2 ^ (d - 1 - 1) : ℕ) : ℝ) = (2 : ℝ) ^ d := by exact_mod_cast hpow
      linarith
    have hp01 : (1 / 8 : ℝ) ≤ p (idx0, idx1) := by
      dsimp only [p]; nlinarith
    have hp10 : (1 / 8 : ℝ) ≤ p (idx1, idx0) := by
      dsimp only [p]; nlinarith
    nlinarith
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by
    have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
    nlinarith
  have hm2_ne : ((m : ℝ) ^ 2 - 1) ≠ 0 := ne_of_gt hm2_pos
  have hcoef_le : 1 - 24 * (p (idx0, idx1) * p (idx1, idx0)) / ((m : ℝ) ^ 2 - 1) ≤
      1 - 3 / (8 * ((m : ℝ) ^ 2 - 1)) := by
    have h1 : 3 / (8 * ((m : ℝ) ^ 2 - 1)) = 24 * (1 / 64 : ℝ) / ((m : ℝ) ^ 2 - 1) := by
      field_simp; ring
    rw [h1]
    have h2 : 24 * (1 / 64 : ℝ) / ((m : ℝ) ^ 2 - 1) ≤
        24 * (p (idx0, idx1) * p (idx1, idx0)) / ((m : ℝ) ^ 2 - 1) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hm2_pos)
      linarith
    linarith
  exact le_trans hbound (mul_le_mul_of_nonneg_right hcoef_le (Finset.sum_nonneg fun y _ => sq_nonneg _))

/-! ### 1.7 Adjoint Identities & Universal Exponential Total-Variation Decay -/

private theorem modCompMarkov_adj {m : ℕ} [NeZero m] (f g : ZMod m → ℝ) :
    ∑ x : ZMod m, modCompMarkov m f x * g x = ∑ y : ZMod m, f y * modCompPush m g y := by
  unfold modCompMarkov modCompPush
  have hl : ∑ x : ZMod m, ((1 / 2 : ℝ) * f (modStep0 m x) + (1 / 2 : ℝ) * f (modStep1 m x)) * g x =
      ∑ x : ZMod m, ∑ y : ZMod m,
        f y * (g x * ((if modStep0 m x = y then (1 / 2 : ℝ) else 0) +
          (if modStep1 m x = y then (1 / 2 : ℝ) else 0))) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    ring
  rw [hl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum]

private theorem modSyrMarkov_adj {m : ℕ} [NeZero m] (f g : ZMod m → ℝ) :
    ∑ x : ZMod m, modSyrMarkov m f x * g x = ∑ y : ZMod m, f y * modSyrPush m g y := by
  unfold modSyrMarkov modSyrPush
  have hl : ∑ x : ZMod m,
        (∑ r : Fin (modSyrPeriod m), geomWeight (modSyrPeriod m) r * f (modSyrBranch m (r.val + 1) x)) * g x =
      ∑ x : ZMod m, ∑ y : ZMod m,
        f y * (g x * ∑ r : Fin (modSyrPeriod m),
          if modSyrBranch m (r.val + 1) x = y then geomWeight (modSyrPeriod m) r else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    have hrhs : ∑ y : ZMod m,
        f y * (g x * ∑ r : Fin (modSyrPeriod m),
          if modSyrBranch m (r.val + 1) x = y then geomWeight (modSyrPeriod m) r else 0) =
        ∑ r : Fin (modSyrPeriod m), geomWeight (modSyrPeriod m) r * f (modSyrBranch m (r.val + 1) x) * g x := by
      have h1 : ∀ y : ZMod m,
          f y * (g x * ∑ r : Fin (modSyrPeriod m),
            if modSyrBranch m (r.val + 1) x = y then geomWeight (modSyrPeriod m) r else 0) =
          ∑ r : Fin (modSyrPeriod m),
            if modSyrBranch m (r.val + 1) x = y then
              geomWeight (modSyrPeriod m) r * f y * g x
            else 0 := by
        intro y
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> ring
      simp only [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => by simp
    exact hrhs.symm
  rw [hl, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum]

private theorem modCompPush_sum {m : ℕ} [NeZero m] (μ : ZMod m → ℝ) :
    ∑ y : ZMod m, modCompPush m μ y = ∑ x : ZMod m, μ x := by
  have h := modCompMarkov_adj (fun _ => (1 : ℝ)) μ
  have h1 : ∀ x : ZMod m, modCompMarkov m (fun _ => (1 : ℝ)) x = 1 := by
    intro x; unfold modCompMarkov; norm_num
  simpa [h1] using h.symm

private theorem modCompPush_unif {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m] :
    modCompPush m (modUnif m) = modUnif m := by
  funext y
  unfold modCompPush modUnif
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have h0 : ∑ x : ZMod m, (if modStep0 m x = y then (1 / 2 : ℝ) else 0) = 1 / 2 := by
    let e := Equiv.ofBijective (modStep0 m) (modStep0_bijective hm)
    have he : ∀ x, modStep0 m (e.symm x) = x := fun x => e.apply_symm_apply x
    rw [← Equiv.sum_comp e.symm (fun x => if modStep0 m x = y then (1 / 2 : ℝ) else 0)]
    simp [he]
  have h1 : ∑ x : ZMod m, (if modStep1 m x = y then (1 / 2 : ℝ) else 0) = 1 / 2 := by
    let e := Equiv.ofBijective (modStep1 m) (modStep1_bijective hm)
    have he : ∀ x, modStep1 m (e.symm x) = x := fun x => e.apply_symm_apply x
    rw [← Equiv.sum_comp e.symm (fun x => if modStep1 m x = y then (1 / 2 : ℝ) else 0)]
    simp [he]
  rw [h0, h1]
  ring

private theorem modSyrPush_sum {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m] (μ : ZMod m → ℝ) :
    ∑ y : ZMod m, modSyrPush m μ y = ∑ x : ZMod m, μ x := by
  have h := modSyrMarkov_adj (fun _ => (1 : ℝ)) μ
  have h1 : ∀ x : ZMod m, modSyrMarkov m (fun _ => (1 : ℝ)) x = 1 := by
    intro x; unfold modSyrMarkov; simp [sum_geomWeight (modSyrPeriod_pos hm)]
  simpa [h1] using h.symm

private theorem modSyrPush_unif {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m] :
    modSyrPush m (modUnif m) = modUnif m := by
  funext y
  unfold modSyrPush modUnif
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hr : ∀ r : Fin (modSyrPeriod m),
      ∑ x : ZMod m, (if modSyrBranch m (r.val + 1) x = y then geomWeight (modSyrPeriod m) r else 0) =
        geomWeight (modSyrPeriod m) r := by
    intro r
    let e := Equiv.ofBijective (modSyrBranch m (r.val + 1)) (modSyrBranch_bijective hm (r.val + 1))
    have he : ∀ x, modSyrBranch m (r.val + 1) (e.symm x) = x := fun x => e.apply_symm_apply x
    rw [← Equiv.sum_comp e.symm
      (fun x => if modSyrBranch m (r.val + 1) x = y then geomWeight (modSyrPeriod m) r else 0)]
    simp [he]
  simp only [hr, sum_geomWeight (modSyrPeriod_pos hm), mul_one]

private theorem modCompPush_sub {m : ℕ} [NeZero m] (μ ν : ZMod m → ℝ) :
    modCompPush m (fun x => μ x - ν x) = fun y => modCompPush m μ y - modCompPush m ν y := by
  funext y; unfold modCompPush; simp only [sub_mul, Finset.sum_sub_distrib]

private theorem modSyrPush_sub {m : ℕ} [NeZero m] (μ ν : ZMod m → ℝ) :
    modSyrPush m (fun x => μ x - ν x) = fun y => modSyrPush m μ y - modSyrPush m ν y := by
  funext y; unfold modSyrPush; simp only [sub_mul, Finset.sum_sub_distrib]

private theorem tv_le_sqrt_div_two_mul_l2 {m : ℕ} [NeZero m] (μ ν : ZMod m → ℝ) :
    modTV m μ ν ≤ (Real.sqrt (m : ℝ) / 2) * Real.sqrt (∑ y : ZMod m, (μ y - ν y) ^ 2) := by
  unfold modTV
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (ZMod m)) (fun y => |μ y - ν y|)
  simp only [Finset.card_univ, ZMod.card, sq_abs] at hcs
  have hsq : ∑ y : ZMod m, |μ y - ν y| ≤
      Real.sqrt (m : ℝ) * Real.sqrt (∑ y : ZMod m, (μ y - ν y) ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg m)]
    have hnn : 0 ≤ ∑ y : ZMod m, |μ y - ν y| := Finset.sum_nonneg fun y _ => abs_nonneg _
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hcs
  linarith

private theorem l2_decay_from_twoStep {m : ℕ} [NeZero m]
    (T : (ZMod m → ℝ) → (ZMod m → ℝ)) (γ : ℝ) (hγ1 : γ ≤ 1)
    (hT_mean : ∀ g, ∑ y : ZMod m, g y = 0 → ∑ y : ZMod m, T g y = 0)
    (hT1 : ∀ g, ∑ y : ZMod m, (T g y) ^ 2 ≤ ∑ y : ZMod m, (g y) ^ 2)
    (hT2 : ∀ g, ∑ y : ZMod m, g y = 0 →
      ∑ y : ZMod m, (T (T g) y) ^ 2 ≤ (1 - γ) * ∑ y : ZMod m, (g y) ^ 2)
    {g : ZMod m → ℝ} (hg_mean : ∑ y : ZMod m, g y = 0) :
    ∀ k : ℕ, ∑ y : ZMod m, ((T^[k]) g y) ^ 2 ≤ (1 - γ) ^ (k / 2) * ∑ y : ZMod m, (g y) ^ 2 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 =>
      simpa using hT1 g
    | k' + 2 =>
      have hmean_k' : ∑ y : ZMod m, (T^[k']) g y = 0 := by
        clear ih
        induction k' with
        | zero => exact hg_mean
        | succ j ihj =>
          rw [Function.iterate_succ_apply']
          exact hT_mean _ ihj
      have hstep : (T^[k' + 2]) g = T (T ((T^[k']) g)) := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [hstep]
      have h2 := hT2 ((T^[k']) g) hmean_k'
      have hik := ih k' (by omega)
      have hdiv : (k' + 2) / 2 = k' / 2 + 1 := by omega
      rw [hdiv, pow_succ', mul_assoc]
      exact le_trans h2 (mul_le_mul_of_nonneg_left hik (by linarith))

private theorem sqrt_one_sub_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Real.sqrt (1 - γ) ≤ 1 - γ / 2 := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

private theorem sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih]

/-- **Universal Quantitative Exponential Mixing for Compressed Collatz `P_m` (`modCompMarkov_tv_exp_decay`)**:
For EVERY `m ≥ 5` with `Nat.Coprime m 6`, EVERY starting residue `r : ZMod m`, and EVERY `k : ℕ`:
`modTV m (modCompDist m k r) (modUnif m) ≤ (√m / 2) * (1 - 3 / (4 * (m^2 - 1))) ^ (k / 2)`. -/
theorem modCompMarkov_tv_exp_decay {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    (r : ZMod m) (k : ℕ) :
    modTV m (modCompDist m k r) (modUnif m) ≤
      (Real.sqrt (m : ℝ) / 2) * (1 - 3 / (4 * ((m : ℝ) ^ 2 - 1))) ^ (k / 2) := by
  set γ : ℝ := 3 / (2 * ((m : ℝ) ^ 2 - 1))
  have hm2 : (24 : ℝ) ≤ (m : ℝ) ^ 2 - 1 := by
    have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
    nlinarith
  have hm2_ne : ((m : ℝ) ^ 2 - 1) ≠ 0 := by linarith
  have hγ0 : 0 ≤ γ := by dsimp only [γ]; positivity
  have hγ1 : γ ≤ 1 := by dsimp only [γ]; rw [div_le_one (by linarith)]; linarith
  have hT_mean : ∀ g : ZMod m → ℝ, ∑ y : ZMod m, g y = 0 → ∑ y : ZMod m, modCompPush m g y = 0 := by
    intro g hg; rw [modCompPush_sum, hg]
  have hT1 : ∀ g : ZMod m → ℝ, ∑ y : ZMod m, (modCompPush m g y) ^ 2 ≤ ∑ y : ZMod m, (g y) ^ 2 := by
    intro g
    -- Use adjoint duality on ALL `g` via 1-step L² non-expansiveness of `modCompMarkov`
    set nB := ∑ y : ZMod m, (modCompPush m g y) ^ 2
    by_cases h0 : nB = 0
    · rw [h0]; exact Finset.sum_nonneg fun y _ => sq_nonneg _
    · have hpos : 0 < nB := lt_of_le_of_ne (Finset.sum_nonneg fun y _ => sq_nonneg _) (Ne.symm h0)
      have hinner : nB = ∑ x : ZMod m, modCompMarkov m (modCompPush m g) x * g x := by
        rw [modCompMarkov_adj]
        refine Finset.sum_congr rfl fun y _ => by ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => modCompMarkov m (modCompPush m g) x) g
      have hA1 : ∑ x : ZMod m, (modCompMarkov m (modCompPush m g) x) ^ 2 ≤ nB := by
        have hP : ∀ x, modCompMarkov m (modCompPush m g) x =
            ∑ b : Bool, (1 / 2 : ℝ) * modCompPush m g (modStep m b x) := by
          intro x; unfold modCompMarkov; simp [modStep]; ring
        simp only [hP]
        exact bijective_mixture_l2_le (fun _ : Bool => (1 / 2 : ℝ))
          (fun _ => by norm_num) (by simp)
          (fun b => modStep m b) (fun b => modStep_bijective hm6 b) (modCompPush m g)
      have hsq : nB ^ 2 ≤ nB * ∑ y : ZMod m, (g y) ^ 2 := by
        calc nB ^ 2 = (∑ x : ZMod m, modCompMarkov m (modCompPush m g) x * g x) ^ 2 := by rw [hinner]
          _ ≤ (∑ x : ZMod m, (modCompMarkov m (modCompPush m g) x) ^ 2) * ∑ y : ZMod m, (g y) ^ 2 := hcs
          _ ≤ nB * ∑ y : ZMod m, (g y) ^ 2 :=
            mul_le_mul_of_nonneg_right hA1 (Finset.sum_nonneg fun y _ => sq_nonneg _)
      nlinarith
  have hT2 : ∀ g : ZMod m → ℝ, ∑ y : ZMod m, g y = 0 →
      ∑ y : ZMod m, (modCompPush m (modCompPush m g) y) ^ 2 ≤ (1 - γ) * ∑ y : ZMod m, (g y) ^ 2 := by
    intro g hg
    exact adjoint_l2_contraction_of_forward
      (fun f => modCompMarkov m (modCompMarkov m f))
      (fun h => modCompPush m (modCompPush m h))
      (1 - γ) (by linarith)
      (fun f h => by rw [modCompMarkov_adj, modCompMarkov_adj])
      (fun h hh => hT_mean _ (hT_mean _ hh))
      (fun f hf => modCompMarkov_twoStep_l2_contraction hm5 hm6 hf)
      hg
  -- Represent `modCompDist m k r - modUnif m = (modCompPush m)^[k] (δ_r - modUnif m)`
  set g0 : ZMod m → ℝ := fun y => modCompDist m 0 r y - modUnif m y
  have hg_iter : ∀ j : ℕ, (fun y => modCompDist m j r y - modUnif m y) = (modCompPush m)^[j] g0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ← ih]
      change (fun y => modCompPush m (modCompDist m j r) y - modUnif m y) =
        modCompPush m (fun y => modCompDist m j r y - modUnif m y)
      rw [modCompPush_sub, modCompPush_unif hm6]
  have hg0_mean : ∑ y : ZMod m, g0 y = 0 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [g0, modCompDist, modUnif, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp; ring
  have hg0_l2 : ∑ y : ZMod m, (g0 y) ^ 2 ≤ 1 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp : ∀ y : ZMod m,
        (g0 y) ^ 2 = (if r = y then (1 : ℝ) else 0) - 2 / (m : ℝ) * (if r = y then (1 : ℝ) else 0) +
          (1 / (m : ℝ)) ^ 2 := by
      intro y; dsimp only [g0, modCompDist, modUnif]; split_ifs <;> ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    have hval : 1 - 2 / (m : ℝ) * 1 + (m : ℝ) * (1 / (m : ℝ)) ^ 2 = 1 - 1 / (m : ℝ) := by
      field_simp; ring
    rw [hval]
    have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    linarith
  have hl2_k : ∑ y : ZMod m, (modCompDist m k r y - modUnif m y) ^ 2 ≤ (1 - γ) ^ (k / 2) := by
    have heq := congrFun (hg_iter k)
    simp only [heq]
    calc ∑ y : ZMod m, ((modCompPush m)^[k] g0 y) ^ 2
        ≤ (1 - γ) ^ (k / 2) * ∑ y : ZMod m, (g0 y) ^ 2 :=
          l2_decay_from_twoStep (modCompPush m) γ hγ1 hT_mean hT1 hT2 hg0_mean k
      _ ≤ (1 - γ) ^ (k / 2) * 1 := mul_le_mul_of_nonneg_left hg0_l2 (pow_nonneg (by linarith) _)
      _ = (1 - γ) ^ (k / 2) := mul_one _
  have hsqrt : Real.sqrt (∑ y : ZMod m, (modCompDist m k r y - modUnif m y) ^ 2) ≤
      (1 - 3 / (4 * ((m : ℝ) ^ 2 - 1))) ^ (k / 2) := by
    calc Real.sqrt (∑ y : ZMod m, (modCompDist m k r y - modUnif m y) ^ 2)
        ≤ Real.sqrt ((1 - γ) ^ (k / 2)) := Real.sqrt_le_sqrt hl2_k
      _ = (Real.sqrt (1 - γ)) ^ (k / 2) := sqrt_pow_eq (by linarith) (k / 2)
      _ ≤ (1 - γ / 2) ^ (k / 2) := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_one_sub_le hγ0 hγ1) _
      _ = (1 - 3 / (4 * ((m : ℝ) ^ 2 - 1))) ^ (k / 2) := by dsimp only [γ]; congr 1; field_simp; ring
  exact le_trans (tv_le_sqrt_div_two_mul_l2 _ _) (mul_le_mul_of_nonneg_left hsqrt (by positivity))

/-- **Universal Quantitative Exponential Mixing for Syracuse `P_m^{syr}` (`modSyrMarkov_tv_exp_decay`)**:
For EVERY `m ≥ 5` with `Nat.Coprime m 6`, EVERY starting residue `r : ZMod m`, and EVERY `k : ℕ`:
`modTV m (modSyrDist m k r) (modUnif m) ≤ (√m / 2) * (1 - 3 / (16 * (m^2 - 1))) ^ (k / 2)`. -/
theorem modSyrMarkov_tv_exp_decay {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6) [NeZero m]
    (r : ZMod m) (k : ℕ) :
    modTV m (modSyrDist m k r) (modUnif m) ≤
      (Real.sqrt (m : ℝ) / 2) * (1 - 3 / (16 * ((m : ℝ) ^ 2 - 1))) ^ (k / 2) := by
  set γ : ℝ := 3 / (8 * ((m : ℝ) ^ 2 - 1))
  have hm2 : (24 : ℝ) ≤ (m : ℝ) ^ 2 - 1 := by
    have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
    nlinarith
  have hm2_ne : ((m : ℝ) ^ 2 - 1) ≠ 0 := by linarith
  have hγ0 : 0 ≤ γ := by dsimp only [γ]; positivity
  have hγ1 : γ ≤ 1 := by dsimp only [γ]; rw [div_le_one (by linarith)]; linarith
  have hT_mean : ∀ g : ZMod m → ℝ, ∑ y : ZMod m, g y = 0 → ∑ y : ZMod m, modSyrPush m g y = 0 := by
    intro g hg; rw [modSyrPush_sum hm6, hg]
  have hT1 : ∀ g : ZMod m → ℝ, ∑ y : ZMod m, (modSyrPush m g y) ^ 2 ≤ ∑ y : ZMod m, (g y) ^ 2 := by
    intro g
    set nB := ∑ y : ZMod m, (modSyrPush m g y) ^ 2
    by_cases h0 : nB = 0
    · rw [h0]; exact Finset.sum_nonneg fun y _ => sq_nonneg _
    · have hpos : 0 < nB := lt_of_le_of_ne (Finset.sum_nonneg fun y _ => sq_nonneg _) (Ne.symm h0)
      have hinner : nB = ∑ x : ZMod m, modSyrMarkov m (modSyrPush m g) x * g x := by
        rw [modSyrMarkov_adj]
        refine Finset.sum_congr rfl fun y _ => by ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => modSyrMarkov m (modSyrPush m g) x) g
      have hA1 : ∑ x : ZMod m, (modSyrMarkov m (modSyrPush m g) x) ^ 2 ≤ nB :=
        bijective_mixture_l2_le (geomWeight (modSyrPeriod m))
          (geomWeight_nonneg _) (sum_geomWeight (modSyrPeriod_pos hm6))
          (fun idx => modSyrBranch m (idx.val + 1))
          (fun idx => modSyrBranch_bijective hm6 (idx.val + 1)) (modSyrPush m g)
      have hsq : nB ^ 2 ≤ nB * ∑ y : ZMod m, (g y) ^ 2 := by
        calc nB ^ 2 = (∑ x : ZMod m, modSyrMarkov m (modSyrPush m g) x * g x) ^ 2 := by rw [hinner]
          _ ≤ (∑ x : ZMod m, (modSyrMarkov m (modSyrPush m g) x) ^ 2) * ∑ y : ZMod m, (g y) ^ 2 := hcs
          _ ≤ nB * ∑ y : ZMod m, (g y) ^ 2 :=
            mul_le_mul_of_nonneg_right hA1 (Finset.sum_nonneg fun y _ => sq_nonneg _)
      nlinarith
  have hT2 : ∀ g : ZMod m → ℝ, ∑ y : ZMod m, g y = 0 →
      ∑ y : ZMod m, (modSyrPush m (modSyrPush m g) y) ^ 2 ≤ (1 - γ) * ∑ y : ZMod m, (g y) ^ 2 := by
    intro g hg
    exact adjoint_l2_contraction_of_forward
      (fun f => modSyrMarkov m (modSyrMarkov m f))
      (fun h => modSyrPush m (modSyrPush m h))
      (1 - γ) (by linarith)
      (fun f h => by rw [modSyrMarkov_adj, modSyrMarkov_adj])
      (fun h hh => hT_mean _ (hT_mean _ hh))
      (fun f hf => modSyrMarkov_twoStep_l2_contraction hm5 hm6 hf)
      hg
  set g0 : ZMod m → ℝ := fun y => modSyrDist m 0 r y - modUnif m y
  have hg_iter : ∀ j : ℕ, (fun y => modSyrDist m j r y - modUnif m y) = (modSyrPush m)^[j] g0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ← ih]
      change (fun y => modSyrPush m (modSyrDist m j r) y - modUnif m y) =
        modSyrPush m (fun y => modSyrDist m j r y - modUnif m y)
      rw [modSyrPush_sub, modSyrPush_unif hm6]
  have hg0_mean : ∑ y : ZMod m, g0 y = 0 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [g0, modSyrDist, modUnif, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp; ring
  have hg0_l2 : ∑ y : ZMod m, (g0 y) ^ 2 ≤ 1 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp : ∀ y : ZMod m,
        (g0 y) ^ 2 = (if r = y then (1 : ℝ) else 0) - 2 / (m : ℝ) * (if r = y then (1 : ℝ) else 0) +
          (1 / (m : ℝ)) ^ 2 := by
      intro y; dsimp only [g0, modSyrDist, modUnif]; split_ifs <;> ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    have hval : 1 - 2 / (m : ℝ) * 1 + (m : ℝ) * (1 / (m : ℝ)) ^ 2 = 1 - 1 / (m : ℝ) := by
      field_simp; ring
    rw [hval]
    have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    linarith
  have hl2_k : ∑ y : ZMod m, (modSyrDist m k r y - modUnif m y) ^ 2 ≤ (1 - γ) ^ (k / 2) := by
    have heq := congrFun (hg_iter k)
    simp only [heq]
    calc ∑ y : ZMod m, ((modSyrPush m)^[k] g0 y) ^ 2
        ≤ (1 - γ) ^ (k / 2) * ∑ y : ZMod m, (g0 y) ^ 2 :=
          l2_decay_from_twoStep (modSyrPush m) γ hγ1 hT_mean hT1 hT2 hg0_mean k
      _ ≤ (1 - γ) ^ (k / 2) * 1 := mul_le_mul_of_nonneg_left hg0_l2 (pow_nonneg (by linarith) _)
      _ = (1 - γ) ^ (k / 2) := mul_one _
  have hsqrt : Real.sqrt (∑ y : ZMod m, (modSyrDist m k r y - modUnif m y) ^ 2) ≤
      (1 - 3 / (16 * ((m : ℝ) ^ 2 - 1))) ^ (k / 2) := by
    calc Real.sqrt (∑ y : ZMod m, (modSyrDist m k r y - modUnif m y) ^ 2)
        ≤ Real.sqrt ((1 - γ) ^ (k / 2)) := Real.sqrt_le_sqrt hl2_k
      _ = (Real.sqrt (1 - γ)) ^ (k / 2) := sqrt_pow_eq (by linarith) (k / 2)
      _ ≤ (1 - γ / 2) ^ (k / 2) := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_one_sub_le hγ0 hγ1) _
      _ = (1 - 3 / (16 * ((m : ℝ) ^ 2 - 1))) ^ (k / 2) := by dsimp only [γ]; congr 1; field_simp; ring
  exact le_trans (tv_le_sqrt_div_two_mul_l2 _ _) (mul_le_mul_of_nonneg_left hsqrt (by positivity))

end PoincareAndTwoStepSpectralGap

/-! ## §2. Exact Full-Period Identity & Unconditional Modular Equidistribution (`T^k` & `S^k`) -/

section FullPeriodAndEquidistribution

/-! ### 2.1 Exact Full-Period Identity & Fixed-Residue Mixing (`Nat.Coprime m 6`) -/

/-- One-step congruence: `(compStep n : ZMod m) = modStep m (decide (n % 2 = 1)) (n : ZMod m)`
whenever `Nat.Coprime m 6`. -/
theorem compStep_mod_eq_modStep {m : ℕ} (hm : Nat.Coprime m 6) (n : ℕ) :
    (compStep n : ZMod m) = modStep m (decide (n % 2 = 1)) (n : ZMod m) := by
  have : NeZero m := neZero_of_coprime_six hm
  have h2 := two_mul_inv_zmod hm
  by_cases hpar : n % 2 = 0
  · have hdec : decide (n % 2 = 1) = false := by simp [hpar]
    rw [hdec, compStep_even hpar]
    unfold modStep modStep0
    have hmul : ((2 * (n / 2) : ℕ) : ZMod m) = (n : ZMod m) := by
      congr 1; omega
    calc ((n / 2 : ℕ) : ZMod m)
        = (2 : ZMod m)⁻¹ * ((2 : ZMod m) * ((n / 2 : ℕ) : ZMod m)) := by
          rw [← mul_assoc, mul_comm (2 : ZMod m)⁻¹, h2, one_mul]
      _ = (2 : ZMod m)⁻¹ * ((2 * (n / 2) : ℕ) : ZMod m) := by push_cast; rfl
      _ = (2 : ZMod m)⁻¹ * (n : ZMod m) := by rw [hmul]
  · have hodd : n % 2 = 1 := by omega
    have hdec : decide (n % 2 = 1) = true := by simp [hodd]
    rw [hdec, compStep_odd hodd]
    unfold modStep modStep1
    have hmul : ((2 * ((3 * n + 1) / 2) : ℕ) : ZMod m) = ((3 * n + 1 : ℕ) : ZMod m) := by
      congr 1; omega
    calc (((3 * n + 1) / 2 : ℕ) : ZMod m)
        = (2 : ZMod m)⁻¹ * ((2 : ZMod m) * (((3 * n + 1) / 2 : ℕ) : ZMod m)) := by
          rw [← mul_assoc, mul_comm (2 : ZMod m)⁻¹, h2, one_mul]
      _ = (2 : ZMod m)⁻¹ * ((2 * ((3 * n + 1) / 2) : ℕ) : ZMod m) := by push_cast; rfl
      _ = (2 : ZMod m)⁻¹ * ((3 * n + 1 : ℕ) : ZMod m) := by rw [hmul]
      _ = (2 : ZMod m)⁻¹ * (3 * (n : ZMod m) + 1) := by push_cast; ring

/-- Exact `k`-step congruence: `(compIter k n : ZMod m) = modWordIter m (compParityVec k n) (n : ZMod m)`
whenever `Nat.Coprime m 6`. -/
theorem compIter_mod_eq_modWordIter {m : ℕ} (hm : Nat.Coprime m 6) (k n : ℕ) :
    (compIter k n : ZMod m) = modWordIter m (compParityVec k n) (n : ZMod m) := by
  induction k generalizing n with
  | zero => simp [compIter_zero, modWordIter_zero]
  | succ k ih =>
    rw [compIter_succ, ih (compStep n), modWordIter_succ]
    have htail : (fun i : Fin k => compParityVec (k + 1) n i.succ) = compParityVec k (compStep n) := by
      funext i
      unfold compParityVec
      simp [compIter_succ]
    have hhead : compParityVec (k + 1) n 0 = decide (n % 2 = 1) := rfl
    rw [htail, hhead, ← compStep_mod_eq_modStep hm n]

private theorem modCompPush_add {m : ℕ} [NeZero m] (μ ν : ZMod m → ℝ) :
    modCompPush m (fun x => μ x + ν x) = fun y => modCompPush m μ y + modCompPush m ν y := by
  funext y; unfold modCompPush; simp only [add_mul, Finset.sum_add_distrib]

private theorem modCompPush_smul {m : ℕ} [NeZero m] (c : ℝ) (μ : ZMod m → ℝ) :
    modCompPush m (fun x => c * μ x) = fun y => c * modCompPush m μ y := by
  funext y; unfold modCompPush; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Forward Chapman–Kolmogorov recursion for `modCompDist`:
`modCompDist m (k + 1) r a = (1/2) modCompDist m k (modStep0 m r) a + (1/2) modCompDist m k (modStep1 m r) a`. -/
theorem modCompDist_succ_left (m : ℕ) [NeZero m] (k : ℕ) (r a : ZMod m) :
    modCompDist m (k + 1) r a =
      (1 / 2 : ℝ) * modCompDist m k (modStep0 m r) a +
      (1 / 2 : ℝ) * modCompDist m k (modStep1 m r) a := by
  induction k generalizing a with
  | zero =>
    simp only [modCompDist, modCompPush, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    split_ifs <;> ring
  | succ k ih =>
    change modCompPush m (modCompDist m (k + 1) r) a = _
    have hfun : modCompDist m (k + 1) r = fun x =>
        (1 / 2 : ℝ) * modCompDist m k (modStep0 m r) x +
        (1 / 2 : ℝ) * modCompDist m k (modStep1 m r) x := funext ih
    rw [hfun, modCompPush_add, modCompPush_smul, modCompPush_smul]
    rfl

/-- Exact word-count representation of `modCompDist`:
`modCompDist m k r a = #{w : Fin k → Bool | modWordIter m w r = a} / 2^k`. -/
theorem modCompDist_eq_word_count (m : ℕ) [NeZero m] (k : ℕ) (r a : ZMod m) :
    modCompDist m k r a =
      (((Finset.univ : Finset (Fin k → Bool)).filter (fun w => modWordIter m w r = a)).card : ℝ) /
        (2 : ℝ) ^ k := by
  induction k generalizing r with
  | zero =>
    have hcard : ((Finset.univ : Finset (Fin 0 → Bool)).filter (fun w => modWordIter m w r = a)).card =
        if r = a then 1 else 0 := by
      by_cases hra : r = a
      · simp [hra, modWordIter_zero]
      · simp [hra, modWordIter_zero]
    rw [hcard]
    simp [modCompDist]
  | succ k ih =>
    rw [modCompDist_succ_left, ih (modStep0 m r), ih (modStep1 m r)]
    -- Partition `Fin (k + 1) → Bool` by `w 0 = false` vs `w 0 = true` via `Fin.cons`
    let S := (Finset.univ : Finset (Fin (k + 1) → Bool)).filter (fun w => modWordIter m w r = a)
    let S0 := (Finset.univ : Finset (Fin k → Bool)).filter (fun w => modWordIter m w (modStep0 m r) = a)
    let S1 := (Finset.univ : Finset (Fin k → Bool)).filter (fun w => modWordIter m w (modStep1 m r) = a)
    have hcard_split : S.card = S0.card + S1.card := by
      have hpart : S = (S.filter (fun w => w 0 = false)) ∪ (S.filter (fun w => w 0 = true)) := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hw; cases h : w 0 <;> simp [hw]
        · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
      have hdisj : Disjoint (S.filter (fun w => w 0 = false)) (S.filter (fun w => w 0 = true)) := by
        rw [Finset.disjoint_left]; intro w h0 h1
        have h0' := (Finset.mem_filter.mp h0).2
        have h1' := (Finset.mem_filter.mp h1).2
        rw [h0'] at h1'; exact Bool.false_ne_true h1'
      have hc0 : (S.filter (fun w => w 0 = false)).card = S0.card := by
        refine Finset.card_nbij (fun w => fun i : Fin k => w i.succ) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_coe, S, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          have hiter := hw.1
          rw [modWordIter_succ, hw.2] at hiter
          exact hiter
        · intro w₁ hw₁ w₂ hw₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
          funext i
          refine Fin.cases (hw₁.2.trans hw₂.2.symm) (fun j => congrFun heq j) i
        · intro v hv
          simp only [Finset.mem_coe, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          refine ⟨Fin.cons false v, ?_, ?_⟩
          · simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_zero]
            refine ⟨?_, trivial⟩
            rw [modWordIter_succ, Fin.cons_zero]
            simpa [modStep] using hv
          · funext j; simp
      have hc1 : (S.filter (fun w => w 0 = true)).card = S1.card := by
        refine Finset.card_nbij (fun w => fun i : Fin k => w i.succ) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_coe, S, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          have hiter := hw.1
          rw [modWordIter_succ, hw.2] at hiter
          exact hiter
        · intro w₁ hw₁ w₂ hw₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
          funext i
          refine Fin.cases (hw₁.2.trans hw₂.2.symm) (fun j => congrFun heq j) i
        · intro v hv
          simp only [Finset.mem_coe, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          refine ⟨Fin.cons true v, ?_, ?_⟩
          · simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.cons_zero]
            refine ⟨?_, trivial⟩
            rw [modWordIter_succ, Fin.cons_zero]
            simpa [modStep] using hv
          · funext j; simp
      rw [hpart, Finset.card_union_of_disjoint hdisj, hc0, hc1]
    have hcardR : (S.card : ℝ) = (S0.card : ℝ) + (S1.card : ℝ) := by exact_mod_cast hcard_split
    change _ = (S.card : ℝ) / (2 : ℝ) ^ (k + 1)
    rw [hcardR, pow_succ]
    ring

/-- **Exact Full-Period Identity (`compIter_mod_full_period_eq_markov`)**:
For EVERY `m` with `Nat.Coprime m 6`, EVERY `k : ℕ`, EVERY basepoint `L : ℕ`, and EVERY target
`a : ZMod m`, the empirical distribution of `compIter k (L + t * m) mod m` over one full `2^k`
parity period `t ∈ Finset.range (2^k)` equals the EXACT Markov distribution
`modCompDist m k (L : ZMod m) a` (with ZERO error!). -/
theorem compIter_mod_full_period_eq_markov {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (k L : ℕ) (a : ZMod m) :
    (((Finset.range (2 ^ k)).filter (fun t => (compIter k (L + t * m) : ZMod m) = a)).card : ℝ) /
      (2 : ℝ) ^ k = modCompDist m k (L : ZMod m) a := by
  rw [modCompDist_eq_word_count]
  congr 1
  norm_cast
  -- Bijection `t ∈ range (2^k) ↦ compParityVec k (L + t * m) ∈ (Fin k → Bool)`
  have hodd : Odd m := Nat.coprime_two_right.mp
    (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm)
  have hcop2k : Nat.Coprime m (2 ^ k) :=
    Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr hodd)
  have hbij_mod : Function.Bijective (fun t : Fin (2 ^ k) =>
      (⟨(L + t.val * m) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ : Fin (2 ^ k))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro t₁ t₂ hEq
    have hmod : (L + t₁.val * m) % 2 ^ k = (L + t₂.val * m) % 2 ^ k := congrArg Fin.val hEq
    have hmodeq : L + t₁.val * m ≡ L + t₂.val * m [MOD 2 ^ k] := hmod
    have hsub : t₁.val * m ≡ t₂.val * m [MOD 2 ^ k] := Nat.ModEq.add_left_cancel' L hmodeq
    have hcancel : t₁.val ≡ t₂.val [MOD 2 ^ k] := Nat.ModEq.cancel_right_of_coprime hcop2k.symm hsub
    have hlt1 : t₁.val < 2 ^ k := t₁.isLt
    have hlt2 : t₂.val < 2 ^ k := t₂.isLt
    have hval : t₁.val = t₂.val := by
      have := hcancel
      unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at this
    exact Fin.ext hval
  have hbij_vec : Function.Bijective (fun t : Fin (2 ^ k) => compParityVec k (L + t.val * m)) := by
    have hcomp : (fun t : Fin (2 ^ k) => compParityVec k (L + t.val * m)) =
        (fun r : Fin (2 ^ k) => compParityVec k r.val) ∘
          (fun t : Fin (2 ^ k) => ⟨(L + t.val * m) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩) := by
      funext t; exact (compParityVec_mod k (L + t.val * m)).symm
    rw [hcomp]
    exact (compParityVec_bijective k).comp hbij_mod
  have hbase : ∀ t : ℕ, ((L + t * m : ℕ) : ZMod m) = (L : ZMod m) := by
    intro t; push_cast; simp
  refine Finset.card_nbij (fun t => compParityVec k (L + t * m)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at ht ⊢
    rw [← hbase t, ← compIter_mod_eq_modWordIter hm k (L + t * m)]
    exact ht.2
  · intro t₁ ht₁ t₂ ht₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
    have hfin := hbij_vec.1 (a₁ := ⟨t₁, ht₁.1⟩) (a₂ := ⟨t₂, ht₂.1⟩) hEq
    exact congrArg Fin.val hfin
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hbij_vec.2 w with ⟨⟨t, ht⟩, hwt⟩
    refine ⟨t, ?_, hwt⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨ht, ?_⟩
    rw [compIter_mod_eq_modWordIter hm k (L + t * m), hbase t]
    dsimp only at hwt
    rw [hwt]
    exact hw

/-- Empirical probability on `[1, X]` conditioned on the residue class `n ≡ r (mod m)`. -/
noncomputable def probIccMod (X m : ℕ) (r : ZMod m) (P : ℕ → Prop) : ℝ :=
  open Classical in
  (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ZMod m) = r ∧ P n)).card : ℝ) /
    (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ZMod m) = r)).card : ℝ)

private theorem abs_sub_le_modTV {m : ℕ} [NeZero m] {μ ν : ZMod m → ℝ}
    (hsum : ∑ y : ZMod m, μ y = ∑ y : ZMod m, ν y) (a : ZMod m) :
    |μ a - ν a| ≤ modTV m μ ν := by
  have hzero : ∑ y : ZMod m, (μ y - ν y) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hsplit : (μ a - ν a) + ∑ y ∈ Finset.univ.erase a, (μ y - ν y) = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun y => μ y - ν y) (Finset.mem_univ a)]
    exact hzero
  have hrest : |μ a - ν a| ≤ ∑ y ∈ Finset.univ.erase a, |μ y - ν y| := by
    have heq : μ a - ν a = -(∑ y ∈ Finset.univ.erase a, (μ y - ν y)) := eq_neg_of_add_eq_zero_left hsplit
    rw [heq, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have htot : ∑ y : ZMod m, |μ y - ν y| = |μ a - ν a| + ∑ y ∈ Finset.univ.erase a, |μ y - ν y| :=
    (Finset.add_sum_erase Finset.univ (fun y => |μ y - ν y|) (Finset.mem_univ a)).symm
  unfold modTV
  linarith

private theorem modCompDist_sum {m : ℕ} [NeZero m] (k : ℕ) (r : ZMod m) :
    ∑ y : ZMod m, modCompDist m k r y = 1 := by
  induction k with
  | zero => simp [modCompDist]
  | succ k ih =>
    change ∑ y : ZMod m, modCompPush m (modCompDist m k r) y = 1
    rw [modCompPush_sum, ih]

/-- **Quantitative Fixed-Residue Equidistribution (`compIter_mod_equidist_residue_class_quant`)**:
For EVERY `m ≥ 5` with `Nat.Coprime m 6`, EVERY starting residue `r : ZMod m`, EVERY target
`a : ZMod m`, EVERY `k : ℕ`, and EVERY `X ≥ 2 * m`:
`|probIccMod X m r (fun n => (compIter k n : ZMod m) = a) - 1 / m| ≤ 2 m 2^k / X + (√m / 2) (1 - 3 / (4 (m^2 - 1)))^(k/2)`. -/
theorem compIter_mod_equidist_residue_class_quant {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6)
    [NeZero m] (r a : ZMod m) {X : ℕ} (hX : 2 * m ≤ X) (k : ℕ) :
    |probIccMod X m r (fun n => (compIter k n : ZMod m) = a) - 1 / (m : ℝ)| ≤
      (2 * (m : ℝ) * (2 : ℝ) ^ k) / (X : ℝ) +
        (Real.sqrt (m : ℝ) / 2) * (1 - 3 / (4 * ((m : ℝ) ^ 2 - 1))) ^ (k / 2) := by
  -- Step 1: Enumerate `{n ∈ Icc 1 X | (n : ZMod m) = r}` as `{L + t * m | t < N}`
  let L : ℕ := if r.val = 0 then m else r.val
  have hL1 : 1 ≤ L := by
    dsimp only [L]; split_ifs with h0 <;> omega
  have hLm : L ≤ m := by
    dsimp only [L]; split_ifs with h0
    · exact le_refl m
    · exact le_of_lt (ZMod.val_lt r)
  have hLX : L ≤ X := by omega
  have hLmod : (L : ZMod m) = r := by
    dsimp only [L]; split_ifs with h0
    · rw [ZMod.natCast_self]
      have : r.val = (0 : ZMod m).val := by simp [h0]
      exact (ZMod.val_injective m this).symm
    · exact ZMod.natCast_zmod_val r
  let N : ℕ := (X - L) / m + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have h2mN : X ≤ 2 * m * N := by
    have h1 : X - L < m * ((X - L) / m + 1) := by
      have := Nat.lt_div_mul_add (a := X - L) (b := m) (by omega)
      linarith
    have h2 : X ≤ m * N + m := by dsimp only [N]; omega
    have h3 : m ≤ m * N := Nat.le_mul_of_pos_right m hN_pos
    linarith
  -- Bijection `Finset.range N ↔ {n ∈ Icc 1 X | (n : ZMod m) = r}`
  let S_all := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ZMod m) = r)
  let S_hit := (Finset.Icc 1 X).filter (fun n : ℕ => (n : ZMod m) = r ∧ (compIter k n : ZMod m) = a)
  have hmem_iff : ∀ n : ℕ, n ∈ S_all ↔ ∃ t < N, n = L + t * m := by
    intro n
    simp only [S_all, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hn1, hnX⟩, hnr⟩
      have hLle : L ≤ n := by
        dsimp only [L]; split_ifs with h0
        · have hdvd : m ∣ n := (ZMod.natCast_eq_zero_iff n m).mp (by
            rw [hnr]; have : r.val = (0 : ZMod m).val := by simp [h0]
            exact ZMod.val_injective m this)
          exact Nat.le_of_dvd (by omega) hdvd
        · have hmod : n % m = r.val := by
            rw [← hnr, ZMod.val_natCast]
          have : r.val ≤ n := by rw [← hmod]; exact Nat.mod_le n m
          exact this
      have hdvd : m ∣ n - L := by
        have hmod : n ≡ L [MOD m] := (ZMod.natCast_eq_natCast_iff n L m).mp (hnr.trans hLmod.symm)
        exact (Nat.modEq_iff_dvd' hLle).mp hmod.symm
      rcases hdvd with ⟨t, ht⟩
      rw [mul_comm] at ht
      refine ⟨t, ?_, by omega⟩
      have htm : t * m ≤ X - L := by omega
      have hlt : t ≤ (X - L) / m := (Nat.le_div_iff_mul_le (by omega)).mpr htm
      dsimp only [N]; omega
    · rintro ⟨t, htN, rfl⟩
      have htm : t * m ≤ X - L := by
        have : t ≤ (X - L) / m := by dsimp only [N] at htN; omega
        exact (Nat.le_div_iff_mul_le (by omega)).mp this
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      push_cast; simp [hLmod]
  have hcard_all : S_all.card = N := by
    rw [← Finset.card_range N]
    symm
    refine Finset.card_nbij (fun t => L + t * m) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_range] at ht ⊢
      exact (hmem_iff _).mpr ⟨t, ht, rfl⟩
    · intro t₁ _ t₂ _ heq; dsimp only at heq
      have hm0 : 0 < m := by omega
      have : t₁ * m = t₂ * m := by omega
      exact Nat.eq_of_mul_eq_mul_right hm0 this
    · intro n hn
      simp only [Finset.mem_coe] at hn
      rcases (hmem_iff n).mp hn with ⟨t, htN, rfl⟩
      exact ⟨t, Finset.mem_coe.mpr (Finset.mem_range.mpr htN), rfl⟩
  have hcard_hit : S_hit.card =
      ((Finset.range N).filter (fun t => (compIter k (L + t * m) : ZMod m) = a)).card := by
    symm
    refine Finset.card_nbij (fun t => L + t * m) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
      have hnS := (hmem_iff (L + t * m)).mpr ⟨t, ht.1, rfl⟩
      simp only [Finset.mem_coe, S_all, S_hit, Finset.mem_filter] at hnS ⊢
      exact ⟨hnS.1, hnS.2, ht.2⟩
    · intro t₁ _ t₂ _ heq; dsimp only at heq
      have hm0 : 0 < m := by omega
      have : t₁ * m = t₂ * m := by omega
      exact Nat.eq_of_mul_eq_mul_right hm0 this
    · intro n hn
      simp only [Finset.mem_coe, S_hit, Finset.mem_filter] at hn
      have hnS : n ∈ S_all := Finset.mem_filter.mpr ⟨hn.1, hn.2.1⟩
      rcases (hmem_iff n).mp hnS with ⟨t, htN, rfl⟩
      exact ⟨t, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htN, hn.2.2⟩), rfl⟩
  -- Step 2: Slice `Finset.range N` into `Q = N / 2^k` full periods of length `2^k` plus remainder `R < 2^k`
  set B : ℕ := 2 ^ k
  have hB_pos : 0 < B := Nat.two_pow_pos k
  set Q : ℕ := N / B
  set R : ℕ := N % B
  have hN_eq : N = Q * B + R := (Nat.div_add_mod' N B).symm
  have hR_lt : R < B := Nat.mod_lt N hB_pos
  set p : ℝ := modCompDist m k r a
  have hp0 : 0 ≤ p := by
    dsimp only [p]; rw [modCompDist_eq_word_count]
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) k)
  have hp1 : p ≤ 1 := by
    dsimp only [p]; rw [modCompDist_eq_word_count]
    rw [div_le_one (by positivity)]
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin k → Bool))
      (fun w => modWordIter m w r = a)
    have hcard_univ : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hcard_univ] at hle
    exact_mod_cast hle
  -- Count on `range (Q * B)` equals `Q * (2^k * p)` by `compIter_mod_full_period_eq_markov`
  have hfull_count : ∀ q : ℕ,
      (((Finset.range (q * B)).filter (fun t => (compIter k (L + t * m) : ZMod m) = a)).card : ℝ) =
        (q : ℝ) * ((B : ℝ) * p) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : Finset.range ((q + 1) * B) =
          Finset.range (q * B) ∪ Finset.Ico (q * B) ((q + 1) * B) := by
        have hmul : (q + 1) * B = q * B + B := by ring
        ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (q * B)) (Finset.Ico (q * B) ((q + 1) * B)) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
      push_cast
      rw [ih]
      have hblock :
          (((Finset.Ico (q * B) ((q + 1) * B)).filter
            (fun t => (compIter k (L + t * m) : ZMod m) = a)).card : ℝ) = (B : ℝ) * p := by
        have hbi : ((Finset.Ico (q * B) ((q + 1) * B)).filter
              (fun t => (compIter k (L + t * m) : ZMod m) = a)).card =
            ((Finset.range B).filter
              (fun s => (compIter k ((L + q * B * m) + s * m) : ZMod m) = a)).card := by
          refine Finset.card_nbij (fun t => t - q * B) ?_ ?_ ?_
          · intro t ht
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at ht ⊢
            have hmul : (q + 1) * B = q * B + B := by ring
            refine ⟨by omega, ?_⟩
            have heq : L + q * B * m + (t - q * B) * m = L + t * m := by
              have h1 : q * B + (t - q * B) = t := by omega
              calc L + q * B * m + (t - q * B) * m = L + (q * B + (t - q * B)) * m := by ring
                _ = L + t * m := by rw [h1]
            rw [heq]; exact ht.2
          · intro t₁ ht₁ t₂ ht₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at ht₁ ht₂
            dsimp only at heq; omega
          · intro s hs
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs
            refine ⟨q * B + s, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
            refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
            have heq : L + (q * B + s) * m = L + q * B * m + s * m := by ring
            rw [heq]; exact hs.2
        rw [hbi]
        have hfp := compIter_mod_full_period_eq_markov hm6 k (L + q * B * m) a
        have hbase : ((L + q * B * m : ℕ) : ZMod m) = r := by
          push_cast; simp [hLmod]
        rw [hbase] at hfp
        have hBcast : (B : ℝ) = (2 : ℝ) ^ k := by dsimp only [B]; push_cast; rfl
        have hBne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        calc (((Finset.range B).filter (fun s => (compIter k (L + q * B * m + s * m) : ZMod m) = a)).card : ℝ)
            = (2 : ℝ) ^ k *
                ((((Finset.range (2 ^ k)).filter (fun s => (compIter k (L + q * B * m + s * m) : ZMod m) = a)).card : ℝ) /
                  (2 : ℝ) ^ k) := by
              dsimp only [B]; rw [mul_div_cancel₀ _ hBne]
          _ = (B : ℝ) * p := by rw [hfp, ← hBcast]
      rw [hblock]
      ring
  -- Combine full periods + remainder `R < B`
  have hrange_split : Finset.range N = Finset.range (Q * B) ∪ Finset.Ico (Q * B) N := by
    ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hrange_disj : Disjoint (Finset.range (Q * B)) (Finset.Ico (Q * B) N) := by
    rw [Finset.disjoint_left]; intro t h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have hhit_split :
      (((Finset.range N).filter (fun t => (compIter k (L + t * m) : ZMod m) = a)).card : ℝ) =
        (Q : ℝ) * ((B : ℝ) * p) +
        (((Finset.Ico (Q * B) N).filter (fun t => (compIter k (L + t * m) : ZMod m) = a)).card : ℝ) := by
    rw [hrange_split, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hrange_disj)]
    push_cast
    rw [hfull_count Q]
  have hrem_le : (((Finset.Ico (Q * B) N).filter
      (fun t => (compIter k (L + t * m) : ZMod m) = a)).card : ℝ) ≤ (R : ℝ) := by
    have hle : ((Finset.Ico (Q * B) N).filter
        (fun t => (compIter k (L + t * m) : ZMod m) = a)).card ≤ (Finset.Ico (Q * B) N).card :=
      Finset.card_filter_le _ _
    rw [Nat.card_Ico] at hle
    have hsub : N - Q * B = R := by omega
    rw [hsub] at hle
    exact_mod_cast hle
  have hN_real : (N : ℝ) = (Q : ℝ) * (B : ℝ) + (R : ℝ) := by exact_mod_cast hN_eq
  have hprob_eq : probIccMod X m r (fun n => (compIter k n : ZMod m) = a) =
      (((Finset.range N).filter (fun t => (compIter k (L + t * m) : ZMod m) = a)).card : ℝ) / (N : ℝ) := by
    unfold probIccMod
    refine congrArg₂ (· / ·) ?_ ?_
    · rw [← hcard_hit]; exact congrArg (fun s : Finset ℕ => (s.card : ℝ)) (by ext n; simp [S_hit])
    · rw [← hcard_all]
  have herr_markov : |probIccMod X m r (fun n => (compIter k n : ZMod m) = a) - p| ≤
      (2 * (m : ℝ) * (2 : ℝ) ^ k) / (X : ℝ) := by
    rw [hprob_eq, hhit_split]
    have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hX_posR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff : ((Q : ℝ) * ((B : ℝ) * p) +
          (((Finset.Ico (Q * B) N).filter (fun t => (compIter k (L + t * m) : ZMod m) = a)).card : ℝ)) /
          (N : ℝ) - p =
        ((((Finset.Ico (Q * B) N).filter (fun t => (compIter k (L + t * m) : ZMod m) = a)).card : ℝ) -
          (R : ℝ) * p) / (N : ℝ) := by
      field_simp [ne_of_gt hN_posR]
      rw [hN_real]; ring
    rw [hdiff, abs_div, abs_of_pos hN_posR]
    have hnum_le : |(((Finset.Ico (Q * B) N).filter
        (fun t => (compIter k (L + t * m) : ZMod m) = a)).card : ℝ) - (R : ℝ) * p| ≤ (B : ℝ) := by
      have hnn : (0 : ℝ) ≤ (((Finset.Ico (Q * B) N).filter
          (fun t => (compIter k (L + t * m) : ZMod m) = a)).card : ℝ) := Nat.cast_nonneg _
      have hRB : (R : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_of_lt hR_lt
      rw [abs_le]
      constructor <;> nlinarith
    have hBN : (B : ℝ) / (N : ℝ) ≤ (2 * (m : ℝ) * (2 : ℝ) ^ k) / (X : ℝ) := by
      rw [div_le_div_iff₀ hN_posR hX_posR]
      have hBcast : (B : ℝ) = (2 : ℝ) ^ k := by dsimp only [B]; push_cast; rfl
      have h2mNR : (X : ℝ) ≤ 2 * (m : ℝ) * (N : ℝ) := by exact_mod_cast h2mN
      rw [hBcast]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
    exact le_trans (div_le_div_of_nonneg_right hnum_le (le_of_lt hN_posR)) hBN
  -- Step 3: Combine with universal 2-step spectral gap TV decay `modCompMarkov_tv_exp_decay`
  have htv_pt : |p - 1 / (m : ℝ)| ≤ modTV m (modCompDist m k r) (modUnif m) := by
    have hsum_eq : ∑ y : ZMod m, modCompDist m k r y = ∑ y : ZMod m, modUnif m y := by
      rw [modCompDist_sum]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [modUnif, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp
    exact abs_sub_le_modTV hsum_eq a
  have hdecay := modCompMarkov_tv_exp_decay hm5 hm6 r k
  have htri : |probIccMod X m r (fun n => (compIter k n : ZMod m) = a) - 1 / (m : ℝ)| ≤
      |probIccMod X m r (fun n => (compIter k n : ZMod m) = a) - p| + |p - 1 / (m : ℝ)| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (probIccMod X m r (fun n => (compIter k n : ZMod m) = a) - p) (p - 1 / (m : ℝ))
  linarith

/-- **Asymptotic Fixed-Residue Equidistribution (`compIter_mod_equidist_residue_class`)**:
For EVERY `m ≥ 5` with `Nat.Coprime m 6`, EVERY starting residue `r : ZMod m`, EVERY target
`a : ZMod m`, and EVERY horizon `k : ℕ → ℕ` with `k X → ∞` and `2^(k X) / X → 0`:
`probIccMod X m r (fun n => (compIter (k X) n : ZMod m) = a) → 1 / m`. -/
theorem compIter_mod_equidist_residue_class {m : ℕ} (hm5 : 5 ≤ m) (hm6 : Nat.Coprime m 6)
    [NeZero m] (r a : ZMod m) {k : ℕ → ℕ}
    (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_sub : Filter.Tendsto (fun X : ℕ => (2 : ℝ) ^ (k X) / (X : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun X : ℕ => probIccMod X m r (fun n => (compIter (k X) n : ZMod m) = a))
      Filter.atTop (nhds (1 / (m : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ρ : ℝ := 1 - 3 / (4 * ((m : ℝ) ^ 2 - 1))
  have hm2 : (24 : ℝ) ≤ (m : ℝ) ^ 2 - 1 := by
    have : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
    nlinarith
  have hρ0 : 0 ≤ ρ := by
    dsimp only [ρ]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hρ1 : ρ < 1 := by
    dsimp only [ρ]; linarith [div_pos (by norm_num : (0 : ℝ) < 3) (by linarith : (0 : ℝ) < 4 * ((m : ℝ) ^ 2 - 1))]
  have htend_rhs : Filter.Tendsto
      (fun X : ℕ => (2 * (m : ℝ) * (2 : ℝ) ^ (k X)) / (X : ℝ) +
        (Real.sqrt (m : ℝ) / 2) * ρ ^ (k X / 2))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun X : ℕ => (2 * (m : ℝ)) * ((2 : ℝ) ^ (k X) / (X : ℝ)))
        Filter.atTop (nhds ((2 * (m : ℝ)) * 0)) := hk_sub.const_mul (2 * (m : ℝ))
    have h1' : Filter.Tendsto (fun X : ℕ => (2 * (m : ℝ) * (2 : ℝ) ^ (k X)) / (X : ℝ))
        Filter.atTop (nhds 0) := by
      simpa [mul_div_assoc, mul_zero] using h1
    have hdiv2 : Filter.Tendsto (fun X : ℕ => k X / 2) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop] at hk_top ⊢
      intro B
      obtain ⟨N, hN⟩ := hk_top (2 * B)
      exact ⟨N, fun X hX => by have := hN X hX; omega⟩
    have h2 : Filter.Tendsto (fun X : ℕ => (Real.sqrt (m : ℝ) / 2) * ρ ^ (k X / 2))
        Filter.atTop (nhds ((Real.sqrt (m : ℝ) / 2) * 0)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp hdiv2).const_mul _
    simpa [mul_zero, add_zero] using h1'.add h2
  rw [Metric.tendsto_atTop] at htend_rhs
  obtain ⟨N₀, hN₀⟩ := htend_rhs ε hε
  refine ⟨max N₀ (2 * m), fun X hX => ?_⟩
  rw [Real.dist_eq]
  have hquant := compIter_mod_equidist_residue_class_quant hm5 hm6 r a (le_trans (le_max_right _ _) hX) (k X)
  have hsmall := hN₀ X (le_trans (le_max_left _ _) hX)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  exact lt_of_le_of_lt hquant hsmall

/-! ### 2.2 Instant Uniformity on `[1, X]` for ALL `M` with `¬ (3 ∣ M)` (`k ≥ 0`) -/

/-- Core bijection lemma powered by `Core.compIter_add_pow_two`: whenever `¬ (3 ∣ M)`,
for EVERY basepoint `L : ℕ`, EVERY `r m' : ℕ`, and EVERY target `b : ZMod M`, the arithmetic
progression `t ↦ (compIter r (L + 2^r * 3^{m'} * t) : ZMod M)` hits `b` **EXACTLY ONCE**
as `t` ranges over `Finset.range M`. -/
private theorem card_range_compIter_step_eq_one {M : ℕ} (hM : 1 ≤ M) (h3M : ¬ (3 ∣ M))
    (L r m' : ℕ) (b : ZMod M) :
    ((Finset.range M).filter (fun t => (compIter r (L + 2 ^ r * 3 ^ m' * t) : ZMod M) = b)).card = 1 := by
  have : NeZero M := ⟨by omega⟩
  have hcop3 : Nat.Coprime 3 M := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3M
  have hu3 : IsUnit (3 : ZMod M) := (ZMod.isUnit_iff_coprime 3 M).mpr hcop3
  set e : ℕ := compOddCount r L + m'
  have hue : IsUnit ((3 : ZMod M) ^ e) := hu3.pow e
  rcases hue with ⟨u, hu_eq⟩
  have hstep : ∀ t : ℕ, (compIter r (L + 2 ^ r * 3 ^ m' * t) : ZMod M) =
      (compIter r L : ZMod M) + (u : ZMod M) * (t : ZMod M) := by
    intro t
    have hmul : L + 2 ^ r * 3 ^ m' * t = L + 2 ^ r * (3 ^ m' * t) := by ring
    unfold compIter
    rw [hmul, compIter_add_pow_two r L (3 ^ m' * t)]
    push_cast
    rw [hu_eq]
    dsimp only [e]
    rw [pow_add]
    ring
  let t₀ : ZMod M := ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * (b - (compIter r L : ZMod M))
  have hiff : ∀ t ∈ Finset.range M,
      (compIter r (L + 2 ^ r * 3 ^ m' * t) : ZMod M) = b ↔ t = t₀.val := by
    intro t ht
    have htlt : t < M := Finset.mem_range.mp ht
    rw [hstep t]
    constructor
    · intro heq
      have h1 : (u : ZMod M) * (t : ZMod M) = b - (compIter r L : ZMod M) := eq_sub_of_add_eq' heq
      have h2 := congrArg (fun z => ((u⁻¹ : (ZMod M)ˣ) : ZMod M) * z) h1
      have h3 : (t : ZMod M) = t₀ := by
        simpa [t₀, ← mul_assoc] using h2
      have hval := congrArg ZMod.val h3
      rwa [ZMod.val_natCast_of_lt htlt] at hval
    · intro ht_eq
      subst ht_eq
      rw [ZMod.natCast_zmod_val]
      dsimp only [t₀]
      rw [← mul_assoc, Units.mul_inv, one_mul, add_sub_cancel]
  have hflt : (Finset.range M).filter
      (fun t => (compIter r (L + 2 ^ r * 3 ^ m' * t) : ZMod M) = b) = {t₀.val} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro ht; exact (hiff t ht.1).mp ht.2
    · intro ht; subst ht
      have hlt : t₀.val < M := ZMod.val_lt t₀
      exact ⟨Finset.mem_range.mpr hlt, (hiff t₀.val (Finset.mem_range.mpr hlt)).mpr rfl⟩
  rw [hflt, Finset.card_singleton]

/-- **Instant Uniformity for Every Modulus Coprime to `3` (`compIter_mod_not_dvd_three_quant`)**:
For EVERY `M ≥ 1` with `¬ (3 ∣ M)` (covering `M = 2^a`, `M = m` with `Nat.Coprime m 6`, AND
`M = 2^a * m`), EVERY `k ≥ 0` (even `k = 0, 1, 2`!), EVERY `b : ZMod M`, and EVERY `X ≥ 1`:
`|probIcc X (fun n => (compIter k n : ZMod M) = b) - 1 / M| ≤ 2^k * M / X`. -/
theorem compIter_mod_not_dvd_three_quant {M : ℕ} (hM : 1 ≤ M) (h3M : ¬ (3 ∣ M))
    (k : ℕ) (b : ZMod M) {X : ℕ} (hX : 1 ≤ X) :
    |probIcc X (fun n => (compIter k n : ZMod M) = b) - 1 / (M : ℝ)| ≤
      (((2 ^ k * M : ℕ) : ℝ)) / (X : ℝ) := by
  set B : ℕ := 2 ^ k * M
  have hB_pos : 0 < B := Nat.mul_pos (Nat.two_pow_pos k) hM
  -- In any block `Ico L (L + B)`, exactly `2^k` elements satisfy `(compIter k n : ZMod M) = b`
  have hblock : ∀ L : ℕ,
      ((Finset.Ico L (L + B)).filter (fun n => (compIter k n : ZMod M) = b)).card = 2 ^ k := by
    intro L
    -- Partition `Ico L (L + 2^k * M)` by `u₀ = (n - L) % 2^k`
    let slice : ℕ → Finset ℕ := fun u₀ =>
      ((Finset.range M).filter (fun t => (compIter k ((L + u₀) + 2 ^ k * 3 ^ 0 * t) : ZMod M) = b)).image
        (fun t => L + u₀ + 2 ^ k * t)
    have hflt_eq : (Finset.Ico L (L + B)).filter (fun n => (compIter k n : ZMod M) = b) =
        (Finset.range (2 ^ k)).biUnion slice := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_range,
        slice, Finset.mem_image]
      constructor
      · rintro ⟨⟨hLn, hnB⟩, hnb⟩
        refine ⟨(n - L) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k), (n - L) / 2 ^ k, ⟨?_, ?_⟩, ?_⟩
        · have hlt : n - L < 2 ^ k * M := by dsimp only [B] at hnB; omega
          exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (by rw [mul_comm]; exact hlt)
        · have heq : L + (n - L) % 2 ^ k + 2 ^ k * 3 ^ 0 * ((n - L) / 2 ^ k) = n := by
            have hdm := Nat.mod_add_div (n - L) (2 ^ k)
            simp only [pow_zero, mul_one]; omega
          rwa [heq]
        · have hdm := Nat.mod_add_div (n - L) (2 ^ k); omega
      · rintro ⟨u₀, hu₀, t, ⟨htM, htb⟩, rfl⟩
        have hlt : u₀ + 2 ^ k * t < 2 ^ k * M := by
          have : 2 ^ k * (t + 1) ≤ 2 ^ k * M := Nat.mul_le_mul_left (2 ^ k) htM
          linarith
        refine ⟨⟨by omega, by dsimp only [B]; omega⟩, ?_⟩
        simpa only [pow_zero, mul_one] using htb
    have hpair : Set.PairwiseDisjoint (↑(Finset.range (2 ^ k)) : Set ℕ) slice := by
      intro u₁ hu₁ u₂ hu₂ hne
      show Disjoint (slice u₁) (slice u₂)
      rw [Finset.disjoint_left]
      intro n h1 h2
      rcases Finset.mem_image.mp h1 with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨t₂, _, heq⟩
      have h1lt : u₁ < 2 ^ k := Finset.mem_range.mp hu₁
      have h2lt : u₂ < 2 ^ k := Finset.mem_range.mp hu₂
      have hmod : (L + (u₁ + 2 ^ k * t₁) - L) % 2 ^ k = (L + (u₂ + 2 ^ k * t₂) - L) % 2 ^ k := by
        rw [← add_assoc, ← add_assoc, heq]
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hmod
      have hsub1 : (u₁ + 2 ^ k * t₁) % 2 ^ k = u₁ := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1lt]
      have hsub2 : (u₂ + 2 ^ k * t₂) % 2 ^ k = u₂ := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2lt]
      rw [hsub1, hsub2] at hmod
      exact hne hmod
    have hcard_slice : ∀ u₀, (slice u₀).card = 1 := by
      intro u₀
      dsimp only [slice]
      rw [Finset.card_image_of_injective _ (fun t₁ t₂ heq => by
        have : 2 ^ k * t₁ = 2 ^ k * t₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) this)]
      exact card_range_compIter_step_eq_one hM h3M (L + u₀) k 0 b
    rw [hflt_eq, Finset.card_biUnion hpair]
    simp only [hcard_slice, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  -- Slice `Icc 1 X = Ico 1 (X + 1)` into `Q = X / B` full blocks plus remainder `R = X % B < B`
  set Q : ℕ := X / B
  set R : ℕ := X % B
  have hX_eq : X = Q * B + R := (Nat.div_add_mod' X B).symm
  have hR_lt : R < B := Nat.mod_lt X hB_pos
  have hfull : ∀ q : ℕ,
      ((Finset.Ico 1 (1 + q * B)).filter (fun n => (compIter k n : ZMod M) = b)).card = q * 2 ^ k := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : Finset.Ico 1 (1 + (q + 1) * B) =
          Finset.Ico 1 (1 + q * B) ∪ Finset.Ico (1 + q * B) (1 + q * B + B) := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_union]; constructor
        · intro ⟨h1, h2⟩; by_cases h : n < 1 + q * B
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr ⟨by omega, by nlinarith⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> nlinarith
      have hdisj : Disjoint (Finset.Ico 1 (1 + q * B)) (Finset.Ico (1 + q * B) (1 + q * B + B)) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
        ih, hblock (1 + q * B)]
      ring
  have hIcc_eq : Finset.Icc 1 X = Finset.Ico 1 (1 + Q * B) ∪ Finset.Ico (1 + Q * B) (X + 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hIcc_disj : Disjoint (Finset.Ico 1 (1 + Q * B)) (Finset.Ico (1 + Q * B) (X + 1)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Ico] at h1 h2; omega
  have hcard_split :
      ((Finset.Icc 1 X).filter (fun n => (compIter k n : ZMod M) = b)).card =
        Q * 2 ^ k + ((Finset.Ico (1 + Q * B) (X + 1)).filter (fun n => (compIter k n : ZMod M) = b)).card := by
    rw [hIcc_eq, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hIcc_disj),
      hfull Q]
  have hrem_le : ((Finset.Ico (1 + Q * B) (X + 1)).filter (fun n => (compIter k n : ZMod M) = b)).card ≤ R := by
    calc ((Finset.Ico (1 + Q * B) (X + 1)).filter _).card
        ≤ (Finset.Ico (1 + Q * B) (X + 1)).card := Finset.card_filter_le _ _
      _ = R := by rw [Nat.card_Ico]; omega
  -- Convert to `probIcc` (handling `Classical.decPred`)
  have hprob_eq : probIcc X (fun n => (compIter k n : ZMod M) = b) =
      ((((Finset.Icc 1 X).filter (fun n => (compIter k n : ZMod M) = b)).card : ℝ)) / (X : ℝ) := by
    unfold probIcc
    congr 1
    exact_mod_cast (by congr 1; ext n; simp :
      (@Finset.filter ℕ (fun n => (compIter k n : ZMod M) = b)
        (Classical.decPred _) (Finset.Icc 1 X)).card =
      ((Finset.Icc 1 X).filter (fun n => (compIter k n : ZMod M) = b)).card)
  rw [hprob_eq, hcard_split]
  push_cast
  have hX_posR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hX_real : (X : ℝ) = (Q : ℝ) * ((2 : ℝ) ^ k * (M : ℝ)) + (R : ℝ) := by
    have : X = Q * (2 ^ k * M) + R := hX_eq
    exact_mod_cast this
  have hdiff : ((Q : ℝ) * (2 : ℝ) ^ k +
        (((Finset.Ico (1 + Q * B) (X + 1)).filter (fun n => (compIter k n : ZMod M) = b)).card : ℝ)) /
        (X : ℝ) - 1 / (M : ℝ) =
      ((((Finset.Ico (1 + Q * B) (X + 1)).filter (fun n => (compIter k n : ZMod M) = b)).card : ℝ) -
        (R : ℝ) / (M : ℝ)) / (X : ℝ) := by
    field_simp [ne_of_gt hX_posR, ne_of_gt hM_posR]
    rw [hX_real]; ring
  rw [hdiff, abs_div, abs_of_pos hX_posR]
  apply div_le_div_of_nonneg_right _ (le_of_lt hX_posR)
  have hremR : (((Finset.Ico (1 + Q * B) (X + 1)).filter
      (fun n => (compIter k n : ZMod M) = b)).card : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrem_le
  have hR_le_B : (R : ℝ) ≤ ((2 ^ k * M : ℕ) : ℝ) := by exact_mod_cast le_of_lt hR_lt
  have hnn : (0 : ℝ) ≤ (((Finset.Ico (1 + Q * B) (X + 1)).filter
      (fun n => (compIter k n : ZMod M) = b)).card : ℝ) := Nat.cast_nonneg _
  have hRM_le : (R : ℝ) / (M : ℝ) ≤ (R : ℝ) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    exact div_le_self (Nat.cast_nonneg R) hM1
  have hRM_nn : (0 : ℝ) ≤ (R : ℝ) / (M : ℝ) := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- Sub-Terras equidistribution for EVERY `M ≥ 1` with `¬ (3 ∣ M)` and ANY horizon `k X` with
`2^(k X) / X → 0` (does not even require `k X → ∞`!). -/
theorem compIter_mod_not_dvd_three_subTerras {M : ℕ} (hM : 1 ≤ M) (h3M : ¬ (3 ∣ M))
    (b : ZMod M) {k : ℕ → ℕ}
    (hk_sub : Filter.Tendsto (fun X : ℕ => (2 : ℝ) ^ (k X) / (X : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => (compIter (k X) n : ZMod M) = b))
      Filter.atTop (nhds (1 / (M : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmul : Filter.Tendsto (fun X : ℕ => (M : ℝ) * ((2 : ℝ) ^ (k X) / (X : ℝ)))
      Filter.atTop (nhds ((M : ℝ) * 0)) := hk_sub.const_mul (M : ℝ)
  have hmul' : Filter.Tendsto (fun X : ℕ => (((2 ^ (k X) * M : ℕ) : ℝ)) / (X : ℝ))
      Filter.atTop (nhds 0) := by
    rw [← mul_zero (M : ℝ)]
    exact hmul.congr fun X => by push_cast; ring
  rw [Metric.tendsto_atTop] at hmul'
  obtain ⟨N₀, hN₀⟩ := hmul' ε hε
  refine ⟨max N₀ 1, fun X hX => ?_⟩
  rw [Real.dist_eq]
  have hq := compIter_mod_not_dvd_three_quant hM h3M (k X) b (le_trans (le_max_right _ _) hX)
  have hs := hN₀ X (le_trans (le_max_left _ _) hX)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hs
  exact lt_of_le_of_lt hq hs

/-! ### 2.3 Unconditional `4.82×`-Past-Terras Syracuse Equidistribution (`0 < c < 1 / log(4/3)`) -/

private theorem log_four_thirds_pos_mod : 0 < Real.log (4 / 3 : ℝ) :=
  Real.log_pos (by norm_num)

private theorem exp_neg_le_factorial_div_pow (A : ℕ) {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    Real.exp (-(α * u)) ≤ ((A.factorial : ℝ) / α ^ A) * u ^ (-(A : ℝ)) := by
  have hy_pos : 0 < α * u := mul_pos hα hu
  have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hy_pos) (A + 1)
  have hterm : (α * u) ^ A / (A.factorial : ℝ) ≤ Real.exp (α * u) := by
    have hmem : A ∈ Finset.range (A + 1) := Finset.mem_range.mpr (Nat.lt_succ_self A)
    have hsingle := Finset.single_le_sum (f := fun i => (α * u) ^ i / (i.factorial : ℝ))
      (fun i _ => div_nonneg (pow_nonneg (le_of_lt hy_pos) i) (Nat.cast_nonneg _)) hmem
    exact le_trans hsingle hsum
  have hfact_pos : (0 : ℝ) < (A.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos A)
  have hpow_pos : (0 : ℝ) < (α * u) ^ A := pow_pos hy_pos A
  rw [Real.exp_neg, Real.rpow_neg (le_of_lt hu), Real.rpow_natCast]
  have hinv : (Real.exp (α * u))⁻¹ ≤ (A.factorial : ℝ) / (α * u) ^ A := by
    rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hpow_pos]
    have := (div_le_iff₀ hfact_pos).mp hterm
    linarith
  calc (Real.exp (α * u))⁻¹
      ≤ (A.factorial : ℝ) / (α * u) ^ A := hinv
    _ = ((A.factorial : ℝ) / α ^ A) * (u ^ A)⁻¹ := by
      rw [mul_pow]; field_simp [ne_of_gt (pow_pos hα A), ne_of_gt (pow_pos hu A)]

/-- Elementary arithmetic-progression counting in `Ioc A B`: for ANY `A ≤ B`, `1 ≤ q`, and
`r < q`, `|#{n ∈ Ioc A B | n % q = r} - (B - A) / q| ≤ 1`. -/
private theorem card_Ioc_filter_mod_approx {A B q r : ℕ} (hAB : A ≤ B) (hq : 1 ≤ q) (hr : r < q) :
    |(((Finset.Ioc A B).filter (fun n => n % q = r)).card : ℝ) - ((B - A : ℕ) : ℝ) / (q : ℝ)| ≤ 1 := by
  have hblock : ∀ L : ℕ, ((Finset.Ioc L (L + q)).filter (fun n => n % q = r)).card = 1 := by
    intro L
    let s : ℕ := (q - (L + 1) % q + r) % q
    have hs_lt : s < q := Nat.mod_lt _ hq
    let n₀ : ℕ := L + 1 + s
    have hn₀_mem : n₀ ∈ Finset.Ioc L (L + q) := by
      simp only [Finset.mem_Ioc, n₀]; omega
    have hn₀_mod : n₀ % q = r := by
      have h1 : (L + 1) % q < q := Nat.mod_lt _ hq
      have h2 : n₀ % q = ((L + 1) % q + (q - (L + 1) % q + r) % q) % q := by
        dsimp only [n₀, s]
        rw [Nat.add_mod, Nat.mod_mod]
      rw [h2, Nat.add_mod_mod]
      have h3 : (L + 1) % q + (q - (L + 1) % q + r) = q + r := by omega
      rw [h3, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
    have hflt : (Finset.Ioc L (L + q)).filter (fun n => n % q = r) = {n₀} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hLn, hnLq⟩, hnr⟩
        have hdm1 := Nat.mod_add_div n q
        have hdm2 := Nat.mod_add_div n₀ q
        rw [hnr] at hdm1
        rw [hn₀_mod] at hdm2
        have hqeq : n / q = n₀ / q := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : q * (n / q + 1) ≤ q * (n₀ / q) := Nat.mul_le_mul_left q hlt
            have hn₀_le : n₀ ≤ L + q := (Finset.mem_Ioc.mp hn₀_mem).2
            nlinarith
          · have : q * (n₀ / q + 1) ≤ q * (n / q) := Nat.mul_le_mul_left q hgt
            have hn₀_gt : L < n₀ := (Finset.mem_Ioc.mp hn₀_mem).1
            nlinarith
        rw [← hdm1, ← hdm2, hqeq]
      · intro h; subst h; exact ⟨Finset.mem_Ioc.mp hn₀_mem, hn₀_mod⟩
    rw [hflt, Finset.card_singleton]
  set Q : ℕ := (B - A) / q
  set rem : ℕ := (B - A) % q
  have hBA : B - A = Q * q + rem := (Nat.div_add_mod' (B - A) q).symm
  have hrem_lt : rem < q := Nat.mod_lt (B - A) hq
  have hfull : ∀ k : ℕ, ((Finset.Ioc A (A + k * q)).filter (fun n => n % q = r)).card = k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Ioc A (A + (k + 1) * q) =
          Finset.Ioc A (A + k * q) ∪ Finset.Ioc (A + k * q) (A + k * q + q) := by
        have hmul : (k + 1) * q = k * q + q := by ring
        ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ioc A (A + k * q)) (Finset.Ioc (A + k * q) (A + k * q + q)) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_Ioc] at h1 h2; omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
        ih, hblock (A + k * q)]
  have hsplit_all : Finset.Ioc A B = Finset.Ioc A (A + Q * q) ∪ Finset.Ioc (A + Q * q) B := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj_all : Disjoint (Finset.Ioc A (A + Q * q)) (Finset.Ioc (A + Q * q) B) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Ioc] at h1 h2; omega
  have hcard_eq : ((Finset.Ioc A B).filter (fun n => n % q = r)).card =
      Q + ((Finset.Ioc (A + Q * q) B).filter (fun n => n % q = r)).card := by
    rw [hsplit_all, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_all), hfull Q]
  have hrem_le : ((Finset.Ioc (A + Q * q) B).filter (fun n => n % q = r)).card ≤ 1 := by
    have hsub : (Finset.Ioc (A + Q * q) B).filter (fun n => n % q = r) ⊆
        (Finset.Ioc (A + Q * q) (A + Q * q + q)).filter (fun n => n % q = r) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
      exact ⟨⟨hn.1.1, by omega⟩, hn.2⟩
    calc ((Finset.Ioc (A + Q * q) B).filter (fun n => n % q = r)).card
        ≤ ((Finset.Ioc (A + Q * q) (A + Q * q + q)).filter (fun n => n % q = r)).card :=
          Finset.card_le_card hsub
      _ = 1 := hblock (A + Q * q)
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hBA_real : ((B - A : ℕ) : ℝ) / (q : ℝ) = (Q : ℝ) + (rem : ℝ) / (q : ℝ) := by
    have hcast : ((B - A : ℕ) : ℝ) = (Q : ℝ) * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hBA
    rw [hcast]; field_simp [ne_of_gt hq_posR]
  have hrem_div_lt : (rem : ℝ) / (q : ℝ) ≤ 1 := by
    rw [div_le_one hq_posR]; exact_mod_cast le_of_lt hrem_lt
  have hrem_div_nn : (0 : ℝ) ≤ (rem : ℝ) / (q : ℝ) := by positivity
  have hcard_R : (((Finset.Ioc A B).filter (fun n => n % q = r)).card : ℝ) =
      (Q : ℝ) + (((Finset.Ioc (A + Q * q) B).filter (fun n => n % q = r)).card : ℝ) := by
    exact_mod_cast hcard_eq
  have hrem_card_R : (((Finset.Ioc (A + Q * q) B).filter (fun n => n % q = r)).card : ℝ) ≤ 1 := by
    exact_mod_cast hrem_le
  have hrem_card_nn : (0 : ℝ) ≤ (((Finset.Ioc (A + Q * q) B).filter (fun n => n % q = r)).card : ℝ) :=
    Nat.cast_nonneg _
  rw [hcard_R, hBA_real, abs_le]
  constructor <;> linarith

/-- Exact CRT equidistribution of `(N : ZMod m) = a` inside ANY dyadic odd mod-`3^{m'}` progression
`dyadicOddMod3 Y m' Z'` whenever `Nat.Coprime m 6` and `8 * 3^{m'} ≤ Y`. -/
private theorem probDyadicOddMod3_mod_coprime_approx {m : ℕ} (hm : Nat.Coprime m 6) [NeZero m]
    (a : ZMod m) {Y m' : ℕ} (hY : 8 * 3 ^ m' ≤ Y) (Z' : ZMod (3 ^ m')) :
    |probDyadicOddMod3 Y m' Z' (fun N => (N : ZMod m) = a) - 1 / (m : ℝ)| ≤
      (16 * ((3 ^ m' : ℕ) : ℝ)) / (Y : ℝ) := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  set q : ℕ := 2 * 3 ^ m'
  have hq1 : 1 ≤ q := Nat.succ_le_of_lt (by dsimp only [q]; positivity)
  obtain ⟨r₀, hr₀_lt, hr₀_iff⟩ := exists_unique_mod_two_pow_mul_three_pow 1 m' (r₂ := 1) (by decide) Z'
  simp only [pow_one] at hr₀_lt hr₀_iff
  have hS_eq : dyadicOddMod3 Y m' Z' = (Finset.Ioc (Y / 2) Y).filter (fun N => N % q = r₀) := by
    ext N
    simp only [dyadicOddMod3, Finset.mem_filter, Nat.odd_iff]
    exact ⟨fun h => ⟨h.1, (hr₀_iff N).mp h.2⟩, fun h => ⟨h.1, (hr₀_iff N).mpr h.2⟩⟩
  have hcop_qm : Nat.Coprime q m := by
    dsimp only [q]
    have h2 : Nat.Coprime 2 m := (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm).symm
    have h3 : Nat.Coprime 3 m := (Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hm).symm
    exact h2.mul_left (h3.pow_left m')
  let crt := Nat.chineseRemainder hcop_qm r₀ a.val
  let r₁ : ℕ := crt.val % (q * m)
  have hr₁_lt : r₁ < q * m := Nat.mod_lt _ (Nat.mul_pos hq1 hm1)
  have hr₁_q : r₁ % q = r₀ := by
    have hmod : r₁ ≡ crt.val [MOD q] := Nat.ModEq.of_mul_right m (Nat.mod_modEq crt.val (q * m))
    have hcrt : crt.val ≡ r₀ [MOD q] := crt.property.1
    have htr : r₁ ≡ r₀ [MOD q] := hmod.trans hcrt
    unfold Nat.ModEq at htr
    rwa [Nat.mod_eq_of_lt hr₀_lt] at htr
  have hr₁_m : r₁ % m = a.val := by
    have hmod : r₁ ≡ crt.val [MOD m] := Nat.ModEq.of_mul_left q (Nat.mod_modEq crt.val (q * m))
    have hcrt : crt.val ≡ a.val [MOD m] := crt.property.2
    have htr : r₁ ≡ a.val [MOD m] := hmod.trans hcrt
    unfold Nat.ModEq at htr
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt a)] at htr
  have hiff_qm : ∀ N : ℕ, (N % q = r₀ ∧ (N : ZMod m) = a) ↔ N % (q * m) = r₁ := by
    intro N
    have hmod_a : (N : ZMod m) = a ↔ N % m = a.val := by
      constructor
      · intro h; rw [← h, ZMod.val_natCast]
      · intro h
        have h1 : ((N % m : ℕ) : ZMod m) = (a.val : ZMod m) := by rw [h]
        simpa [ZMod.natCast_mod, ZMod.natCast_zmod_val] using h1
    rw [hmod_a]
    constructor
    · rintro ⟨hNq, hNm⟩
      have h1 : N ≡ r₁ [MOD q] := by unfold Nat.ModEq; rw [hNq, hr₁_q]
      have h2 : N ≡ r₁ [MOD m] := by unfold Nat.ModEq; rw [hNm, hr₁_m]
      have h3 : N ≡ r₁ [MOD q * m] := (Nat.modEq_and_modEq_iff_modEq_mul hcop_qm).mp ⟨h1, h2⟩
      unfold Nat.ModEq at h3
      rwa [Nat.mod_eq_of_lt hr₁_lt] at h3
    · intro hN
      have h1 : N ≡ r₁ [MOD q * m] := by
        unfold Nat.ModEq; rw [hN, Nat.mod_eq_of_lt hr₁_lt]
      have h2 := (Nat.modEq_and_modEq_iff_modEq_mul hcop_qm).mpr h1
      constructor
      · have hq' := h2.1; unfold Nat.ModEq at hq'; rwa [hr₁_q] at hq'
      · have hm' := h2.2; unfold Nat.ModEq at hm'; rwa [hr₁_m] at hm'
  have hnum_eq : (dyadicOddMod3 Y m' Z').filter (fun N : ℕ => (N : ZMod m) = a) =
      (Finset.Ioc (Y / 2) Y).filter (fun N => N % (q * m) = r₁) := by
    rw [hS_eq]
    ext N
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hIoc, hNq⟩, hNm⟩; exact ⟨hIoc, (hiff_qm N).mp ⟨hNq, hNm⟩⟩
    · rintro ⟨hIoc, hNqm⟩; rcases (hiff_qm N).mpr hNqm with ⟨hNq, hNm⟩; exact ⟨⟨hIoc, hNq⟩, hNm⟩
  set C_den : ℝ := ((dyadicOddMod3 Y m' Z').card : ℝ)
  set C_num : ℝ := (((dyadicOddMod3 Y m' Z').filter (fun N : ℕ => (N : ZMod m) = a)).card : ℝ)
  have hden_app := card_Ioc_filter_mod_approx (Nat.div_le_self Y 2) hq1 hr₀_lt
  have hnum_app := card_Ioc_filter_mod_approx (Nat.div_le_self Y 2) (Nat.mul_pos hq1 hm1) hr₁_lt
  rw [← hS_eq] at hden_app
  rw [← hnum_eq] at hnum_app
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hdiff_num : |C_num - C_den / (m : ℝ)| ≤ 2 := by
    have hident : C_num - C_den / (m : ℝ) =
        (C_num - ((Y - Y / 2 : ℕ) : ℝ) / ((q * m : ℕ) : ℝ)) -
        (C_den - ((Y - Y / 2 : ℕ) : ℝ) / (q : ℝ)) / (m : ℝ) := by
      push_cast; field_simp [ne_of_gt hm_posR, ne_of_gt hq_posR]; ring
    rw [hident]
    have htri := abs_sub
      (C_num - ((Y - Y / 2 : ℕ) : ℝ) / ((q * m : ℕ) : ℝ))
      ((C_den - ((Y - Y / 2 : ℕ) : ℝ) / (q : ℝ)) / (m : ℝ))
    have hdivm : |(C_den - ((Y - Y / 2 : ℕ) : ℝ) / (q : ℝ)) / (m : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hm_posR]
      have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      exact le_trans (div_le_div_of_nonneg_right hden_app (le_of_lt hm_posR))
        (div_le_one_of_le₀ h1 (le_of_lt hm_posR))
    linarith
  have hCden_lo : (Y : ℝ) / (8 * ((3 ^ m' : ℕ) : ℝ)) ≤ C_den := by
    have hcard_app := card_dyadicOddMod3_approx Y m' Z'
    have hlo := (abs_le.mp hcard_app).1
    have hY_ge : 8 * ((3 ^ m' : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    have h3_pos : (0 : ℝ) < ((3 ^ m' : ℕ) : ℝ) := by positivity
    have h1 : (1 : ℝ) ≤ (Y : ℝ) / (8 * ((3 ^ m' : ℕ) : ℝ)) := by
      rw [one_le_div (by positivity)]; exact hY_ge
    have h2 : (Y : ℝ) / (4 * ((3 ^ m' : ℕ) : ℝ)) = 2 * ((Y : ℝ) / (8 * ((3 ^ m' : ℕ) : ℝ))) := by ring
    dsimp only [C_den]
    linarith
  have hY_posR : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hY)
  have hCden_pos : 0 < C_den := lt_of_lt_of_le (by positivity) hCden_lo
  have hprob_eq : probDyadicOddMod3 Y m' Z' (fun N => (N : ZMod m) = a) = C_num / C_den := by
    unfold probDyadicOddMod3
    dsimp only [C_num, C_den]
    congr 1; congr 1; congr 1
    ext N; simp
  rw [hprob_eq]
  have hsub_eq : C_num / C_den - 1 / (m : ℝ) = (C_num - C_den / (m : ℝ)) / C_den := by
    field_simp [ne_of_gt hCden_pos, ne_of_gt hm_posR]
  rw [hsub_eq, abs_div, abs_of_pos hCden_pos]
  calc |C_num - C_den / (m : ℝ)| / C_den
      ≤ 2 / C_den := div_le_div_of_nonneg_right hdiff_num (le_of_lt hCden_pos)
    _ ≤ 2 / ((Y : ℝ) / (8 * ((3 ^ m' : ℕ) : ℝ))) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hCden_lo
    _ = (16 * ((3 ^ m' : ℕ) : ℝ)) / (Y : ℝ) := by field_simp; ring

private theorem log_le_four_rpow_quarter {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (1 / 4 : ℝ))
  rw [Real.log_rpow hu] at h1
  linarith

/-- Reusable asymptotic scale threshold: for any `A : ℕ`, `D > 0`, `δ > 0`, `L₀ : ℝ`, there exists
`U₀ ≥ 1000` such that all sublinear logarithmic / square-root error budgets are absorbed into
`δ * u` for every `u ≥ U₀`. -/
private theorem exists_log_scale_threshold (A : ℕ) {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) (L₀ : ℝ) :
    ∃ U₀ : ℝ, 1000 ≤ U₀ ∧
      ∀ u : ℝ, U₀ ≤ u →
        L₀ ≤ δ * u ∧
        1000 ≤ δ * u ∧
        (((⌊((A : ℝ) + 1) * Real.log u / Real.log 2⌋₊ + 1 : ℕ) : ℝ) * Real.log 2 ≤ δ * u) ∧
        D * Real.sqrt (u * Real.log u) ≤ δ * u ∧
        Real.log 2 ≤ δ * u := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  let B1 : ℝ := max (L₀ / δ) (1000 / δ)
  let B2 : ℝ := max ((4 * ((A : ℝ) + 2) / δ) ^ (4 : ℕ)) ((2 * D / δ) ^ (8 : ℕ))
  let U₀ : ℝ := max (max B1 B2) 1000
  have hU₀_1000 : 1000 ≤ U₀ := le_max_right _ _
  refine ⟨U₀, hU₀_1000, fun u hu => ?_⟩
  have hu_1000 : 1000 ≤ u := le_trans hU₀_1000 hu
  have hu_pos : 0 < u := by linarith
  have hu_ge1 : 1 ≤ u := by linarith
  have hB1 : B1 ≤ u := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hu)
  have hB2 : B2 ≤ u := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hu)
  have hL0 : L₀ ≤ δ * u := by
    have h := (div_le_iff₀ hδ).mp (le_trans (le_max_left _ _) hB1)
    linarith only [h]
  have h1000 : 1000 ≤ δ * u := by
    have h := (div_le_iff₀ hδ).mp (le_trans (le_max_right _ _) hB1)
    linarith only [h]
  have hlog2_small : Real.log 2 ≤ δ * u := by linarith only [hlog2_le1, h1000]
  have hlog_u_le : Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter hu_pos
  have hK_bound : (((⌊((A : ℝ) + 1) * Real.log u / Real.log 2⌋₊ + 1 : ℕ) : ℝ) * Real.log 2) ≤ δ * u := by
    have hfl : (⌊((A : ℝ) + 1) * Real.log u / Real.log 2⌋₊ : ℝ) ≤
        ((A : ℝ) + 1) * Real.log u / Real.log 2 := Nat.floor_le (by
          have : 0 ≤ Real.log u := Real.log_nonneg hu_ge1
          positivity)
    have h1 : (((⌊((A : ℝ) + 1) * Real.log u / Real.log 2⌋₊ + 1 : ℕ) : ℝ)) * Real.log 2 ≤
        ((A : ℝ) + 1) * Real.log u + Real.log 2 := by
      push_cast
      rw [add_mul, one_mul]
      have hmul := (mul_le_mul_iff_of_pos_right hlog2_pos).mpr hfl
      rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)] at hmul
      linarith only [hmul]
    have hU2 : (4 * ((A : ℝ) + 2) / δ) ^ (4 : ℕ) ≤ u := le_trans (le_max_left _ _) hB2
    have hroot : 4 * ((A : ℝ) + 2) / δ ≤ u ^ (1 / 4 : ℝ) := by
      have hpow : (4 * ((A : ℝ) + 2) / δ) ^ (4 : ℕ) ≤ (u ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast (u ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (le_of_lt hu_pos)]
        norm_num; exact hU2
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
    have hu14_ge2 : (2 : ℝ) ≤ u ^ (1 / 4 : ℝ) := by
      have hpow : (2 : ℝ) ^ (4 : ℕ) ≤ (u ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast (u ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (le_of_lt hu_pos)]
        norm_num; linarith only [hu_1000]
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
    have h34_ge : 2 * u ^ (1 / 4 : ℝ) ≤ u ^ (3 / 4 : ℝ) := by
      have hpow : u ^ (3 / 4 : ℝ) = u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]; norm_num
      rw [hpow]
      have hpos14 := Real.rpow_pos_of_pos hu_pos (1 / 4 : ℝ)
      nlinarith only [hu14_ge2, hpos14]
    have hu_split : u ^ (1 / 4 : ℝ) * u ^ (3 / 4 : ℝ) = u := by
      rw [← Real.rpow_add hu_pos]; norm_num
    have hprod : (4 * ((A : ℝ) + 2) / δ) * (2 * u ^ (1 / 4 : ℝ)) ≤ u := by
      calc (4 * ((A : ℝ) + 2) / δ) * (2 * u ^ (1 / 4 : ℝ))
          ≤ u ^ (1 / 4 : ℝ) * u ^ (3 / 4 : ℝ) :=
            mul_le_mul hroot h34_ge (by positivity) (by positivity)
        _ = u := hu_split
    have hmul_δ := mul_le_mul_of_nonneg_left hprod (le_of_lt hδ)
    rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hδ)] at hmul_δ
    have h2 : ((A : ℝ) + 1) * Real.log u ≤ (δ / 2) * u := by
      have h3 : ((A : ℝ) + 1) * Real.log u ≤ ((A : ℝ) + 1) * (4 * u ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_u_le (by positivity)
      have hpos14 := Real.rpow_pos_of_pos hu_pos (1 / 4 : ℝ)
      nlinarith only [h3, hmul_δ, hpos14]
    linarith only [h1, h2, hlog2_le1, h1000]
  have hDA_bound : D * Real.sqrt (u * Real.log u) ≤ δ * u := by
    have hU3 : (2 * D / δ) ^ (8 : ℕ) ≤ u := le_trans (le_max_right _ _) hB2
    have hroot : 2 * D / δ ≤ u ^ (1 / 8 : ℝ) := by
      have hpow : (2 * D / δ) ^ (8 : ℕ) ≤ (u ^ (1 / 8 : ℝ)) ^ (8 : ℕ) := by
        rw [← Real.rpow_natCast (u ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul (le_of_lt hu_pos)]
        norm_num; exact hU3
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
    have hu_mul : u * u ^ (1 / 4 : ℝ) = u ^ (5 / 4 : ℝ) := by
      calc u * u ^ (1 / 4 : ℝ) = u ^ (1 : ℝ) * u ^ (1 / 4 : ℝ) := by rw [Real.rpow_one]
        _ = u ^ ((1 : ℝ) + 1 / 4) := (Real.rpow_add hu_pos 1 (1 / 4)).symm
        _ = u ^ (5 / 4 : ℝ) := by norm_num
    have hsq : u * Real.log u ≤ (2 * u ^ (5 / 8 : ℝ)) ^ 2 := by
      calc u * Real.log u ≤ u * (4 * u ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hlog_u_le (le_of_lt hu_pos)
        _ = 4 * u ^ (5 / 4 : ℝ) := by linarith only [hu_mul]
        _ = (2 * u ^ (5 / 8 : ℝ)) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (u ^ (5 / 8 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hu_pos)]
          norm_num
    have hsqrt_le : Real.sqrt (u * Real.log u) ≤ 2 * u ^ (5 / 8 : ℝ) :=
      le_trans (Real.sqrt_le_sqrt hsq) (by rw [Real.sqrt_sq (by positivity)])
    have h58_le : u ^ (5 / 8 : ℝ) ≤ u ^ (7 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu_ge1 (by norm_num)
    have hu_split : u ^ (1 / 8 : ℝ) * u ^ (7 / 8 : ℝ) = u := by
      rw [← Real.rpow_add hu_pos]; norm_num
    have hprod : (2 * D / δ) * u ^ (5 / 8 : ℝ) ≤ u := by
      calc (2 * D / δ) * u ^ (5 / 8 : ℝ)
          ≤ u ^ (1 / 8 : ℝ) * u ^ (7 / 8 : ℝ) := mul_le_mul hroot h58_le (by positivity) (by positivity)
        _ = u := hu_split
    have hmul_δ := mul_le_mul_of_nonneg_left hprod (le_of_lt hδ)
    rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hδ)] at hmul_δ
    have hmul_D := mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hD)
    linarith only [hmul_δ, hmul_D]
  exact ⟨hL0, h1000, hK_bound, hDA_bound, hlog2_small⟩

/-- Reusable `3^{m'}` growth bound at intermediate scales `1000 ≤ log Y` and `m' ≤ ⌊√(min 1 (100 ρ) log Y)⌋₊`:
gives both `8 * 3^{m'} ≤ Y` and `3^{m'} ≤ exp((1/2) * log Y)` (in fact `≤ exp((1/10) * log Y)`!). -/
private theorem three_pow_le_exp_tenth_log {Y m' : ℕ} {ρ : ℝ}
    (hlogY : 1000 ≤ Real.log (Y : ℝ))
    (hm' : m' ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (Y : ℝ))⌋₊) :
    8 * 3 ^ m' ≤ Y ∧ ((3 ^ m' : ℕ) : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * Real.log (Y : ℝ)) := by
  have hY_posR : (0 : ℝ) < (Y : ℝ) := by
    by_contra hle
    have hY0 : Y = 0 := by exact_mod_cast le_antisymm (not_lt.mp hle) (Nat.cast_nonneg Y)
    subst hY0; norm_num at hlogY
  have hm'_le_sqrt : (m' : ℝ) ≤ Real.sqrt (Real.log (Y : ℝ)) := by
    have h1 : (m' : ℝ) ≤ Real.sqrt (min 1 (100 * ρ) * Real.log (Y : ℝ)) :=
      le_trans (Nat.cast_le.mpr hm') (Nat.floor_le (Real.sqrt_nonneg _))
    have h2 : min 1 (100 * ρ) * Real.log (Y : ℝ) ≤ Real.log (Y : ℝ) := by
      have : min 1 (100 * ρ) ≤ 1 := min_le_left _ _
      nlinarith
    exact le_trans h1 (Real.sqrt_le_sqrt h2)
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hsqrt_le : Real.sqrt (Real.log (Y : ℝ)) ≤ Real.log (Y : ℝ) / 30 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hm'log3 : (m' : ℝ) * Real.log 3 ≤ (1 / 10 : ℝ) * Real.log (Y : ℝ) := by
    have hnn : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have := mul_le_mul hm'_le_sqrt hlog3 hnn (Real.sqrt_nonneg _)
    linarith
  have h3pow : ((3 ^ m' : ℕ) : ℝ) = Real.exp ((m' : ℝ) * Real.log 3) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  have hle_exp : ((3 ^ m' : ℕ) : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * Real.log (Y : ℝ)) := by
    rw [h3pow]; exact Real.exp_le_exp.mpr hm'log3
  have h8Y : 8 * 3 ^ m' ≤ Y := by
    have hlog8 : Real.log 8 ≤ 8 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)
      linarith
    have hsum_le : Real.log 8 + (1 / 10 : ℝ) * Real.log (Y : ℝ) ≤ Real.log (Y : ℝ) := by linarith
    have hexp := Real.exp_le_exp.mpr hsum_le
    rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hY_posR] at hexp
    have h8_le : 8 * ((3 ^ m' : ℕ) : ℝ) ≤ (Y : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hle_exp (by norm_num)) hexp
    exact_mod_cast h8_le
  exact ⟨h8Y, hle_exp⟩

/-- Reusable dyadic-core tail bound: for `K_dyad = ⌊(A + 1) * log u / log 2⌋₊ + 1` with `u = log X ≥ 1000`
and `K_dyad * log 2 ≤ u`, `(oddIcc (X / 2^K_dyad)).card / (oddIcc X).card ≤ 8 * u^(-A)`. -/
private theorem oddIcc_dyadic_core_tail_le {X A : ℕ} (hX : 2 ≤ X)
    (hu_1000 : 1000 ≤ Real.log (X : ℝ))
    (hK_le : (((⌊((A : ℝ) + 1) * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ + 1 : ℕ) : ℝ)) *
      Real.log 2 ≤ Real.log (X : ℝ)) :
    ((oddIcc (X / 2 ^ (⌊((A : ℝ) + 1) * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ + 1))).card : ℝ) /
      ((oddIcc X).card : ℝ) ≤ 8 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  set u : ℝ := Real.log (X : ℝ)
  set K_dyad : ℕ := ⌊((A : ℝ) + 1) * Real.log u / Real.log 2⌋₊ + 1
  have hu_pos : 0 < u := by linarith
  have hu_ge1 : 1 ≤ u := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX_posR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [oddIcc_card_eq, oddIcc_card_eq]
  have hden_ge : (X : ℝ) / 2 ≤ (((X + 1) / 2 : ℕ) : ℝ) := by
    have hnat : X ≤ 2 * ((X + 1) / 2) := by omega
    have : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hnum_le : (((X / 2 ^ K_dyad + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K_dyad + 1 := by
    have hnat : (X / 2 ^ K_dyad + 1) / 2 ≤ X / 2 ^ K_dyad + 1 := Nat.div_le_self _ 2
    have hdiv : ((X / 2 ^ K_dyad : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K_dyad := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self X (2 ^ K_dyad)
    have : (((X / 2 ^ K_dyad + 1) / 2 : ℕ) : ℝ) ≤ ((X / 2 ^ K_dyad : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have h2K_ge : u ^ ((A : ℝ) + 1) ≤ (2 : ℝ) ^ K_dyad := by
    have hfl_lt : ((A : ℝ) + 1) * Real.log u / Real.log 2 < (K_dyad : ℝ) := by
      dsimp only [K_dyad]; push_cast; exact Nat.lt_floor_add_one _
    have hmul_lt : ((A : ℝ) + 1) * Real.log u < (K_dyad : ℝ) * Real.log 2 :=
      (div_lt_iff₀ hlog2_pos).mp hfl_lt
    have hexp := Real.exp_le_exp.mpr (le_of_lt hmul_lt)
    rw [mul_comm ((A : ℝ) + 1), ← Real.rpow_def_of_pos hu_pos] at hexp
    have hrhs : Real.exp ((K_dyad : ℝ) * Real.log 2) = (2 : ℝ) ^ K_dyad := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
    rwa [hrhs] at hexp
  have h2K_ge_uA : u ^ (A : ℝ) ≤ (2 : ℝ) ^ K_dyad :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hu_ge1 (by linarith)) h2K_ge
  have hX_ge_2K : (2 : ℝ) ^ K_dyad ≤ (X : ℝ) := by
    have h2 := Real.exp_le_exp.mpr hK_le
    rw [Real.exp_log hX_posR, mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast] at h2
    exact h2
  have hnum_le2 : (((X / 2 ^ K_dyad + 1) / 2 : ℕ) : ℝ) ≤ 2 * ((X : ℝ) / (2 : ℝ) ^ K_dyad) := by
    have : (1 : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K_dyad := by
      rw [one_le_div (by positivity)]; exact hX_ge_2K
    linarith
  calc (((X / 2 ^ K_dyad + 1) / 2 : ℕ) : ℝ) / (((X + 1) / 2 : ℕ) : ℝ)
      ≤ (2 * ((X : ℝ) / (2 : ℝ) ^ K_dyad)) / ((X : ℝ) / 2) :=
        div_le_div₀ (by positivity) hnum_le2 (by positivity) hden_ge
    _ = 4 / (2 : ℝ) ^ K_dyad := by field_simp [ne_of_gt hX_posR]; ring
    _ ≤ 4 / u ^ (A : ℝ) := div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hu_pos _) h2K_ge_uA
    _ = 4 * u ^ (-(A : ℝ)) := by rw [Real.rpow_neg (le_of_lt hu_pos), div_eq_mul_inv]
    _ ≤ 8 * u ^ (-(A : ℝ)) := by
      have hnn : 0 ≤ u ^ (-(A : ℝ)) := Real.rpow_nonneg (le_of_lt hu_pos) _
      linarith

/-- **Unconditional `4.82×`-Past-Terras Superpolynomial Syracuse Equidistribution
(`syrIter_mod_equidist_odd_Icc_superpoly`)**:
For EVERY `A ≥ 1`, EVERY `m` with `Nat.Coprime m 6`, EVERY target residue `a : ZMod m`, and EVERY
window `0 < c₁ ≤ c₂ < 1 / log(4/3)` (extending `4.82×` past Terras's `1 / log 2` threshold!),
there exists `K > 0` such that for ALL `X ≥ 2` and ALL `k` with `c₁ log X ≤ k ≤ c₂ log X`:
`|probOddIcc X (fun N => (syracuseIter k N : ZMod m) = a) - 1 / m| ≤ K * (log X)^(-A)`. -/
theorem syrIter_mod_equidist_odd_Icc_superpoly (A : ℕ) (hA : 1 ≤ A)
    {m : ℕ} (hm : Nat.Coprime m 6) (a : ZMod m)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₂ : c₂ < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X k : ℕ}, 2 ≤ X →
        c₁ * Real.log (X : ℝ) ≤ (k : ℝ) → (k : ℝ) ≤ c₂ * Real.log (X : ℝ) →
        |probOddIcc X (fun N => (syracuseIter k N : ZMod m) = a) - 1 / (m : ℝ)| ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  have : NeZero m := neZero_of_coprime_six hm
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := log_four_thirds_pos_mod
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htvBeta_pos : 0 < tvBeta := by unfold tvBeta; positivity
  set ρ : ℝ := min (c₁ / 2) ((2 / 5 : ℝ) * tvBeta)
  have hρ0 : 0 < ρ := lt_min (by linarith only [hc₁]) (by positivity)
  have hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta := min_le_right _ _
  have hρc₁ : ρ ≤ c₁ / 2 := min_le_left _ _
  obtain ⟨D_A, L_0, C_dyn, hD_pos, hL0_400, hCdyn_pos, htrans⟩ :=
    dynamic_pushforward_transfer_general A hA hρ0 hρle
  have hc2_prod_lt : c₂ * Real.log (4 / 3 : ℝ) < 1 := (lt_div_iff₀ hlog43_pos).mp hc₂
  set δ_gap : ℝ := (1 - c₂ * Real.log (4 / 3 : ℝ)) / 4
  have hδ_pos : 0 < δ_gap := by dsimp only [δ_gap]; linarith only [hc2_prod_lt]
  have hδ_le_quarter : δ_gap ≤ 1 / 4 := by
    have hprod_pos : 0 < c₂ * Real.log (4 / 3 : ℝ) := mul_pos (lt_of_lt_of_le hc₁ hc₁₂) hlog43_pos
    dsimp only [δ_gap]; linarith only [hprod_pos]
  obtain ⟨U₀, hU₀_ge1000, hthresh⟩ := exists_log_scale_threshold A hD_pos hδ_pos L_0
  let C_exp : ℝ := 16 * ((A.factorial : ℝ) / (9 / 10 : ℝ) ^ A) * δ_gap ^ (-(A : ℝ))
  let C_main : ℝ := C_dyn * δ_gap ^ (-(A : ℝ)) + C_exp + 8
  let K : ℝ := max C_main (U₀ ^ (A : ℝ))
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith only [hU₀_ge1000]) _) (le_max_right _ _)
  refine ⟨K, hK_pos, fun {X k} hX2 hk1 hk2 => ?_⟩
  have hX_posR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  set u : ℝ := Real.log (X : ℝ)
  have hu_pos : 0 < u := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hu_big : U₀ ≤ u
  · obtain ⟨hLcur_L0, hLcur_1000, hK_dyad_log2_le, hDA_le, hlog2_small⟩ := hthresh u hu_big
    have hu_1000 : 1000 ≤ u := le_trans hU₀_ge1000 hu_big
    set L_cur : ℝ := δ_gap * u
    set K_dyad : ℕ := ⌊((A : ℝ) + 1) * Real.log u / Real.log 2⌋₊ + 1
    set ε_term : ℝ := 16 * Real.exp (-((9 / 10 : ℝ) * L_cur))
    have hε_nn : 0 ≤ ε_term := by positivity
    have hterm_all : ∀ (Y m' : ℕ) (Z' : ZMod (3 ^ m')) (_ : ℕ),
        L_cur ≤ Real.log (Y : ℝ) →
        Real.log (Y : ℝ) ≤ u →
        m' ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (Y : ℝ))⌋₊ →
        |probDyadicOddMod3 Y m' Z' (fun N => (N : ZMod m) = a) - 1 / (m : ℝ)| ≤ ε_term := by
      intro Y m' Z' _ hLY _ hm'
      have hlogY_1000 : 1000 ≤ Real.log (Y : ℝ) := le_trans hLcur_1000 hLY
      have hY_posR : (0 : ℝ) < (Y : ℝ) := by
        by_contra hle
        have hY0 : Y = 0 := by exact_mod_cast le_antisymm (not_lt.mp hle) (Nat.cast_nonneg Y)
        subst hY0; norm_num at hlogY_1000
      obtain ⟨h8Y, h3m_exp⟩ := three_pow_le_exp_tenth_log hlogY_1000 hm'
      have happ := probDyadicOddMod3_mod_coprime_approx hm a h8Y Z'
      have hY_exp : (Y : ℝ) = Real.exp (Real.log (Y : ℝ)) := (Real.exp_log hY_posR).symm
      have hdiv_le : (16 * ((3 ^ m' : ℕ) : ℝ)) / (Y : ℝ) ≤ ε_term := by
        dsimp only [ε_term]
        calc (16 * ((3 ^ m' : ℕ) : ℝ)) / (Y : ℝ)
            ≤ 16 * Real.exp ((1 / 10 : ℝ) * Real.log (Y : ℝ)) / Real.exp (Real.log (Y : ℝ)) := by
              rw [← hY_exp]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3m_exp (by norm_num)) (le_of_lt hY_posR)
          _ = 16 * Real.exp (-((9 / 10 : ℝ) * Real.log (Y : ℝ))) := by
              rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring
          _ ≤ 16 * Real.exp (-((9 / 10 : ℝ) * L_cur)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hLY])) (by norm_num)
      exact le_trans happ hdiv_le
    have hδu_le : δ_gap * u ≤ (1 / 4 : ℝ) * u := mul_le_mul_of_nonneg_right hδ_le_quarter (le_of_lt hu_pos)
    have hshells : ∀ j < K_dyad,
        |probDyadicOddMod3 (X / 2 ^ j) 0 0 (fun N => (syracuseIter k N : ZMod m) = a) - 1 / (m : ℝ)| ≤
          C_dyn * L_cur ^ (-(A : ℝ)) + ε_term := by
      intro j hj
      set X_j : ℕ := X / 2 ^ j
      have hj_le : (j : ℝ) * Real.log 2 ≤ δ_gap * u :=
        le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hj)) (le_of_lt hlog2_pos))
          hK_dyad_log2_le
      have h2j_le_X : 2 * 2 ^ j ≤ X := by
        have h1 : Real.log (2 * (2 : ℝ) ^ j) ≤ u := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          linarith only [hj_le, hlog2_small, hδu_le, hu_1000]
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log (by positivity), Real.exp_log hX_posR] at h2
        exact_mod_cast h2
      have hXj_pos : 1 ≤ X_j := by
        dsimp only [X_j]; exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr (by omega)
      have hXj_posR : (0 : ℝ) < (X_j : ℝ) := Nat.cast_pos.mpr hXj_pos
      have hlogXj_le : Real.log (X_j : ℝ) ≤ u :=
        Real.log_le_log hXj_posR (by exact_mod_cast Nat.div_le_self X (2 ^ j))
      have hlogXj_lo : u - (j : ℝ) * Real.log 2 - Real.log 2 ≤ Real.log (X_j : ℝ) := by
        have hdiv_ge : (X : ℝ) / (2 * (2 : ℝ) ^ j) ≤ (X_j : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          have hnat : X < (X_j + 1) * 2 ^ j := by
            dsimp only [X_j]
            have hlt := Nat.lt_div_mul_add (a := X) (b := 2 ^ j) (Nat.two_pow_pos j)
            linarith only [hlt]
          have hnat2 : X ≤ 2 * X_j * 2 ^ j :=
            le_trans (le_of_lt hnat) (Nat.mul_le_mul_right _ (by omega))
          have hcast : (X : ℝ) ≤ 2 * (X_j : ℝ) * (2 : ℝ) ^ j := by exact_mod_cast hnat2
          linarith only [hcast]
        have hlog_ge := Real.log_le_log (by positivity) hdiv_ge
        rw [Real.log_div (ne_of_gt hX_posR) (by positivity),
          Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_ge
        linarith only [hlog_ge]
      have hlogXj_ge_half : u / 2 ≤ Real.log (X_j : ℝ) := by
        linarith only [hlogXj_lo, hj_le, hlog2_small, hδu_le, hu_1000]
      have hcond1 : L_cur + D_A * Real.sqrt (Real.log (X_j : ℝ) * Real.log (Real.log (X_j : ℝ))) ≤
          Real.log (X_j : ℝ) - (k : ℝ) * Real.log (4 / 3 : ℝ) := by
        have hsqrt_mono : Real.sqrt (Real.log (X_j : ℝ) * Real.log (Real.log (X_j : ℝ))) ≤
            Real.sqrt (u * Real.log u) := by
          apply Real.sqrt_le_sqrt
          have hlogXj_pos : 0 < Real.log (X_j : ℝ) := by linarith only [hlogXj_ge_half, hu_1000]
          exact mul_le_mul hlogXj_le (Real.log_le_log hlogXj_pos hlogXj_le)
            (Real.log_nonneg (by linarith only [hlogXj_ge_half, hu_1000])) (le_of_lt hu_pos)
        have hDA_j : D_A * Real.sqrt (Real.log (X_j : ℝ) * Real.log (Real.log (X_j : ℝ))) ≤ δ_gap * u :=
          le_trans (mul_le_mul_of_nonneg_left hsqrt_mono (le_of_lt hD_pos)) hDA_le
        have hk_prod : (k : ℝ) * Real.log (4 / 3 : ℝ) ≤ (1 - 4 * δ_gap) * u := by
          have : c₂ * Real.log (4 / 3 : ℝ) = 1 - 4 * δ_gap := by dsimp only [δ_gap]; ring
          calc (k : ℝ) * Real.log (4 / 3 : ℝ)
              ≤ (c₂ * u) * Real.log (4 / 3 : ℝ) := mul_le_mul_of_nonneg_right hk2 (le_of_lt hlog43_pos)
            _ = (1 - 4 * δ_gap) * u := by rw [← this]; ring
        dsimp only [L_cur]; linarith only [hlogXj_lo, hj_le, hlog2_small, hDA_j, hk_prod]
      have hcond2 : k = 0 ∨ ρ * Real.log (X_j : ℝ) ≤ (k : ℝ) := Or.inr (by
        have h1 : ρ * Real.log (X_j : ℝ) ≤ (c₁ / 2) * u :=
          mul_le_mul hρc₁ hlogXj_le (by linarith only [hlogXj_ge_half, hu_1000]) (by linarith only [hc₁])
        linarith only [h1, hk1, hc₁, hu_pos])
      have htr := htrans hLcur_L0 (X := X_j) (m := k) (m₀ := 0)
        hcond1 hcond2 (Nat.zero_le _) (0 : ZMod (3 ^ 0))
        (fun _ N => (N : ZMod m) = a) (fun _ => 1 / (m : ℝ)) ε_term
        (fun _ => ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hm1) (le_of_lt hm_posR)⟩)
        hε_nn
        (fun Y m' Z' S hLY hYXj hm' => hterm_all Y m' Z' S hLY (le_trans hYXj hlogXj_le) hm')
      rw [syrSumExp_const k (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hm1) (le_of_lt hm_posR))] at htr
      exact htr
    have hagg := probOddIcc_sub_le_of_dyadic (X := X) (K := K_dyad) (by omega)
      (fun N => (syracuseIter k N : ZMod m) = a)
      (p := 1 / (m : ℝ)) (ε := C_dyn * L_cur ^ (-(A : ℝ)) + ε_term)
      (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hm1) (le_of_lt hm_posR))
      (by positivity) hshells
    have hp1 : C_dyn * L_cur ^ (-(A : ℝ)) = (C_dyn * δ_gap ^ (-(A : ℝ))) * u ^ (-(A : ℝ)) := by
      dsimp only [L_cur]; rw [Real.mul_rpow (le_of_lt hδ_pos) (le_of_lt hu_pos)]; ring
    have hp2 : ε_term ≤ C_exp * u ^ (-(A : ℝ)) := by
      dsimp only [ε_term, C_exp]
      have hexp := exp_neg_le_factorial_div_pow A (α := 9 / 10) (u := L_cur) (by norm_num) (by linarith only [hLcur_1000])
      calc 16 * Real.exp (-((9 / 10 : ℝ) * L_cur))
          ≤ 16 * (((A.factorial : ℝ) / (9 / 10 : ℝ) ^ A) * L_cur ^ (-(A : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp (by norm_num)
        _ = (16 * ((A.factorial : ℝ) / (9 / 10 : ℝ) ^ A) * δ_gap ^ (-(A : ℝ))) * u ^ (-(A : ℝ)) := by
            dsimp only [L_cur]; rw [Real.mul_rpow (le_of_lt hδ_pos) (le_of_lt hu_pos)]; ring
    have hp3 : ((oddIcc (X / 2 ^ K_dyad)).card : ℝ) / ((oddIcc X).card : ℝ) ≤ 8 * u ^ (-(A : ℝ)) :=
      oddIcc_dyadic_core_tail_le hX2 hu_1000 (by linarith only [hK_dyad_log2_le, hδu_le, hu_1000])
    have htot : |probOddIcc X (fun N => (syracuseIter k N : ZMod m) = a) - 1 / (m : ℝ)| ≤
        C_main * u ^ (-(A : ℝ)) := by
      dsimp only [C_main]; linarith only [hagg, hp1, hp2, hp3]
    exact le_trans htot (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hu_big
    have htriv : |probOddIcc X (fun N => (syracuseIter k N : ZMod m) = a) - 1 / (m : ℝ)| ≤ 1 := by
      have hp0 := probOddIcc_nonneg X (fun N => (syracuseIter k N : ZMod m) = a)
      have hp1 := probOddIcc_le_one X (fun N => (syracuseIter k N : ZMod m) = a)
      have hm_le1 : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm1) (le_of_lt hm_posR)
      have hm_nn : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
      rw [abs_le]; constructor <;> linarith only [hp0, hp1, hm_le1, hm_nn]
    have hu_pow_le : u ^ (A : ℝ) ≤ U₀ ^ (A : ℝ) :=
      Real.rpow_le_rpow (le_of_lt hu_pos) (le_of_lt hu_big) (Nat.cast_nonneg A)
    have h1_le : (1 : ℝ) ≤ K * u ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hu_pos), ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hu_pos _)]
      exact le_trans hu_pow_le (le_max_right _ _)
    exact le_trans htriv h1_le

/-- **Asymptotic `4.82×`-Past-Terras Syracuse Equidistribution (`syrIter_mod_equidist_odd_Icc`)**:
For EVERY `m` with `Nat.Coprime m 6`, EVERY `a : ZMod m`, and EVERY `0 < c < 1 / log(4/3)`:
`probOddIcc X (fun N => (syracuseIter ⌊c * log X⌋₊ N : ZMod m) = a) → 1 / m`. -/
theorem syrIter_mod_equidist_odd_Icc {m : ℕ} (hm : Nat.Coprime m 6) (a : ZMod m)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N => (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ N : ZMod m) = a))
      Filter.atTop (nhds (1 / (m : ℝ))) := by
  obtain ⟨K, hK_pos, hbound⟩ := syrIter_mod_equidist_odd_Icc_superpoly 1 (le_refl 1) hm a
    (c₁ := c / 2) (c₂ := c) (by linarith only [hc0]) (by linarith only [hc0]) hclt
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X₀, hX₀⟩ := exists_nat_gt (Real.exp (max (2 / c) (K / ε) + 2))
  refine ⟨max X₀ 3, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hX_posR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_gt : max (2 / c) (K / ε) + 2 < Real.log (X : ℝ) := by
    have h1 : Real.exp (max (2 / c) (K / ε) + 2) < (X : ℝ) := by
      have hle : (X₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hX
      linarith only [hX₀, hle]
    have := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log (X : ℝ) := by
    have hnn : (0 : ℝ) ≤ max (2 / c) (K / ε) := le_trans (by positivity) (le_max_left _ _)
    exact lt_of_le_of_lt (by linarith only [hnn]) hlog_gt
  have hk1 : (c / 2) * Real.log (X : ℝ) ≤ (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by
    have hfl := Nat.lt_floor_add_one (c * Real.log (X : ℝ))
    have h2c : 2 / c < Real.log (X : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_trans (lt_add_of_pos_right _ (by norm_num)) hlog_gt)
    have h1 : (2 : ℝ) < Real.log (X : ℝ) * c := (div_lt_iff₀ hc0).mp h2c
    linarith only [hfl, h1]
  have hk2 : (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) ≤ c * Real.log (X : ℝ) :=
    Nat.floor_le (by positivity)
  have hb := hbound hX2 hk1 hk2
  rw [Real.dist_eq]
  have hsmall : K * (Real.log (X : ℝ)) ^ (-((1 : ℕ) : ℝ)) < ε := by
    rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_iff₀ hlog_pos]
    have hKe : K / ε < Real.log (X : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_trans (lt_add_of_pos_right _ (by norm_num)) hlog_gt)
    have h2 : K < Real.log (X : ℝ) * ε := (div_lt_iff₀ hε).mp hKe
    linarith only [h2]
  exact lt_of_le_of_lt hb hsmall

/-! ### 2.4 Unconditional `4.82×`-Past-Terras Compressed Collatz Equidistribution (`0 < c < 2 / log(4/3)`) -/

/-- Uniformity of `compIter r N mod M` (`1 ≤ r`, `¬ (3 ∣ M)`) inside ANY dyadic odd mod-`3^{m'}`
progression `dyadicOddMod3 Y m' Z'`, powered by `Core.compIter_add_pow_two`. -/
private theorem probDyadicOddMod3_compIter_mod_not_dvd_three {M : ℕ} (hM : 1 ≤ M) (h3M : ¬ (3 ∣ M))
    (b : ZMod M) {r : ℕ} (hr : 1 ≤ r) {Y m' : ℕ} (hY : 8 * 3 ^ m' ≤ Y) (Z' : ZMod (3 ^ m')) :
    |probDyadicOddMod3 Y m' Z' (fun N => (compIter r N : ZMod M) = b) - 1 / (M : ℝ)| ≤
      (8 * ((2 ^ (r - 1) * 3 ^ m' * M : ℕ) : ℝ)) / (Y : ℝ) := by
  set q : ℕ := 2 * 3 ^ m'
  have hq1 : 1 ≤ q := Nat.succ_le_of_lt (by dsimp only [q]; positivity)
  obtain ⟨r₀, hr₀_lt, hr₀_iff⟩ := exists_unique_mod_two_pow_mul_three_pow 1 m' (r₂ := 1) (by decide) Z'
  simp only [pow_one] at hr₀_lt hr₀_iff
  have hS_eq : dyadicOddMod3 Y m' Z' = (Finset.Ioc (Y / 2) Y).filter (fun N => N % q = r₀) := by
    ext N
    simp only [dyadicOddMod3, Finset.mem_filter, Nat.odd_iff]
    exact ⟨fun h => ⟨h.1, (hr₀_iff N).mp h.2⟩, fun h => ⟨h.1, (hr₀_iff N).mpr h.2⟩⟩
  have hpos_card : 0 < (dyadicOddMod3 Y m' Z').card := card_dyadicOddMod3_pos hY Z'
  have hne : (dyadicOddMod3 Y m' Z').Nonempty := Finset.card_pos.mp hpos_card
  set L₀ : ℕ := (dyadicOddMod3 Y m' Z').min' hne
  have hL₀_mem : L₀ ∈ dyadicOddMod3 Y m' Z' := Finset.min'_mem _ hne
  have hL₀_prop : (Y / 2 < L₀ ∧ L₀ ≤ Y) ∧ L₀ % q = r₀ := by
    rw [hS_eq] at hL₀_mem
    simpa only [Finset.mem_filter, Finset.mem_Ioc] using hL₀_mem
  set N_tot : ℕ := (Y - L₀) / q + 1
  have hN_pos : 0 < N_tot := Nat.succ_pos _
  -- Exact AP enumeration `dyadicOddMod3 Y m' Z' = {L₀ + j * q | j < N_tot}`
  have hmem_ap : ∀ N : ℕ, N ∈ dyadicOddMod3 Y m' Z' ↔ ∃ j < N_tot, N = L₀ + j * q := by
    intro N
    rw [hS_eq]
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hY2, hNY⟩, hNq⟩
      have hL₀_le : L₀ ≤ N := Finset.min'_le _ N (by rw [hS_eq]; simp [Finset.mem_filter, Finset.mem_Ioc, hY2, hNY, hNq])
      have hdvd : q ∣ N - L₀ := by
        have hmod : N ≡ L₀ [MOD q] := by unfold Nat.ModEq; rw [hNq, hL₀_prop.2]
        exact (Nat.modEq_iff_dvd' hL₀_le).mp hmod.symm
      rcases hdvd with ⟨j, hj⟩
      rw [mul_comm] at hj
      refine ⟨j, ?_, by omega⟩
      have hjq : j * q ≤ Y - L₀ := by omega
      have hj_le : j ≤ (Y - L₀) / q := (Nat.le_div_iff_mul_le hq1).mpr hjq
      dsimp only [N_tot]; omega
    · rintro ⟨j, hjN, rfl⟩
      have hj_le : j ≤ (Y - L₀) / q := by dsimp only [N_tot] at hjN; omega
      have hjq : j * q ≤ Y - L₀ := (Nat.le_div_iff_mul_le hq1).mp hj_le
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.add_mul_mod_self_right, hL₀_prop.2]
  have hcard_S : (dyadicOddMod3 Y m' Z').card = N_tot := by
    rw [← Finset.card_range N_tot]
    symm
    refine Finset.card_nbij (fun j => L₀ + j * q) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj ⊢
      exact (hmem_ap _).mpr ⟨j, hj, rfl⟩
    · intro j₁ _ j₂ _ heq; dsimp only at heq
      exact Nat.eq_of_mul_eq_mul_right hq1 (by omega)
    · intro N hN
      simp only [Finset.mem_coe] at hN
      rcases (hmem_ap N).mp hN with ⟨j, hj, rfl⟩
      exact ⟨j, Finset.mem_coe.mpr (Finset.mem_range.mpr hj), rfl⟩
  have hcard_hit : ((dyadicOddMod3 Y m' Z').filter (fun N => (compIter r N : ZMod M) = b)).card =
      ((Finset.range N_tot).filter (fun j => (compIter r (L₀ + j * q) : ZMod M) = b)).card := by
    symm
    refine Finset.card_nbij (fun j => L₀ + j * q) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨(hmem_ap _).mpr ⟨j, hj.1, rfl⟩, hj.2⟩
    · intro j₁ _ j₂ _ heq; dsimp only at heq
      exact Nat.eq_of_mul_eq_mul_right hq1 (by omega)
    · intro N hN
      simp only [Finset.mem_coe, Finset.mem_filter] at hN
      rcases (hmem_ap N).mp hN.1 with ⟨j, hj, rfl⟩
      exact ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hN.2⟩), rfl⟩
  -- Slice `Finset.range N_tot` into blocks of length `B_j := 2^(r - 1) * M`
  set s2 : ℕ := 2 ^ (r - 1)
  have hs2_pos : 0 < s2 := Nat.two_pow_pos (r - 1)
  set B_j : ℕ := s2 * M
  have hBj_pos : 0 < B_j := Nat.mul_pos hs2_pos hM
  have h2r_eq : s2 * q = 2 ^ r * 3 ^ m' := by
    dsimp only [s2, q]
    have hr_eq : r = (r - 1) + 1 := by omega
    conv_rhs => rw [hr_eq, pow_succ]
    ring
  have hblock : ∀ J : ℕ,
      ((Finset.Ico J (J + B_j)).filter (fun j => (compIter r (L₀ + j * q) : ZMod M) = b)).card = s2 := by
    intro J
    let slice : ℕ → Finset ℕ := fun u₀ =>
      ((Finset.range M).filter
        (fun t => (compIter r ((L₀ + (J + u₀) * q) + 2 ^ r * 3 ^ m' * t) : ZMod M) = b)).image
        (fun t => J + u₀ + s2 * t)
    have hflt_eq : (Finset.Ico J (J + B_j)).filter (fun j => (compIter r (L₀ + j * q) : ZMod M) = b) =
        (Finset.range s2).biUnion slice := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_range,
        slice, Finset.mem_image]
      constructor
      · rintro ⟨⟨hJj, hjB⟩, hjb⟩
        refine ⟨(j - J) % s2, Nat.mod_lt _ hs2_pos, (j - J) / s2, ⟨?_, ?_⟩, ?_⟩
        · have hlt : j - J < s2 * M := by dsimp only [B_j] at hjB; omega
          exact (Nat.div_lt_iff_lt_mul hs2_pos).mpr (by rw [mul_comm]; exact hlt)
        · have hdm := Nat.mod_add_div (j - J) s2
          have heq : L₀ + (J + (j - J) % s2) * q + 2 ^ r * 3 ^ m' * ((j - J) / s2) = L₀ + j * q := by
            rw [← h2r_eq]
            calc L₀ + (J + (j - J) % s2) * q + s2 * q * ((j - J) / s2)
                = L₀ + (J + ((j - J) % s2 + s2 * ((j - J) / s2))) * q := by ring
              _ = L₀ + (J + (j - J)) * q := by rw [hdm]
              _ = L₀ + j * q := by congr 2; omega
          rwa [heq]
        · have hdm := Nat.mod_add_div (j - J) s2; omega
      · rintro ⟨u₀, hu₀, t, ⟨htM, htb⟩, rfl⟩
        have hlt : u₀ + s2 * t < s2 * M := by
          have : s2 * (t + 1) ≤ s2 * M := Nat.mul_le_mul_left s2 htM
          linarith
        refine ⟨⟨by omega, by dsimp only [B_j]; omega⟩, ?_⟩
        have heq : L₀ + (J + u₀ + s2 * t) * q = L₀ + (J + u₀) * q + 2 ^ r * 3 ^ m' * t := by
          rw [← h2r_eq]; ring
        rwa [heq]
    have hpair : Set.PairwiseDisjoint (↑(Finset.range s2) : Set ℕ) slice := by
      intro u₁ hu₁ u₂ hu₂ hne_u
      show Disjoint (slice u₁) (slice u₂)
      rw [Finset.disjoint_left]
      intro j h1 h2
      rcases Finset.mem_image.mp h1 with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨t₂, _, heq⟩
      have h1lt : u₁ < s2 := Finset.mem_range.mp hu₁
      have h2lt : u₂ < s2 := Finset.mem_range.mp hu₂
      have hmod : (J + (u₁ + s2 * t₁) - J) % s2 = (J + (u₂ + s2 * t₂) - J) % s2 := by
        rw [← add_assoc, ← add_assoc, heq]
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1lt,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2lt] at hmod
      exact hne_u hmod
    have hcard_slice : ∀ u₀, (slice u₀).card = 1 := by
      intro u₀
      dsimp only [slice]
      rw [Finset.card_image_of_injective _ (fun t₁ t₂ heq => by
        exact Nat.eq_of_mul_eq_mul_left hs2_pos (by omega))]
      exact card_range_compIter_step_eq_one hM h3M (L₀ + (J + u₀) * q) r m' b
    rw [hflt_eq, Finset.card_biUnion hpair]
    simp only [hcard_slice, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  set Q : ℕ := N_tot / B_j
  set R : ℕ := N_tot % B_j
  have hN_eq : N_tot = Q * B_j + R := (Nat.div_add_mod' N_tot B_j).symm
  have hR_lt : R < B_j := Nat.mod_lt N_tot hBj_pos
  have hfull : ∀ k_blk : ℕ,
      ((Finset.range (k_blk * B_j)).filter (fun j => (compIter r (L₀ + j * q) : ZMod M) = b)).card =
        k_blk * s2 := by
    intro k_blk
    induction k_blk with
    | zero => simp
    | succ k_blk ih =>
      have hsplit : Finset.range ((k_blk + 1) * B_j) =
          Finset.range (k_blk * B_j) ∪ Finset.Ico (k_blk * B_j) (k_blk * B_j + B_j) := by
        have hmul : (k_blk + 1) * B_j = k_blk * B_j + B_j := by ring
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (k_blk * B_j)) (Finset.Ico (k_blk * B_j) (k_blk * B_j + B_j)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
        ih, hblock (k_blk * B_j)]
      ring
  have hrange_split : Finset.range N_tot = Finset.range (Q * B_j) ∪ Finset.Ico (Q * B_j) N_tot := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hrange_disj : Disjoint (Finset.range (Q * B_j)) (Finset.Ico (Q * B_j) N_tot) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have hhit_split :
      ((Finset.range N_tot).filter (fun j => (compIter r (L₀ + j * q) : ZMod M) = b)).card =
        Q * s2 + ((Finset.Ico (Q * B_j) N_tot).filter (fun j => (compIter r (L₀ + j * q) : ZMod M) = b)).card := by
    rw [hrange_split, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hrange_disj), hfull Q]
  have hrem_le : ((Finset.Ico (Q * B_j) N_tot).filter (fun j => (compIter r (L₀ + j * q) : ZMod M) = b)).card ≤ R := by
    calc ((Finset.Ico (Q * B_j) N_tot).filter _).card
        ≤ (Finset.Ico (Q * B_j) N_tot).card := Finset.card_filter_le _ _
      _ = R := by rw [Nat.card_Ico]; omega
  have hprob_eq : probDyadicOddMod3 Y m' Z' (fun N => (compIter r N : ZMod M) = b) =
      (((Finset.range N_tot).filter (fun j => (compIter r (L₀ + j * q) : ZMod M) = b)).card : ℝ) / (N_tot : ℝ) := by
    unfold probDyadicOddMod3
    refine congrArg₂ (· / ·) ?_ ?_
    · rw [← hcard_hit]; exact congrArg (fun s : Finset ℕ => (s.card : ℝ)) (by ext N; simp)
    · rw [hcard_S]
  rw [hprob_eq, hhit_split]
  push_cast
  have hN_posR : (0 : ℝ) < (N_tot : ℝ) := Nat.cast_pos.mpr hN_pos
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN_real : (N_tot : ℝ) = (Q : ℝ) * ((s2 : ℝ) * (M : ℝ)) + (R : ℝ) := by
    have : N_tot = Q * (s2 * M) + R := hN_eq
    exact_mod_cast this
  have hdiff : ((Q : ℝ) * (s2 : ℝ) +
        (((Finset.Ico (Q * B_j) N_tot).filter (fun j => (compIter r (L₀ + j * q) : ZMod M) = b)).card : ℝ)) /
        (N_tot : ℝ) - 1 / (M : ℝ) =
      ((((Finset.Ico (Q * B_j) N_tot).filter (fun j => (compIter r (L₀ + j * q) : ZMod M) = b)).card : ℝ) -
        (R : ℝ) / (M : ℝ)) / (N_tot : ℝ) := by
    field_simp [ne_of_gt hN_posR, ne_of_gt hM_posR]
    rw [hN_real]; ring
  rw [hdiff, abs_div, abs_of_pos hN_posR]
  have hnum_le : |(((Finset.Ico (Q * B_j) N_tot).filter
      (fun j => (compIter r (L₀ + j * q) : ZMod M) = b)).card : ℝ) - (R : ℝ) / (M : ℝ)| ≤ (B_j : ℝ) := by
    have hremR : (((Finset.Ico (Q * B_j) N_tot).filter
        (fun j => (compIter r (L₀ + j * q) : ZMod M) = b)).card : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrem_le
    have hR_le_Bj : (R : ℝ) ≤ (B_j : ℝ) := by exact_mod_cast le_of_lt hR_lt
    have hnn : (0 : ℝ) ≤ (((Finset.Ico (Q * B_j) N_tot).filter
        (fun j => (compIter r (L₀ + j * q) : ZMod M) = b)).card : ℝ) := Nat.cast_nonneg _
    have hRM_le : (R : ℝ) / (M : ℝ) ≤ (R : ℝ) := div_le_self (Nat.cast_nonneg R) (by exact_mod_cast hM)
    have hRM_nn : (0 : ℝ) ≤ (R : ℝ) / (M : ℝ) := by positivity
    rw [abs_le]; constructor <;> linarith
  have hN_lo : (Y : ℝ) / (8 * ((3 ^ m' : ℕ) : ℝ)) ≤ (N_tot : ℝ) := by
    have hcard_app := card_dyadicOddMod3_approx Y m' Z'
    have hlo := (abs_le.mp hcard_app).1
    have hY_ge : 8 * ((3 ^ m' : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    have h1 : (1 : ℝ) ≤ (Y : ℝ) / (8 * ((3 ^ m' : ℕ) : ℝ)) := by
      rw [one_le_div (by positivity)]; exact hY_ge
    have h2 : (Y : ℝ) / (4 * ((3 ^ m' : ℕ) : ℝ)) = 2 * ((Y : ℝ) / (8 * ((3 ^ m' : ℕ) : ℝ))) := by ring
    rw [← hcard_S]
    linarith
  have hY_posR : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hY)
  calc |(((Finset.Ico (Q * B_j) N_tot).filter
        (fun j => (compIter r (L₀ + j * q) : ZMod M) = b)).card : ℝ) - (R : ℝ) / (M : ℝ)| / (N_tot : ℝ)
      ≤ (B_j : ℝ) / (N_tot : ℝ) := div_le_div_of_nonneg_right hnum_le (le_of_lt hN_posR)
    _ ≤ (B_j : ℝ) / ((Y : ℝ) / (8 * ((3 ^ m' : ℕ) : ℝ))) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg B_j) (by positivity) hN_lo
    _ = (8 * ((s2 : ℝ) * (3 : ℝ) ^ m' * (M : ℝ))) / (Y : ℝ) := by
        dsimp only [B_j]; push_cast; rw [div_div_eq_mul_div]; ring

open Classical in
private theorem syrSumExp_indicator_const (m : ℕ) (E : ℕ → Prop) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    syrSumExp m (fun S => if E S then c else 0) = c * syrSumLaw m E := by
  have htrunc : ∀ L : ℕ,
      syrSumExpTrunc m (fun S => if E S then c else 0) L = c * syrSumLawTrunc m E L := by
    intro L
    unfold syrSumExpTrunc syrSumLawTrunc
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => by by_cases hE : E S <;> simp [hE, mul_comm]
  have hv1 : ∀ S : ℕ, (if E S then c else 0) ≤ 1 := fun S => by split_ifs <;> linarith
  apply le_antisymm
  · unfold syrSumExp
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    rw [htrunc L]
    have hle : syrSumLawTrunc m E L ≤ syrSumLaw m E :=
      le_csSup (syrSumLawTrunc_bddAbove m E) ⟨L, rfl⟩
    exact mul_le_mul_of_nonneg_left hle hc0
  · by_cases hc_eq : c = 0
    · subst hc_eq
      rw [zero_mul]
      exact syrSumExp_nonneg m (fun S => by split_ifs <;> norm_num) hv1
    · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_eq)
      rw [← le_div_iff₀' hc_pos]
      unfold syrSumLaw
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨L, rfl⟩
      rw [le_div_iff₀' hc_pos, ← htrunc L]
      exact syrSumExpTrunc_le_syrSumExp m hv1 L

private theorem syrSumLaw_not_abs_le_chernoff {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 ≤ lam) :
    syrSumLaw m (fun S => ¬ (|(S : ℝ) - 2 * (m : ℝ)| ≤ lam)) ≤
      2 * (Real.exp (-(lam ^ 2 / (12 * (m : ℝ)))) + Real.exp (-(lam / 6))) := by
  set M_cut : ℕ := ⌊2 * (m : ℝ) + lam⌋₊ + 1
  have hM_gt : 2 * (m : ℝ) + lam < (M_cut : ℝ) := by
    dsimp only [M_cut]; push_cast; exact Nat.lt_floor_add_one _
  have hch := syrSumProb_two_sided_chernoff (M := M_cut) hm hlam hM_gt
  have hgood_ge :
      ∑ S ∈ (Finset.range M_cut).filter (fun S : ℕ => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam), syrSumProb m S ≤
        syrSumLaw m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam) := by
    have htr : syrSumLawTrunc m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam) M_cut ≤
        syrSumLaw m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam) :=
      le_csSup (syrSumLawTrunc_bddAbove m _) ⟨M_cut, rfl⟩
    convert htr using 1
    unfold syrSumLawTrunc
    rfl
  have hcompl := syrSumLaw_add_compl m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam)
  linarith

private theorem probDyadicOddMod3_zero_of_forall {Y m' : ℕ} {Z' : ZMod (3 ^ m')} {P : ℕ → Prop}
    (h : ∀ N ∈ dyadicOddMod3 Y m' Z', ¬ P N) :
    probDyadicOddMod3 Y m' Z' P = 0 := by
  have hcongr : probDyadicOddMod3 Y m' Z' P = probDyadicOddMod3 Y m' Z' (fun _ => False) :=
    probDyadicOddMod3_congr Y m' Z' fun N hN => by simp [h N hN]
  rw [hcongr]
  unfold probDyadicOddMod3
  simp

private theorem probDyadicOddMod3_symm_diff_le (X m₀ : ℕ) (Z₀ : ZMod (3 ^ m₀))
    {E₁ E₂ Bad : ℕ → Prop}
    (hagree : ∀ N ∈ dyadicOddMod3 X m₀ Z₀, ¬ Bad N → (E₁ N ↔ E₂ N)) :
    |probDyadicOddMod3 X m₀ Z₀ E₁ - probDyadicOddMod3 X m₀ Z₀ E₂| ≤
      probDyadicOddMod3 X m₀ Z₀ Bad := by
  classical
  have hdir : ∀ F₁ F₂ : ℕ → Prop,
      (∀ N ∈ dyadicOddMod3 X m₀ Z₀, F₁ N → F₂ N ∨ Bad N) →
      probDyadicOddMod3 X m₀ Z₀ F₁ ≤ probDyadicOddMod3 X m₀ Z₀ F₂ + probDyadicOddMod3 X m₀ Z₀ Bad := by
    intro F₁ F₂ himp
    unfold probDyadicOddMod3
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hsub : (dyadicOddMod3 X m₀ Z₀).filter F₁ ⊆
        (dyadicOddMod3 X m₀ Z₀).filter F₂ ∪ (dyadicOddMod3 X m₀ Z₀).filter Bad := by
      intro N hN
      simp only [Finset.mem_filter, Finset.mem_union] at hN ⊢
      rcases himp N hN.1 hN.2 with h2 | hb
      · exact Or.inl ⟨hN.1, h2⟩
      · exact Or.inr ⟨hN.1, hb⟩
    have hcard : ((dyadicOddMod3 X m₀ Z₀).filter F₁).card ≤
        ((dyadicOddMod3 X m₀ Z₀).filter F₂).card + ((dyadicOddMod3 X m₀ Z₀).filter Bad).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    exact_mod_cast hcard
  have h1 := hdir E₁ E₂ (fun N hN h1 => by
    by_cases hb : Bad N
    · exact Or.inr hb
    · exact Or.inl ((hagree N hN hb).mp h1))
  have h2 := hdir E₂ E₁ (fun N hN h2 => by
    by_cases hb : Bad N
    · exact Or.inr hb
    · exact Or.inl ((hagree N hN hb).mpr h2))
  rw [abs_le]; constructor <;> linarith

private theorem compIter_two_pow_mul (v N : ℕ) : compIter v (2 ^ v * N) = N := by
  induction v with
  | zero => simp [compIter_zero]
  | succ v ih =>
    rw [compIter_succ, pow_succ', mul_assoc, compStep_even (by omega),
      Nat.mul_div_right _ (by decide)]
    exact ih

private theorem twoVal_two_pow_mul_odd_mod {M : ℕ} (hModd : Odd M) (v : ℕ) :
    twoVal (2 ^ v * M) = v := by
  induction v with
  | zero =>
    rw [pow_zero, one_mul]
    exact twoVal_odd (Nat.odd_iff.mp hModd)
  | succ v ih =>
    have hMpos : 0 < M := by rcases hModd with ⟨k, rfl⟩; omega
    have hne : 2 * (2 ^ v * M) ≠ 0 := by positivity
    rw [pow_succ', mul_assoc, twoVal_even hne (by omega), Nat.mul_div_right _ (by decide), ih]

/-- Elementary `2^v`-shell reduction from `probIcc` to `probOddIcc`:
if `|probOddIcc (X / 2^v) (fun M => P (2^v * M)) - p| ≤ ε` for all `v < K`, then
`|probIcc X P - p| ≤ ε + 1 / 2^K`. -/
private theorem probIcc_sub_le_of_oddIcc_pow_two_mod {X K : ℕ} (hX1 : 1 ≤ X) (P : ℕ → Prop) {p ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hshells : ∀ v < K, |probOddIcc (X / 2 ^ v) (fun M => P (2 ^ v * M)) - p| ≤ ε) :
    |probIcc X P - p| ≤ ε + 1 / (2 : ℝ) ^ K := by
  classical
  let S_v : ℕ → Finset ℕ := fun v => (oddIcc (X / 2 ^ v)).image (fun M => 2 ^ v * M)
  let S_hi : Finset ℕ := (Finset.Icc 1 X).filter (fun n => K ≤ twoVal n)
  have hinj : ∀ v, Set.InjOn (fun M : ℕ => 2 ^ v * M) ↑(oddIcc (X / 2 ^ v)) := by
    intro v M₁ _ M₂ _ hEq; exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) hEq
  have hS_v_mem : ∀ v n, n ∈ S_v v ↔ n ∈ Finset.Icc 1 X ∧ twoVal n = v := by
    intro v n
    constructor
    · intro hn
      rcases Finset.mem_image.mp hn with ⟨M, hM, rfl⟩
      rcases Finset.mem_filter.mp hM with ⟨hMIcc, hModd⟩
      rcases Finset.mem_Icc.mp hMIcc with ⟨hM1, hMle⟩
      have h2pos : 0 < 2 ^ v := Nat.two_pow_pos v
      have hprod_le : 2 ^ v * M ≤ X := le_trans (Nat.mul_le_mul_left (2 ^ v) hMle) (Nat.mul_div_le X (2 ^ v))
      exact ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hprod_le⟩, twoVal_two_pow_mul_odd_mod hModd v⟩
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
    rw [Finset.disjoint_left]; intro n hhi hbi
    have hge : K ≤ twoVal n := (Finset.mem_filter.mp hhi).2
    rcases Finset.mem_biUnion.mp hbi with ⟨v, hv, hnv⟩
    have hlt : v < K := Finset.mem_range.mp hv
    have heq : twoVal n = v := ((hS_v_mem v n).mp hnv).2
    omega
  have hpair : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) S_v := by
    intro v₁ _ v₂ _ hne
    show Disjoint (S_v v₁) (S_v v₂)
    rw [Finset.disjoint_left]; intro n hn₁ hn₂
    exact hne (((hS_v_mem v₁ n).mp hn₁).2.symm.trans ((hS_v_mem v₂ n).mp hn₂).2)
  have hcard_Sv : ∀ v, (S_v v).card = (oddIcc (X / 2 ^ v)).card := fun v =>
    Finset.card_image_of_injOn (hinj v)
  have hcard_Sv_P : ∀ v, ((S_v v).filter P).card =
      ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card := by
    intro v
    have hfilt : (S_v v).filter P =
        ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).image (fun M => 2 ^ v * M) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_image, S_v]
      constructor
      · rintro ⟨⟨M, hM, rfl⟩, hp⟩; exact ⟨M, ⟨hM, hp⟩, rfl⟩
      · rintro ⟨M, ⟨hM, hp⟩, rfl⟩; exact ⟨⟨M, hM, rfl⟩, hp⟩
    rw [hfilt]
    exact Finset.card_image_of_injOn ((hinj v).mono fun M hM => (Finset.mem_filter.mp hM).1)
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
    have hpartP : (Finset.Icc 1 X).filter P =
        S_hi.filter P ∪ (Finset.range K).biUnion (fun v => (S_v v).filter P) := by
      rw [hpart, Finset.filter_union, Finset.filter_biUnion]
    have hdisjP : Disjoint (S_hi.filter P) ((Finset.range K).biUnion (fun v => (S_v v).filter P)) := by
      rw [← Finset.filter_biUnion]; exact Finset.disjoint_filter_filter hdisj
    have hpairP : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun v => (S_v v).filter P) := by
      intro v₁ hv₁ v₂ hv₂ hne
      exact Finset.disjoint_filter_filter (hpair hv₁ hv₂ hne)
    have hnat : ((Finset.Icc 1 X).filter P).card =
        (S_hi.filter P).card +
          ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card := by
      calc ((Finset.Icc 1 X).filter P).card
          = (S_hi.filter P).card + ∑ v ∈ Finset.range K, ((S_v v).filter P).card := by
            rw [hpartP, Finset.card_union_of_disjoint hdisjP, Finset.card_biUnion hpairP]
        _ = (S_hi.filter P).card +
              ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card := by
            congr 1; exact Finset.sum_congr rfl fun v _ => hcard_Sv_P v
    exact_mod_cast hnat
  have hShi_le : (S_hi.card : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K := by
    have hsub : S_hi ⊆ (Finset.Icc 1 (X / 2 ^ K)).image (fun q => 2 ^ K * q) := by
      intro n hn
      simp only [S_hi, Finset.mem_filter, Finset.mem_Icc] at hn
      have hdvd : 2 ^ K ∣ n := by
        refine ⟨2 ^ (twoVal n - K) * stripTwos n, ?_⟩
        have hadd : K + (twoVal n - K) = twoVal n := by omega
        calc n = 2 ^ twoVal n * stripTwos n := (twoVal_mul_stripTwos n).symm
          _ = 2 ^ (K + (twoVal n - K)) * stripTwos n := by rw [hadd]
          _ = 2 ^ K * (2 ^ (twoVal n - K) * stripTwos n) := by rw [pow_add, mul_assoc]
      rcases hdvd with ⟨q, rfl⟩
      simp only [Finset.mem_image, Finset.mem_Icc]
      refine ⟨q, ⟨?_, ?_⟩, rfl⟩
      · by_contra hq0; have : q = 0 := by omega
        subst this; omega
      · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos K)).mpr (by rw [mul_comm]; exact hn.1.2)
    have hcard_le : S_hi.card ≤ X / 2 ^ K := by
      calc S_hi.card ≤ ((Finset.Icc 1 (X / 2 ^ K)).image (fun q => 2 ^ K * q)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (X / 2 ^ K)).card := Finset.card_image_le
        _ = X / 2 ^ K := by simp
    rw [le_div_iff₀ (by positivity)]
    have hnat : S_hi.card * 2 ^ K ≤ X := le_trans (Nat.mul_le_mul_right _ hcard_le) (Nat.div_mul_le_self X (2 ^ K))
    exact_mod_cast hnat
  have hprob_eq : probIcc X P = (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) := by
    unfold probIcc; rfl
  rw [hprob_eq]
  have hnum_diff : |(((Finset.Icc 1 X).filter P).card : ℝ) - p * (X : ℝ)| ≤
      ε * (X : ℝ) + (S_hi.card : ℝ) := by
    have hshell_diff : ∀ v ∈ Finset.range K,
        |(((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
          p * ((oddIcc (X / 2 ^ v)).card : ℝ)| ≤ ε * ((oddIcc (X / 2 ^ v)).card : ℝ) := by
      intro v hv
      have hvK : v < K := Finset.mem_range.mp hv
      by_cases h0 : (oddIcc (X / 2 ^ v)).card = 0
      · have hflt0 : ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card = 0 :=
          Nat.eq_zero_of_le_zero (h0 ▸ Finset.card_filter_le _ _)
        simp [h0, hflt0]
      · have hc_pos : (0 : ℝ) < ((oddIcc (X / 2 ^ v)).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hsh := hshells v hvK
        unfold probOddIcc at hsh
        have hrew : (((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) /
            ((oddIcc (X / 2 ^ v)).card : ℝ) - p =
          ((((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
            p * ((oddIcc (X / 2 ^ v)).card : ℝ)) / ((oddIcc (X / 2 ^ v)).card : ℝ) := by
          rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hc_pos)]
        rw [hrew, abs_div, abs_of_pos hc_pos, div_le_iff₀ hc_pos] at hsh
        exact hsh
    have hhi_diff : |((S_hi.filter P).card : ℝ) - p * (S_hi.card : ℝ)| ≤ (S_hi.card : ℝ) := by
      have h1 : ((S_hi.filter P).card : ℝ) ≤ (S_hi.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      have h2 : (0 : ℝ) ≤ ((S_hi.filter P).card : ℝ) := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ (S_hi.card : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> nlinarith
    have hdecomp : (((Finset.Icc 1 X).filter P).card : ℝ) - p * (X : ℝ) =
        (((S_hi.filter P).card : ℝ) - p * (S_hi.card : ℝ)) +
          ∑ v ∈ Finset.range K,
            ((((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
              p * ((oddIcc (X / 2 ^ v)).card : ℝ)) := by
      rw [hcard_P, hcard_total, mul_add, Finset.mul_sum, Finset.sum_sub_distrib]; ring
    rw [hdecomp]
    calc |(((S_hi.filter P).card : ℝ) - p * (S_hi.card : ℝ)) +
            ∑ v ∈ Finset.range K,
              ((((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
                p * ((oddIcc (X / 2 ^ v)).card : ℝ))|
        ≤ |((S_hi.filter P).card : ℝ) - p * (S_hi.card : ℝ)| +
          ∑ v ∈ Finset.range K,
            |(((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
              p * ((oddIcc (X / 2 ^ v)).card : ℝ)| :=
          le_trans (abs_add_le _ _) (add_le_add_right (Finset.abs_sum_le_sum_abs _ (Finset.range K)) _)
      _ ≤ (S_hi.card : ℝ) + ∑ v ∈ Finset.range K, ε * ((oddIcc (X / 2 ^ v)).card : ℝ) :=
          add_le_add hhi_diff (Finset.sum_le_sum hshell_diff)
      _ = (S_hi.card : ℝ) + ε * ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ ε * (X : ℝ) + (S_hi.card : ℝ) := by
          have hsum_le : ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) := by
            have : (0 : ℝ) ≤ (S_hi.card : ℝ) := Nat.cast_nonneg _
            linarith
          nlinarith
  have hrew : (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) - p =
      ((((Finset.Icc 1 X).filter P).card : ℝ) - p * (X : ℝ)) / (X : ℝ) := by
    field_simp [ne_of_gt hX_pos]
  rw [hrew, abs_div, abs_of_pos hX_pos, div_le_iff₀ hX_pos]
  have h1 : (ε + 1 / (2 : ℝ) ^ K) * (X : ℝ) = ε * (X : ℝ) + (X : ℝ) / (2 : ℝ) ^ K := by ring
  rw [h1]; linarith

/-- **Unconditional `4.82×`-Past-Terras Superpolynomial Compressed Collatz Equidistribution on ALL
`[1, X]` for EVERY `¬ (3 ∣ M)` (`compIter_mod_not_dvd_three_equidist_Icc_superpoly`)**:
For EVERY `A ≥ 1`, EVERY `M ≥ 1` with `¬ (3 ∣ M)` (covering `M = 2^a`, `M = m` coprime to `6`,
and `M = 2^a * m`), EVERY target residue `b : ZMod M`, and EVERY `0 < c < 2 / log(4/3)`
(extending `4.82×` past Terras's `1 / log 2` threshold!), there exists `K > 0` such that for
ALL `X ≥ 2`:
`|probIcc X (fun n => (compIter ⌊c * log X⌋₊ n : ZMod M) = b) - 1 / M| ≤ K * (log X)^(-A)`. -/
theorem compIter_mod_not_dvd_three_equidist_Icc_superpoly (A : ℕ) (hA : 1 ≤ A)
    {M : ℕ} (hM : 1 ≤ M) (h3M : ¬ (3 ∣ M)) (b : ZMod M)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 2 ≤ X →
        |probIcc X (fun n => (compIter ⌊c * Real.log (X : ℝ)⌋₊ n : ZMod M) = b) - 1 / (M : ℝ)| ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_le1 : 1 / (M : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hM) (le_of_lt hM_posR)
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := log_four_thirds_pos_mod
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have htvBeta_pos : 0 < tvBeta := by unfold tvBeta; positivity
  -- Split `(c / 2) * log(4/3) < 1` with explicit 5-way slack `δ_gap` and Chernoff half-width `δ_syr`
  have hc_half_lt : (c / 2) * Real.log (4 / 3 : ℝ) < 1 := by
    have h1 := (lt_div_iff₀ hlog43_pos).mp hclt; linarith
  set δ_gap : ℝ := (1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 5
  have hδ_pos : 0 < δ_gap := by dsimp only [δ_gap]; linarith
  have hδ_le_fifth : δ_gap ≤ 1 / 5 := by
    dsimp only [δ_gap]; nlinarith [mul_pos hc0 hlog43_pos]
  set δ_syr : ℝ := min (c / 10) (δ_gap / (20 * Real.log 2))
  have hδsyr_pos : 0 < δ_syr := lt_min (by linarith) (by positivity)
  have hδsyr_c : δ_syr ≤ c / 10 := min_le_left _ _
  have hδsyr_gap : δ_syr * (20 * Real.log 2) ≤ δ_gap :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  set c_syr : ℝ := c / 2 - δ_syr
  have hcsyr_pos : 0 < c_syr := by dsimp only [c_syr]; linarith
  set ρ : ℝ := min (c_syr / 2) ((2 / 5 : ℝ) * tvBeta)
  have hρ0 : 0 < ρ := lt_min (by linarith) (by positivity)
  have hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta := min_le_right _ _
  have hρc : ρ ≤ c_syr / 2 := min_le_left _ _
  obtain ⟨D_A, L_0, C_dyn, hD_pos, hL0_400, hCdyn_pos, htrans⟩ :=
    dynamic_pushforward_transfer_general A hA hρ0 hρle
  set δ_small : ℝ := min δ_gap (δ_syr / 4)
  have hδsm_pos : 0 < δ_small := lt_min hδ_pos (by linarith)
  obtain ⟨U₀_base, hU₀b_1000, hthresh⟩ := exists_log_scale_threshold A hD_pos hδsm_pos L_0
  let U₀ : ℝ := max U₀_base (max (100 / δ_syr) (100 / c_syr))
  have hU₀_1000 : 1000 ≤ U₀ := le_trans hU₀b_1000 (le_max_left _ _)
  -- Exponential decay rate `α_ch` for the two-sided Chernoff tail of `S`
  set α_ch : ℝ := min (δ_syr ^ 2 / (12 * c_syr)) (δ_syr / 6)
  have hαch_pos : 0 < α_ch := lt_min (by positivity) (by linarith)
  let C_term : ℝ := 8 * (M : ℝ) * ((A.factorial : ℝ) / (7 / 10 : ℝ) ^ A) * δ_gap ^ (-(A : ℝ))
  let C_ch : ℝ := 8 * ((A.factorial : ℝ) / α_ch ^ A)
  let C_main : ℝ := 2 * C_dyn * δ_gap ^ (-(A : ℝ)) + C_term + C_ch + 16
  let K : ℝ := max C_main (U₀ ^ (A : ℝ))
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) (le_max_right _ _)
  refine ⟨K, hK_pos, fun {X} hX2 => ?_⟩
  have hX_posR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  set u : ℝ := Real.log (X : ℝ)
  have hu_pos : 0 < u := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hu_big : U₀ ≤ u
  · have hu_base : U₀_base ≤ u := le_trans (le_max_left _ _) hu_big
    obtain ⟨hL_sm_L0, hL_sm_1000, hK_sh_log2_sm, hDA_sm, hlog2_sm⟩ := hthresh u hu_base
    have hu_1000 : 1000 ≤ u := le_trans hU₀_1000 hu_big
    have hu_ge1 : 1 ≤ u := by linarith
    have hδsm_le_gap : δ_small ≤ δ_gap := min_le_left _ _
    have hδsm_le_syr : δ_small ≤ δ_syr / 4 := min_le_right _ _
    have hδsyr_u_100 : 100 ≤ δ_syr * u := by
      have h1 : 100 / δ_syr ≤ u := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hu_big)
      linarith [(div_le_iff₀ hδsyr_pos).mp h1]
    have hcsyr_u_100 : 100 ≤ c_syr * u := by
      have h1 : 100 / c_syr ≤ u := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hu_big)
      linarith [(div_le_iff₀ hcsyr_pos).mp h1]
    set L_cur : ℝ := δ_gap * u
    have hLcur_ge_sm : δ_small * u ≤ L_cur := mul_le_mul_of_nonneg_right hδsm_le_gap (le_of_lt hu_pos)
    have hLcur_L0 : L_0 ≤ L_cur := le_trans hL_sm_L0 hLcur_ge_sm
    have hLcur_1000 : 1000 ≤ L_cur := le_trans hL_sm_1000 hLcur_ge_sm
    set k_X : ℕ := ⌊c * u⌋₊
    set m_syr : ℕ := ⌊c_syr * u⌋₊
    have hm_syr_ge1 : 1 ≤ m_syr := by
      have h1 : (99 : ℝ) ≤ (m_syr : ℝ) := by
        have hfl := Nat.lt_floor_add_one (c_syr * u); linarith
      have : (1 : ℝ) ≤ (m_syr : ℝ) := by linarith
      exact_mod_cast this
    have hm_syr_le : (m_syr : ℝ) ≤ c_syr * u := Nat.floor_le (by positivity)
    have hm_syr_ge_half : (c_syr / 2) * u ≤ (m_syr : ℝ) := by
      have hfl := Nat.lt_floor_add_one (c_syr * u); linarith
    set K_sh : ℕ := ⌊((A : ℝ) + 1) * Real.log u / Real.log 2⌋₊ + 1
    have hKsh_log2_gap : (K_sh : ℝ) * Real.log 2 ≤ δ_gap * u := le_trans hK_sh_log2_sm hLcur_ge_sm
    have hKsh_le_syr : (K_sh : ℝ) ≤ (δ_syr / 2) * u := by
      have h1 : (K_sh : ℝ) * Real.log 2 ≤ (δ_syr / 4) * u :=
        le_trans hK_sh_log2_sm (mul_le_mul_of_nonneg_right hδsm_le_syr (le_of_lt hu_pos))
      nlinarith
    have h2Ksh_ge_uA : u ^ (A : ℝ) ≤ (2 : ℝ) ^ K_sh := by
      have hfl_lt : ((A : ℝ) + 1) * Real.log u / Real.log 2 < (K_sh : ℝ) := by
        dsimp only [K_sh]; push_cast; exact Nat.lt_floor_add_one _
      have hmul_lt : ((A : ℝ) + 1) * Real.log u < (K_sh : ℝ) * Real.log 2 :=
        (div_lt_iff₀ hlog2_pos).mp hfl_lt
      have hexp := Real.exp_le_exp.mpr (le_of_lt hmul_lt)
      rw [mul_comm ((A : ℝ) + 1), ← Real.rpow_def_of_pos hu_pos] at hexp
      have hrhs : Real.exp ((K_sh : ℝ) * Real.log 2) = (2 : ℝ) ^ K_sh := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
      rw [hrhs] at hexp
      exact le_trans (Real.rpow_le_rpow_of_exponent_le hu_ge1 (by linarith)) hexp
    -- Typical `S`-window `W` and its Chernoff tail bound `≤ 4 * exp(-(α_ch * u))`
    let W : ℕ → Prop := fun S => |(S : ℝ) - 2 * (m_syr : ℝ)| ≤ δ_syr * u
    have hW_tail : syrSumLaw m_syr (fun S => ¬ W S) ≤ 4 * Real.exp (-(α_ch * u)) := by
      have hch := syrSumLaw_not_abs_le_chernoff hm_syr_ge1 (lam := δ_syr * u) (by positivity)
      have h1 : α_ch * u ≤ (δ_syr * u) ^ 2 / (12 * (m_syr : ℝ)) := by
        have hm_posR : (0 : ℝ) < (m_syr : ℝ) := Nat.cast_pos.mpr hm_syr_ge1
        have hstep1 : α_ch * u ≤ (δ_syr ^ 2 / (12 * c_syr)) * u :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hu_pos)
        have hstep2 : (δ_syr ^ 2 / (12 * c_syr)) * u = (δ_syr * u) ^ 2 / (12 * (c_syr * u)) := by
          field_simp [ne_of_gt hcsyr_pos, ne_of_gt hu_pos]
        have hstep3 : (δ_syr * u) ^ 2 / (12 * (c_syr * u)) ≤ (δ_syr * u) ^ 2 / (12 * (m_syr : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hm_syr_le])
        linarith only [hstep1, hstep2, hstep3]
      have h2 : α_ch * u ≤ (δ_syr * u) / 6 := by
        have h := mul_le_mul_of_nonneg_right (min_le_right (δ_syr ^ 2 / (12 * c_syr)) (δ_syr / 6)) (le_of_lt hu_pos)
        linarith only [h]
      have he1 : Real.exp (-((δ_syr * u) ^ 2 / (12 * (m_syr : ℝ)))) ≤ Real.exp (-(α_ch * u)) :=
        Real.exp_le_exp.mpr (by linarith only [h1])
      have he2 : Real.exp (-((δ_syr * u) / 6)) ≤ Real.exp (-(α_ch * u)) :=
        Real.exp_le_exp.mpr (by linarith only [h2])
      linarith only [hch, he1, he2]
    set ε_term : ℝ := 8 * (M : ℝ) * Real.exp (-((7 / 10 : ℝ) * L_cur))
    have hε_nn : 0 ≤ ε_term := by positivity
    set ε_dyad : ℝ := 2 * C_dyn * L_cur ^ (-(A : ℝ)) + ε_term + 2 * syrSumLaw m_syr (fun S => ¬ W S)
    have hε_dyad_nn : 0 ≤ ε_dyad := by
      dsimp only [ε_dyad]
      have := syrSumLaw_nonneg m_syr (fun S => ¬ W S)
      positivity
    have hLcur_le_fifth : L_cur ≤ (1 / 5 : ℝ) * u := mul_le_mul_of_nonneg_right hδ_le_fifth (le_of_lt hu_pos)
    have hlog2_le_Lcur : Real.log 2 ≤ L_cur := le_trans hlog2_sm hLcur_ge_sm
    have hc_ge_syr : δ_syr * u ≤ (c / 10) * u := mul_le_mul_of_nonneg_right hδsyr_c (le_of_lt hu_pos)
    -- Bound each `2^v`-shell (`v < K_sh`) by `ε_dyad + 8 * u^(-A)`
    have hv_shells : ∀ v < K_sh,
        |probOddIcc (X / 2 ^ v) (fun N => (compIter k_X (2 ^ v * N) : ZMod M) = b) - 1 / (M : ℝ)| ≤
          ε_dyad + 8 * u ^ (-(A : ℝ)) := by
      intro v hv
      have hv_le_kX : v ≤ k_X := by
        have hv_le : (v : ℝ) ≤ (δ_syr / 2) * u := le_trans (Nat.cast_le.mpr (le_of_lt hv)) hKsh_le_syr
        have hkX_gt : c * u - 1 < (k_X : ℝ) := Nat.sub_one_lt_floor (c * u)
        have hle_R : (v : ℝ) ≤ (k_X : ℝ) := by linarith only [hv_le, hkX_gt, hc_ge_syr, hδsyr_u_100]
        exact_mod_cast hle_R
      set k' : ℕ := k_X - v
      have hrewrite_pred : ∀ N : ℕ, compIter k_X (2 ^ v * N) = compIter k' N := by
        intro N
        have hadd : k' + v = k_X := Nat.sub_add_cancel hv_le_kX
        rw [← hadd, compIter_add, compIter_two_pow_mul]
      simp only [hrewrite_pred]
      set X_v : ℕ := X / 2 ^ v
      have hv_log2 : (v : ℝ) * Real.log 2 ≤ L_cur :=
        le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hv)) (le_of_lt hlog2_pos)) hKsh_log2_gap
      have h2v_le_X : 2 * 2 ^ v ≤ X := by
        have h1 : Real.log (2 * (2 : ℝ) ^ v) ≤ u := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          linarith only [hv_log2, hlog2_le_Lcur, hLcur_le_fifth, hu_1000]
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log (by positivity), Real.exp_log hX_posR] at h2
        exact_mod_cast h2
      have hXv_pos : 1 ≤ X_v := (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr (by omega)
      have hXv_posR : (0 : ℝ) < (X_v : ℝ) := Nat.cast_pos.mpr hXv_pos
      -- Check `S ∈ W → 1 ≤ k' - S` and `(k' - S - 1) * log 2 ≤ (1/5) * L_cur`
      have hW_rem_bounds : ∀ S : ℕ, W S →
          1 ≤ k' - S ∧ (((k' - S - 1 : ℕ) : ℝ)) * Real.log 2 ≤ (1 / 5 : ℝ) * L_cur := by
        intro S hWS
        have hS_hi : (S : ℝ) ≤ 2 * (m_syr : ℝ) + δ_syr * u := by linarith only [(abs_le.mp hWS).2]
        have hS_lo : 2 * (m_syr : ℝ) - δ_syr * u ≤ (S : ℝ) := by linarith only [(abs_le.mp hWS).1]
        have hv_le : (v : ℝ) ≤ (δ_syr / 2) * u := le_trans (Nat.cast_le.mpr (le_of_lt hv)) hKsh_le_syr
        have hkX_lo : c * u - 1 < (k_X : ℝ) := Nat.sub_one_lt_floor (c * u)
        have hkX_hi : (k_X : ℝ) ≤ c * u := Nat.floor_le (by positivity)
        have hm_lo : c_syr * u - 1 < (m_syr : ℝ) := Nat.sub_one_lt_floor (c_syr * u)
        have hk'_eq : (k' : ℝ) = (k_X : ℝ) - (v : ℝ) := Nat.cast_sub hv_le_kX
        have hk'_lo : (c - δ_syr / 2) * u - 1 ≤ (k' : ℝ) := by linarith only [hk'_eq, hkX_lo, hv_le]
        have hS_lt_k' : S + 1 ≤ k' := by
          have hm_hi' : (m_syr : ℝ) ≤ (c / 2 - δ_syr) * u := hm_syr_le
          have h1 : (S : ℝ) + 1 ≤ (k' : ℝ) := by linarith only [hS_hi, hm_hi', hk'_lo, hδsyr_u_100]
          exact_mod_cast h1
        have hrem_hi : ((k' - S - 1 : ℕ) : ℝ) ≤ 3 * δ_syr * u + 2 := by
          have hv_nn : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
          have h1 : (k' : ℝ) ≤ c * u := by linarith only [hk'_eq, hkX_hi, hv_nn]
          have hnat : (k' - S - 1) + S ≤ k' := by omega
          have h2 : ((k' - S - 1 : ℕ) : ℝ) + (S : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hnat
          have hm_lo' : (c / 2 - δ_syr) * u - 1 < (m_syr : ℝ) := hm_lo
          linarith only [h1, h2, hS_lo, hm_lo']
        refine ⟨by omega, ?_⟩
        have hmul : ((k' - S - 1 : ℕ) : ℝ) * Real.log 2 ≤ (3 * δ_syr * u + 2) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hrem_hi (le_of_lt hlog2_pos)
        have h320 : 3 * δ_syr * Real.log 2 ≤ (3 / 20 : ℝ) * δ_gap := by linarith only [hδsyr_gap]
        have h320u : 3 * δ_syr * u * Real.log 2 ≤ (3 / 20 : ℝ) * L_cur := by
          have h := mul_le_mul_of_nonneg_right h320 (le_of_lt hu_pos)
          dsimp only [L_cur]; linarith only [h]
        linarith only [hmul, h320u, hlog2_le1, hLcur_1000]
      -- Terminal bound for `G S N' := W S ∧ (compIter (k' - S) N' : ZMod M) = b`
      let G : ℕ → ℕ → Prop := fun S N' => W S ∧ (compIter (k' - S) N' : ZMod M) = b
      let v_fn : ℕ → ℝ := fun S => if W S then 1 / (M : ℝ) else 0
      have hterm_G : ∀ (Y m' : ℕ) (Z' : ZMod (3 ^ m')) (S : ℕ),
          L_cur ≤ Real.log (Y : ℝ) →
          Real.log (Y : ℝ) ≤ u →
          m' ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (Y : ℝ))⌋₊ →
          |probDyadicOddMod3 Y m' Z' (G S) - v_fn S| ≤ ε_term := by
        intro Y m' Z' S hLY _ hm'
        by_cases hWS : W S
        · have hG_eq : probDyadicOddMod3 Y m' Z' (G S) =
              probDyadicOddMod3 Y m' Z' (fun N' => (compIter (k' - S) N' : ZMod M) = b) :=
            probDyadicOddMod3_congr Y m' Z' fun N' _ => by simp [G, hWS]
          rw [hG_eq]
          simp only [v_fn, hWS, ↓reduceIte]
          have hlogY_1000 : 1000 ≤ Real.log (Y : ℝ) := le_trans hLcur_1000 hLY
          have hY_posR : (0 : ℝ) < (Y : ℝ) := by
            by_contra hle
            have hY0 : Y = 0 := by exact_mod_cast le_antisymm (not_lt.mp hle) (Nat.cast_nonneg Y)
            subst hY0; norm_num at hlogY_1000
          obtain ⟨h8Y, h3m_exp⟩ := three_pow_le_exp_tenth_log hlogY_1000 hm'
          obtain ⟨hr1, hrem_log⟩ := hW_rem_bounds S hWS
          have happ := probDyadicOddMod3_compIter_mod_not_dvd_three hM h3M b hr1 h8Y Z'
          have h2r_exp : ((2 ^ (k' - S - 1) : ℕ) : ℝ) ≤ Real.exp ((1 / 5 : ℝ) * Real.log (Y : ℝ)) := by
            have hpow : ((2 ^ (k' - S - 1) : ℕ) : ℝ) = Real.exp (((k' - S - 1 : ℕ) : ℝ) * Real.log 2) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
            rw [hpow]
            exact Real.exp_le_exp.mpr (by linarith)
          have hprod_exp : ((2 ^ (k' - S - 1) * 3 ^ m' : ℕ) : ℝ) ≤
              Real.exp ((3 / 10 : ℝ) * Real.log (Y : ℝ)) := by
            push_cast
            calc (2 : ℝ) ^ (k' - S - 1) * (3 : ℝ) ^ m'
                ≤ Real.exp ((1 / 5 : ℝ) * Real.log (Y : ℝ)) * Real.exp ((1 / 10 : ℝ) * Real.log (Y : ℝ)) := by
                  have h2cast : (2 : ℝ) ^ (k' - S - 1) = ((2 ^ (k' - S - 1) : ℕ) : ℝ) := by push_cast; rfl
                  have h3cast : (3 : ℝ) ^ m' = ((3 ^ m' : ℕ) : ℝ) := by push_cast; rfl
                  rw [h2cast, h3cast]
                  exact mul_le_mul h2r_exp h3m_exp (Nat.cast_nonneg _) (by positivity)
              _ = Real.exp ((3 / 10 : ℝ) * Real.log (Y : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          have hY_exp : (Y : ℝ) = Real.exp (Real.log (Y : ℝ)) := (Real.exp_log hY_posR).symm
          have hdiv_le : (8 * ((2 ^ (k' - S - 1) * 3 ^ m' * M : ℕ) : ℝ)) / (Y : ℝ) ≤ ε_term := by
            dsimp only [ε_term]
            have hnum : 8 * ((2 ^ (k' - S - 1) * 3 ^ m' * M : ℕ) : ℝ) ≤
                8 * (M : ℝ) * Real.exp ((3 / 10 : ℝ) * Real.log (Y : ℝ)) := by
              have hcast : ((2 ^ (k' - S - 1) * 3 ^ m' * M : ℕ) : ℝ) =
                  ((2 ^ (k' - S - 1) * 3 ^ m' : ℕ) : ℝ) * (M : ℝ) := by push_cast; ring
              rw [hcast]
              have := mul_le_mul_of_nonneg_right hprod_exp (le_of_lt hM_posR)
              linarith
            calc (8 * ((2 ^ (k' - S - 1) * 3 ^ m' * M : ℕ) : ℝ)) / (Y : ℝ)
                ≤ (8 * (M : ℝ) * Real.exp ((3 / 10 : ℝ) * Real.log (Y : ℝ))) / Real.exp (Real.log (Y : ℝ)) := by
                  rw [← hY_exp]; exact div_le_div_of_nonneg_right hnum (le_of_lt hY_posR)
              _ = 8 * (M : ℝ) * Real.exp (-((7 / 10 : ℝ) * Real.log (Y : ℝ))) := by
                  rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring
              _ ≤ 8 * (M : ℝ) * Real.exp (-((7 / 10 : ℝ) * L_cur)) :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
          exact le_trans happ hdiv_le
        · have hG0 : probDyadicOddMod3 Y m' Z' (G S) = 0 :=
            probDyadicOddMod3_zero_of_forall fun _ _ hG => hWS hG.1
          simp only [hG0, v_fn, hWS, ↓reduceIte, sub_self, abs_zero]
          exact hε_nn
      -- Inner dyadic shells `X_v / 2^j` (`j < K_sh`)
      have hj_shells : ∀ j < K_sh,
          |probDyadicOddMod3 (X_v / 2 ^ j) 0 0 (fun N => (compIter k' N : ZMod M) = b) - 1 / (M : ℝ)| ≤
            ε_dyad := by
        intro j hj
        set X_vj : ℕ := X_v / 2 ^ j
        have hXvj_eq : X_vj = X / 2 ^ (v + j) := by
          dsimp only [X_vj, X_v]; rw [Nat.div_div_eq_div_mul, ← pow_add]
        have hj_log2 : (j : ℝ) * Real.log 2 ≤ L_cur :=
          le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hj)) (le_of_lt hlog2_pos)) hKsh_log2_gap
        have h2vj_le_X : 2 * 2 ^ (v + j) ≤ X := by
          have h1 : Real.log (2 * (2 : ℝ) ^ (v + j)) ≤ u := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
            push_cast
            linarith only [hv_log2, hj_log2, hlog2_le_Lcur, hLcur_le_fifth, hu_1000]
          have h2 := Real.exp_le_exp.mpr h1
          rw [Real.exp_log (by positivity), Real.exp_log hX_posR] at h2
          exact_mod_cast h2
        have hXvj_pos : 1 ≤ X_vj := by
          rw [hXvj_eq]; exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos (v + j))).mpr (by omega)
        have hXvj_posR : (0 : ℝ) < (X_vj : ℝ) := Nat.cast_pos.mpr hXvj_pos
        have hlogXvj_le : Real.log (X_vj : ℝ) ≤ u := by
          rw [hXvj_eq]; exact Real.log_le_log (by rw [← hXvj_eq]; exact hXvj_posR)
            (by exact_mod_cast Nat.div_le_self X (2 ^ (v + j)))
        have hlogXvj_lo : u - ((v : ℝ) + (j : ℝ)) * Real.log 2 - Real.log 2 ≤ Real.log (X_vj : ℝ) := by
          have hdiv_ge : (X : ℝ) / (2 * (2 : ℝ) ^ (v + j)) ≤ (X_vj : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            have hnat : X < (X_vj + 1) * 2 ^ (v + j) := by
              rw [hXvj_eq]; have hlt := Nat.lt_div_mul_add (a := X) (b := 2 ^ (v + j)) (Nat.two_pow_pos (v + j))
              linarith only [hlt]
            have hnat2 : X ≤ 2 * X_vj * 2 ^ (v + j) :=
              le_trans (le_of_lt hnat) (Nat.mul_le_mul_right _ (by omega))
            have hcast : (X : ℝ) ≤ 2 * (X_vj : ℝ) * (2 : ℝ) ^ (v + j) := by exact_mod_cast hnat2
            linarith only [hcast]
          have hlog_ge := Real.log_le_log (by positivity) hdiv_ge
          rw [Real.log_div (ne_of_gt hX_posR) (by positivity),
            Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_ge
          push_cast at hlog_ge; linarith only [hlog_ge]
        have hlogXvj_ge_half : u / 2 ≤ Real.log (X_vj : ℝ) := by
          linarith only [hlogXvj_lo, hv_log2, hj_log2, hlog2_le1, hLcur_le_fifth, hu_1000]
        have hcond1 : L_cur + D_A * Real.sqrt (Real.log (X_vj : ℝ) * Real.log (Real.log (X_vj : ℝ))) ≤
            Real.log (X_vj : ℝ) - (m_syr : ℝ) * Real.log (4 / 3 : ℝ) := by
          have hsqrt_mono : Real.sqrt (Real.log (X_vj : ℝ) * Real.log (Real.log (X_vj : ℝ))) ≤
              Real.sqrt (u * Real.log u) := by
            apply Real.sqrt_le_sqrt
            have hpos : 0 < Real.log (X_vj : ℝ) := by linarith only [hlogXvj_ge_half, hu_1000]
            exact mul_le_mul hlogXvj_le (Real.log_le_log hpos hlogXvj_le)
              (Real.log_nonneg (by linarith only [hlogXvj_ge_half, hu_1000])) (le_of_lt hu_pos)
          have hDA_j : D_A * Real.sqrt (Real.log (X_vj : ℝ) * Real.log (Real.log (X_vj : ℝ))) ≤ L_cur :=
            le_trans (mul_le_mul_of_nonneg_left hsqrt_mono (le_of_lt hD_pos)) (le_trans hDA_sm hLcur_ge_sm)
          have hm_prod : (m_syr : ℝ) * Real.log (4 / 3 : ℝ) ≤ u - 5 * L_cur := by
            have hδeq : (c / 2) * Real.log (4 / 3 : ℝ) = 1 - 5 * δ_gap := by dsimp only [δ_gap]; ring
            have hle : (m_syr : ℝ) ≤ (c / 2) * u := by
              have h1 : (m_syr : ℝ) ≤ (c / 2 - δ_syr) * u := hm_syr_le
              linarith only [h1, hδsyr_u_100]
            calc (m_syr : ℝ) * Real.log (4 / 3 : ℝ)
                ≤ ((c / 2) * u) * Real.log (4 / 3 : ℝ) := mul_le_mul_of_nonneg_right hle (le_of_lt hlog43_pos)
              _ = u - 5 * L_cur := by dsimp only [L_cur]; rw [mul_right_comm, hδeq]; ring
          linarith only [hlogXvj_lo, hv_log2, hj_log2, hlog2_le1, hLcur_1000, hDA_j, hm_prod]
        have hcond2 : m_syr = 0 ∨ ρ * Real.log (X_vj : ℝ) ≤ (m_syr : ℝ) := Or.inr (by
          have h1 : ρ * Real.log (X_vj : ℝ) ≤ (c_syr / 2) * u :=
            mul_le_mul hρc hlogXvj_le (by linarith only [hlogXvj_ge_half, hu_1000]) (by linarith only [hcsyr_pos])
          linarith only [h1, hm_syr_ge_half])
        -- Transfer 1: `G`
        have htr1 := htrans hLcur_L0 (X := X_vj) (m := m_syr) (m₀ := 0)
          hcond1 hcond2 (Nat.zero_le _) (0 : ZMod (3 ^ 0)) G v_fn ε_term
          (fun S => by dsimp only [v_fn]; split_ifs <;> exact ⟨by positivity, by linarith only [hM_le1]⟩)
          hε_nn
          (fun Y m' Z' S hLY hYX hm' => hterm_G Y m' Z' S hLY (le_trans hYX hlogXvj_le) hm')
        -- Transfer 2: bad event `¬ W S` (exact terminal error `0`!)
        have htr2 := htrans hLcur_L0 (X := X_vj) (m := m_syr) (m₀ := 0)
          hcond1 hcond2 (Nat.zero_le _) (0 : ZMod (3 ^ 0))
          (fun S _ => ¬ W S) (fun S => if ¬ W S then (1 : ℝ) else 0) 0
          (fun S => by split_ifs <;> norm_num) (le_refl 0)
          (fun Y m' Z' S hLY _ hm' => by
            by_cases hWS : W S
            · have h0 : probDyadicOddMod3 Y m' Z' (fun _ => ¬ W S) = 0 :=
                probDyadicOddMod3_zero_of_forall fun _ _ h => h hWS
              rw [h0]; simp [hWS]
            · have h8Y : 8 * 3 ^ m' ≤ Y := (three_pow_le_exp_tenth_log (le_trans hLcur_1000 hLY) hm').1
              have h1 : probDyadicOddMod3 Y m' Z' (fun _ => ¬ W S) = 1 := by
                have hcongr : probDyadicOddMod3 Y m' Z' (fun _ => ¬ W S) =
                    probDyadicOddMod3 Y m' Z' (fun _ => True) :=
                  probDyadicOddMod3_congr Y m' Z' fun _ _ => by simp [hWS]
                rw [hcongr]
                exact probDyadicOddMod3_true (card_dyadicOddMod3_pos h8Y Z')
              rw [h1]; simp [hWS])
        -- Compare real event `compIter k' N mod M = b` with `G (syracuseVals m_syr N).sum (syracuseIter m_syr N)`
        have hagree : ∀ N ∈ dyadicOddMod3 X_vj 0 0,
            ¬ (¬ W (syracuseVals m_syr N).sum) →
            ((compIter k' N : ZMod M) = b ↔ G (syracuseVals m_syr N).sum (syracuseIter m_syr N)) := by
          intro N hN hnotnot
          have hWS : W (syracuseVals m_syr N).sum := not_not.mp hnotnot
          have hoddN : N % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hN).2.1
          have hr1 : 1 ≤ k' - (syracuseVals m_syr N).sum := (hW_rem_bounds _ hWS).1
          have hSle : (syracuseVals m_syr N).sum ≤ k' := by omega
          have hsync : compIter k' N = compIter (k' - (syracuseVals m_syr N).sum) (syracuseIter m_syr N) := by
            have hadd : (k' - (syracuseVals m_syr N).sum) + (syracuseVals m_syr N).sum = k' :=
              Nat.sub_add_cancel hSle
            conv_lhs => rw [← hadd]
            rw [compIter_add, compIter_syracuseVals_eq hoddN m_syr]
          simp only [G, hWS, true_and, hsync]
        have hdiff_real := probDyadicOddMod3_symm_diff_le X_vj 0 0 hagree
        have hvfn_eq : syrSumExp m_syr v_fn = (1 / (M : ℝ)) * syrSumLaw m_syr W :=
          syrSumExp_indicator_const m_syr W (by positivity) hM_le1
        have hbad_eq : syrSumExp m_syr (fun S => if ¬ W S then (1 : ℝ) else 0) =
            syrSumLaw m_syr (fun S => ¬ W S) := by
          have h := syrSumExp_indicator_const m_syr (fun S => ¬ W S) (c := 1) (by norm_num) (by norm_num)
          rw [one_mul] at h
          convert h using 2
          funext S; by_cases hW : W S <;> simp [hW]
        rw [hvfn_eq] at htr1
        rw [hbad_eq, add_zero] at htr2
        have hbad_prob_le :
            probDyadicOddMod3 X_vj 0 0 (fun N => ¬ W (syracuseVals m_syr N).sum) ≤
              syrSumLaw m_syr (fun S => ¬ W S) + C_dyn * L_cur ^ (-(A : ℝ)) := by
          linarith only [(abs_le.mp htr2).2]
        have hmean_diff : |(1 / (M : ℝ)) * syrSumLaw m_syr W - 1 / (M : ℝ)| ≤
            syrSumLaw m_syr (fun S => ¬ W S) := by
          have hcompl := syrSumLaw_add_compl m_syr W
          have hrew : (1 / (M : ℝ)) * syrSumLaw m_syr W - 1 / (M : ℝ) =
              -(1 / (M : ℝ) * syrSumLaw m_syr (fun S => ¬ W S)) := by
            have hsub : syrSumLaw m_syr W - 1 = -syrSumLaw m_syr (fun S => ¬ W S) := by linarith only [hcompl]
            calc (1 / (M : ℝ)) * syrSumLaw m_syr W - 1 / (M : ℝ)
                = (1 / (M : ℝ)) * (syrSumLaw m_syr W - 1) := by ring
              _ = -(1 / (M : ℝ) * syrSumLaw m_syr (fun S => ¬ W S)) := by rw [hsub]; ring
          rw [hrew, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (syrSumLaw_nonneg m_syr _))]
          calc 1 / (M : ℝ) * syrSumLaw m_syr (fun S => ¬ W S)
              ≤ 1 * syrSumLaw m_syr (fun S => ¬ W S) :=
                mul_le_mul_of_nonneg_right hM_le1 (syrSumLaw_nonneg m_syr _)
            _ = syrSumLaw m_syr (fun S => ¬ W S) := one_mul _
        have htri1 : |probDyadicOddMod3 X_vj 0 0 (fun N => (compIter k' N : ZMod M) = b) - 1 / (M : ℝ)| ≤
            |probDyadicOddMod3 X_vj 0 0 (fun N => (compIter k' N : ZMod M) = b) -
              probDyadicOddMod3 X_vj 0 0 (fun N => G (syracuseVals m_syr N).sum (syracuseIter m_syr N))| +
            |probDyadicOddMod3 X_vj 0 0 (fun N => G (syracuseVals m_syr N).sum (syracuseIter m_syr N)) -
              (1 / (M : ℝ)) * syrSumLaw m_syr W| +
            |(1 / (M : ℝ)) * syrSumLaw m_syr W - 1 / (M : ℝ)| := by
          have h1 := abs_sub_le
            (probDyadicOddMod3 X_vj 0 0 (fun N => (compIter k' N : ZMod M) = b))
            (probDyadicOddMod3 X_vj 0 0 (fun N => G (syracuseVals m_syr N).sum (syracuseIter m_syr N)))
            (1 / (M : ℝ))
          have h2 := abs_sub_le
            (probDyadicOddMod3 X_vj 0 0 (fun N => G (syracuseVals m_syr N).sum (syracuseIter m_syr N)))
            ((1 / (M : ℝ)) * syrSumLaw m_syr W)
            (1 / (M : ℝ))
          linarith only [h1, h2]
        dsimp only [ε_dyad]
        linarith only [htri1, hdiff_real, htr1, hmean_diff, hbad_prob_le]
      -- Aggregate inner dyadic shells over `oddIcc X_v`
      have hagg_v := probOddIcc_sub_le_of_dyadic (X := X_v) (K := K_sh) hXv_pos
        (fun N => (compIter k' N : ZMod M) = b)
        (p := 1 / (M : ℝ)) (ε := ε_dyad) (by positivity) hM_le1 hε_dyad_nn hj_shells
      -- Bound `(oddIcc (X_v / 2^K_sh)).card / (oddIcc X_v).card ≤ 8 * u^(-A)`
      have htail_v : ((oddIcc (X_v / 2 ^ K_sh)).card : ℝ) / ((oddIcc X_v).card : ℝ) ≤ 8 * u ^ (-(A : ℝ)) := by
        rw [oddIcc_card_eq, oddIcc_card_eq]
        have h2K_le_Xv : (2 : ℝ) ^ K_sh ≤ (X_v : ℝ) := by
          have h1 : Real.log ((2 : ℝ) ^ K_sh * (2 * (2 : ℝ) ^ v)) ≤ u := by
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
            linarith only [hKsh_log2_gap, hv_log2, hlog2_le_Lcur, hLcur_le_fifth, hu_1000]
          have h2 := Real.exp_le_exp.mpr h1
          rw [Real.exp_log (by positivity), Real.exp_log hX_posR] at h2
          have hnat : 2 ^ K_sh * (2 * 2 ^ v) ≤ X := by exact_mod_cast h2
          have hnat2 : 2 ^ K_sh ≤ X / 2 ^ v := (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr
            (le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))) hnat)
          exact_mod_cast hnat2
        have hden_ge : (X_v : ℝ) / 2 ≤ (((X_v + 1) / 2 : ℕ) : ℝ) := by
          have hnat : X_v ≤ 2 * ((X_v + 1) / 2) := by omega
          have hcast : (X_v : ℝ) ≤ 2 * (((X_v + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith only [hcast]
        have hnum_le : (((X_v / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ 2 * ((X_v : ℝ) / (2 : ℝ) ^ K_sh) := by
          have hnat : (X_v / 2 ^ K_sh + 1) / 2 ≤ X_v / 2 ^ K_sh + 1 := Nat.div_le_self _ 2
          have hdiv : ((X_v / 2 ^ K_sh : ℕ) : ℝ) ≤ (X_v : ℝ) / (2 : ℝ) ^ K_sh := by
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self X_v (2 ^ K_sh)
          have hge1 : (1 : ℝ) ≤ (X_v : ℝ) / (2 : ℝ) ^ K_sh := by
            rw [one_le_div (by positivity)]; exact h2K_le_Xv
          have hcast : (((X_v / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ ((X_v / 2 ^ K_sh : ℕ) : ℝ) + 1 := by
            exact_mod_cast hnat
          linarith only [hcast, hdiv, hge1]
        calc (((X_v / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) / (((X_v + 1) / 2 : ℕ) : ℝ)
            ≤ (2 * ((X_v : ℝ) / (2 : ℝ) ^ K_sh)) / ((X_v : ℝ) / 2) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
          _ = 4 / (2 : ℝ) ^ K_sh := by field_simp [ne_of_gt hXv_posR]; ring
          _ ≤ 4 / u ^ (A : ℝ) := div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hu_pos _) h2Ksh_ge_uA
          _ = 4 * u ^ (-(A : ℝ)) := by rw [Real.rpow_neg (le_of_lt hu_pos), div_eq_mul_inv]
          _ ≤ 8 * u ^ (-(A : ℝ)) := by
              have hnn : 0 ≤ u ^ (-(A : ℝ)) := Real.rpow_nonneg (le_of_lt hu_pos) _
              linarith only [hnn]
      linarith only [hagg_v, htail_v]
    -- Aggregate `2^v`-shells over ALL `[1, X]` via `probIcc_sub_le_of_oddIcc_pow_two_mod`
    have hagg_all := probIcc_sub_le_of_oddIcc_pow_two_mod (X := X) (K := K_sh) (by omega)
      (fun n => (compIter k_X n : ZMod M) = b)
      (p := 1 / (M : ℝ)) (ε := ε_dyad + 8 * u ^ (-(A : ℝ)))
      (by positivity) hM_le1 (by positivity) hv_shells
    -- Bound every piece cleanly by `C_main * u^(-A)`
    have hp1 : 2 * C_dyn * L_cur ^ (-(A : ℝ)) = (2 * C_dyn * δ_gap ^ (-(A : ℝ))) * u ^ (-(A : ℝ)) := by
      dsimp only [L_cur]; rw [Real.mul_rpow (le_of_lt hδ_pos) (le_of_lt hu_pos)]; ring
    have hp2 : ε_term ≤ C_term * u ^ (-(A : ℝ)) := by
      dsimp only [ε_term, C_term]
      have hexp := exp_neg_le_factorial_div_pow A (α := 7 / 10) (u := L_cur) (by norm_num) (by linarith only [hLcur_1000])
      calc 8 * (M : ℝ) * Real.exp (-((7 / 10 : ℝ) * L_cur))
          ≤ 8 * (M : ℝ) * (((A.factorial : ℝ) / (7 / 10 : ℝ) ^ A) * L_cur ^ (-(A : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (8 * (M : ℝ) * ((A.factorial : ℝ) / (7 / 10 : ℝ) ^ A) * δ_gap ^ (-(A : ℝ))) * u ^ (-(A : ℝ)) := by
            dsimp only [L_cur]; rw [Real.mul_rpow (le_of_lt hδ_pos) (le_of_lt hu_pos)]; ring
    have hp3 : 2 * syrSumLaw m_syr (fun S => ¬ W S) ≤ C_ch * u ^ (-(A : ℝ)) := by
      dsimp only [C_ch]
      have hexp := exp_neg_le_factorial_div_pow A (α := α_ch) (u := u) hαch_pos hu_pos
      calc 2 * syrSumLaw m_syr (fun S => ¬ W S)
          ≤ 8 * Real.exp (-(α_ch * u)) := by linarith only [hW_tail]
        _ ≤ 8 * (((A.factorial : ℝ) / α_ch ^ A) * u ^ (-(A : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp (by norm_num)
        _ = (8 * ((A.factorial : ℝ) / α_ch ^ A)) * u ^ (-(A : ℝ)) := by ring
    have hp4 : 1 / (2 : ℝ) ^ K_sh ≤ 8 * u ^ (-(A : ℝ)) := by
      calc 1 / (2 : ℝ) ^ K_sh
          ≤ 1 / u ^ (A : ℝ) := div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hu_pos _) h2Ksh_ge_uA
        _ = u ^ (-(A : ℝ)) := by rw [Real.rpow_neg (le_of_lt hu_pos), one_div]
        _ ≤ 8 * u ^ (-(A : ℝ)) := by
            have hnn : 0 ≤ u ^ (-(A : ℝ)) := Real.rpow_nonneg (le_of_lt hu_pos) _
            linarith only [hnn]
    have htot : |probIcc X (fun n => (compIter k_X n : ZMod M) = b) - 1 / (M : ℝ)| ≤
        C_main * u ^ (-(A : ℝ)) := by
      dsimp only [C_main, ε_dyad] at hagg_all ⊢
      linarith only [hagg_all, hp1, hp2, hp3, hp4]
    exact le_trans htot (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (le_of_lt hu_pos) _))
  · push Not at hu_big
    have htriv : |probIcc X (fun n => (compIter ⌊c * u⌋₊ n : ZMod M) = b) - 1 / (M : ℝ)| ≤ 1 := by
      have hp0 := probIcc_nonneg X (fun n => (compIter ⌊c * u⌋₊ n : ZMod M) = b)
      have hp1 := probIcc_le_one X (fun n => (compIter ⌊c * u⌋₊ n : ZMod M) = b)
      have hM_nn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
      rw [abs_le]; constructor <;> linarith
    have hu_pow_le : u ^ (A : ℝ) ≤ U₀ ^ (A : ℝ) :=
      Real.rpow_le_rpow (le_of_lt hu_pos) (le_of_lt hu_big) (Nat.cast_nonneg A)
    have h1_le : (1 : ℝ) ≤ K * u ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hu_pos), ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hu_pos _)]
      exact le_trans hu_pow_le (le_max_right _ _)
    exact le_trans htriv h1_le

/-- **Asymptotic `4.82×`-Past-Terras Compressed Collatz Equidistribution on `[1, X]` for EVERY
`¬ (3 ∣ M)` (`compIter_mod_not_dvd_three_equidist_Icc`)**:
For EVERY `M ≥ 1` with `¬ (3 ∣ M)`, EVERY `b : ZMod M`, and EVERY `0 < c < 2 / log(4/3)`:
`probIcc X (fun n => (compIter ⌊c * log X⌋₊ n : ZMod M) = b) → 1 / M`. -/
theorem compIter_mod_not_dvd_three_equidist_Icc {M : ℕ} (hM : 1 ≤ M) (h3M : ¬ (3 ∣ M))
    (b : ZMod M) {c : ℝ} (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => (compIter ⌊c * Real.log (X : ℝ)⌋₊ n : ZMod M) = b))
      Filter.atTop (nhds (1 / (M : ℝ))) := by
  obtain ⟨K, hK_pos, hbound⟩ := compIter_mod_not_dvd_three_equidist_Icc_superpoly 1 (le_refl 1) hM h3M b hc0 hclt
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X₀, hX₀⟩ := exists_nat_gt (Real.exp (K / ε + 2))
  refine ⟨max X₀ 3, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hlog_gt : K / ε + 2 < Real.log (X : ℝ) := by
    have h1 : Real.exp (K / ε + 2) < (X : ℝ) := by
      have hle : (X₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hX
      linarith only [hX₀, hle]
    have := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log (X : ℝ) := by
    have hnn : (0 : ℝ) ≤ K / ε := by positivity
    exact lt_of_le_of_lt (by linarith only [hnn]) hlog_gt
  have hb := hbound hX2
  rw [Real.dist_eq]
  have hsmall : K * (Real.log (X : ℝ)) ^ (-((1 : ℕ) : ℝ)) < ε := by
    rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_iff₀ hlog_pos]
    have hKe : K / ε < Real.log (X : ℝ) := lt_trans (lt_add_of_pos_right _ (by norm_num)) hlog_gt
    have h2 : K < Real.log (X : ℝ) * ε := (div_lt_iff₀ hε).mp hKe
    linarith only [h2]
  exact lt_of_le_of_lt hb hsmall

/-- Specialization of `compIter_mod_not_dvd_three_equidist_Icc` to any modulus `m` with
`Nat.Coprime m 6` (`0 < c < 2 / log(4/3)`). -/
theorem compIter_mod_equidist_Icc {m : ℕ} (hm : Nat.Coprime m 6) (a : ZMod m)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => (compIter ⌊c * Real.log (X : ℝ)⌋₊ n : ZMod m) = a))
      Filter.atTop (nhds (1 / (m : ℝ))) := by
  have : NeZero m := neZero_of_coprime_six hm
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h3m : ¬ (3 ∣ m) := by
    have hcop3 : Nat.Coprime 3 m := (Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hm).symm
    exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mp hcop3
  exact compIter_mod_not_dvd_three_equidist_Icc hm1 h3m a hc0 hclt

end FullPeriodAndEquidistribution

/-! ## §3. Exact `3`-Adic Stationary Operator Identity & `3 ∣ M` Non-Uniformity Obstruction -/

section ThreeAdicNonUniformity

/-- Even Compressed `3`-adic step `D(x) = 2⁻¹ x` on `ZMod (3^b)`. -/
def comp3StepEven (b : ℕ) (x : ZMod (3 ^ b)) : ZMod (3 ^ b) :=
  inv2ModThreePow b * x

/-- Odd Compressed `3`-adic step `DA(x) = 2⁻¹ (3 x + 1)` on `ZMod (3^b)`. -/
def comp3StepOdd (b : ℕ) (x : ZMod (3 ^ b)) : ZMod (3 ^ b) :=
  inv2ModThreePow b * (3 * x + 1)

/-- Compressed `3`-adic Markov pushforward `P_T^* = (1/2) D^* + (1/2) (DA)^*` on `ZMod (3^b)`. -/
noncomputable def comp3MarkovPush (b : ℕ) (μ : ZMod (3 ^ b) → ℝ) (y : ZMod (3 ^ b)) : ℝ :=
  ∑ x : ZMod (3 ^ b), μ x *
    ((if comp3StepEven b x = y then (1 / 2 : ℝ) else 0) +
     (if comp3StepOdd b x = y then (1 / 2 : ℝ) else 0))

/-- Syracuse `3`-adic Markov action on functions `f : ZMod (3^b) → ℝ`:
`(syr3MarkovFn b f)(x) = ∑_{r < φ(3^b)} geomWeight (syrPeriod b) r * f (syrMod b (r + 1) x)`. -/
noncomputable def syr3MarkovFn (b : ℕ) (f : ZMod (3 ^ b) → ℝ) (x : ZMod (3 ^ b)) : ℝ :=
  ∑ r : Fin (syrPeriod b), geomWeight (syrPeriod b) r * f (syrMod b (r.val + 1) x)

/-- **Exact `3`-Adic Stationary Operator Identity (`syr3Markov_comp_even_identity`)**:
For EVERY `b ≥ 1`, EVERY `f : ZMod (3^b) → ℝ`, and EVERY `x : ZMod (3^b)`,
`(P_{3^b}^{syr} (I - (1/2) D) f)(x) = (1/2) (DA f)(x)`. -/
theorem syr3Markov_comp_even_identity {b : ℕ} (hb : 1 ≤ b) (f : ZMod (3 ^ b) → ℝ)
    (x : ZMod (3 ^ b)) :
    syr3MarkovFn b f x - (1 / 2 : ℝ) * syr3MarkovFn b (fun z => f (comp3StepEven b z)) x =
      (1 / 2 : ℝ) * f (comp3StepOdd b x) := by
  set P := syrPeriod b
  have hP2 : 2 ≤ P := by
    unfold P syrPeriod
    have : 1 ≤ 3 ^ (b - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  have hden_pos : (0 : ℝ) < ((2 ^ P - 1 : ℕ) : ℝ) := by
    have : 1 < 2 ^ P := by
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.cast_pos.mpr (by omega)
  have hden_ne : ((2 ^ P - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hden_pos
  have hstep : ∀ a : ℕ, comp3StepEven b (syrMod b a x) = syrMod b (a + 1) x := by
    intro a; unfold comp3StepEven syrMod; rw [pow_succ]; ring
  have hwrap : syrMod b (P + 1) x = comp3StepOdd b x := by
    unfold syrMod comp3StepOdd
    rw [pow_succ, inv2ModThreePow_pow_syrPeriod hb, one_mul]
  have h1 : syrMod b 1 x = comp3StepOdd b x := by
    unfold syrMod comp3StepOdd; rw [pow_one]
  unfold syr3MarkovFn
  simp only [hstep]
  -- Pull out `1 / (2^P - 1)` and shift the second sum by 1 cyclically
  have hsum_eq :
      ∑ r : Fin P, geomWeight P r * f (syrMod b (r.val + 1) x) -
        (1 / 2 : ℝ) * ∑ r : Fin P, geomWeight P r * f (syrMod b (r.val + 1 + 1) x) =
      (1 / 2 : ℝ) * f (comp3StepOdd b x) := by
    -- Split first sum at `r = 0` (`r = 0` plus `r = s + 1`) and second sum at `r = P - 1`
    have hrangeP : Finset.range P = Finset.range ((P - 1) + 1) := by congr 1; omega
    have hfirst : ∑ r : Fin P, geomWeight P r * f (syrMod b (r.val + 1) x) =
        geomWeight P ⟨0, by omega⟩ * f (comp3StepOdd b x) +
          ∑ s ∈ Finset.range (P - 1),
            (((2 ^ (P - 2 - s) : ℕ) : ℝ) / ((2 ^ P - 1 : ℕ) : ℝ)) * f (syrMod b (s + 2) x) := by
      unfold geomWeight
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        (((2 ^ (P - 1 - k) : ℕ) : ℝ) / ((2 ^ P - 1 : ℕ) : ℝ)) * f (syrMod b (k + 1) x)) P]
      rw [hrangeP, Finset.sum_range_succ', add_comm]
      congr 1
      · simp [h1]
      · refine Finset.sum_congr rfl fun s hs => ?_
        have hs' : s < P - 1 := Finset.mem_range.mp hs
        have hsub : P - 1 - (s + 1) = P - 2 - s := by omega
        rw [hsub]
    have hsecond : ∑ r : Fin P, geomWeight P r * f (syrMod b (r.val + 1 + 1) x) =
        (∑ s ∈ Finset.range (P - 1),
          (((2 ^ (P - 1 - s) : ℕ) : ℝ) / ((2 ^ P - 1 : ℕ) : ℝ)) * f (syrMod b (s + 2) x)) +
        (((1 : ℕ) : ℝ) / ((2 ^ P - 1 : ℕ) : ℝ)) * f (comp3StepOdd b x) := by
      unfold geomWeight
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        (((2 ^ (P - 1 - k) : ℕ) : ℝ) / ((2 ^ P - 1 : ℕ) : ℝ)) * f (syrMod b (k + 1 + 1) x)) P]
      rw [hrangeP, Finset.sum_range_succ]
      congr 1
      have hsub : P - 1 - (P - 1) = 0 := by omega
      have hadd : P - 1 + 1 + 1 = P + 1 := by omega
      rw [hsub, pow_zero, hadd, hwrap]
    rw [hfirst, hsecond]
    have hcancel :
        (1 / 2 : ℝ) * ∑ s ∈ Finset.range (P - 1),
          (((2 ^ (P - 1 - s) : ℕ) : ℝ) / ((2 ^ P - 1 : ℕ) : ℝ)) * f (syrMod b (s + 2) x) =
        ∑ s ∈ Finset.range (P - 1),
          (((2 ^ (P - 2 - s) : ℕ) : ℝ) / ((2 ^ P - 1 : ℕ) : ℝ)) * f (syrMod b (s + 2) x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' : s < P - 1 := Finset.mem_range.mp hs
      have hpow : 2 ^ (P - 1 - s) = 2 * 2 ^ (P - 2 - s) := by
        have heq : P - 1 - s = (P - 2 - s) + 1 := by omega
        rw [heq, pow_succ, mul_comm]
      have hpowR : ((2 ^ (P - 1 - s) : ℕ) : ℝ) = 2 * ((2 ^ (P - 2 - s) : ℕ) : ℝ) := by
        exact_mod_cast hpow
      rw [hpowR]; ring
    rw [mul_add, hcancel]
    have hhead : geomWeight P ⟨0, by omega⟩ - (1 / 2 : ℝ) * (((1 : ℕ) : ℝ) / ((2 ^ P - 1 : ℕ) : ℝ)) =
        (1 / 2 : ℝ) := by
      unfold geomWeight
      dsimp only
      have h2P : 2 * 2 ^ (P - 1 - 0) = 2 ^ P := by
        have heq : P = (P - 1) + 1 := by omega
        conv_rhs => rw [heq, pow_succ, mul_comm]
        simp
      have hsub1 : (1 : ℕ) ≤ 2 ^ P := Nat.one_le_pow _ _ (by decide)
      have h2PR : ((2 ^ P - 1 : ℕ) : ℝ) = 2 * ((2 ^ (P - 1 - 0) : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub hsub1, ← h2P]; push_cast; ring
      field_simp
      push_cast at h2PR ⊢
      linarith
    linarith [congrArg (fun c => c * f (comp3StepOdd b x)) hhead]
  exact hsum_eq

/-- **Compressed-Equals-Syracuse `3`-Adic Stationary Measure Theorem (`syrMeasure_comp3_stationary`)**:
For EVERY `b ≥ 1`, Tao's exact `3`-adic Syracuse limiting measure `syrMeasure b` is ALSO an
exact stationary distribution of the Compressed Collatz `3`-adic Markov operator `comp3MarkovPush b`
(with zero mass on all multiples of `3`). -/
theorem syrMeasure_comp3_stationary {b : ℕ} (hb : 1 ≤ b) :
    comp3MarkovPush b (syrMeasure b) = syrMeasure b := by
  funext y
  -- Pair `syr3Markov_comp_even_identity` at indicator `f = δ_y` against `syrMeasure b`
  set f : ZMod (3 ^ b) → ℝ := fun z => if z = y then 1 else 0
  have h1 : ∑ x : ZMod (3 ^ b), syrMeasure b x *
        (syr3MarkovFn b f x - (1 / 2 : ℝ) * syr3MarkovFn b (fun z => f (comp3StepEven b z)) x) =
      ∑ x : ZMod (3 ^ b), syrMeasure b x * ((1 / 2 : ℝ) * f (comp3StepOdd b x)) :=
    Finset.sum_congr rfl fun x _ =>
      congrArg (fun t => syrMeasure b x * t) (syr3Markov_comp_even_identity hb f x)
  simp only [mul_sub, Finset.sum_sub_distrib] at h1
  -- Evaluate `∑_x syrMeasure b x * syr3MarkovFn b g x = ∑_z syrMeasure b z * g z` via `syrMeasure_stationary`!
  have hstat_fn : ∀ g : ZMod (3 ^ b) → ℝ,
      ∑ x : ZMod (3 ^ b), syrMeasure b x * syr3MarkovFn b g x =
        ∑ z : ZMod (3 ^ b), syrMeasure b z * g z := by
    intro g
    have hker : ∀ x : ZMod (3 ^ b),
        syr3MarkovFn b g x = ∑ z : ZMod (3 ^ b), syrKernel b 1 x z * g z := by
      intro x
      unfold syr3MarkovFn syrKernel
      have h0 : ∀ z : ZMod (3 ^ b),
          (∑ r : Fin (syrPeriod b), geomWeight (syrPeriod b) r *
            (if syrMod b (r.val + 1) x = z then (1 : ℝ) else 0)) * g z =
          ∑ r : Fin (syrPeriod b),
            if syrMod b (r.val + 1) x = z then geomWeight (syrPeriod b) r * g z else 0 := by
        intro z
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
      simp only [syrKernel, h0]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => by simp
    simp only [hker, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hst := congrFun (syrMeasure_stationary b) z
    unfold syrMarkov at hst
    calc ∑ x : ZMod (3 ^ b), syrMeasure b x * (syrKernel b 1 x z * g z)
        = (∑ x : ZMod (3 ^ b), syrKernel b 1 x z * syrMeasure b x) * g z := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
      _ = syrMeasure b z * g z := by rw [hst]
  have hL1 := hstat_fn f
  have hL2 : ∑ x : ZMod (3 ^ b), syrMeasure b x *
        ((1 / 2 : ℝ) * syr3MarkovFn b (fun z => f (comp3StepEven b z)) x) =
      ∑ z : ZMod (3 ^ b), syrMeasure b z * (if comp3StepEven b z = y then (1 / 2 : ℝ) else 0) := by
    have ha : ∑ x : ZMod (3 ^ b), syrMeasure b x *
        ((1 / 2 : ℝ) * syr3MarkovFn b (fun z => f (comp3StepEven b z)) x) =
      (1 / 2 : ℝ) * ∑ x : ZMod (3 ^ b), syrMeasure b x * syr3MarkovFn b (fun z => f (comp3StepEven b z)) x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [ha, hstat_fn (fun z => f (comp3StepEven b z)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by dsimp only [f]; split_ifs <;> ring
  have hR : ∑ x : ZMod (3 ^ b), syrMeasure b x * ((1 / 2 : ℝ) * f (comp3StepOdd b x)) =
      ∑ x : ZMod (3 ^ b), syrMeasure b x * (if comp3StepOdd b x = y then (1 / 2 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun x _ => by dsimp only [f]; split_ifs <;> ring
  have hLf : ∑ z : ZMod (3 ^ b), syrMeasure b z * f z = syrMeasure b y := by
    simp [f]
  unfold comp3MarkovPush
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

/-- Exact orbit divisibility characterization: `3 ∣ compIter k n ↔ (3 * 2^k) ∣ n`. -/
theorem three_dvd_compIter_iff (k n : ℕ) :
    3 ∣ compIter k n ↔ 3 * 2 ^ k ∣ n := by
  induction k generalizing n with
  | zero => simp [compIter_zero]
  | succ k ih =>
    rw [compIter_succ, ih (compStep n)]
    by_cases hpar : n % 2 = 0
    · rw [compStep_even hpar]
      have h2n : 2 * (n / 2) = n := by omega
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨q, ?_⟩
        calc n = 2 * (n / 2) := h2n.symm
          _ = 2 * (3 * 2 ^ k * q) := by rw [hq]
          _ = 3 * 2 ^ (k + 1) * q := by rw [pow_succ]; ring
      · rintro ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have h1 : 2 * (n / 2) = 2 * (3 * 2 ^ k * q) := by
          calc 2 * (n / 2) = n := h2n
            _ = 3 * 2 ^ (k + 1) * q := hq
            _ = 2 * (3 * 2 ^ k * q) := by rw [pow_succ]; ring
        omega
    · rw [compStep_odd (by omega)]
      constructor
      · rintro ⟨q, hq⟩
        have h3 : 3 ∣ (3 * n + 1) / 2 := dvd_trans (dvd_mul_right 3 (2 ^ k)) ⟨q, hq⟩
        have h2e : 2 * ((3 * n + 1) / 2) = 3 * n + 1 := by omega
        rcases h3 with ⟨t, ht⟩
        omega
      · rintro ⟨q, hq⟩
        have h2 : 2 ∣ n := by
          refine ⟨3 * 2 ^ k * q, ?_⟩
          rw [hq, pow_succ]; ring
        omega

/-- Exact non-divisibility for Syracuse: for every `k ≥ 1` and `n : ℕ`, `¬ (3 ∣ syracuseIter k n)`. -/
theorem not_three_dvd_syracuseIter {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ¬ (3 ∣ syracuseIter k n) := by
  have hk1 : k = (k - 1) + 1 := by omega
  rw [hk1, syracuseIter, Function.iterate_succ_apply']
  set m := syracuseIter (k - 1) n
  intro h3
  have hmul := syracuseVal_mul_syracuseStep m
  have h3dvd : 3 ∣ 3 * m + 1 := by
    rw [← hmul]; exact dvd_mul_of_dvd_right h3 _
  omega

/-- Exact upper bound on the density of `3 ∣ compIter k n` in `[1, X]`: `≤ 1 / (3 * 2^k)`. -/
theorem probIcc_three_dvd_compIter_le (X k : ℕ) :
    probIcc X (fun n => 3 ∣ compIter k n) ≤ 1 / (3 * (2 : ℝ) ^ k) := by
  unfold probIcc
  by_cases hX : X = 0
  · subst hX; simp
  · have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX)
    have hcard : ((Finset.Icc 1 X).filter (fun n => 3 ∣ compIter k n)).card ≤ X / (3 * 2 ^ k) := by
      have heq : (Finset.Icc 1 X).filter (fun n => 3 ∣ compIter k n) =
          (Finset.Icc 1 X).filter (fun n => 3 * 2 ^ k ∣ n) := by
        ext n; simp [three_dvd_compIter_iff]
      rw [heq]
      have hsub : (Finset.Icc 1 X).filter (fun n => 3 * 2 ^ k ∣ n) ⊆
          (Finset.Icc 1 (X / (3 * 2 ^ k))).image (fun q => (3 * 2 ^ k) * q) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        rcases hn.2 with ⟨q, rfl⟩
        simp only [Finset.mem_image, Finset.mem_Icc]
        refine ⟨q, ⟨?_, ?_⟩, rfl⟩
        · by_contra hq0
          have : q = 0 := by omega
          subst this; omega
        · exact Nat.le_div_iff_mul_le (by positivity) |>.mpr (by rw [mul_comm]; exact hn.1.2)
      calc ((Finset.Icc 1 X).filter (fun n => 3 * 2 ^ k ∣ n)).card
          ≤ ((Finset.Icc 1 (X / (3 * 2 ^ k))).image (fun q => (3 * 2 ^ k) * q)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (X / (3 * 2 ^ k))).card := Finset.card_image_le
        _ = X / (3 * 2 ^ k) := by simp
    have hdiv_le : ((X / (3 * 2 ^ k) : ℕ) : ℝ) ≤ (X : ℝ) / (3 * (2 : ℝ) ^ k) := by
      rw [le_div_iff₀ (by positivity)]
      have hnat : X / (3 * 2 ^ k) * (3 * 2 ^ k) ≤ X := Nat.div_mul_le_self X (3 * 2 ^ k)
      exact_mod_cast hnat
    rw [div_le_iff₀ hXpos]
    have hcard_cast : (@Finset.filter ℕ (fun n => 3 ∣ compIter k n)
        (Classical.decPred _) (Finset.Icc 1 X)).card ≤ X / (3 * 2 ^ k) := by
      convert hcard using 2
      ext n; simp
    calc ((@Finset.filter ℕ (fun n => 3 ∣ compIter k n)
            (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ)
        ≤ ((X / (3 * 2 ^ k) : ℕ) : ℝ) := by exact_mod_cast hcard_cast
      _ ≤ (X : ℝ) / (3 * (2 : ℝ) ^ k) := hdiv_le
      _ = 1 / (3 * (2 : ℝ) ^ k) * (X : ℝ) := by ring

/-- **Non-Uniformity Obstruction for Every Modulus `M` with `3 ∣ M`**:
Whenever `3 ∣ M` (`M ≥ 1`), for EVERY `k ≥ 0` and `X ≥ 0`,
`probIcc X (fun n => (compIter k n : ZMod M) = 0) ≤ 1 / (3 * 2^k)`!
Hence for any `k_X → ∞`, `compIter k_X n mod M` NEVER equilibrates to uniform `1 / M`
(indeed total mass on `{a : ZMod M | 3 ∣ a.val}` decays to `0` vs uniform `1 / 3`). -/
theorem probIcc_compIter_zero_mod_le_of_three_dvd {M : ℕ} (h3M : 3 ∣ M) (X k : ℕ) :
    probIcc X (fun n => (compIter k n : ZMod M) = 0) ≤ 1 / (3 * (2 : ℝ) ^ k) := by
  have hmono : probIcc X (fun n => (compIter k n : ZMod M) = 0) ≤
      probIcc X (fun n => 3 ∣ compIter k n) := by
    apply probIcc_mono
    intro n _ h0
    have hMdvd : M ∣ compIter k n := (ZMod.natCast_eq_zero_iff _ M).mp h0
    exact dvd_trans h3M hMdvd
  exact le_trans hmono (probIcc_three_dvd_compIter_le X k)

theorem compIter_not_uniform_of_three_dvd {M : ℕ} (hM : 1 ≤ M) (h3M : 3 ∣ M)
    {k : ℕ → ℕ} (hk : Filter.Tendsto k Filter.atTop Filter.atTop) :
    ¬ Filter.Tendsto (fun X : ℕ => probIcc X (fun n => (compIter (k X) n : ZMod M) = 0))
        Filter.atTop (nhds (1 / (M : ℝ))) := by
  intro htend
  have h0 : Filter.Tendsto (fun X : ℕ => probIcc X (fun n => (compIter (k X) n : ZMod M) = 0))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun X => probIcc_nonneg X _)
      (fun X => probIcc_compIter_zero_mod_le_of_three_dvd h3M X (k X)) ?_
    have hpow : Filter.Tendsto (fun t : ℕ => (1 / 2 : ℝ) ^ t) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hcomp := hpow.comp hk
    have hmul : Filter.Tendsto (fun X : ℕ => (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ (k X))
        Filter.atTop (nhds ((1 / 3 : ℝ) * 0)) := hcomp.const_mul (1 / 3 : ℝ)
    simp only [mul_zero] at hmul
    refine hmul.congr fun X => ?_
    rw [one_div_pow]; ring
  have heq : (1 / (M : ℝ)) = 0 := tendsto_nhds_unique htend h0
  have hpos : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  linarith

end ThreeAdicNonUniformity

/-! ## §4. Instant `2`-Adic Uniformity, CRT Factorization on `2^a · m`, & Exact `↔ ¬ (3 ∣ M)` Master Dichotomy -/

section CompleteModularDichotomy

/-- Empirical distribution of `compIter k n mod M` over `n ∈ [1, X]`. -/
noncomputable def empModDist (X M k : ℕ) (r : ZMod M) : ℝ :=
  probIcc X (fun n => (compIter k n : ZMod M) = r)

/-- **Instant `2`-Adic Uniformity (`compIter_mod_twoPow_uniform`)**:
For EVERY `a : ℕ`, EVERY `k ≥ 0` (even `k = 0, 1, 2`!), EVERY target `b : ZMod (2^a)`, and
EVERY `X ≥ 1`:
`|probIcc X (fun n => (compIter k n : ZMod (2^a)) = b) - 1 / 2^a| ≤ 2^(k + a) / X`. -/
theorem compIter_mod_twoPow_uniform (a k : ℕ) (b : ZMod (2 ^ a)) {X : ℕ} (hX : 1 ≤ X) :
    |probIcc X (fun n => (compIter k n : ZMod (2 ^ a)) = b) - 1 / ((2 ^ a : ℕ) : ℝ)| ≤
      (((2 ^ (k + a) : ℕ) : ℝ)) / (X : ℝ) := by
  have h3not : ¬ (3 ∣ 2 ^ a) := by
    have hcop : Nat.Coprime 3 (2 ^ a) := Nat.Coprime.pow_right a (by decide)
    exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mp hcop
  have hq := compIter_mod_not_dvd_three_quant (Nat.one_le_pow a 2 (by decide)) h3not k b hX
  rwa [← pow_add] at hq

/-- **Exact CRT Product Factorization on `M = 2^a * m` (`compIter_mod_coprime_three_crt_factorization`)**:
For EVERY `a : ℕ`, EVERY `m` with `Nat.Coprime m 6`, EVERY pair of residues
`(b₂, b_m) : ZMod (2^a) × ZMod m`, and EVERY `0 < c < 2 / log(4/3)` (`4.82×` past Terras),
the joint modular event `(compIter ⌊c log X⌋₊ n mod 2^a = b₂) ∧ (compIter ⌊c log X⌋₊ n mod m = b_m)`
equilibrates to the exact product density `(1 / 2^a) * (1 / m)`. -/
theorem compIter_mod_coprime_three_crt_factorization (a : ℕ) {m : ℕ} (hm : Nat.Coprime m 6)
    (b₂ : ZMod (2 ^ a)) (b_m : ZMod m) {c : ℝ} (hc0 : 0 < c)
    (hclt : c < 2 / Real.log (4 / 3 : ℝ)) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        (compIter ⌊c * Real.log (X : ℝ)⌋₊ n : ZMod (2 ^ a)) = b₂ ∧
        (compIter ⌊c * Real.log (X : ℝ)⌋₊ n : ZMod m) = b_m))
      Filter.atTop (nhds ((1 / ((2 ^ a : ℕ) : ℝ)) * (1 / (m : ℝ)))) := by
  have : NeZero m := neZero_of_coprime_six hm
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h2a1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
  have hcop2m : Nat.Coprime (2 ^ a) m :=
    Nat.Coprime.pow_left a ((Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm).symm)
  set M : ℕ := 2 ^ a * m
  have hM1 : 1 ≤ M := Nat.mul_pos h2a1 hm1
  have h3M : ¬ (3 ∣ M) := by
    have hcop32 : Nat.Coprime 3 (2 ^ a) := Nat.Coprime.pow_right a (by decide)
    have hcop3m : Nat.Coprime 3 m := (Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hm).symm
    exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mp (hcop32.mul_right hcop3m)
  let crt := Nat.chineseRemainder hcop2m b₂.val b_m.val
  let b : ZMod M := (crt.val : ZMod M)
  have hiff : ∀ N : ℕ, ((N : ZMod (2 ^ a)) = b₂ ∧ (N : ZMod m) = b_m) ↔ (N : ZMod M) = b := by
    intro N
    have h1 : (N : ZMod (2 ^ a)) = b₂ ↔ N ≡ crt.val [MOD 2 ^ a] := by
      have hcast : (N : ZMod (2 ^ a)) = b₂ ↔ N ≡ b₂.val [MOD 2 ^ a] := by
        conv_lhs => rw [← ZMod.natCast_zmod_val b₂]
        exact ZMod.natCast_eq_natCast_iff N b₂.val (2 ^ a)
      rw [hcast]
      exact ⟨fun h => h.trans crt.property.1.symm, fun h => h.trans crt.property.1⟩
    have h2 : (N : ZMod m) = b_m ↔ N ≡ crt.val [MOD m] := by
      have hcast : (N : ZMod m) = b_m ↔ N ≡ b_m.val [MOD m] := by
        conv_lhs => rw [← ZMod.natCast_zmod_val b_m]
        exact ZMod.natCast_eq_natCast_iff N b_m.val m
      rw [hcast]
      exact ⟨fun h => h.trans crt.property.2.symm, fun h => h.trans crt.property.2⟩
    have h3 : (N : ZMod M) = b ↔ N ≡ crt.val [MOD M] :=
      ZMod.natCast_eq_natCast_iff N crt.val M
    rw [h1, h2, h3]
    exact Nat.modEq_and_modEq_iff_modEq_mul hcop2m
  have htend := compIter_mod_not_dvd_three_equidist_Icc hM1 h3M b hc0 hclt
  have hprod : 1 / (M : ℝ) = (1 / ((2 ^ a : ℕ) : ℝ)) * (1 / (m : ℝ)) := by
    dsimp only [M]; push_cast; ring
  rw [hprod] at htend
  refine htend.congr fun X => ?_
  unfold probIcc
  congr 1; congr 1; congr 1
  ext n; simp only [Finset.mem_filter, hiff]

private theorem modTV_ge_sub_sum {M : ℕ} [NeZero M] {μ ν : ZMod M → ℝ}
    (hsum : ∑ r : ZMod M, μ r = ∑ r : ZMod M, ν r) (S : Finset (ZMod M)) :
    ∑ r ∈ S, (ν r - μ r) ≤ modTV M μ ν := by
  have htot_zero : ∑ r : ZMod M, (μ r - ν r) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hsplit_zero : (∑ r ∈ S, (μ r - ν r)) + ∑ r ∈ Sᶜ, (μ r - ν r) = 0 := by
    rw [Finset.sum_add_sum_compl, htot_zero]
  have hcompl_eq : ∑ r ∈ Sᶜ, (μ r - ν r) = ∑ r ∈ S, (ν r - μ r) := by
    have h1 : ∑ r ∈ S, (ν r - μ r) = -(∑ r ∈ S, (μ r - ν r)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ => by ring
    linarith only [hsplit_zero, h1]
  have h1 : ∑ r ∈ S, (ν r - μ r) ≤ ∑ r ∈ S, |μ r - ν r| :=
    Finset.sum_le_sum fun r _ => by rw [abs_sub_comm]; exact le_abs_self _
  have h2 : ∑ r ∈ Sᶜ, (μ r - ν r) ≤ ∑ r ∈ Sᶜ, |μ r - ν r| :=
    Finset.sum_le_sum fun r _ => le_abs_self _
  have hsplit_abs : ∑ r : ZMod M, |μ r - ν r| =
      (∑ r ∈ S, |μ r - ν r|) + ∑ r ∈ Sᶜ, |μ r - ν r| :=
    (Finset.sum_add_sum_compl S (fun r => |μ r - ν r|)).symm
  unfold modTV
  linarith only [h1, h2, hcompl_eq, hsplit_abs]

private theorem empModDist_sum {X M : ℕ} (hX : 1 ≤ X) [NeZero M] (k : ℕ) :
    ∑ r : ZMod M, empModDist X M k r = 1 := by
  classical
  unfold empModDist probIcc
  rw [← Finset.sum_div]
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  rw [div_eq_one_iff_eq (ne_of_gt hX_pos)]
  have hpart : Finset.Icc 1 X =
      (Finset.univ : Finset (ZMod M)).biUnion (fun r => (Finset.Icc 1 X).filter (fun n => (compIter k n : ZMod M) = r)) := by
    ext n; simp
  have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod M)) : Set (ZMod M))
      (fun r => (Finset.Icc 1 X).filter (fun n => (compIter k n : ZMod M) = r)) := by
    intro r₁ _ r₂ _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]; intro n h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hnat : ∑ r : ZMod M, ((Finset.Icc 1 X).filter (fun n => (compIter k n : ZMod M) = r)).card = X := by
    rw [← Finset.card_biUnion hpair, ← hpart, Nat.card_Icc]; omega
  have hsum_nat : ∑ r : ZMod M,
      (@Finset.filter ℕ (fun n => (compIter k n : ZMod M) = r)
        (Classical.decPred _) (Finset.Icc 1 X)).card = X := by
    calc ∑ r : ZMod M, (@Finset.filter ℕ (fun n => (compIter k n : ZMod M) = r)
            (Classical.decPred _) (Finset.Icc 1 X)).card
        = ∑ r : ZMod M, ((Finset.Icc 1 X).filter (fun n => (compIter k n : ZMod M) = r)).card :=
          Finset.sum_congr rfl fun r _ => congrArg Finset.card (by ext n; simp)
      _ = X := hnat
  have hsum_cast : (∑ r : ZMod M,
      ((@Finset.filter ℕ (fun n => (compIter k n : ZMod M) = r)
        (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ)) = (X : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hsum_nat
  simpa using hsum_cast

/-- **Exact Unconditional `3 ∣ M` Total-Variation Obstruction (`probIcc_compIter_three_dvd_tv_lower`)**:
Whenever `3 ∣ M` (`M ≥ 1`), for EVERY `X ≥ 1` and EVERY `k ≥ 0`, the empirical distribution of
`compIter k n mod M` on `[1, X]` stays at total variation distance AT LEAST `1/3 - 1/(3 * 2^k)`
away from the uniform distribution `1 / M`! -/
theorem probIcc_compIter_three_dvd_tv_lower {M : ℕ} (hM : 1 ≤ M) (h3M : 3 ∣ M) [NeZero M]
    {X : ℕ} (hX : 1 ≤ X) (k : ℕ) :
    1 / 3 - 1 / (3 * (2 : ℝ) ^ k) ≤ modTV M (empModDist X M k) (modUnif M) := by
  classical
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsum_eq : ∑ r : ZMod M, empModDist X M k r = ∑ r : ZMod M, modUnif M r := by
    rw [empModDist_sum hX k]
    simp only [modUnif, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
  let S : Finset (ZMod M) := Finset.univ.filter (fun r : ZMod M => 3 ∣ r.val)
  have htv := modTV_ge_sub_sum hsum_eq S
  rw [Finset.sum_sub_distrib] at htv
  -- Evaluate `∑ r ∈ S, modUnif M r = 1 / 3`
  have hS_card : S.card = M / 3 := by
    rw [← Finset.card_range (M / 3)]
    symm
    refine Finset.card_nbij (fun t => ((3 * t : ℕ) : ZMod M)) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_range, S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      have h3t_lt : 3 * t < M := by rcases h3M with ⟨q, rfl⟩; omega
      rw [ZMod.val_natCast_of_lt h3t_lt]
      exact dvd_mul_right 3 t
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
      have h1 : 3 * t₁ < M := by rcases h3M with ⟨q, rfl⟩; omega
      have h2 : 3 * t₂ < M := by rcases h3M with ⟨q, rfl⟩; omega
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
      omega
    · intro r hr
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases hr with ⟨t, ht⟩
      have hrlt : r.val < M := ZMod.val_lt r
      refine ⟨t, Finset.mem_coe.mpr (Finset.mem_range.mpr (by rcases h3M with ⟨q, rfl⟩; omega)), ?_⟩
      dsimp only
      rw [← ht, ZMod.natCast_zmod_val]
  have hunif_S : ∑ r ∈ S, modUnif M r = 1 / 3 := by
    simp only [modUnif, Finset.sum_const, nsmul_eq_mul, hS_card]
    rcases h3M with ⟨q, hq⟩
    have hdiv : M / 3 = q := by omega
    rw [hdiv, hq]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    push_cast
    field_simp [ne_of_gt hq_pos]
  -- Evaluate `∑ r ∈ S, empModDist X M k r = probIcc X (fun n => 3 ∣ compIter k n)`
  have hemp_S : ∑ r ∈ S, empModDist X M k r = probIcc X (fun n => 3 ∣ compIter k n) := by
    unfold empModDist probIcc
    rw [← Finset.sum_div]
    congr 1
    have hdiv_iff : ∀ n : ℕ, 3 ∣ compIter k n ↔ ((compIter k n : ZMod M) ∈ S) := by
      intro n
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast]
      rcases h3M with ⟨q, hq⟩
      have hmod : compIter k n = (compIter k n / M) * M + compIter k n % M := by
        have := Nat.div_add_mod (compIter k n) M; linarith
      have hmul3 : (compIter k n / M) * M = 3 * ((compIter k n / M) * q) := by
        rw [hq]; ring
      constructor
      · rintro ⟨t, ht⟩
        have h3eq : 3 * t = 3 * (compIter k n / M * q) + compIter k n % M := by
          linarith only [ht, hmod, hmul3]
        refine ⟨t - (compIter k n / M) * q, ?_⟩
        omega
      · rintro ⟨t, ht⟩
        refine ⟨(compIter k n / M) * q + t, ?_⟩
        omega
    have hpart : (Finset.Icc 1 X).filter (fun n => 3 ∣ compIter k n) =
        S.biUnion (fun r => (Finset.Icc 1 X).filter (fun n => (compIter k n : ZMod M) = r)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · intro ⟨hn, h3⟩; exact ⟨(compIter k n : ZMod M), (hdiv_iff n).mp h3, hn, rfl⟩
      · rintro ⟨r, hr, hn, heq⟩; exact ⟨hn, (hdiv_iff n).mpr (by rwa [heq])⟩
    have hpair : Set.PairwiseDisjoint (↑S : Set (ZMod M))
        (fun r => (Finset.Icc 1 X).filter (fun n => (compIter k n : ZMod M) = r)) := by
      intro r₁ _ r₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]; intro n h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Nat.cast_sum]
    congr 1
    have hsum_congr : ∑ r ∈ S, (@Finset.filter ℕ (fun n => (compIter k n : ZMod M) = r)
          (Classical.decPred _) (Finset.Icc 1 X)).card =
        ∑ r ∈ S, ((Finset.Icc 1 X).filter (fun n => (compIter k n : ZMod M) = r)).card :=
      Finset.sum_congr rfl fun r _ => congrArg Finset.card (by ext n; simp)
    have hrhs_congr : (@Finset.filter ℕ (fun n => 3 ∣ compIter k n)
          (Classical.decPred _) (Finset.Icc 1 X)).card =
        ((Finset.Icc 1 X).filter (fun n => 3 ∣ compIter k n)).card :=
      congrArg Finset.card (by ext n; simp)
    calc _ = ∑ r ∈ S, ((Finset.Icc 1 X).filter (fun n => (compIter k n : ZMod M) = r)).card := hsum_congr
      _ = ((Finset.Icc 1 X).filter (fun n => 3 ∣ compIter k n)).card := by
          rw [← Finset.card_biUnion hpair, ← hpart]
      _ = _ := hrhs_congr.symm
  have hle3 := probIcc_three_dvd_compIter_le X k
  rw [hunif_S, hemp_S] at htv
  linarith only [htv, hle3]

/-- **THE CROWN-JEWEL MODULAR EQUIDISTRIBUTION DICHOTOMY (`4.82×` Past Terras)**:
For EVERY modulus `M ≥ 1` and EVERY horizon rate `0 < c < 2 / log(4/3)`:
`compIter ⌊c * log X⌋₊ n mod M` equilibrates to the uniform distribution `1 / M` on `ZMod M`
**IF AND ONLY IF** `¬ (3 ∣ M)`. -/
theorem modular_collatz_equidistribution_iff_not_dvd_three {M : ℕ} (hM : 1 ≤ M)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) :
    (∀ b : ZMod M,
      Filter.Tendsto
        (fun X : ℕ => probIcc X (fun n => (compIter ⌊c * Real.log (X : ℝ)⌋₊ n : ZMod M) = b))
        Filter.atTop (nhds (1 / (M : ℝ))))
    ↔ ¬ (3 ∣ M) := by
  constructor
  · intro hunif h3M
    have hk_top : Filter.Tendsto (fun X : ℕ => ⌊c * Real.log (X : ℝ)⌋₊) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro B
      obtain ⟨X₀, hX₀⟩ := exists_nat_gt (Real.exp (((B : ℝ) + 1) / c))
      refine ⟨max X₀ 1, fun X hX => ?_⟩
      have hX_gt : Real.exp (((B : ℝ) + 1) / c) < (X : ℝ) := by
        have hle : (X₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hX
        linarith only [hX₀, hle]
      have hlog : ((B : ℝ) + 1) / c < Real.log (X : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos _) hX_gt
        rwa [Real.log_exp] at this
      have hmul : (B : ℝ) + 1 < Real.log (X : ℝ) * c := (div_lt_iff₀ hc0).mp hlog
      exact Nat.le_floor (by linarith only [hmul])
    exact compIter_not_uniform_of_three_dvd hM h3M hk_top (hunif 0)
  · intro h3M b
    exact compIter_mod_not_dvd_three_equidist_Icc hM h3M b hc0 hclt

/-- **Sub-Terras Modular Equidistribution Dichotomy (`modular_collatz_equidistribution_subTerras_iff`)**:
For EVERY modulus `M ≥ 1` and EVERY growing sub-Terras horizon `k : ℕ → ℕ` (`k X → ∞` and
`2^(k X) / X → 0`), `compIter (k X) n mod M` equilibrates to uniform `1 / M`
**IF AND ONLY IF** `¬ (3 ∣ M)`. -/
theorem modular_collatz_equidistribution_subTerras_iff {M : ℕ} (hM : 1 ≤ M)
    {k : ℕ → ℕ}
    (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_sub : Filter.Tendsto (fun X : ℕ => (2 : ℝ) ^ (k X) / (X : ℝ)) Filter.atTop (nhds 0)) :
    (∀ b : ZMod M,
      Filter.Tendsto
        (fun X : ℕ => probIcc X (fun n => (compIter (k X) n : ZMod M) = b))
        Filter.atTop (nhds (1 / (M : ℝ))))
    ↔ ¬ (3 ∣ M) := by
  constructor
  · intro hunif h3M
    exact compIter_not_uniform_of_three_dvd hM h3M hk_top (hunif 0)
  · intro h3M b
    exact compIter_mod_not_dvd_three_subTerras hM h3M b hk_sub

/-- **Master Capstone (`modular_collatz_equidistribution_master`)**:
Synthesizes all four pillars of the complete modular Collatz equidistribution & mixing theory:
1. Universal 2-step `4⁻¹` commutator exponential TV decay for both `P_m` and `P_m^{syr}`
   (coupled with exact 1-step unit-norm sharpness obstructions `‖P_m|_{1^⊥}‖_2 = 1`, `‖P_m^{syr}|_{1^⊥}‖_2 = 1`);
2. Exact full-period identity & unconditional `4.82×`-past-Terras equidistribution for `S^k mod m`
   (`0 < c < 1 / log(4/3)`) and `T^k mod M` (`0 < c < 2 / log(4/3)`) on ALL `[1, X]`;
3. Exact `3`-adic stationary operator identity `P_{3^b}^{syr} (I - (1/2) D) = (1/2) DA` proving
   `comp3MarkovPush b (syrMeasure b) = syrMeasure b`, exact orbit divisibility
   `3 ∣ compIter k n ↔ 3 * 2^k ∣ n`, and exact `TV ≥ 1/3 - 1/(3 * 2^k)` obstruction whenever `3 ∣ M`;
4. Complete modular equidistribution dichotomy: `T^[⌊c log X⌋₊](n) mod M → 1 / M ↔ ¬ (3 ∣ M)`. -/
theorem modular_collatz_equidistribution_master :
    -- (1) Universal 2-step spectral gap TV decay & 1-step sharpness for every `m ≥ 5, gcd(m, 6) = 1`
    (∀ {m : ℕ}, 5 ≤ m → ∀ (hm6 : Nat.Coprime m 6),
      letI : NeZero m := neZero_of_coprime_six hm6
      (∃ f : ZMod m → ℝ, (∑ y, f y = 0) ∧ (0 < ∑ y, (f y) ^ 2) ∧
        (∑ x, (modCompMarkov m f x) ^ 2 = ∑ y, (f y) ^ 2)) ∧
      (∀ (r : ZMod m) (k : ℕ),
        modTV m (modCompDist m k r) (modUnif m) ≤
          (Real.sqrt (m : ℝ) / 2) * (1 - 3 / (4 * ((m : ℝ) ^ 2 - 1))) ^ (k / 2)) ∧
      (∀ (r : ZMod m) (k : ℕ),
        modTV m (modSyrDist m k r) (modUnif m) ≤
          (Real.sqrt (m : ℝ) / 2) * (1 - 3 / (16 * ((m : ℝ) ^ 2 - 1))) ^ (k / 2))) ∧
    -- (2) Unconditional `4.82×`-past-Terras Syracuse equidistribution (`0 < c < 1 / log(4/3)`)
    (∀ {m : ℕ} (_ : Nat.Coprime m 6) (a : ZMod m) {c : ℝ},
      0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
      Filter.Tendsto
        (fun X : ℕ => probOddIcc X (fun N => (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ N : ZMod m) = a))
        Filter.atTop (nhds (1 / (m : ℝ)))) ∧
    -- (3) Exact `3`-adic Compressed = Syracuse stationary measure + `3 ∣ compIter k n ↔ 3 * 2^k ∣ n`
    ((∀ {b : ℕ}, 1 ≤ b → comp3MarkovPush b (syrMeasure b) = syrMeasure b) ∧
     (∀ k n : ℕ, 3 ∣ compIter k n ↔ 3 * 2 ^ k ∣ n)) ∧
    -- (4) Exact Modular Equidistribution Dichotomy (`4.82×` Past Terras): uniform mod `M` ↔ `¬ (3 ∣ M)`
    (∀ {M : ℕ}, 1 ≤ M → ∀ {c : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
      ((∀ b : ZMod M,
        Filter.Tendsto
          (fun X : ℕ => probIcc X (fun n => (compIter ⌊c * Real.log (X : ℝ)⌋₊ n : ZMod M) = b))
          Filter.atTop (nhds (1 / (M : ℝ))))
      ↔ ¬ (3 ∣ M))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm5 hm6
    have : NeZero m := neZero_of_coprime_six hm6
    exact ⟨modCompMarkov_oneStep_unit_norm hm5 hm6,
      fun r k => modCompMarkov_tv_exp_decay hm5 hm6 r k,
      fun r k => modSyrMarkov_tv_exp_decay hm5 hm6 r k⟩
  · intro m hm a c hc0 hclt
    exact syrIter_mod_equidist_odd_Icc hm a hc0 hclt
  · exact ⟨fun hb => syrMeasure_comp3_stationary hb, three_dvd_compIter_iff⟩
  · intro M hM c hc0 hclt
    exact modular_collatz_equidistribution_iff_not_dvd_three hM hc0 hclt

end CompleteModularDichotomy

end
