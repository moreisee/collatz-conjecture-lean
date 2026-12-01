module

public import Collatz.Core
public import Collatz.LogDensity
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier Coset Rotational Symmetry, Block-Triangular Isomorphism, and `D_t = 0` Binary Cancellation

This standalone module formalizes the harmonic-analytic, spectral-isomorphism, and binary
step-cancellation laws from `[EL1]`, `[EM1]`, `[EN1]`, `[EO1]`, `[EP1]`, and `[EQ1]`:

1. **Part 1 — General `d`-Fold Rotational DFT Block-Shift Theorem (`[EO1] + [EP1]`)**:
   - `syrModMatC p a L` defines the `(a * x + 1) / 2^v (mod p)` Syracuse Markov kernel on
     `ZMod p` and proves unconditional row-stochasticity and column-stochasticity whenever
     `Nat.Coprime a p` and `Nat.Coprime 2 p`, plus the exact diagonal trace law
     `Tr(P_p - J_p / p) = -∑_{2^v = a} w_v`.
   - Under the unitary discrete Fourier transform `dftF p`, `syrCenteredDFT := dftFinv * C_p * dftF`
     vanishes on frequency `0` and maps every nonzero frequency `m` strictly inside the coset
     shift `[m * a]` modulo `⟨2⟩`.
   - For any character `ψ : (ZMod p)ˣ →* ℂˣ` trivial on `2`, the invertible diagonal matrix
     `D := charDiagZMod p ψ` satisfies `D * C_hat = ψ a • (C_hat * D)`, forcing
     `(ψ a)^k ≠ 1 → Tr(C_p^k) = 0` and exact `d`-fold spectral rotation `λ ↦ (ψ a) * λ`,
     instantiated across `p ∈ {7, 17, 31, 43, 73}`, `5x + 1 mod 7`, and contrasted with
     `3 ∈ ⟨2⟩` at `p = 5` (`Tr = -2/15`) and `p = 23` (`Tr = -8/2047`).

2. **Part 2 — Skew-Product Block-Triangular Isomorphism & `σ_2(P_p) ≥ 1` Gram Spike (`[EL1] + [EQ1]`)**:
   - Proves `charpoly (Matrix.fromBlocks A B 0 N) = charpoly A * X ^ r` whenever `N ^ k = 0`
     over an integral domain (`Spec^*(M) = Spec^*(A)` under conjugation), plus explicit `10 × 10`
     conjugation of the `(ℤ / 4ℤ)^× × ℤ / 5ℤ` skew chain `syrJoint4x5` to `fromBlocks 0 B_5 0 P_5`
     (`syrJoint4x5.charpoly = X ^ 5 * P_5.charpoly`, `Tr(syrJoint4x5^k) = Tr(P_5^k)`), and exact
     `P5Int.charpoly = (X - 15) * (X^4 + 2 X^3 - 120 X^2 + 3375)`.
   - Proves for every prime `p ≥ 5` with `Nat.Coprime p 6` that `syrCenteredR` preserves the
     Euclidean norm of `spikeVec p = δ_0 - 1 / p ∈ 1^⊥` identically (`‖C_p (δ_0 - 1/p)‖₂ = ‖δ_0 - 1/p‖₂`),
     yielding `σ_2(P_p) ≥ 1` via deterministic preimage `x_* = -3⁻¹ mod p`.

3. **Part 3 — Compressed Affine `D_t = o_a(t) - o_b(t) = 0` Cancellation Switch (`[EM1] + [EN1] + [EP1]`)**:
   - Tracks `(X_t, o_t, c_t)` satisfying `2^t * X_t = a^{o_t} * X_0 + c_t` and derives the exact
     two-trajectory gap equation `2^t * (Y_t - X_t) = (a^{o_b} - a^{o_a}) * X_0 + a^{o_b} * (Y_0 - X_0) + (c_b - c_a)`.
   - When `D_t = 0` (`o_a = o_b`), `X_0` vanishes identically, `c_t / 2^t` stays `O(1)` along
     subcritical suffixes (`|s| / (2 * (1 - ρ))`), and balanced `a = 3` initial gaps contract by
     `(3/4)^{t/2}`, contrasting with linear `(a - 1) * a^{min} * |X_0|` explosion when `D_t ≠ 0`.

4. **Part 4 — Master Capstone**: `fourier_coset_rotational_symmetry_and_binary_cancellation_master`.
-/

@[expose] public section

namespace Collatz

namespace FourierCosetRotationalSymmetryAndBinaryStepCancellation

/-! ## Part 1: General `d`-Fold Rotational DFT Block-Shift Theorem -/

/-- Exact complex geometric coset weight `2 ^ (L - v) / (2 ^ L - 1)` for `1 ≤ v ≤ L`. -/
noncomputable def syrGeomWt (L v : ℕ) : ℂ :=
  ((2 ^ (L - v) : ℕ) : ℂ) / ((2 ^ L - 1 : ℕ) : ℂ)

theorem sum_syrGeomWt {L : ℕ} (hL : 0 < L) :
    ∑ v ∈ Finset.Icc 1 L, syrGeomWt L v = 1 := by
  unfold syrGeomWt
  rw [← Finset.sum_div]
  have hnat : ∑ v ∈ Finset.Icc 1 L, 2 ^ (L - v) = 2 ^ L - 1 := by
    have hbij : ∑ v ∈ Finset.Icc 1 L, 2 ^ (L - v) = ∑ k ∈ Finset.range L, 2 ^ k := by
      refine Finset.sum_bij (fun v _ => L - v) ?_ ?_ ?_ ?_
      · intro v hv
        have h := Finset.mem_Icc.mp hv
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab
        have ha' := Finset.mem_Icc.mp ha
        have hb' := Finset.mem_Icc.mp hb
        omega
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        exact ⟨L - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    clear hbij hL
    induction L with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      rw [pow_succ]
      omega
  have hcast : (∑ v ∈ Finset.Icc 1 L, ((2 ^ (L - v) : ℕ) : ℂ)) = ((2 ^ L - 1 : ℕ) : ℂ) := by
    exact_mod_cast hnat
  have hne : ((2 ^ L - 1 : ℕ) : ℂ) ≠ 0 := by
    have h1 : 1 < 2 ^ L := Nat.one_lt_pow (by omega) (by norm_num)
    exact_mod_cast (by omega : 2 ^ L - 1 ≠ 0)
  rw [hcast, div_self hne]

/-- Exact complex `(a x + 1) / 2^v mod p` Syracuse Markov transition matrix on `ZMod p`. -/
noncomputable def syrModMatC (p a L : ℕ) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun x y =>
    ∑ v ∈ Finset.Icc 1 L,
      if (((a : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v = y) then syrGeomWt L v else 0

/-- Centered Syracuse Markov operator `C_p := P_p - (1 / p) J_p` on `ZMod p`. -/
noncomputable def syrCenteredC (p a L : ℕ) : Matrix (ZMod p) (ZMod p) ℂ :=
  syrModMatC p a L - (1 / (p : ℂ)) • Matrix.of (fun _ _ => 1)

private theorem zmod_affine_bijective {p a : ℕ} [NeZero p]
    (ha : Nat.Coprime a p) (h2 : Nat.Coprime 2 p) (v : ℕ) :
    Function.Bijective (fun x : ZMod p => ((a : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v) := by
  have hua : IsUnit (a : ZMod p) := (ZMod.isUnit_iff_coprime a p).mpr ha
  have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr h2
  have huinv : IsUnit ((2 : ZMod p)⁻¹ ^ v) := by
    have h2mul : (2 : ZMod p)⁻¹ * 2 = 1 := ZMod.inv_mul_of_unit _ hu2
    exact (IsUnit.of_mul_eq_one _ h2mul).pow v
  obtain ⟨ua, hua_eq⟩ := hua
  obtain ⟨uinv, huinv_eq⟩ := huinv
  let invFn : ZMod p → ZMod p := fun y => (ua⁻¹ : (ZMod p)ˣ) * ((uinv⁻¹ : (ZMod p)ˣ) * y - 1)
  rw [Function.bijective_iff_has_inverse]
  refine ⟨invFn, ?_, ?_⟩
  · intro x
    dsimp only [invFn]
    rw [← hua_eq, ← huinv_eq]
    calc
      (ua⁻¹ : (ZMod p)ˣ) *
            ((uinv⁻¹ : (ZMod p)ˣ) * (((ua : (ZMod p)ˣ) * x + 1) * (uinv : (ZMod p)ˣ)) - 1)
          = (ua⁻¹ : (ZMod p)ˣ) *
              (((uinv⁻¹ : (ZMod p)ˣ) * (uinv : (ZMod p)ˣ) * ((ua : (ZMod p)ˣ) * x + 1)) - 1) := by
            ring
      _ = (ua⁻¹ : (ZMod p)ˣ) * ((ua : (ZMod p)ˣ) * x + 1 - 1) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = ((ua⁻¹ : (ZMod p)ˣ) * (ua : (ZMod p)ˣ)) * x := by ring
      _ = x := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  · intro y
    dsimp only [invFn]
    rw [← hua_eq, ← huinv_eq]
    calc
      ((ua : (ZMod p)ˣ) * ((ua⁻¹ : (ZMod p)ˣ) * ((uinv⁻¹ : (ZMod p)ˣ) * y - 1)) + 1) *
          (uinv : (ZMod p)ˣ)
          = (((ua : (ZMod p)ˣ) * (ua⁻¹ : (ZMod p)ˣ) * ((uinv⁻¹ : (ZMod p)ˣ) * y - 1)) + 1) *
              (uinv : (ZMod p)ˣ) := by ring
      _ = ((uinv : (ZMod p)ˣ) * (uinv⁻¹ : (ZMod p)ˣ)) * y := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, sub_add_cancel]; ring
      _ = y := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- **Unconditional doubly-stochastic law on `ℤ / p ℤ`**: for every `p, a, L` with `0 < L` and
`Nat.Coprime a p`, `Nat.Coprime 2 p`, `syrModMatC p a L` has row sums `1` and column sums `1`. -/
theorem syrModMatC_doublyStochastic {p a L : ℕ} [NeZero p] (hL : 0 < L)
    (ha : Nat.Coprime a p) (h2 : Nat.Coprime 2 p) :
    (∀ x : ZMod p, ∑ y : ZMod p, syrModMatC p a L x y = 1) ∧
      (∀ y : ZMod p, ∑ x : ZMod p, syrModMatC p a L x y = 1) := by
  refine ⟨?_, ?_⟩
  · intro x
    unfold syrModMatC
    simp only [Matrix.of_apply]
    rw [Finset.sum_comm]
    have hrow : ∀ v ∈ Finset.Icc 1 L,
        (∑ y : ZMod p,
          if (((a : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v = y) then syrGeomWt L v else 0) =
          syrGeomWt L v := by
      intro v _
      simp
    rw [Finset.sum_congr rfl hrow]
    exact sum_syrGeomWt hL
  · intro y
    unfold syrModMatC
    simp only [Matrix.of_apply]
    rw [Finset.sum_comm]
    have hterm : ∀ v ∈ Finset.Icc 1 L,
        (∑ x : ZMod p,
          if (((a : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v = y) then syrGeomWt L v else 0) =
          syrGeomWt L v := by
      intro v _
      have hbij := zmod_affine_bijective ha h2 v
      obtain ⟨x₀, hx₀⟩ := hbij.2 y
      have huniq : ∀ x : ZMod p,
          (((a : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v = y) ↔ x = x₀ := by
        intro x
        constructor
        · intro hx; exact hbij.1 (hx.trans hx₀.symm)
        · intro hx; subst hx; exact hx₀
      simp_rw [huniq]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm]
    exact sum_syrGeomWt hL

/-- **Exact trace law for `syrModMatC` and `syrCenteredC` (`[EN1]`)**:
for any prime `p`, `Tr(P_p) = 1 - ∑_{v ∈ Icc 1 L, 2^v = a} syrGeomWt L v` and
`Tr(C_p) = - ∑_{v ∈ Icc 1 L, 2^v = a} syrGeomWt L v`. -/
theorem syrModMatC_and_centered_trace {p a L : ℕ} [Fact p.Prime] (hL : 0 < L)
    (h2 : Nat.Coprime 2 p) :
    Matrix.trace (syrModMatC p a L) =
      1 - ∑ v ∈ Finset.Icc 1 L,
        (if (2 : ZMod p) ^ v = (a : ZMod p) then syrGeomWt L v else 0) ∧
      Matrix.trace (syrCenteredC p a L) =
        - ∑ v ∈ Finset.Icc 1 L,
          (if (2 : ZMod p) ^ v = (a : ZMod p) then syrGeomWt L v else 0) := by
  have hprime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hprime.two_le
  have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr h2
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu2
  have hp_tr :
      Matrix.trace (syrModMatC p a L) =
        ∑ v ∈ Finset.Icc 1 L,
          if (2 : ZMod p) ^ v = (a : ZMod p) then 0 else syrGeomWt L v := by
    unfold Matrix.trace syrModMatC
    simp only [Matrix.diag_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hinv_pow : (2 : ZMod p) ^ v * (2 : ZMod p)⁻¹ ^ v = 1 := by
      rw [← mul_pow, h2inv, one_pow]
    have hiff : ∀ x : ZMod p,
        ((((a : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v = x) ↔
          ((2 : ZMod p) ^ v - (a : ZMod p)) * x = 1) := by
      intro x
      constructor
      · intro h
        have hmul := congrArg (fun z : ZMod p => (2 : ZMod p) ^ v * z) h
        calc
          ((2 : ZMod p) ^ v - (a : ZMod p)) * x
              = (2 : ZMod p) ^ v * x - (a : ZMod p) * x := by ring
          _ = (2 : ZMod p) ^ v * (((a : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v) - (a : ZMod p) * x := by
              rw [hmul]
          _ = ((2 : ZMod p) ^ v * (2 : ZMod p)⁻¹ ^ v) * ((a : ZMod p) * x + 1) - (a : ZMod p) * x := by
              ring
          _ = 1 := by rw [hinv_pow, one_mul]; ring
      · intro h
        calc
          ((a : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v
              = ((a : ZMod p) * x + ((2 : ZMod p) ^ v - (a : ZMod p)) * x) * (2 : ZMod p)⁻¹ ^ v := by
                rw [h]
          _ = ((2 : ZMod p) ^ v * (2 : ZMod p)⁻¹ ^ v) * x := by ring
          _ = x := by rw [hinv_pow, one_mul]
    simp_rw [hiff]
    by_cases heq : (2 : ZMod p) ^ v = (a : ZMod p)
    · simp only [heq, sub_self, zero_mul, ↓reduceIte]
      have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
      simp [h01]
    · simp only [heq, ↓reduceIte]
      have hdiff_ne : (2 : ZMod p) ^ v - (a : ZMod p) ≠ 0 := sub_ne_zero.mpr heq
      have huniq : ∀ x : ZMod p,
          (((2 : ZMod p) ^ v - (a : ZMod p)) * x = 1) ↔
            x = ((2 : ZMod p) ^ v - (a : ZMod p))⁻¹ := by
        intro x
        constructor
        · intro hx
          calc
            x = ((2 : ZMod p) ^ v - (a : ZMod p))⁻¹ * (((2 : ZMod p) ^ v - (a : ZMod p)) * x) := by
                rw [← mul_assoc, inv_mul_cancel₀ hdiff_ne, one_mul]
            _ = ((2 : ZMod p) ^ v - (a : ZMod p))⁻¹ := by rw [hx, mul_one]
        · intro hx
          subst hx
          exact mul_inv_cancel₀ hdiff_ne
      simp_rw [huniq]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsplit :
      (∑ v ∈ Finset.Icc 1 L, if (2 : ZMod p) ^ v = (a : ZMod p) then 0 else syrGeomWt L v) =
        1 - ∑ v ∈ Finset.Icc 1 L,
          if (2 : ZMod p) ^ v = (a : ZMod p) then syrGeomWt L v else 0 := by
    rw [← sum_syrGeomWt hL]
    have hadd :
        (∑ v ∈ Finset.Icc 1 L, if (2 : ZMod p) ^ v = (a : ZMod p) then 0 else syrGeomWt L v) +
          (∑ v ∈ Finset.Icc 1 L, if (2 : ZMod p) ^ v = (a : ZMod p) then syrGeomWt L v else 0) =
          ∑ v ∈ Finset.Icc 1 L, syrGeomWt L v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : (2 : ZMod p) ^ v = (a : ZMod p) <;> simp [hv]
    exact eq_sub_of_add_eq hadd
  have hp_tr' :
      Matrix.trace (syrModMatC p a L) =
        1 - ∑ v ∈ Finset.Icc 1 L,
          if (2 : ZMod p) ^ v = (a : ZMod p) then syrGeomWt L v else 0 :=
    hp_tr.trans hsplit
  have hcent_tr :
      Matrix.trace (syrCenteredC p a L) = Matrix.trace (syrModMatC p a L) - 1 := by
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold Matrix.trace syrCenteredC
    simp only [Matrix.diag_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [mul_one_div_cancel hp_ne]
  refine ⟨hp_tr', ?_⟩
  rw [hcent_tr, hp_tr']
  ring

/-- Primitive `p`-th root of unity `exp(2 π i / p)` on `ℂ`. -/
noncomputable def zmodOmega (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

/-- Additive character `e_k(x) = ω ^ (k * x).val` on `ZMod p`. -/
noncomputable def zmodChar (p : ℕ) (k x : ZMod p) : ℂ :=
  (zmodOmega p) ^ (k * x).val

theorem zmodOmega_pow_card (p : ℕ) [NeZero p] : (zmodOmega p) ^ p = 1 := by
  unfold zmodOmega
  rw [← Complex.exp_nat_mul]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

theorem zmodOmega_pow_mod {p : ℕ} [NeZero p] (n : ℕ) :
    (zmodOmega p) ^ ((n : ZMod p).val) = (zmodOmega p) ^ n := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, zmodOmega_pow_card, one_pow, one_mul]

theorem zmodChar_add_right {p : ℕ} [NeZero p] (k x y : ZMod p) :
    zmodChar p k (x + y) = zmodChar p k x * zmodChar p k y := by
  unfold zmodChar
  rw [mul_add]
  have hcast : k * x + k * y = (((k * x).val + (k * y).val : ℕ) : ZMod p) := by
    push_cast; simp only [ZMod.natCast_zmod_val]
  rw [hcast, zmodOmega_pow_mod, pow_add]

theorem zmodChar_neg_left {p : ℕ} [NeZero p] (k x : ZMod p) :
    zmodChar p (-k) x * zmodChar p k x = 1 := by
  unfold zmodChar
  rw [← pow_add]
  have hcast : ((((-k) * x).val + (k * x).val : ℕ) : ZMod p) = 0 := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  rw [← zmodOmega_pow_mod, hcast]
  simp

theorem zmodOmega_pow_val_ne_one {p : ℕ} [NeZero p] (_hp : 2 ≤ p) {r : ZMod p} (hr : r ≠ 0) :
    (zmodOmega p) ^ r.val ≠ 1 := by
  unfold zmodOmega
  rw [← Complex.exp_nat_mul]
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hfrac : ((r.val : ℂ) / (p : ℂ)) * (2 * Real.pi * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    calc
      ((r.val : ℂ) / (p : ℂ)) * (2 * Real.pi * Complex.I)
          = (r.val : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) := by ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
  have hrat : (r.val : ℂ) / (p : ℂ) = (k : ℂ) := mul_right_cancel₀ hpi hfrac
  have hmul_c : (r.val : ℂ) = (k : ℂ) * (p : ℂ) := (div_eq_iff hp_ne).mp hrat
  have hmul : (r.val : ℝ) = (k : ℝ) * (p : ℝ) := by exact_mod_cast hmul_c
  have hlt : r.val < p := ZMod.val_lt r
  have hpos : 0 < r.val :=
    Nat.pos_of_ne_zero (fun h0 => hr (ZMod.val_injective p (by simpa [ZMod.val_zero] using h0)))
  have hk_pos : (0 : ℤ) < k := by
    have h1 : (0 : ℝ) < (k : ℝ) * (p : ℝ) := by rw [← hmul]; positivity
    have h2 : (0 : ℝ) < (k : ℝ) := by nlinarith [show (0 : ℝ) < p by positivity]
    exact_mod_cast h2
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have hge : (p : ℝ) ≤ (k : ℝ) * (p : ℝ) := by nlinarith [show (0 : ℝ) < p by positivity]
  have hrlt : (r.val : ℝ) < (p : ℝ) := by exact_mod_cast hlt
  linarith

theorem sum_zmodChar {p : ℕ} [NeZero p] (hp : 2 ≤ p) (r : ZMod p) :
    ∑ x : ZMod p, zmodChar p r x = if r = 0 then (p : ℂ) else 0 := by
  by_cases hr : r = 0
  · subst hr; simp [zmodChar]
  · simp only [hr, ↓reduceIte]
    have hpow : ∀ x : ZMod p, zmodChar p r x = ((zmodOmega p) ^ r.val) ^ x.val := by
      intro x
      unfold zmodChar
      have hcast : r * x = (((r.val * x.val : ℕ) : ZMod p)) := by push_cast; simp
      rw [hcast, zmodOmega_pow_mod, pow_mul]
    simp_rw [hpow]
    have hsum : (∑ x : ZMod p, ((zmodOmega p) ^ r.val) ^ x.val) =
        ∑ j ∈ Finset.range p, ((zmodOmega p) ^ r.val) ^ j := by
      refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
      · intro a _ b _ hab; exact ZMod.val_injective p hab
      · intro j hj
        refine ⟨(j : ZMod p), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
      · intro _ _; rfl
    rw [hsum]
    have hne : (zmodOmega p) ^ r.val ≠ 1 := zmodOmega_pow_val_ne_one hp hr
    have hmul := geom_sum_mul ((zmodOmega p) ^ r.val) p
    rw [← pow_mul, mul_comm r.val p, pow_mul, zmodOmega_pow_card, one_pow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)

/-- Normalized DFT matrix `F_{x, k} = (1 / √p) e_k(x)` on `ZMod p`. -/
noncomputable def dftF (p : ℕ) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun x k => (1 / (Real.sqrt p : ℂ)) * zmodChar p k x

/-- Adjoint / inverse DFT matrix `(F^*)_{k, x} = (1 / √p) e_{-k}(x)` on `ZMod p`. -/
noncomputable def dftFinv (p : ℕ) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun k x => (1 / (Real.sqrt p : ℂ)) * zmodChar p (-k) x

theorem dftFinv_mul_dftF {p : ℕ} [NeZero p] (hp : 2 ≤ p) :
    dftFinv p * dftF p = 1 := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hsq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hp_pos)
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext k m
  simp only [Matrix.mul_apply, dftFinv, dftF, Matrix.of_apply]
  have hterm :
      (∑ x : ZMod p,
        ((1 / (Real.sqrt p : ℂ)) * zmodChar p (-k) x) *
          ((1 / (Real.sqrt p : ℂ)) * zmodChar p m x)) =
        (1 / (p : ℂ)) * ∑ x : ZMod p, zmodChar p (m - k) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hch : zmodChar p (-k) x * zmodChar p m x = zmodChar p (m - k) x := by
      unfold zmodChar
      have hcast : ((((-k) * x).val + (m * x).val : ℕ) : ZMod p) = (m - k) * x := by
        push_cast; simp only [ZMod.natCast_zmod_val]; ring
      rw [← pow_add, ← zmodOmega_pow_mod, hcast]
    calc
      ((1 / (Real.sqrt p : ℂ)) * zmodChar p (-k) x) * ((1 / (Real.sqrt p : ℂ)) * zmodChar p m x)
          = (1 / ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ))) * (zmodChar p (-k) x * zmodChar p m x) := by
            ring
      _ = (1 / (p : ℂ)) * zmodChar p (m - k) x := by rw [hsq, hch]
  rw [hterm, sum_zmodChar hp (m - k)]
  by_cases hkm : k = m
  · subst hkm; simp [sub_self, hp_ne]
  · have hsub : m - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hkm)
    simp [hkm, hsub]

theorem dftF_mul_dftFinv {p : ℕ} [NeZero p] (hp : 2 ≤ p) :
    dftF p * dftFinv p = 1 := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hsq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hp_pos)
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext x y
  simp only [Matrix.mul_apply, dftF, dftFinv, Matrix.of_apply]
  have hterm :
      (∑ k : ZMod p,
        ((1 / (Real.sqrt p : ℂ)) * zmodChar p k x) *
          ((1 / (Real.sqrt p : ℂ)) * zmodChar p (-k) y)) =
        (1 / (p : ℂ)) * ∑ k : ZMod p, zmodChar p k (x - y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hch : zmodChar p k x * zmodChar p (-k) y = zmodChar p k (x - y) := by
      unfold zmodChar
      have hcast : (((k * x).val + ((-k) * y).val : ℕ) : ZMod p) = k * (x - y) := by
        push_cast; simp only [ZMod.natCast_zmod_val]; ring
      rw [← pow_add, ← zmodOmega_pow_mod, hcast]
    calc
      ((1 / (Real.sqrt p : ℂ)) * zmodChar p k x) * ((1 / (Real.sqrt p : ℂ)) * zmodChar p (-k) y)
          = (1 / ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ))) * (zmodChar p k x * zmodChar p (-k) y) := by
            ring
      _ = (1 / (p : ℂ)) * zmodChar p k (x - y) := by rw [hsq, hch]
  rw [hterm]
  have hcomm : (∑ k : ZMod p, zmodChar p k (x - y)) = ∑ k : ZMod p, zmodChar p (x - y) k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [zmodChar, mul_comm]
  rw [hcomm, sum_zmodChar hp (x - y)]
  by_cases hxy : x = y
  · subst hxy; simp [sub_self, hp_ne]
  · have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
    simp [hxy, hsub]

/-- **Exact Frequency Transport (`syrModMatC_mulVec_char`)**:
`syrModMatC p a L` maps frequency character `e_m` strictly into `span { e_{m · a · 2^{-v}} }`. -/
theorem syrModMatC_mulVec_char {p a L : ℕ} [NeZero p] (m : ZMod p) :
    Matrix.mulVec (syrModMatC p a L) (fun y => zmodChar p m y) =
      fun x => ∑ v ∈ Finset.Icc 1 L,
        syrGeomWt L v * zmodChar p m ((2 : ZMod p)⁻¹ ^ v) *
          zmodChar p (m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v) x := by
  ext x
  simp only [Matrix.mulVec, dotProduct, syrModMatC, Matrix.of_apply]
  have hswap :
      (∑ y : ZMod p,
        (∑ v ∈ Finset.Icc 1 L,
          if (((a : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v = y) then syrGeomWt L v else 0) *
          zmodChar p m y) =
        ∑ v ∈ Finset.Icc 1 L,
          ∑ y : ZMod p,
            if (((a : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v = y) then
              syrGeomWt L v * zmodChar p m y
            else 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  rw [hswap]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have heq :
      ((a : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v =
        (2 : ZMod p)⁻¹ ^ v + (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v * x := by ring
  rw [heq, zmodChar_add_right]
  have hmul : zmodChar p m ((a : ZMod p) * (2 : ZMod p)⁻¹ ^ v * x) =
      zmodChar p (m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v) x := by
    unfold zmodChar; ring_nf
  rw [hmul]
  ring

/-- Centered operator in the unitary DFT basis: `C_hat := dftFinv * C_p * dftF`. -/
noncomputable def syrCenteredDFT (p a L : ℕ) [NeZero p] : Matrix (ZMod p) (ZMod p) ℂ :=
  dftFinv p * syrCenteredC p a L * dftF p

theorem syrCenteredC_eq_dft_conj {p a L : ℕ} [NeZero p] (hp : 2 ≤ p) :
    syrCenteredC p a L = dftF p * syrCenteredDFT p a L * dftFinv p := by
  unfold syrCenteredDFT
  calc
    syrCenteredC p a L = 1 * syrCenteredC p a L * 1 := by simp
    _ = (dftF p * dftFinv p) * syrCenteredC p a L * (dftF p * dftFinv p) := by
          rw [dftF_mul_dftFinv hp]
    _ = dftF p * (dftFinv p * syrCenteredC p a L * dftF p) * dftFinv p := by
          simp only [Matrix.mul_assoc]

/-- **Exact DFT Closed Form & Block-Shift Support (`[EP1]`)**:
`C_hat` vanishes identically whenever `k = 0` or `m = 0`, and for `k ≠ 0, m ≠ 0` is supported
strictly inside the coset shift `k ∈ m * a * ⟨2⁻¹⟩`. -/
theorem syrCenteredDFT_entry {p a L : ℕ} [NeZero p] (hp : 2 ≤ p) (hL : 0 < L)
    (ha : Nat.Coprime a p) (h2 : Nat.Coprime 2 p) (k m : ZMod p) :
    syrCenteredDFT p a L k m =
      if k = 0 ∨ m = 0 then 0
      else
        ∑ v ∈ Finset.Icc 1 L,
          if k = m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v then
            syrGeomWt L v * zmodChar p m ((2 : ZMod p)⁻¹ ^ v)
          else 0 := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hsq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hp_pos)
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_km_clean : syrCenteredDFT p a L k m =
      (1 / (p : ℂ)) *
        ∑ x : ZMod p, zmodChar p (-k) x *
          Matrix.mulVec (syrCenteredC p a L) (fun y => zmodChar p m y) x := by
    unfold syrCenteredDFT
    simp only [Matrix.mulVec, dotProduct]
    calc
      ∑ y : ZMod p,
          (∑ x : ZMod p, (1 / (Real.sqrt p : ℂ)) * zmodChar p (-k) x * syrCenteredC p a L x y) *
            ((1 / (Real.sqrt p : ℂ)) * zmodChar p m y)
          = ∑ y : ZMod p, ∑ x : ZMod p, (1 / (p : ℂ)) *
              (zmodChar p (-k) x * (syrCenteredC p a L x y * zmodChar p m y)) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            calc
              (1 / (Real.sqrt p : ℂ)) * zmodChar p (-k) x * syrCenteredC p a L x y *
                  ((1 / (Real.sqrt p : ℂ)) * zmodChar p m y)
                  = (1 / ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ))) *
                      (zmodChar p (-k) x * (syrCenteredC p a L x y * zmodChar p m y)) := by ring
              _ = (1 / (p : ℂ)) * (zmodChar p (-k) x * (syrCenteredC p a L x y * zmodChar p m y)) := by
                    rw [hsq]
      _ = ∑ x : ZMod p, (1 / (p : ℂ)) *
            (zmodChar p (-k) x * ∑ y : ZMod p, syrCenteredC p a L x y * zmodChar p m y) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = (1 / (p : ℂ)) * ∑ x : ZMod p,
            zmodChar p (-k) x * ∑ y : ZMod p, syrCenteredC p a L x y * zmodChar p m y := by
            rw [← Finset.mul_sum]
  rw [hd_km_clean]
  have hdst := syrModMatC_doublyStochastic hL ha h2
  have hC_mul : ∀ x : ZMod p,
      Matrix.mulVec (syrCenteredC p a L) (fun y => zmodChar p m y) x =
        Matrix.mulVec (syrModMatC p a L) (fun y => zmodChar p m y) x - (if m = 0 then 1 else 0) := by
    intro x
    unfold syrCenteredC
    rw [Matrix.sub_mulVec, Pi.sub_apply]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
      ← Finset.mul_sum, sum_zmodChar hp m]
    by_cases hm : m = 0 <;> simp [hm, hp_ne]
  simp_rw [hC_mul]
  by_cases hm : m = 0
  · subst hm
    have hzero : ∀ x : ZMod p,
        Matrix.mulVec (syrModMatC p a L) (fun y => zmodChar p 0 y) x - 1 = 0 := by
      intro x
      have hx : Matrix.mulVec (syrModMatC p a L) (fun y => zmodChar p 0 y) x = 1 := by
        simp only [Matrix.mulVec, dotProduct, zmodChar, zero_mul, ZMod.val_zero, pow_zero, mul_one]
        exact hdst.1 x
      rw [hx, sub_self]
    simp [hzero]
  · simp only [hm, ↓reduceIte, sub_zero, or_false]
    rw [syrModMatC_mulVec_char]
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, neg_zero, zmodChar, zero_mul, ZMod.val_zero, pow_zero, one_mul]
      rw [Finset.sum_comm]
      have hvanish : ∀ v ∈ Finset.Icc 1 L,
          (∑ x : ZMod p,
            syrGeomWt L v * (zmodOmega p) ^ (m * (2 : ZMod p)⁻¹ ^ v).val *
              (zmodOmega p) ^ (m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v * x).val) = 0 := by
        intro v _
        rw [← Finset.mul_sum]
        have hfreq : m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v ≠ 0 := by
          have hua : IsUnit (a : ZMod p) := (ZMod.isUnit_iff_coprime a p).mpr ha
          have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr h2
          have huinv : IsUnit ((2 : ZMod p)⁻¹ ^ v) :=
            (IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ hu2)).pow v
          intro h0
          have h1 : m * ((a : ZMod p) * (2 : ZMod p)⁻¹ ^ v) = 0 := by
            calc m * ((a : ZMod p) * (2 : ZMod p)⁻¹ ^ v)
                = m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v := by ring
              _ = 0 := h0
          have hmul_u := (hua.mul huinv).mul_left_eq_zero.mp h1
          exact hm hmul_u
        have hsum0 := sum_zmodChar hp (m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v)
        simp only [hfreq, ↓reduceIte] at hsum0
        unfold zmodChar at hsum0
        rw [hsum0, mul_zero]
      rw [Finset.sum_congr rfl hvanish]
      simp
    · simp only [hk, ↓reduceIte]
      have hswap :
          (∑ x : ZMod p, zmodChar p (-k) x *
            ∑ v ∈ Finset.Icc 1 L,
              syrGeomWt L v * zmodChar p m ((2 : ZMod p)⁻¹ ^ v) *
                zmodChar p (m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v) x) =
            ∑ v ∈ Finset.Icc 1 L,
              syrGeomWt L v * zmodChar p m ((2 : ZMod p)⁻¹ ^ v) *
                ∑ x : ZMod p, zmodChar p (m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v - k) x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        refine Finset.sum_congr rfl fun x _ => ?_
        have hch : zmodChar p (-k) x *
              zmodChar p (m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v) x =
            zmodChar p (m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v - k) x := by
          unfold zmodChar
          have hcast :
              ((((-k) * x).val + (m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v * x).val : ℕ) : ZMod p) =
                (m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v - k) * x := by
            push_cast; simp only [ZMod.natCast_zmod_val]; ring
          rw [← pow_add, ← zmodOmega_pow_mod, hcast]
        calc
          zmodChar p (-k) x *
              (syrGeomWt L v * zmodChar p m ((2 : ZMod p)⁻¹ ^ v) *
                zmodChar p (m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v) x)
              = syrGeomWt L v * zmodChar p m ((2 : ZMod p)⁻¹ ^ v) *
                  (zmodChar p (-k) x * zmodChar p (m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v) x) := by
                ring
          _ = syrGeomWt L v * zmodChar p m ((2 : ZMod p)⁻¹ ^ v) *
                zmodChar p (m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v - k) x := by rw [hch]
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [sum_zmodChar hp (m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v - k)]
      by_cases hkm : k = m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v
      · have hzero : m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v - k = 0 := by rw [← hkm, sub_self]
        rw [hzero]
        simp only [hkm, ↓reduceIte]
        rw [← mul_assoc, mul_comm (1 / (p : ℂ)), mul_assoc]
        field_simp [hp_ne]
      · have hne : m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v - k ≠ 0 :=
          sub_ne_zero.mpr (Ne.symm hkm)
        simp [hkm, hne]

/-- Whenever `(syrCenteredDFT p a L) k m ≠ 0`, `k` and `m` are nonzero and lie in the exact coset
shift `[k] = [m · a]` modulo `⟨2⁻¹⟩`. -/
theorem syrCenteredDFT_blockShift {p a L : ℕ} [NeZero p] (hp : 2 ≤ p) (hL : 0 < L)
    (ha : Nat.Coprime a p) (h2 : Nat.Coprime 2 p) {k m : ZMod p}
    (hne : syrCenteredDFT p a L k m ≠ 0) :
    k ≠ 0 ∧ m ≠ 0 ∧ ∃ v ∈ Finset.Icc 1 L, k = m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v := by
  rw [syrCenteredDFT_entry hp hL ha h2 k m] at hne
  by_cases hkm : k = 0 ∨ m = 0
  · simp [hkm] at hne
  · simp only [hkm, ↓reduceIte] at hne
    have hk0 : k ≠ 0 := fun h => hkm (Or.inl h)
    have hm0 : m ≠ 0 := fun h => hkm (Or.inr h)
    refine ⟨hk0, hm0, ?_⟩
    by_contra hno
    apply hne
    refine Finset.sum_eq_zero fun v hv => ?_
    have hneq : k ≠ m * (a : ZMod p) * (2 : ZMod p)⁻¹ ^ v := fun heq => hno ⟨v, hv, heq⟩
    simp [hneq]

/-- Invertible diagonal character operator on `ZMod p` (extending `ψ : (ZMod p)ˣ →* ℂˣ` by `1`
at `0`). -/
noncomputable def charDiagZMod (p : ℕ) [Fact p.Prime] (ψ : (ZMod p)ˣ →* ℂˣ) :
    Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.diagonal fun k => if hk : k = 0 then 1 else (ψ (Ne.isUnit hk).unit : ℂ)

/-- Explicit inverse diagonal character operator on `ZMod p`. -/
noncomputable def charDiagZModInv (p : ℕ) [Fact p.Prime] (ψ : (ZMod p)ˣ →* ℂˣ) :
    Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.diagonal fun k => if hk : k = 0 then 1 else ((ψ (Ne.isUnit hk).unit)⁻¹ : ℂˣ)

theorem charDiagZMod_mul_inv (p : ℕ) [Fact p.Prime] (ψ : (ZMod p)ˣ →* ℂˣ) :
    charDiagZMod p ψ * charDiagZModInv p ψ = 1 ∧
      charDiagZModInv p ψ * charDiagZMod p ψ = 1 := by
  constructor
  · ext i j
    simp only [charDiagZMod, charDiagZModInv, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = 0
      · simp [hi]
      · simp only [Matrix.diagonal_apply_eq, hi, ↓reduceDIte, Matrix.one_apply_eq]
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    · simp [hij]
  · ext i j
    simp only [charDiagZMod, charDiagZModInv, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = 0
      · simp [hi]
      · simp only [Matrix.diagonal_apply_eq, hi, ↓reduceDIte, Matrix.one_apply_eq]
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    · simp [hij]

/-- **Core Conjugation Law (`[EO1] + [EP1]`)**:
for ANY character `ψ : (ZMod p)ˣ →* ℂˣ` trivial on `2` (`ψ u2 = 1`),
`D * C_hat = ψ ua • (C_hat * D)` where `D = charDiagZMod p ψ`. -/
theorem syrCenteredDFT_char_conj {p a L : ℕ} [Fact p.Prime] (hL : 0 < L)
    (ha : Nat.Coprime a p) (h2 : Nat.Coprime 2 p)
    (ψ : (ZMod p)ˣ →* ℂˣ)
    (hψ2 : (ψ ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit : ℂ) = 1) :
    charDiagZMod p ψ * syrCenteredDFT p a L =
      (ψ ((ZMod.isUnit_iff_coprime a p).mpr ha).unit : ℂ) •
        (syrCenteredDFT p a L * charDiagZMod p ψ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let ua : (ZMod p)ˣ := ((ZMod.isUnit_iff_coprime a p).mpr ha).unit
  let u2 : (ZMod p)ˣ := ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit
  have hua_val : (ua : ZMod p) = (a : ZMod p) := IsUnit.unit_spec _
  have hu2_val : (u2 : ZMod p) = (2 : ZMod p) := IsUnit.unit_spec _
  ext k m
  simp only [charDiagZMod, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases hzero : syrCenteredDFT p a L k m = 0
  · simp [hzero]
  · obtain ⟨hk0, hm0, v, _, hkm_eq⟩ := syrCenteredDFT_blockShift hp2 hL ha h2 hzero
    simp only [hk0, hm0, ↓reduceDIte]
    let uk : (ZMod p)ˣ := (Ne.isUnit hk0).unit
    let um : (ZMod p)ˣ := (Ne.isUnit hm0).unit
    have hunit_eq : uk = um * ua * u2⁻¹ ^ v := by
      apply Units.ext
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
      rw [IsUnit.unit_spec (Ne.isUnit hk0), IsUnit.unit_spec (Ne.isUnit hm0), hua_val, hu2_val]
      exact hkm_eq
    have hψ_mul : (ψ uk : ℂ) = (ψ ua : ℂ) * (ψ um : ℂ) := by
      rw [hunit_eq, map_mul, map_mul, map_pow, map_inv]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
      have hψ2u : (ψ u2 : ℂ) = 1 := hψ2
      rw [hψ2u, inv_one, one_pow, mul_one, mul_comm]
    change (ψ uk : ℂ) * syrCenteredDFT p a L k m =
      (ψ ua : ℂ) * (syrCenteredDFT p a L k m * (ψ um : ℂ))
    rw [hψ_mul]
    ring

/-- General matrix character-conjugation consequences: trace vanishing whenever `c^k ≠ 1`,
eigenvalue rotation `λ ↦ c * λ`, and `(-1)^n` charpoly negation parity when `c = -1`. -/
private theorem mat_conj_scale_pow {n : Type*} [Fintype n] [DecidableEq n]
    (D M Dinv : Matrix n n ℂ) (c : ℂ)
    (h1 : D * Dinv = 1) (h2 : Dinv * D = 1) (hconj : D * M = c • (M * D)) :
    D * M * Dinv = c • M ∧
      (∀ k : ℕ, (D * M ^ k * Dinv = c ^ k • M ^ k)) ∧
      (∀ k : ℕ, c ^ k ≠ 1 → Matrix.trace (M ^ k) = 0) ∧
      (∀ (lam : ℂ) (v : n → ℂ), v ≠ 0 → Matrix.mulVec M v = lam • v →
        Matrix.mulVec Dinv v ≠ 0 ∧ Matrix.mulVec M (Matrix.mulVec Dinv v) = (c * lam) • Matrix.mulVec Dinv v) := by
  have hDM : D * M * Dinv = c • M := by
    rw [hconj, Matrix.smul_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hpow : ∀ k : ℕ, D * M ^ k * Dinv = c ^ k • M ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_smul, Matrix.mul_one, h1]
    | succ k ih =>
      calc
        D * M ^ (k + 1) * Dinv = D * (M ^ k * M) * Dinv := by rw [pow_succ]
        _ = (D * M ^ k * Dinv) * (D * M * Dinv) := by
              calc
                D * (M ^ k * M) * Dinv = D * M ^ k * 1 * M * Dinv := by simp [Matrix.mul_assoc]
                _ = D * M ^ k * (Dinv * D) * M * Dinv := by rw [h2]
                _ = (D * M ^ k * Dinv) * (D * M * Dinv) := by simp only [Matrix.mul_assoc]
        _ = (c ^ k • M ^ k) * (c • M) := by rw [ih, hDM]
        _ = c ^ (k + 1) • M ^ (k + 1) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ, ← pow_succ]
  have htr : ∀ k : ℕ, c ^ k ≠ 1 → Matrix.trace (M ^ k) = 0 := by
    intro k hck
    have htr_eq : Matrix.trace (c ^ k • M ^ k) = Matrix.trace (M ^ k) := by
      rw [← hpow k, Matrix.trace_mul_comm (D * M ^ k) Dinv, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    rw [Matrix.trace_smul, smul_eq_mul] at htr_eq
    have hdiff : (c ^ k - 1) * Matrix.trace (M ^ k) = 0 := by
      calc (c ^ k - 1) * Matrix.trace (M ^ k) = c ^ k * Matrix.trace (M ^ k) - Matrix.trace (M ^ k) := by ring
        _ = 0 := sub_eq_zero.mpr htr_eq
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hck)
  have heig : ∀ (lam : ℂ) (v : n → ℂ), v ≠ 0 → Matrix.mulVec M v = lam • v →
      Matrix.mulVec Dinv v ≠ 0 ∧ Matrix.mulVec M (Matrix.mulVec Dinv v) = (c * lam) • Matrix.mulVec Dinv v := by
    intro lam v hv hev
    have hne : Matrix.mulVec Dinv v ≠ 0 := by
      intro h0
      apply hv
      calc v = Matrix.mulVec (1 : Matrix n n ℂ) v := by simp
        _ = Matrix.mulVec (D * Dinv) v := by rw [h1]
        _ = Matrix.mulVec D (Matrix.mulVec Dinv v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    refine ⟨hne, ?_⟩
    calc
      Matrix.mulVec M (Matrix.mulVec Dinv v)
          = Matrix.mulVec (1 * (M * Dinv)) v := by simp [Matrix.mulVec_mulVec]
      _ = Matrix.mulVec ((Dinv * D) * M * Dinv) v := by rw [h2, Matrix.mul_assoc]
      _ = Matrix.mulVec Dinv (Matrix.mulVec (D * M * Dinv) v) := by
            simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = Matrix.mulVec Dinv (Matrix.mulVec (c • M) v) := by rw [hDM]
      _ = Matrix.mulVec Dinv (c • Matrix.mulVec M v) := by rw [Matrix.smul_mulVec]
      _ = Matrix.mulVec Dinv (c • (lam • v)) := by rw [hev]
      _ = (c * lam) • Matrix.mulVec Dinv v := by
            rw [smul_smul, Matrix.mulVec_smul]
  exact ⟨hDM, hpow, htr, heig⟩

/-- **Trace vanishing and exact `d`-fold spectral rotation for `C_p = syrCenteredC p a L` (`[EO1] + [EP1]`)**:
whenever character `ψ : (ZMod p)ˣ →* ℂˣ` satisfies `ψ 2 = 1`:
1. If `(ψ a)^k ≠ 1`, then `Matrix.trace (syrCenteredC p a L ^ k) = 0`.
2. Every eigenvalue `lam` of `syrCenteredC p a L` rotates to `(ψ a) * lam`! -/
theorem syrCenteredC_trace_and_rot_of_char {p a L : ℕ} [Fact p.Prime] (hL : 0 < L)
    (ha : Nat.Coprime a p) (h2 : Nat.Coprime 2 p)
    (ψ : (ZMod p)ˣ →* ℂˣ)
    (hψ2 : (ψ ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit : ℂ) = 1) :
    let c : ℂ := (ψ ((ZMod.isUnit_iff_coprime a p).mpr ha).unit : ℂ)
    (∀ k : ℕ, c ^ k ≠ 1 → Matrix.trace (syrCenteredC p a L ^ k) = 0) ∧
      (∀ (lam : ℂ) (v : ZMod p → ℂ), v ≠ 0 → Matrix.mulVec (syrCenteredC p a L) v = lam • v →
        ∃ w : ZMod p → ℂ, w ≠ 0 ∧ Matrix.mulVec (syrCenteredC p a L) w = (c * lam) • w) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hDF := dftF_mul_dftFinv hp2
  have hDFinv := dftFinv_mul_dftF hp2
  have hD := charDiagZMod_mul_inv p ψ
  have hconj := syrCenteredDFT_char_conj hL ha h2 ψ hψ2
  have hscale := mat_conj_scale_pow (charDiagZMod p ψ) (syrCenteredDFT p a L)
    (charDiagZModInv p ψ) _ hD.1 hD.2 hconj
  have hC_eq : syrCenteredC p a L = dftF p * syrCenteredDFT p a L * dftFinv p :=
    syrCenteredC_eq_dft_conj hp2
  have hC_pow : ∀ k : ℕ, syrCenteredC p a L ^ k = dftF p * syrCenteredDFT p a L ^ k * dftFinv p := by
    intro k
    induction k with
    | zero => simp [hDF]
    | succ k ih =>
      calc syrCenteredC p a L ^ (k + 1) = syrCenteredC p a L ^ k * syrCenteredC p a L := by rw [pow_succ]
        _ = (dftF p * syrCenteredDFT p a L ^ k * dftFinv p) * (dftF p * syrCenteredDFT p a L * dftFinv p) := by
              rw [ih, hC_eq]
        _ = dftF p * syrCenteredDFT p a L ^ k * (dftFinv p * dftF p) * syrCenteredDFT p a L * dftFinv p := by
              simp only [Matrix.mul_assoc]
        _ = dftF p * syrCenteredDFT p a L ^ (k + 1) * dftFinv p := by
              rw [hDFinv, Matrix.mul_one]
              simp only [Matrix.mul_assoc, ← pow_succ]
  refine ⟨?_, ?_⟩
  · intro k hck
    rw [hC_pow k, Matrix.trace_mul_comm (dftF p * syrCenteredDFT p a L ^ k) (dftFinv p),
      ← Matrix.mul_assoc, hDFinv, Matrix.one_mul]
    exact hscale.2.2.1 k hck
  · intro lam v hv hev
    let vhat := Matrix.mulVec (dftFinv p) v
    have hvhat_ne : vhat ≠ 0 := by
      intro h0
      apply hv
      calc v = Matrix.mulVec (1 : Matrix (ZMod p) (ZMod p) ℂ) v := by simp
        _ = Matrix.mulVec (dftF p * dftFinv p) v := by rw [hDF]
        _ = Matrix.mulVec (dftF p) vhat := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hvhat_eig : Matrix.mulVec (syrCenteredDFT p a L) vhat = lam • vhat := by
      have hhat : syrCenteredDFT p a L = dftFinv p * syrCenteredC p a L * dftF p := rfl
      calc
        Matrix.mulVec (syrCenteredDFT p a L) vhat
            = Matrix.mulVec (dftFinv p * syrCenteredC p a L * (dftF p * dftFinv p)) v := by
                simp only [hhat, vhat, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = Matrix.mulVec (dftFinv p) (Matrix.mulVec (syrCenteredC p a L) v) := by
              rw [hDF, Matrix.mul_one, Matrix.mulVec_mulVec]
        _ = Matrix.mulVec (dftFinv p) (lam • v) := by rw [hev]
        _ = lam • vhat := by rw [Matrix.mulVec_smul]
    let what := Matrix.mulVec (charDiagZModInv p ψ) vhat
    obtain ⟨hwhat_ne, hwhat_eig⟩ := hscale.2.2.2 lam vhat hvhat_ne hvhat_eig
    refine ⟨Matrix.mulVec (dftF p) what, ?_, ?_⟩
    · intro h0
      apply hwhat_ne
      calc Matrix.mulVec (charDiagZModInv p ψ) vhat
          = Matrix.mulVec (1 : Matrix (ZMod p) (ZMod p) ℂ) what := by simp [what]
        _ = Matrix.mulVec (dftFinv p * dftF p) what := by rw [hDFinv]
        _ = Matrix.mulVec (dftFinv p) (Matrix.mulVec (dftF p) what) :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    · calc
        Matrix.mulVec (syrCenteredC p a L) (Matrix.mulVec (dftF p) what)
            = Matrix.mulVec (syrCenteredC p a L * dftF p) what :=
                Matrix.mulVec_mulVec _ _ _
        _ = Matrix.mulVec ((dftF p * syrCenteredDFT p a L * dftFinv p) * dftF p) what := by
              rw [hC_eq]
        _ = Matrix.mulVec (dftF p * syrCenteredDFT p a L * (dftFinv p * dftF p)) what := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.mulVec (dftF p * syrCenteredDFT p a L) what := by rw [hDFinv, Matrix.mul_one]
        _ = Matrix.mulVec (dftF p) (Matrix.mulVec (syrCenteredDFT p a L) what) := by
              rw [← Matrix.mulVec_mulVec]
        _ = Matrix.mulVec (dftF p)
              (((ψ ((ZMod.isUnit_iff_coprime a p).mpr ha).unit : ℂ) * lam) • what) := by
              rw [hwhat_eig]
        _ = ((ψ ((ZMod.isUnit_iff_coprime a p).mpr ha).unit : ℂ) * lam) •
              Matrix.mulVec (dftF p) what := by rw [Matrix.mulVec_smul]

/-- Universal quadratic Legendre character `u ↦ u ^ ((p - 1) / 2)` as `(ZMod p)ˣ →* ℂˣ`
for any odd prime `p ≥ 3`. -/
noncomputable def quadCharZMod (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) : (ZMod p)ˣ →* ℂˣ where
  toFun u := if (u : ZMod p) ^ ((p - 1) / 2) = 1 then 1 else -1
  map_one' := by simp
  map_mul' u v := by
    have hodd : p % 2 = 1 := by
      have hpr := (Fact.out : p.Prime)
      rcases hpr.eq_two_or_odd with rfl | ho
      · omega
      · exact ho
    have hexp : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hsq : ∀ w : (ZMod p)ˣ, ((w : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by
      intro w
      rw [← pow_mul, mul_comm, hexp]
      exact ZMod.pow_card_sub_one_eq_one w.ne_zero
    have hpm : ∀ w : (ZMod p)ˣ, (w : ZMod p) ^ ((p - 1) / 2) = 1 ∨ (w : ZMod p) ^ ((p - 1) / 2) = -1 :=
      fun w => sq_eq_one_iff.mp (hsq w)
    have h1n1 : (1 : ZMod p) ≠ -1 := by
      intro heq
      have h20 : (2 : ZMod p) = 0 := by
        calc (2 : ZMod p) = 1 + 1 := by ring
          _ = 1 - (-1) := by ring
          _ = 0 := by rw [← heq, sub_self]
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hmul : ((u * v : (ZMod p)ˣ) : ZMod p) ^ ((p - 1) / 2) =
        ((u : ZMod p) ^ ((p - 1) / 2)) * ((v : ZMod p) ^ ((p - 1) / 2)) := by
      rw [Units.val_mul, mul_pow]
    rcases hpm u with hu | hu <;> rcases hpm v with hv | hv
    · have hval : ((u * v : (ZMod p)ˣ) : ZMod p) ^ ((p - 1) / 2) = 1 := by
        rw [hmul, hu, hv, one_mul]
      change (if ((u * v : (ZMod p)ˣ) : ZMod p) ^ ((p - 1) / 2) = 1 then (1 : ℂˣ) else -1) =
        (if (u : ZMod p) ^ ((p - 1) / 2) = 1 then (1 : ℂˣ) else -1) *
          (if (v : ZMod p) ^ ((p - 1) / 2) = 1 then (1 : ℂˣ) else -1)
      rw [hval, hu, hv]
      simp
    · have hval : ((u * v : (ZMod p)ˣ) : ZMod p) ^ ((p - 1) / 2) = -1 := by
        rw [hmul, hu, hv, one_mul]
      change (if ((u * v : (ZMod p)ˣ) : ZMod p) ^ ((p - 1) / 2) = 1 then (1 : ℂˣ) else -1) =
        (if (u : ZMod p) ^ ((p - 1) / 2) = 1 then (1 : ℂˣ) else -1) *
          (if (v : ZMod p) ^ ((p - 1) / 2) = 1 then (1 : ℂˣ) else -1)
      rw [hval, hu, hv]
      simp [h1n1.symm]
    · have hval : ((u * v : (ZMod p)ˣ) : ZMod p) ^ ((p - 1) / 2) = -1 := by
        rw [hmul, hu, hv, mul_one]
      change (if ((u * v : (ZMod p)ˣ) : ZMod p) ^ ((p - 1) / 2) = 1 then (1 : ℂˣ) else -1) =
        (if (u : ZMod p) ^ ((p - 1) / 2) = 1 then (1 : ℂˣ) else -1) *
          (if (v : ZMod p) ^ ((p - 1) / 2) = 1 then (1 : ℂˣ) else -1)
      rw [hval, hu, hv]
      simp [h1n1.symm]
    · have hval : ((u * v : (ZMod p)ˣ) : ZMod p) ^ ((p - 1) / 2) = 1 := by
        rw [hmul, hu, hv, neg_mul_neg, one_mul]
      change (if ((u * v : (ZMod p)ˣ) : ZMod p) ^ ((p - 1) / 2) = 1 then (1 : ℂˣ) else -1) =
        (if (u : ZMod p) ^ ((p - 1) / 2) = 1 then (1 : ℂˣ) else -1) *
          (if (v : ZMod p) ^ ((p - 1) / 2) = 1 then (1 : ℂˣ) else -1)
      rw [hval, hu, hv]
      simp [h1n1.symm]

/-- Generic cyclic quotient character `(ZMod p)ˣ →* ℂˣ` via `u ↦ exp(2πi · decode(u^powExp) / d)`. -/
noncomputable def cyclicQuotientChar (p d powExp : ℕ) (gen : ZMod p) (decode : ZMod p → Fin d)
    (hne : (1 : ZMod p) ≠ 0) (hd : 0 < d) (hgen_d : gen ^ d = 1)
    (hpow_mem : ∀ x : ZMod p, x ≠ 0 → ∃ k : Fin d, x ^ powExp = gen ^ k.val)
    (hdecode_pow : ∀ k : Fin d, decode (gen ^ k.val) = k) : (ZMod p)ˣ →* ℂˣ where
  toFun u := Units.mk0
    (Complex.exp (2 * Real.pi * Complex.I * ((decode ((u : ZMod p) ^ powExp)).val : ℂ) / (d : ℂ)))
    (Complex.exp_ne_zero _)
  map_one' := by
    have h1 : (1 : ZMod p) = gen ^ (⟨0, hd⟩ : Fin d).val := by simp
    have hdec : decode (1 : ZMod p) = ⟨0, hd⟩ := by
      conv_lhs => rw [h1]
      exact hdecode_pow ⟨0, hd⟩
    ext
    simp [hdec]
  map_mul' u v := by
    have unit_ne_zero : ∀ w : (ZMod p)ˣ, (w : ZMod p) ≠ 0 := by
      intro w hw
      apply hne
      calc (1 : ZMod p) = ((w * w⁻¹ : (ZMod p)ˣ) : ZMod p) := by simp
        _ = (w : ZMod p) * ((w⁻¹ : (ZMod p)ˣ) : ZMod p) := Units.val_mul w w⁻¹
        _ = 0 := by rw [hw, zero_mul]
    obtain ⟨ku, hku⟩ := hpow_mem (u : ZMod p) (unit_ne_zero u)
    obtain ⟨kv, hkv⟩ := hpow_mem (v : ZMod p) (unit_ne_zero v)
    have huv_pow : ((u * v : (ZMod p)ˣ) : ZMod p) ^ powExp =
        gen ^ ((ku.val + kv.val) % d) := by
      rw [Units.val_mul, mul_pow, hku, hkv, ← pow_add]
      conv_lhs =>
        rw [← Nat.div_add_mod (ku.val + kv.val) d, pow_add, pow_mul, hgen_d, one_pow, one_mul]
    let ksum : Fin d := ⟨(ku.val + kv.val) % d, Nat.mod_lt _ hd⟩
    have hdu := hdecode_pow ku
    have hdv := hdecode_pow kv
    have hduv := hdecode_pow ksum
    rw [← hku] at hdu
    rw [← hkv] at hdv
    have hsum_eq : decode (((u * v : (ZMod p)ˣ) : ZMod p) ^ powExp) = ksum := by
      rw [huv_pow]; exact hduv
    have hsum_eq' : decode (((u : ZMod p) * (v : ZMod p)) ^ powExp) = ksum := by
      rw [← Units.val_mul u v]; exact hsum_eq
    rw [Units.ext_iff]
    simp only [Units.val_mul, Units.val_mk0, hdu, hdv, hsum_eq', ksum]
    rw [← Complex.exp_add]
    have hq : ∃ q : ℕ, (ku.val + kv.val : ℕ) = q * d + (ku.val + kv.val) % d :=
      ⟨(ku.val + kv.val) / d, by rw [mul_comm _ d, Nat.div_add_mod]⟩
    obtain ⟨q, hq⟩ := hq
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast :
        (2 * Real.pi * Complex.I * (ku.val : ℂ) / (d : ℂ) +
          2 * Real.pi * Complex.I * (kv.val : ℂ) / (d : ℂ)) =
          ((q : ℂ) * (2 * Real.pi * Complex.I)) +
            2 * Real.pi * Complex.I * (((ku.val + kv.val) % d : ℕ) : ℂ) / (d : ℂ) := by
      have hq' : ((ku.val + kv.val : ℕ) : ℂ) = (q : ℂ) * (d : ℂ) + (((ku.val + kv.val) % d : ℕ) : ℂ) := by
        exact_mod_cast hq
      calc
        2 * Real.pi * Complex.I * (ku.val : ℂ) / (d : ℂ) +
            2 * Real.pi * Complex.I * (kv.val : ℂ) / (d : ℂ)
            = 2 * Real.pi * Complex.I * ((ku.val + kv.val : ℕ) : ℂ) / (d : ℂ) := by
              push_cast; ring
        _ = 2 * Real.pi * Complex.I * ((q : ℂ) * (d : ℂ) + (((ku.val + kv.val) % d : ℕ) : ℂ)) / (d : ℂ) := by
              rw [hq']
        _ = (q : ℂ) * (2 * Real.pi * Complex.I) +
              2 * Real.pi * Complex.I * (((ku.val + kv.val) % d : ℕ) : ℂ) / (d : ℂ) := by
              field_simp [hd_ne]
    rw [hcast, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

/-- Helper proving `syrCenteredC_p7` and general odd-prime Legendre `(2/p)=+1, (a/p)=-1` `±λ` law! -/
private theorem legendre_neg_pairing_helper {p a L : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) (hL : 0 < L)
    (ha : Nat.Coprime a p) (h2 : Nat.Coprime 2 p)
    (h2_qr : (2 : ZMod p) ^ ((p - 1) / 2) = 1)
    (ha_nqr : (a : ZMod p) ^ ((p - 1) / 2) ≠ 1) :
    (∀ m : ℕ, Matrix.trace (syrCenteredC p a L ^ (2 * m + 1)) = 0) ∧
      (∀ (lam : ℂ) (v : ZMod p → ℂ), v ≠ 0 → Matrix.mulVec (syrCenteredC p a L) v = lam • v →
        ∃ w : ZMod p → ℂ, w ≠ 0 ∧ Matrix.mulVec (syrCenteredC p a L) w = (-lam) • w) := by
  let ψ := quadCharZMod p hp3
  have hψ2 : (ψ ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit : ℂ) = 1 := by
    simp only [ψ, quadCharZMod, MonoidHom.coe_mk, OneHom.coe_mk, IsUnit.unit_spec]
    simp [h2_qr]
  have hψa : (ψ ((ZMod.isUnit_iff_coprime a p).mpr ha).unit : ℂ) = -1 := by
    simp only [ψ, quadCharZMod, MonoidHom.coe_mk, OneHom.coe_mk, IsUnit.unit_spec]
    simp [ha_nqr]
  have hrot := syrCenteredC_trace_and_rot_of_char hL ha h2 ψ hψ2
  dsimp only at hrot
  rw [hψa] at hrot
  refine ⟨?_, ?_⟩
  · intro m
    refine hrot.1 (2 * m + 1) ?_
    rw [neg_one_pow_eq_pow_mod_two, show (2 * m + 1) % 2 = 1 by omega, pow_one]
    norm_num
  · intro lam v hv hev
    simpa [neg_one_mul] using hrot.2 lam v hv hev

/-- **`p = 7` (`3x+1`, `ord_7(2) = 3`, `d = 2`) exact odd-trace vanishing & `±λ` pairing (`[EM1]+[EN1]`)**. -/
theorem syrCenteredC_p7_neg_pairing :
    (∀ m : ℕ, Matrix.trace (syrCenteredC 7 3 3 ^ (2 * m + 1)) = 0) ∧
      (∀ (lam : ℂ) (v : ZMod 7 → ℂ), v ≠ 0 → Matrix.mulVec (syrCenteredC 7 3 3) v = lam • v →
        ∃ w : ZMod 7 → ℂ, w ≠ 0 ∧ Matrix.mulVec (syrCenteredC 7 3 3) w = (-lam) • w) :=
  @legendre_neg_pairing_helper 7 3 3 ⟨by decide⟩ (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) (by decide)

/-- **`p = 7, a = 5` (`5x+1`, `d = 2`) exact odd-trace vanishing & `±λ` pairing (`[EO1]`)**. -/
theorem syrCenteredC_p7_a5_neg_pairing :
    (∀ m : ℕ, Matrix.trace (syrCenteredC 7 5 3 ^ (2 * m + 1)) = 0) ∧
      (∀ (lam : ℂ) (v : ZMod 7 → ℂ), v ≠ 0 → Matrix.mulVec (syrCenteredC 7 5 3) v = lam • v →
        ∃ w : ZMod 7 → ℂ, w ≠ 0 ∧ Matrix.mulVec (syrCenteredC 7 5 3) w = (-lam) • w) :=
  @legendre_neg_pairing_helper 7 5 3 ⟨by decide⟩ (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) (by decide)

/-- **`p = 17` (`3x+1`, `ord_17(2) = 8`, `d = 2`) exact odd-trace vanishing & `±λ` pairing (`[EN1]+[EP1]`)**. -/
theorem syrCenteredC_p17_neg_pairing :
    (∀ m : ℕ, Matrix.trace (syrCenteredC 17 3 8 ^ (2 * m + 1)) = 0) ∧
      (∀ (lam : ℂ) (v : ZMod 17 → ℂ), v ≠ 0 → Matrix.mulVec (syrCenteredC 17 3 8) v = lam • v →
        ∃ w : ZMod 17 → ℂ, w ≠ 0 ∧ Matrix.mulVec (syrCenteredC 17 3 8) w = (-lam) • w) :=
  @legendre_neg_pairing_helper 17 3 8 ⟨by decide⟩ (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) (by decide)

/-- **`p = 41` (`3x+1`, `ord_41(2) = 20`, `d = 2`) exact odd-trace vanishing & `±λ` pairing (`[EN1]+[EP1]`)**. -/
theorem syrCenteredC_p41_neg_pairing :
    (∀ m : ℕ, Matrix.trace (syrCenteredC 41 3 20 ^ (2 * m + 1)) = 0) ∧
      (∀ (lam : ℂ) (v : ZMod 41 → ℂ), v ≠ 0 → Matrix.mulVec (syrCenteredC 41 3 20) v = lam • v →
        ∃ w : ZMod 41 → ℂ, w ≠ 0 ∧ Matrix.mulVec (syrCenteredC 41 3 20) w = (-lam) • w) :=
  @legendre_neg_pairing_helper 41 3 20 ⟨by decide⟩ (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) (by decide)

private theorem exp_two_pi_I_mul_div_ne_one {d r : ℕ} (hr0 : 0 < r) (hrd : r < d) :
    Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (d : ℂ)) ≠ 1 := by
  intro hexp
  rw [Complex.exp_eq_one_iff] at hexp
  rcases hexp with ⟨k, hk⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfrac : ((r : ℂ) / (d : ℂ)) * (2 * Real.pi * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    calc
      ((r : ℂ) / (d : ℂ)) * (2 * Real.pi * Complex.I)
          = 2 * Real.pi * Complex.I * (r : ℂ) / (d : ℂ) := by ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
  have hrat : (r : ℂ) / (d : ℂ) = (k : ℂ) := mul_right_cancel₀ hpi hfrac
  have hmul_c : (r : ℂ) = (k : ℂ) * (d : ℂ) := (div_eq_iff hd_ne).mp hrat
  have hmul : (r : ℝ) = (k : ℝ) * (d : ℝ) := by exact_mod_cast hmul_c
  have hd0 : 0 < d := lt_trans hr0 hrd
  have hk_pos : (0 : ℤ) < k := by
    have h1 : (0 : ℝ) < (k : ℝ) * (d : ℝ) := by rw [← hmul]; positivity
    have h2 : (0 : ℝ) < (k : ℝ) := by nlinarith [show (0 : ℝ) < d by exact_mod_cast hd0]
    exact_mod_cast h2
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have hge : (d : ℝ) ≤ (k : ℝ) * (d : ℝ) := by nlinarith [show (0 : ℝ) < d by exact_mod_cast hd0]
  have hrlt : (r : ℝ) < (d : ℝ) := by exact_mod_cast hrd
  linarith

/-- **`p = 31` (`d = 6`) exact `6`-fold DFT rotation (`[EP1]`)**:
`Tr(C_31^k) = 0` for `1 ≤ k ≤ 5` and exact `6`-fold rotational spectrum `λ ↦ exp(-2πi/6) · λ`. -/
theorem syrCenteredC_p31_sixFold_rot :
    let ζ₆ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (5 : ℂ) / (6 : ℂ))
    (∀ k ∈ Finset.Icc 1 5, Matrix.trace (syrCenteredC 31 3 5 ^ k) = 0) ∧
      (∀ (lam : ℂ) (v : ZMod 31 → ℂ), v ≠ 0 → Matrix.mulVec (syrCenteredC 31 3 5) v = lam • v →
        ∃ w : ZMod 31 → ℂ, w ≠ 0 ∧ Matrix.mulVec (syrCenteredC 31 3 5) w = (ζ₆ * lam) • w) := by
  have hpr : Nat.Prime 31 := by decide
  have hc2 : Nat.Coprime 2 31 := by decide
  have hc3 : Nat.Coprime 3 31 := by decide
  let decode31 : ZMod 31 → Fin 6 := fun x =>
    match x.val with
    | 1 => 0 | 6 => 1 | 5 => 2 | 30 => 3 | 25 => 4 | 26 => 5 | _ => 0
  have h1ne : (1 : ZMod 31) ≠ 0 := by decide
  have hgen : (6 : ZMod 31) ^ 6 = 1 := by decide
  have hmem : ∀ x : ZMod 31, x ≠ 0 → ∃ k : Fin 6, x ^ 5 = (6 : ZMod 31) ^ k.val := by decide
  have hdec_pow : ∀ k : Fin 6, decode31 ((6 : ZMod 31) ^ k.val) = k := by decide
  let ψ := cyclicQuotientChar 31 6 5 6 decode31 h1ne (by norm_num) hgen hmem hdec_pow
  have h2dec : decode31 ((2 : ZMod 31) ^ 5) = 0 := by decide
  have h3dec : decode31 ((3 : ZMod 31) ^ 5) = 5 := by decide
  have h2u : ((((ZMod.isUnit_iff_coprime 2 31).mpr hc2).unit : (ZMod 31)ˣ) : ZMod 31) = 2 :=
    IsUnit.unit_spec _
  have h3u : ((((ZMod.isUnit_iff_coprime 3 31).mpr hc3).unit : (ZMod 31)ˣ) : ZMod 31) = 3 :=
    IsUnit.unit_spec _
  have hψ2 : (ψ ((ZMod.isUnit_iff_coprime 2 31).mpr hc2).unit : ℂ) = 1 := by
    simp only [ψ, cyclicQuotientChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, h2u, h2dec]
    simp
  have hψ3 : (ψ ((ZMod.isUnit_iff_coprime 3 31).mpr hc3).unit : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (5 : ℂ) / (6 : ℂ)) := by
    simp only [ψ, cyclicQuotientChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, h3u, h3dec]
    norm_num
  have hrot := @syrCenteredC_trace_and_rot_of_char 31 3 5 ⟨hpr⟩ (by norm_num) hc3 hc2 ψ hψ2
  dsimp only at hrot
  rw [hψ3] at hrot
  refine ⟨fun k hk => hrot.1 k ?_, hrot.2⟩
  have hk_range := Finset.mem_Icc.mp hk
  rw [← Complex.exp_nat_mul]
  have hcast :
      (k : ℂ) * (2 * Real.pi * Complex.I * (5 : ℂ) / (6 : ℂ)) =
        ((k * 5 / 6 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
          2 * Real.pi * Complex.I * (((k * 5) % 6 : ℕ) : ℂ) / (6 : ℂ) := by
    have hdiv : k * 5 = (k * 5 / 6) * 6 + (k * 5) % 6 := by omega
    have hdivc : ((k * 5 : ℕ) : ℂ) = ((k * 5 / 6 : ℕ) : ℂ) * (6 : ℂ) + (((k * 5) % 6 : ℕ) : ℂ) := by
      exact_mod_cast hdiv
    calc
      (k : ℂ) * (2 * Real.pi * Complex.I * (5 : ℂ) / (6 : ℂ))
          = 2 * Real.pi * Complex.I * ((k * 5 : ℕ) : ℂ) / (6 : ℂ) := by push_cast; ring
      _ = 2 * Real.pi * Complex.I * (((k * 5 / 6 : ℕ) : ℂ) * 6 + (((k * 5) % 6 : ℕ) : ℂ)) / 6 := by
            rw [hdivc]
      _ = ((k * 5 / 6 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
            2 * Real.pi * Complex.I * (((k * 5) % 6 : ℕ) : ℂ) / 6 := by
            field_simp
  rw [hcast, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  have hmod_pos : 0 < (k * 5) % 6 := by
    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num
  exact exp_two_pi_I_mul_div_ne_one hmod_pos (Nat.mod_lt _ (by norm_num))

/-- **`p = 43` (`d = 3`) exact `3`-fold DFT rotation (`[EP1]`)**:
`Tr(C_43^1) = Tr(C_43^2) = 0` and exact `3`-fold rotational spectrum `λ ↦ exp(4πi/3) · λ`. -/
theorem syrCenteredC_p43_threeFold_rot :
    let ζ₃ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (2 : ℂ) / (3 : ℂ))
    (Matrix.trace (syrCenteredC 43 3 14 ^ 1) = 0 ∧ Matrix.trace (syrCenteredC 43 3 14 ^ 2) = 0) ∧
      (∀ (lam : ℂ) (v : ZMod 43 → ℂ), v ≠ 0 → Matrix.mulVec (syrCenteredC 43 3 14) v = lam • v →
        ∃ w : ZMod 43 → ℂ, w ≠ 0 ∧ Matrix.mulVec (syrCenteredC 43 3 14) w = (ζ₃ * lam) • w) := by
  have hpr : Nat.Prime 43 := by decide
  have hc2 : Nat.Coprime 2 43 := by decide
  have hc3 : Nat.Coprime 3 43 := by decide
  let decode43 : ZMod 43 → Fin 3 := fun x =>
    match x.val with
    | 1 => 0 | 6 => 1 | 36 => 2 | _ => 0
  have h1ne : (1 : ZMod 43) ≠ 0 := by decide
  have hgen : (6 : ZMod 43) ^ 3 = 1 := by decide
  have hmem : ∀ x : ZMod 43, x ≠ 0 → ∃ k : Fin 3, x ^ 14 = (6 : ZMod 43) ^ k.val := by decide
  have hdec_pow : ∀ k : Fin 3, decode43 ((6 : ZMod 43) ^ k.val) = k := by decide
  let ψ := cyclicQuotientChar 43 3 14 6 decode43 h1ne (by norm_num) hgen hmem hdec_pow
  have h2dec : decode43 ((2 : ZMod 43) ^ 14) = 0 := by decide
  have h3dec : decode43 ((3 : ZMod 43) ^ 14) = 2 := by decide
  have h2u : ((((ZMod.isUnit_iff_coprime 2 43).mpr hc2).unit : (ZMod 43)ˣ) : ZMod 43) = 2 :=
    IsUnit.unit_spec _
  have h3u : ((((ZMod.isUnit_iff_coprime 3 43).mpr hc3).unit : (ZMod 43)ˣ) : ZMod 43) = 3 :=
    IsUnit.unit_spec _
  have hψ2 : (ψ ((ZMod.isUnit_iff_coprime 2 43).mpr hc2).unit : ℂ) = 1 := by
    simp only [ψ, cyclicQuotientChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, h2u, h2dec]
    simp
  have hψ3 : (ψ ((ZMod.isUnit_iff_coprime 3 43).mpr hc3).unit : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (2 : ℂ) / (3 : ℂ)) := by
    simp only [ψ, cyclicQuotientChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, h3u, h3dec]
    norm_num
  have hrot := @syrCenteredC_trace_and_rot_of_char 43 3 14 ⟨hpr⟩ (by norm_num) hc3 hc2 ψ hψ2
  dsimp only at hrot
  rw [hψ3] at hrot
  refine ⟨⟨hrot.1 1 ?_, hrot.1 2 ?_⟩, hrot.2⟩
  · simpa using exp_two_pi_I_mul_div_ne_one (by norm_num : 0 < 2) (by norm_num : 2 < 3)
  · rw [← Complex.exp_nat_mul]
    simp only [Nat.cast_ofNat]
    have h4 : (2 : ℂ) * (2 * Real.pi * Complex.I * (2 : ℂ) / (3 : ℂ)) =
        (1 : ℕ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I * (1 : ℂ) / (3 : ℂ) := by
      push_cast; ring
    rw [h4, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
    simpa using exp_two_pi_I_mul_div_ne_one (by norm_num : 0 < 1) (by norm_num : 1 < 3)

/-- **`p = 73` (`d = 4` on `[3]`, `ord_73(2) = 9`, `p ≡ 1 mod 24`) exact `4`-fold DFT rotation (`[EO1] + [EP1]`)**:
`Tr(C_73^1) = Tr(C_73^2) = Tr(C_73^3) = 0` and exact `4`-fold rotational spectrum `λ ↦ (-i) · λ`. -/
theorem syrCenteredC_p73_fourFold_rot :
    let ζ₄ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (6 : ℂ) / (8 : ℂ))
    (Matrix.trace (syrCenteredC 73 3 9 ^ 1) = 0 ∧
     Matrix.trace (syrCenteredC 73 3 9 ^ 2) = 0 ∧
     Matrix.trace (syrCenteredC 73 3 9 ^ 3) = 0) ∧
      (∀ (lam : ℂ) (v : ZMod 73 → ℂ), v ≠ 0 → Matrix.mulVec (syrCenteredC 73 3 9) v = lam • v →
        ∃ w : ZMod 73 → ℂ, w ≠ 0 ∧ Matrix.mulVec (syrCenteredC 73 3 9) w = (ζ₄ * lam) • w) := by
  have hpr : Nat.Prime 73 := by decide
  have hc2 : Nat.Coprime 2 73 := by decide
  have hc3 : Nat.Coprime 3 73 := by decide
  let decode73 : ZMod 73 → Fin 8 := fun x =>
    match x.val with
    | 1 => 0 | 10 => 1 | 27 => 2 | 51 => 3 | 72 => 4 | 63 => 5 | 46 => 6 | 22 => 7 | _ => 0
  have h1ne : (1 : ZMod 73) ≠ 0 := by decide
  have hgen : (10 : ZMod 73) ^ 8 = 1 := by decide
  have hmem : ∀ x : ZMod 73, x ≠ 0 → ∃ k : Fin 8, x ^ 9 = (10 : ZMod 73) ^ k.val := by decide
  have hdec_pow : ∀ k : Fin 8, decode73 ((10 : ZMod 73) ^ k.val) = k := by decide
  let ψ := cyclicQuotientChar 73 8 9 10 decode73 h1ne (by norm_num) hgen hmem hdec_pow
  have h2dec : decode73 ((2 : ZMod 73) ^ 9) = 0 := by decide
  have h3dec : decode73 ((3 : ZMod 73) ^ 9) = 6 := by decide
  have h2u : ((((ZMod.isUnit_iff_coprime 2 73).mpr hc2).unit : (ZMod 73)ˣ) : ZMod 73) = 2 :=
    IsUnit.unit_spec _
  have h3u : ((((ZMod.isUnit_iff_coprime 3 73).mpr hc3).unit : (ZMod 73)ˣ) : ZMod 73) = 3 :=
    IsUnit.unit_spec _
  have hψ2 : (ψ ((ZMod.isUnit_iff_coprime 2 73).mpr hc2).unit : ℂ) = 1 := by
    simp only [ψ, cyclicQuotientChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, h2u, h2dec]
    simp
  have hψ3 : (ψ ((ZMod.isUnit_iff_coprime 3 73).mpr hc3).unit : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * (6 : ℂ) / (8 : ℂ)) := by
    simp only [ψ, cyclicQuotientChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, h3u, h3dec]
    norm_num
  have hrot := @syrCenteredC_trace_and_rot_of_char 73 3 9 ⟨hpr⟩ (by norm_num) hc3 hc2 ψ hψ2
  dsimp only at hrot
  rw [hψ3] at hrot
  refine ⟨⟨hrot.1 1 ?_, hrot.1 2 ?_, hrot.1 3 ?_⟩, hrot.2⟩
  · simpa using exp_two_pi_I_mul_div_ne_one (by norm_num : 0 < 6) (by norm_num : 6 < 8)
  · rw [← Complex.exp_nat_mul]
    simp only [Nat.cast_ofNat]
    have h4 : (2 : ℂ) * (2 * Real.pi * Complex.I * (6 : ℂ) / (8 : ℂ)) =
        (1 : ℕ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I * (4 : ℂ) / (8 : ℂ) := by
      push_cast; ring
    rw [h4, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
    exact exp_two_pi_I_mul_div_ne_one (by norm_num : 0 < 4) (by norm_num : 4 < 8)
  · rw [← Complex.exp_nat_mul]
    simp only [Nat.cast_ofNat]
    have h4 : (3 : ℂ) * (2 * Real.pi * Complex.I * (6 : ℂ) / (8 : ℂ)) =
        (2 : ℕ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I * (2 : ℂ) / (8 : ℂ) := by
      push_cast; ring
    rw [h4, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
    exact exp_two_pi_I_mul_div_ne_one (by norm_num : 0 < 2) (by norm_num : 2 < 8)

/-- **Coset-order contrast (`3 ∈ ⟨2⟩`, `d = 1`)**: at `p = 5` (`2^3 = 3`) and `p = 23` (`2^8 = 3`),
no odd-trace cancellation holds: `Tr(C_5) = -2 / 15 ≠ 0` and `Tr(C_23) = -8 / 2047 ≠ 0`. -/
theorem syrCenteredC_contrast_p5_p23 :
    (2 : ZMod 5) ^ 3 = 3 ∧
      Matrix.trace (syrCenteredC 5 3 4) = -(2 / 15 : ℂ) ∧
      Matrix.trace (syrCenteredC 5 3 4) ≠ 0 ∧
      (2 : ZMod 23) ^ 8 = 3 ∧
      Matrix.trace (syrCenteredC 23 3 11) = -(8 / 2047 : ℂ) ∧
      Matrix.trace (syrCenteredC 23 3 11) ≠ 0 := by
  have hpr5 : Nat.Prime 5 := by decide
  have hc2_5 : Nat.Coprime 2 5 := by decide
  have h5_3 : (2 : ZMod 5) ^ 3 = ((3 : ℕ) : ZMod 5) := by decide
  have h5_rest : ∀ v ∈ Finset.Icc 1 4, v ≠ 3 → (2 : ZMod 5) ^ v ≠ ((3 : ℕ) : ZMod 5) := by decide
  have h5_in : (3 : ℕ) ∈ Finset.Icc 1 4 := by decide
  have hpr23 : Nat.Prime 23 := by decide
  have hc2_23 : Nat.Coprime 2 23 := by decide
  have h23_8 : (2 : ZMod 23) ^ 8 = ((3 : ℕ) : ZMod 23) := by decide
  have h23_rest : ∀ v ∈ Finset.Icc 1 11, v ≠ 8 → (2 : ZMod 23) ^ v ≠ ((3 : ℕ) : ZMod 23) := by
    decide
  have h23_in : (8 : ℕ) ∈ Finset.Icc 1 11 := by decide
  have h5_tr := (@syrModMatC_and_centered_trace 5 3 4 ⟨hpr5⟩ (by norm_num) hc2_5).2
  have h5_sum :
      (∑ v ∈ Finset.Icc 1 4,
        if (2 : ZMod 5) ^ v = ((3 : ℕ) : ZMod 5) then syrGeomWt 4 v else 0) = syrGeomWt 4 3 := by
    rw [Finset.sum_eq_single 3]
    · simp [h5_3]
    · intro v hv hne
      by_cases hc : (2 : ZMod 5) ^ v = ((3 : ℕ) : ZMod 5)
      · exact absurd hc (h5_rest v hv hne)
      · exact ite_eq_right_iff.mpr fun h => absurd h hc
    · intro habs; exact absurd h5_in habs
  have h5_val : Matrix.trace (syrCenteredC 5 3 4) = -(2 / 15 : ℂ) := by
    rw [h5_tr, h5_sum]
    unfold syrGeomWt
    norm_num
  have h23_tr := (@syrModMatC_and_centered_trace 23 3 11 ⟨hpr23⟩ (by norm_num) hc2_23).2
  have h23_sum :
      (∑ v ∈ Finset.Icc 1 11,
        if (2 : ZMod 23) ^ v = ((3 : ℕ) : ZMod 23) then syrGeomWt 11 v else 0) = syrGeomWt 11 8 := by
    rw [Finset.sum_eq_single 8]
    · simp [h23_8]
    · intro v hv hne
      by_cases hc : (2 : ZMod 23) ^ v = ((3 : ℕ) : ZMod 23)
      · exact absurd hc (h23_rest v hv hne)
      · exact ite_eq_right_iff.mpr fun h => absurd h hc
    · intro habs; exact absurd h23_in habs
  have h23_val : Matrix.trace (syrCenteredC 23 3 11) = -(8 / 2047 : ℂ) := by
    rw [h23_tr, h23_sum]
    unfold syrGeomWt
    norm_num
  refine ⟨h5_3, h5_val, ?_, h23_8, h23_val, ?_⟩
  · rw [h5_val]; norm_num
  · rw [h23_val]; norm_num

/-! ## Part 2: Skew-Product Block-Triangular Isomorphism & `σ_2(P_p) ≥ 1` Gram Spike -/

/-- Characteristic polynomial invariance under algebraic conjugation `D * M * Dinv`. -/
theorem charpoly_conj {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (D M Dinv : Matrix n n R) (h1 : D * Dinv = 1) (_h2 : Dinv * D = 1) :
    (D * M * Dinv).charpoly = M.charpoly := by
  let f : Matrix n n R →+* Matrix n n (Polynomial R) := Polynomial.C.mapMatrix
  let Dc := f D
  let Dcinv := f Dinv
  have h1c : Dc * Dcinv = 1 := by
    rw [← map_mul, h1, map_one]
  have hcharmat_mat : (D * M * Dinv).charmatrix = Dc * M.charmatrix * Dcinv := by
    have hs : Matrix.scalar n Polynomial.X * Dc = Dc * Matrix.scalar n Polynomial.X := by
      ext i j; simp [Matrix.scalar, mul_comm]
    rw [Matrix.charmatrix, Matrix.charmatrix, Matrix.mul_sub, Matrix.sub_mul,
      ← hs, Matrix.mul_assoc _ Dc Dcinv, h1c, Matrix.mul_one]
    change Matrix.scalar n Polynomial.X - f (D * M * Dinv) =
      Matrix.scalar n Polynomial.X - f D * f M * f Dinv
    rw [map_mul, map_mul]
  rw [Matrix.charpoly, hcharmat_mat, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    h1c, Matrix.det_one, one_mul]
  rfl

/-- **Block-Triangular Nilpotent Characteristic Polynomial Theorem (`[EL1]`)**:
for any `M = Matrix.fromBlocks A B 0 N` over an integral domain `R` with nilpotent fiber `N ^ k = 0`,
`M.charpoly = A.charpoly * X ^ r` (identical nonzero spectrum `Spec^*(M) = Spec^*(A)`). -/
theorem charpoly_fromBlocks_nilpotent {R : Type*} [CommRing R] [IsDomain R]
    {m r : ℕ} (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin m) (Fin r) R)
    (N : Matrix (Fin r) (Fin r) R) (k : ℕ) (hN : N ^ k = 0) :
    (Matrix.fromBlocks A B 0 N).charpoly = A.charpoly * Polynomial.X ^ r := by
  rw [Matrix.charpoly_fromBlocks_zero₂₁]
  have hnil : IsNilpotent N := ⟨k, hN⟩
  have hp := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil
  rw [sub_eq_zero.mp hp.eq_zero, Fintype.card_fin]

/-- Lower-triangular variant `fromBlocks A 0 C N` with nilpotent `N ^ k = 0`. -/
theorem charpoly_fromBlocks_zero₁₂_nilpotent {R : Type*} [CommRing R] [IsDomain R]
    {m r : ℕ} (A : Matrix (Fin m) (Fin m) R) (C : Matrix (Fin r) (Fin m) R)
    (N : Matrix (Fin r) (Fin r) R) (k : ℕ) (hN : N ^ k = 0) :
    (Matrix.fromBlocks A 0 C N).charpoly = A.charpoly * Polynomial.X ^ r := by
  rw [Matrix.charpoly_fromBlocks_zero₁₂]
  have hnil : IsNilpotent N := ⟨k, hN⟩
  have hp := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil
  rw [sub_eq_zero.mp hp.eq_zero, Fintype.card_fin]

/-- **Spectral Isomorphism Theorem (`Spec^*(M) = Spec^*(A)`)**:
any matrix `M` conjugate to `Matrix.fromBlocks A B 0 N` with `N ^ k = 0` shares the exact same
nonzero roots of its characteristic polynomial as `A`. -/
theorem spec_nonzero_eq_of_conj_fromBlocks_nilpotent {R : Type*} [CommRing R] [IsDomain R]
    {n m r : ℕ} (M S T : Matrix (Fin n) (Fin n) R)
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin m) (Fin r) R)
    (N : Matrix (Fin r) (Fin r) R) (e : Fin n ≃ (Fin m ⊕ Fin r))
    (hconj : M = S * (Matrix.reindex e e).symm (Matrix.fromBlocks A B 0 N) * T)
    (h1 : S * T = 1) (h2 : T * S = 1) (k : ℕ) (hN : N ^ k = 0) :
    M.charpoly = A.charpoly * Polynomial.X ^ r ∧
      (∀ lam : R, lam ≠ 0 → (M.charpoly.eval lam = 0 ↔ A.charpoly.eval lam = 0)) := by
  have hcp : M.charpoly = A.charpoly * Polynomial.X ^ r := by
    rw [hconj, charpoly_conj S _ T h1 h2, Matrix.reindex_symm, Matrix.charpoly_reindex,
      charpoly_fromBlocks_nilpotent A B N k hN]
  refine ⟨hcp, ?_⟩
  intro lam hlam
  rw [hcp, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have hpow : lam ^ r ≠ 0 := pow_ne_zero r hlam
  constructor
  · intro hm
    exact (mul_eq_zero.mp hm).resolve_right hpow
  · intro ha
    rw [ha, zero_mul]

/-- Exact `15 · P_5` integer transition matrix (`[EL1]`). -/
def P5Int : Matrix (Fin 5) (Fin 5) ℚ :=
  ![![0, 1, 2, 8, 4],
    ![0, 4, 8, 2, 1],
    ![0, 8, 1, 4, 2],
    ![15, 0, 0, 0, 0],
    ![0, 2, 4, 1, 8]]

/-- Exact integer table of `15 · P_5`. -/
def P5IntNum : Fin 5 → Fin 5 → ℤ :=
  fun i j =>
    ∑ v ∈ Finset.Icc 1 4,
      if ((3 * i.val + 1) * (3 ^ v)) % 5 = j.val then (2 ^ (4 - v) : ℤ) else 0

/-- Exact rational `P_5` transition matrix (`1 / 15 • P5Int`). -/
def P5Q : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of fun i j => P5Int i j / 15

/-- **Exact factored characteristic polynomial of `15 · P_5` (`[EL1]`)**:
`P5Int.charpoly = (X - 15) * (X^4 + 2 X^3 - 120 X^2 + 3375)`. -/
theorem P5Int_charpoly :
    P5Int.charpoly =
      (Polynomial.X - 15) *
        (Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 - 120 * Polynomial.X ^ 2 + 3375) := by
  rw [← Matrix.charpoly_transpose, Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_five]
  have he : ∀ i j : Fin 5, (Matrix.transpose P5Int).charmatrix i j =
      (if i = j then Polynomial.X else 0) - Polynomial.C (P5Int j i) := by
    intro i j
    simp [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  have h00 : (Matrix.transpose P5Int).charmatrix 0 0 = Polynomial.X := by
    rw [he]; simp [P5Int]
  have h01 : (Matrix.transpose P5Int).charmatrix 0 1 = 0 := by
    rw [he]; simp [P5Int]
  have h02 : (Matrix.transpose P5Int).charmatrix 0 2 = 0 := by
    rw [he]; simp [P5Int]
  have h03 : (Matrix.transpose P5Int).charmatrix 0 3 = -15 := by
    rw [he]; simp [P5Int, map_ofNat]
  have h04 : (Matrix.transpose P5Int).charmatrix 0 4 = 0 := by
    rw [he]; simp [P5Int]
  rw [h00, h01, h02, h03, h04]
  simp only [Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, add_zero]
  have hc0 : ((Matrix.transpose P5Int).charmatrix.submatrix Fin.succ (Fin.succAbove 0)).det =
      Polynomial.X ^ 4 - 13 * Polynomial.X ^ 3 - 30 * Polynomial.X ^ 2 + 450 * Polynomial.X := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one]
    have r0 : (Matrix.transpose P5Int).charmatrix 1 (Fin.succAbove 0 0) = Polynomial.X - 4 := by
      rw [he]; simp [Fin.succAbove, P5Int, map_ofNat]
    have r1 : (Matrix.transpose P5Int).charmatrix 1 (Fin.succAbove 0 1) = -8 := by
      rw [he]; simp [Fin.succAbove, P5Int, map_ofNat]
    have r2 : (Matrix.transpose P5Int).charmatrix 1 (Fin.succAbove 0 2) = 0 := by
      rw [he]; simp [Fin.succAbove, P5Int]
    have r3 : (Matrix.transpose P5Int).charmatrix 1 (Fin.succAbove 0 3) = -2 := by
      rw [he]; simp [Fin.succAbove, P5Int, map_ofNat]
    rw [r0, r1, r2, r3]
    simp only [mul_zero, zero_mul, add_zero, Matrix.det_fin_three, Matrix.submatrix_apply, he]
    simp [Fin.succAbove, P5Int, map_ofNat]
    ring
  have hc3 : ((Matrix.transpose P5Int).charmatrix.submatrix Fin.succ (Fin.succAbove 3)).det =
      -8 * Polynomial.X ^ 3 + 90 * Polynomial.X ^ 2 + 225 * Polynomial.X - 3375 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one]
    have r0 : (Matrix.transpose P5Int).charmatrix 1 (Fin.succAbove 3 0) = -1 := by
      rw [he]; simp [Fin.succAbove, P5Int]
    have r1 : (Matrix.transpose P5Int).charmatrix 1 (Fin.succAbove 3 1) = Polynomial.X - 4 := by
      rw [he]; simp [Fin.succAbove, P5Int, map_ofNat]
    have r2 : (Matrix.transpose P5Int).charmatrix 1 (Fin.succAbove 3 2) = -8 := by
      rw [he]; simp [Fin.succAbove, P5Int, map_ofNat]
    have r3 : (Matrix.transpose P5Int).charmatrix 1 (Fin.succAbove 3 3) = -2 := by
      rw [he]; simp [Fin.succAbove, P5Int, map_ofNat]
    rw [r0, r1, r2, r3]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, he]
    simp [Fin.succAbove, P5Int, map_ofNat]
    ring
  rw [hc0, hc3]
  simp
  ring

/-- Exact rational `10 × 10` joint skew-product table on `(ℤ / 4ℤ)^× × (ℤ / 5ℤ)` (`denom = 30`, `[EL1]`). -/
def syrJoint4x5Num : Fin 10 → Fin 10 → ℤ :=
  fun i j =>
    let i₂ := i.val / 5
    let x := i.val % 5
    let q := j.val % 5
    if i₂ = 0 then
      ∑ t₀ ∈ Finset.range 4,
        if (((3 * x + 1) * (3 ^ (2 + t₀))) % 5 = q) then (2 ^ (3 - t₀) : ℤ) else 0
    else
      if (((3 * x + 1) * 3) % 5 = q) then 15 else 0

/-- Exact rational `(ℤ / 4ℤ)^× × (ℤ / 5ℤ)` joint Markov matrix `syrJoint4x5`. -/
def syrJoint4x5 : Matrix (Fin 10) (Fin 10) ℚ :=
  Matrix.of fun i j => (syrJoint4x5Num i j : ℚ) / 30

/-- Integer change-of-basis matrix `S` (`V_+` first, `V_-` second). -/
def skewBasis10Num : Fin 10 → Fin 10 → ℤ :=
  fun i j =>
    if i.val % 5 = j.val % 5 then
      if j.val / 5 = 0 then 1 else (if i.val / 5 = 0 then 1 else -1)
    else 0

/-- Integer inverse basis matrix `2 · S⁻¹`. -/
def skewBasis10InvNum : Fin 10 → Fin 10 → ℤ :=
  fun i j =>
    if i.val % 5 = j.val % 5 then
      if i.val / 5 = 0 then 1 else (if j.val / 5 = 0 then 1 else -1)
    else 0

def skewBasis10 : Matrix (Fin 10) (Fin 10) ℚ :=
  Matrix.of fun i j => (skewBasis10Num i j : ℚ)

def skewBasis10Inv : Matrix (Fin 10) (Fin 10) ℚ :=
  Matrix.of fun i j => (skewBasis10InvNum i j : ℚ) / 2

private def B5Skew : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of fun i j => P5Q i j - (if (3 * i.val + 1) * 3 % 5 = j.val then 1 else 0)

private def blockM10Num : Fin 10 → Fin 10 → ℤ :=
  fun i j =>
    let i₂ := i.val / 5
    let i₅ := i.val % 5
    let j₂ := j.val / 5
    let j₅ := j.val % 5
    if j₂ = 0 then
      if i₂ = 0 then P5IntNum ⟨i₅, by omega⟩ ⟨j₅, by omega⟩
      else P5IntNum ⟨i₅, by omega⟩ ⟨j₅, by omega⟩ - (if (3 * i₅ + 1) * 3 % 5 = j₅ then 15 else 0)
    else 0

private def qMatPowInt {n : ℕ} (A : Fin n → Fin n → ℤ) : ℕ → Fin n → Fin n → ℤ
  | 0 => fun i j => if i = j then 1 else 0
  | k + 1 => fun i j => ∑ r : Fin n, qMatPowInt A k i r * A r j

private theorem qMat_pow_scaled {n : ℕ} (d : ℤ) (hd : d ≠ 0) (A : Fin n → Fin n → ℤ) (k : ℕ) :
    (Matrix.of fun i j => (A i j : ℚ) / (d : ℚ)) ^ k =
      Matrix.of fun i j => (qMatPowInt A k i j : ℚ) / (d ^ k : ℚ) := by
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [qMatPowInt, h]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, qMatPowInt]
    have hsum :
        (∑ r : Fin n, ((qMatPowInt A k i r : ℚ) / (d : ℚ) ^ k) * ((A r j : ℚ) / (d : ℚ))) =
          (∑ r : Fin n, ((qMatPowInt A k i r * A r j : ℤ) : ℚ)) / (d : ℚ) ^ (k + 1) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast
      rw [pow_succ]
      field_simp [hdq]
    rw [hsum]
    push_cast
    rfl

private theorem fromBlocks_zero12_pow_succ {R : Type*} [CommRing R] {m r : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (C : Matrix (Fin r) (Fin m) R) (k : ℕ) :
    (Matrix.fromBlocks A 0 C (0 : Matrix (Fin r) (Fin r) R)) ^ (k + 1) =
      Matrix.fromBlocks (A ^ (k + 1)) 0 (C * A ^ k) (0 : Matrix (Fin r) (Fin r) R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.zero_mul,
      ← pow_succ, Matrix.mul_assoc]

private def p5m1 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![0, 1, 2, 8, 4],
    ![0, 4, 8, 2, 1],
    ![0, 8, 1, 4, 2],
    ![15, 0, 0, 0, 0],
    ![0, 2, 4, 1, 8]]

private def p5m2 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![120, 28, 26, 14, 37],
    ![30, 82, 44, 41, 28],
    ![60, 44, 73, 22, 26],
    ![0, 15, 30, 120, 60],
    ![15, 56, 52, 28, 74]]

private def p5m3 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![210, 514, 638, 1157, 856],
    ![615, 766, 872, 608, 514],
    ![330, 872, 649, 886, 638],
    ![1800, 420, 390, 210, 555],
    ![420, 803, 826, 514, 812]]

private def p5m4 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![17355, 9082, 8594, 6116, 9478],
    ![9120, 11683, 10286, 10454, 9082],
    ![13290, 10286, 10837, 7618, 8594],
    ![3150, 7710, 9570, 17355, 12840],
    ![7710, 11864, 11338, 9082, 10631]]

private def p5m5 : Matrix (Fin 5) (Fin 5) ℤ :=
  ![![91740, 141391, 153872, 200858, 171514],
    ![156810, 156304, 158318, 146552, 141391],
    ![114270, 158318, 154081, 178834, 153872],
    ![260325, 136230, 128910, 91740, 142170],
    ![136230, 167132, 164194, 141391, 150428]]

private theorem p5IntNum_eq_p5m1 : ∀ i j : Fin 5, P5IntNum i j = p5m1 i j := by
  intro i j; fin_cases i <;> fin_cases j <;> decide
private theorem qpow1_eq_p5m1 : ∀ i j : Fin 5, qMatPowInt P5IntNum 1 i j = p5m1 i j := by
  intro i j; fin_cases i <;> fin_cases j <;> decide
private theorem p5m1_mul_eq_p5m2 : ∀ i j : Fin 5, ∑ r : Fin 5, p5m1 i r * p5m1 r j = p5m2 i j := by
  intro i j; fin_cases i <;> fin_cases j <;> decide
private theorem p5m2_mul_eq_p5m3 : ∀ i j : Fin 5, ∑ r : Fin 5, p5m2 i r * p5m1 r j = p5m3 i j := by
  intro i j; fin_cases i <;> fin_cases j <;> decide
private theorem p5m3_mul_eq_p5m4 : ∀ i j : Fin 5, ∑ r : Fin 5, p5m3 i r * p5m1 r j = p5m4 i j := by
  intro i j; fin_cases i <;> fin_cases j <;> decide
private theorem p5m4_mul_eq_p5m5 : ∀ i j : Fin 5, ∑ r : Fin 5, p5m4 i r * p5m1 r j = p5m5 i j := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

private theorem qpow2_eq_p5m2 : ∀ i j : Fin 5, qMatPowInt P5IntNum 2 i j = p5m2 i j := fun i j => by
  change ∑ r : Fin 5, qMatPowInt P5IntNum 1 i r * P5IntNum r j = p5m2 i j
  simp_rw [qpow1_eq_p5m1, p5IntNum_eq_p5m1]
  exact p5m1_mul_eq_p5m2 i j

private theorem qpow3_eq_p5m3 : ∀ i j : Fin 5, qMatPowInt P5IntNum 3 i j = p5m3 i j := fun i j => by
  change ∑ r : Fin 5, qMatPowInt P5IntNum 2 i r * P5IntNum r j = p5m3 i j
  simp_rw [qpow2_eq_p5m2, p5IntNum_eq_p5m1]
  exact p5m2_mul_eq_p5m3 i j

private theorem qpow4_eq_p5m4 : ∀ i j : Fin 5, qMatPowInt P5IntNum 4 i j = p5m4 i j := fun i j => by
  change ∑ r : Fin 5, qMatPowInt P5IntNum 3 i r * P5IntNum r j = p5m4 i j
  simp_rw [qpow3_eq_p5m3, p5IntNum_eq_p5m1]
  exact p5m3_mul_eq_p5m4 i j

private theorem qpow5_eq_p5m5 : ∀ i j : Fin 5, qMatPowInt P5IntNum 5 i j = p5m5 i j := fun i j => by
  change ∑ r : Fin 5, qMatPowInt P5IntNum 4 i r * P5IntNum r j = p5m5 i j
  simp_rw [qpow4_eq_p5m4, p5IntNum_eq_p5m1]
  exact p5m4_mul_eq_p5m5 i j

private theorem qpow_traces_1to5 :
    (∑ i : Fin 5, qMatPowInt P5IntNum 1 i i = 13) ∧
    (∑ i : Fin 5, qMatPowInt P5IntNum 2 i i = 469) ∧
    (∑ i : Fin 5, qMatPowInt P5IntNum 3 i i = 2647) ∧
    (∑ i : Fin 5, qMatPowInt P5IntNum 4 i i = 67861) ∧
    (∑ i : Fin 5, qMatPowInt P5IntNum 5 i i = 644293) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [qpow1_eq_p5m1]; simp [p5m1, Fin.sum_univ_five]
  · simp_rw [qpow2_eq_p5m2]; simp [p5m2, Fin.sum_univ_five]
  · simp_rw [qpow3_eq_p5m3]; simp [p5m3, Fin.sum_univ_five]
  · simp_rw [qpow4_eq_p5m4]; simp [p5m4, Fin.sum_univ_five]
  · simp_rw [qpow5_eq_p5m5]; simp [p5m5, Fin.sum_univ_five]

private theorem syrJoint4x5_conj_int : ∀ i j : Fin 10, syrJoint4x5Num i j =
    ∑ r : Fin 10, (∑ k : Fin 10, skewBasis10Num i k * blockM10Num k r) * skewBasis10InvNum r j := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

/-- **Explicit `(ℤ / 4ℤ)^× × (ℤ / 5ℤ)` Skew-Product Spectral Isomorphism (`[EL1]`)**:
`syrJoint4x5` is algebraically conjugate to `Matrix.fromBlocks P5Q 0 B5Skew 0`, forcing
`syrJoint4x5.charpoly = P5Q.charpoly * X ^ 5` (`Spec^*(syrJoint4x5) = Spec^*(P5Q)`) and identical
power traces `Tr(syrJoint4x5 ^ k) = Tr(P5Q ^ k)` for all `1 ≤ k` (specifically `k = 1..5`:
`13/15, 469/225, 2647/3375, 67861/50625, 644293/759375`). -/
theorem syrJoint4x5_skew_spectral_isomorphism :
    skewBasis10 * skewBasis10Inv = 1 ∧
      skewBasis10Inv * skewBasis10 = 1 ∧
      syrJoint4x5.charpoly = P5Q.charpoly * Polynomial.X ^ 5 ∧
      (∀ k : ℕ, 1 ≤ k → Matrix.trace (syrJoint4x5 ^ k) = Matrix.trace (P5Q ^ k)) ∧
      (15 : ℚ) ^ 1 * Matrix.trace (syrJoint4x5 ^ 1) = 13 ∧
      (15 : ℚ) ^ 2 * Matrix.trace (syrJoint4x5 ^ 2) = 469 ∧
      (15 : ℚ) ^ 3 * Matrix.trace (syrJoint4x5 ^ 3) = 2647 ∧
      (15 : ℚ) ^ 4 * Matrix.trace (syrJoint4x5 ^ 4) = 67861 ∧
      (15 : ℚ) ^ 5 * Matrix.trace (syrJoint4x5 ^ 5) = 644293 := by
  have hS1 : skewBasis10 * skewBasis10Inv = 1 := by
    have hnum : ∀ i j : Fin 10, ∑ k : Fin 10, skewBasis10Num i k * skewBasis10InvNum k j =
        if i = j then 2 else 0 := by decide
    ext i j
    simp only [Matrix.mul_apply, skewBasis10, skewBasis10Inv, Matrix.of_apply]
    have hterm :
        (∑ k : Fin 10, (skewBasis10Num i k : ℚ) * ((skewBasis10InvNum k j : ℚ) / 2)) =
          ((∑ k : Fin 10, ((skewBasis10Num i k * skewBasis10InvNum k j : ℤ) : ℚ))) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    have hcast : (∑ k : Fin 10, ((skewBasis10Num i k * skewBasis10InvNum k j : ℤ) : ℚ)) =
        if i = j then (2 : ℚ) else 0 := by
      simpa only [Int.cast_sum, apply_ite, Int.cast_ofNat, Int.cast_zero] using
        congrArg (Int.cast : ℤ → ℚ) (hnum i j)
    rw [hterm, hcast]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hS2 : skewBasis10Inv * skewBasis10 = 1 := by
    have hnum : ∀ i j : Fin 10, ∑ k : Fin 10, skewBasis10InvNum i k * skewBasis10Num k j =
        if i = j then 2 else 0 := by decide
    ext i j
    simp only [Matrix.mul_apply, skewBasis10, skewBasis10Inv, Matrix.of_apply]
    have hterm :
        (∑ k : Fin 10, ((skewBasis10InvNum i k : ℚ) / 2) * (skewBasis10Num k j : ℚ)) =
          ((∑ k : Fin 10, ((skewBasis10InvNum i k * skewBasis10Num k j : ℤ) : ℚ))) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    have hcast : (∑ k : Fin 10, ((skewBasis10InvNum i k * skewBasis10Num k j : ℤ) : ℚ)) =
        if i = j then (2 : ℚ) else 0 := by
      simpa only [Int.cast_sum, apply_ite, Int.cast_ofNat, Int.cast_zero] using
        congrArg (Int.cast : ℤ → ℚ) (hnum i j)
    rw [hterm, hcast]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  let e10 : Fin 10 ≃ (Fin 5 ⊕ Fin 5) :=
    { toFun := fun x => if h : x.val < 5 then Sum.inl ⟨x.val, h⟩ else Sum.inr ⟨x.val - 5, by omega⟩
      invFun := Sum.elim (fun a => ⟨a.val, by omega⟩) (fun b => ⟨b.val + 5, by omega⟩)
      left_inv := fun x => by
        by_cases hx : x.val < 5
        · simp [hx]
        · simp only [hx, ↓reduceDIte, Sum.elim_inr]; ext; dsimp only; omega
      right_inv := fun u => by
        rcases u with a | b
        · simp [a.isLt]
        · simp [show ¬(b.val + 5 < 5) by omega] }
  let Mblock : Matrix (Fin 10) (Fin 10) ℚ :=
    Matrix.of fun i j => (blockM10Num i j : ℚ) / 15
  have hP5eq : ∀ i j : Fin 5, P5Int i j = (P5IntNum i j : ℚ) := by
    let P5Table : Matrix (Fin 5) (Fin 5) ℤ :=
      ![![0, 1, 2, 8, 4],
        ![0, 4, 8, 2, 1],
        ![0, 8, 1, 4, 2],
        ![15, 0, 0, 0, 0],
        ![0, 2, 4, 1, 8]]
    have htab : ∀ i j : Fin 5, P5Table i j = P5IntNum i j := by decide
    intro i j
    rw [← htab i j]
    fin_cases i <;> fin_cases j <;> norm_num [P5Int, P5Table]
  have hMblock_eq : Mblock = (Matrix.reindex e10 e10).symm (Matrix.fromBlocks P5Q 0 B5Skew 0) := by
    ext i j
    have hilt : i.val < 10 := i.isLt
    have hjlt : j.val < 10 := j.isLt
    simp only [Mblock, Matrix.reindex_symm, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_apply, Matrix.of_apply]
    by_cases hi : i.val < 5 <;> by_cases hj : j.val < 5
    · have hei : e10 i = Sum.inl ⟨i.val, hi⟩ := by simp [e10, hi]
      have hej : e10 j = Sum.inl ⟨j.val, hj⟩ := by simp [e10, hj]
      have hi_div : i.val / 5 = 0 := Nat.div_eq_of_lt hi
      have hj_div : j.val / 5 = 0 := Nat.div_eq_of_lt hj
      have him : (⟨i.val % 5, by omega⟩ : Fin 5) = ⟨i.val, hi⟩ :=
        Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt hi)
      have hjm : (⟨j.val % 5, by omega⟩ : Fin 5) = ⟨j.val, hj⟩ :=
        Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt hj)
      rw [hei, hej]
      simp only [Matrix.fromBlocks_apply₁₁, blockM10Num, P5Q, Matrix.of_apply, hi_div, hj_div,
        ↓reduceIte, him, hjm, hP5eq]
    · have hei : e10 i = Sum.inl ⟨i.val, hi⟩ := by simp [e10, hi]
      have hej : e10 j = Sum.inr ⟨j.val - 5, by omega⟩ := by simp [e10, hj]
      have hj_div : j.val / 5 = 1 := by omega
      rw [hei, hej]
      simp [blockM10Num, hj_div]
    · have hei : e10 i = Sum.inr ⟨i.val - 5, by omega⟩ := by simp [e10, hi]
      have hej : e10 j = Sum.inl ⟨j.val, hj⟩ := by simp [e10, hj]
      have hi_div : i.val / 5 = 1 := by omega
      have hj_div : j.val / 5 = 0 := Nat.div_eq_of_lt hj
      have him : (⟨i.val % 5, by omega⟩ : Fin 5) = ⟨i.val - 5, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hjm : (⟨j.val % 5, by omega⟩ : Fin 5) = ⟨j.val, hj⟩ :=
        Fin.ext (by dsimp only; exact Nat.mod_eq_of_lt hj)
      have him_val : i.val % 5 = i.val - 5 := by omega
      have hjm_val : j.val % 5 = j.val := Nat.mod_eq_of_lt hj
      rw [hei, hej]
      simp only [Matrix.fromBlocks_apply₂₁, blockM10Num, B5Skew, P5Q, Matrix.of_apply, hi_div,
        hj_div, him_val, hjm_val, ↓reduceIte, hP5eq]
      by_cases hcond : (3 * (i.val - 5) + 1) * 3 % 5 = j.val
      · simp [hcond]; ring
      · simp [hcond]
    · have hei : e10 i = Sum.inr ⟨i.val - 5, by omega⟩ := by simp [e10, hi]
      have hej : e10 j = Sum.inr ⟨j.val - 5, by omega⟩ := by simp [e10, hj]
      have hj_div : j.val / 5 = 1 := by omega
      rw [hei, hej]
      simp [blockM10Num, hj_div]
  have hconj : syrJoint4x5 = skewBasis10 * Mblock * skewBasis10Inv := by
    have hnum := syrJoint4x5_conj_int
    ext i j
    simp only [Matrix.mul_apply, syrJoint4x5, skewBasis10, Mblock, skewBasis10Inv, Matrix.of_apply]
    have hrhs :
        (∑ r : Fin 10,
          (∑ k : Fin 10, (skewBasis10Num i k : ℚ) * ((blockM10Num k r : ℚ) / 15)) *
            ((skewBasis10InvNum r j : ℚ) / 2)) =
          ((∑ r : Fin 10,
            ((∑ k : Fin 10, skewBasis10Num i k * blockM10Num k r) * skewBasis10InvNum r j : ℤ) : ℚ)) /
            30 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hcast :
        (∑ r : Fin 10,
          ((∑ k : Fin 10, skewBasis10Num i k * blockM10Num k r) * skewBasis10InvNum r j : ℤ) : ℚ) =
          (syrJoint4x5Num i j : ℚ) := by
      exact_mod_cast (hnum i j).symm
    rw [hrhs, hcast]
  have hcp : syrJoint4x5.charpoly = P5Q.charpoly * Polynomial.X ^ 5 := by
    rw [hconj, charpoly_conj skewBasis10 Mblock skewBasis10Inv hS1 hS2, hMblock_eq,
      Matrix.reindex_symm, Matrix.charpoly_reindex]
    exact charpoly_fromBlocks_zero₁₂_nilpotent P5Q B5Skew (0 : Matrix (Fin 5) (Fin 5) ℚ) 1 (by simp)
  have htr_all : ∀ k : ℕ, 1 ≤ k → Matrix.trace (syrJoint4x5 ^ k) = Matrix.trace (P5Q ^ k) := by
    have hpow_conj : ∀ t : ℕ, syrJoint4x5 ^ t = skewBasis10 * Mblock ^ t * skewBasis10Inv := by
      intro t
      induction t with
      | zero => simp [hS1]
      | succ t ih =>
        rw [pow_succ, ih, hconj]
        calc
          (skewBasis10 * Mblock ^ t * skewBasis10Inv) * (skewBasis10 * Mblock * skewBasis10Inv)
              = skewBasis10 * Mblock ^ t * (skewBasis10Inv * skewBasis10) * Mblock * skewBasis10Inv := by
                  simp only [Matrix.mul_assoc]
          _ = skewBasis10 * (Mblock ^ t * Mblock) * skewBasis10Inv := by
                rw [hS2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = skewBasis10 * Mblock ^ (t + 1) * skewBasis10Inv := by rw [pow_succ]
    intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
    have hpow_M : Mblock ^ (m + 1) =
        (Matrix.reindex e10 e10).symm (Matrix.fromBlocks (P5Q ^ (m + 1)) 0 (B5Skew * P5Q ^ m) 0) := by
      rw [hMblock_eq]
      have hre : ∀ (X : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℚ) (t : ℕ),
          ((Matrix.reindex e10 e10).symm X) ^ t = (Matrix.reindex e10 e10).symm (X ^ t) := by
        intro X t
        induction t with
        | zero => ext a b; by_cases hab : a = b <;> simp [hab]
        | succ t ih =>
          rw [pow_succ, ih, pow_succ]
          ext a b
          simp only [Matrix.reindex_symm, Matrix.reindex_apply, Equiv.symm_symm,
            Matrix.submatrix_apply, Matrix.mul_apply]
          exact Fintype.sum_equiv e10 _ _ (fun _ => rfl)
      rw [hre, fromBlocks_zero12_pow_succ]
    rw [hpow_conj (m + 1), Matrix.trace_mul_comm (skewBasis10 * Mblock ^ (m + 1)) skewBasis10Inv,
      ← Matrix.mul_assoc, hS2, Matrix.one_mul, hpow_M]
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.reindex_symm, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.submatrix_apply]
    rw [Fintype.sum_equiv e10
      (fun x => (Matrix.fromBlocks (P5Q ^ (m + 1)) 0 (B5Skew * P5Q ^ m) 0) (e10 x) (e10 x))
      (fun u => (Matrix.fromBlocks (P5Q ^ (m + 1)) 0 (B5Skew * P5Q ^ m) 0) u u)
      (fun _ => rfl), Fintype.sum_sum_type]
    simp
  have hP5_scaled : P5Q = Matrix.of fun i j => ((P5IntNum i j : ℚ) / 15) := by
    ext i j
    simp [P5Q, hP5eq]
  have hP5_traces :
      (15 : ℚ) ^ 1 * Matrix.trace (P5Q ^ 1) = 13 ∧
      (15 : ℚ) ^ 2 * Matrix.trace (P5Q ^ 2) = 469 ∧
      (15 : ℚ) ^ 3 * Matrix.trace (P5Q ^ 3) = 2647 ∧
      (15 : ℚ) ^ 4 * Matrix.trace (P5Q ^ 4) = 67861 ∧
      (15 : ℚ) ^ 5 * Matrix.trace (P5Q ^ 5) = 644293 := by
    have htr_k : ∀ k c : ℕ, (∑ i : Fin 5, qMatPowInt P5IntNum k i i = (c : ℤ)) →
        (15 : ℚ) ^ k * Matrix.trace (P5Q ^ k) = (c : ℚ) := by
      intro k c hc
      rw [hP5_scaled, show (15 : ℚ) = ((15 : ℤ) : ℚ) by norm_num,
        qMat_pow_scaled (15 : ℤ) (by norm_num)]
      unfold Matrix.trace
      simp only [Matrix.diag_apply, Matrix.of_apply, ← Finset.sum_div]
      have hcast : (∑ i : Fin 5, (qMatPowInt P5IntNum k i i : ℚ)) = (c : ℚ) := by exact_mod_cast hc
      rw [hcast]
      field_simp
    exact ⟨htr_k 1 13 qpow_traces_1to5.1, htr_k 2 469 qpow_traces_1to5.2.1,
      htr_k 3 2647 qpow_traces_1to5.2.2.1, htr_k 4 67861 qpow_traces_1to5.2.2.2.1,
      htr_k 5 644293 qpow_traces_1to5.2.2.2.2⟩
  refine ⟨hS1, hS2, hcp, htr_all, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htr_all 1 (by norm_num)]; exact hP5_traces.1
  · rw [htr_all 2 (by norm_num)]; exact hP5_traces.2.1
  · rw [htr_all 3 (by norm_num)]; exact hP5_traces.2.2.1
  · rw [htr_all 4 (by norm_num)]; exact hP5_traces.2.2.2.1
  · rw [htr_all 5 (by norm_num)]; exact hP5_traces.2.2.2.2

/-- Real Syracuse transition matrix on `ZMod p` for Part 2B singular-norm analysis. -/
noncomputable def syrModMatR (p a L : ℕ) : Matrix (ZMod p) (ZMod p) ℝ :=
  Matrix.of fun x y =>
    ∑ v ∈ Finset.Icc 1 L,
      if (((a : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v = y) then
        ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)
      else 0

/-- Centered real Syracuse operator `C_p = P_p - (1/p) J_p` on `ZMod p`. -/
noncomputable def syrCenteredR (p a L : ℕ) : Matrix (ZMod p) (ZMod p) ℝ :=
  syrModMatR p a L - (1 / (p : ℝ)) • Matrix.of (fun _ _ => 1)

/-- Deterministic preimage `x_* = -3⁻¹ mod p` mapping to `0` under `(3 x_* + 1)/2^v (mod p)`. -/
def xStar (p : ℕ) : ZMod p := -(3 : ZMod p)⁻¹

/-- Centered rank-1 unit spike direction `δ_0 - (1 / p) 1 ∈ 1^⊥` on `ZMod p`. -/
noncomputable def spikeVec (p : ℕ) : ZMod p → ℝ :=
  fun z => (if z = 0 then 1 else 0) - 1 / (p : ℝ)

private theorem sum_syrGeomWtR {L : ℕ} (hL : 0 < L) :
    ∑ v ∈ Finset.Icc 1 L, ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) = 1 := by
  rw [← Finset.sum_div]
  have hnat : ∑ v ∈ Finset.Icc 1 L, 2 ^ (L - v) = 2 ^ L - 1 := by
    have hbij : ∑ v ∈ Finset.Icc 1 L, 2 ^ (L - v) = ∑ k ∈ Finset.range L, 2 ^ k := by
      refine Finset.sum_bij (fun v _ => L - v) ?_ ?_ ?_ ?_
      · intro v hv; have h := Finset.mem_Icc.mp hv; exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab
        have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb; omega
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        exact ⟨L - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    clear hbij hL
    induction L with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      rw [pow_succ]; omega
  have hcast : (∑ v ∈ Finset.Icc 1 L, ((2 ^ (L - v) : ℕ) : ℝ)) = ((2 ^ L - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hne : ((2 ^ L - 1 : ℕ) : ℝ) ≠ 0 := by
    have h1 : 1 < 2 ^ L := Nat.one_lt_pow (by omega) (by norm_num)
    exact_mod_cast (by omega : 2 ^ L - 1 ≠ 0)
  rw [hcast, div_self hne]

/-- **Deterministic `x_* = -3⁻¹` Preimage Law & Exact Unit Singular Spike (`σ_2(P_p) ≥ 1`, `[EQ1]`)**:
for EVERY prime `p ≥ 5` coprime to `6`, `spikeVec p ∈ 1^⊥` has squared norm `1 - 1/p > 0`, and
`syrCenteredR p 3 L` maps `spikeVec p` isometrically to `δ_{x_*} - 1/p`, forcing
`‖C_p (δ_0 - 1/p)‖₂ = ‖δ_0 - 1/p‖₂` (`σ_2(P_p) ≥ 1`). -/
theorem syrCenteredR_gram_spike_norm {p L : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hL : 0 < L)
    (h3 : Nat.Coprime 3 p) (h2 : Nat.Coprime 2 p) :
    (3 : ZMod p) * xStar p + 1 = 0 ∧
      (∀ y : ZMod p, syrModMatR p 3 L (xStar p) y = if y = 0 then 1 else 0) ∧
      (∀ x : ZMod p, syrModMatR p 3 L x 0 = if x = xStar p then 1 else 0) ∧
      (∑ z : ZMod p, spikeVec p z = 0) ∧
      0 < ∑ z : ZMod p, (spikeVec p z) ^ 2 ∧
      Matrix.mulVec (syrCenteredR p 3 L) (spikeVec p) =
        (fun x => (if x = xStar p then 1 else 0) - 1 / (p : ℝ)) ∧
      (∑ x : ZMod p, (Matrix.mulVec (syrCenteredR p 3 L) (spikeVec p) x) ^ 2 =
        ∑ z : ZMod p, (spikeVec p z) ^ 2) ∧
      (Matrix.mulVec (Matrix.transpose (syrCenteredR p 3 L) * syrCenteredR p 3 L) (spikeVec p) =
        spikeVec p) := by
  have hp_ne : (p : ℝ) ≠ 0 := by positivity
  have hu3 : IsUnit (3 : ZMod p) := (ZMod.isUnit_iff_coprime 3 p).mpr h3
  have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr h2
  have h3_ne : (3 : ZMod p) ≠ 0 := hu3.ne_zero
  have hxStar : (3 : ZMod p) * xStar p + 1 = 0 := by
    unfold xStar
    rw [mul_neg, mul_inv_cancel₀ h3_ne, neg_add_cancel]
  have hrow_xStar : ∀ y : ZMod p, syrModMatR p 3 L (xStar p) y = if y = 0 then 1 else 0 := by
    intro y
    unfold syrModMatR
    simp only [Matrix.of_apply, Nat.cast_ofNat, hxStar, zero_mul]
    by_cases hy : y = 0
    · subst hy
      simp only [↓reduceIte]
      exact sum_syrGeomWtR hL
    · simp [hy, Ne.symm hy]
  have hcol_0 : ∀ x : ZMod p, syrModMatR p 3 L x 0 = if x = xStar p then 1 else 0 := by
    intro x
    unfold syrModMatR
    simp only [Matrix.of_apply, Nat.cast_ofNat]
    have hiff : ∀ v : ℕ,
        (((3 : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v = 0) ↔ x = xStar p := by
      intro v
      have huinv : IsUnit ((2 : ZMod p)⁻¹ ^ v) :=
        (IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ hu2)).pow v
      constructor
      · intro h
        have hlin : (3 : ZMod p) * x + 1 = 0 := huinv.mul_left_eq_zero.mp h
        calc x = (3 : ZMod p)⁻¹ * ((3 : ZMod p) * x + 1) - (3 : ZMod p)⁻¹ := by
              rw [mul_add, ← mul_assoc, inv_mul_cancel₀ h3_ne, one_mul, mul_one]; ring
          _ = xStar p := by rw [hlin, mul_zero, zero_sub]; rfl
      · intro hx
        subst hx
        rw [hxStar, zero_mul]
    simp_rw [hiff]
    by_cases hxs : x = xStar p
    · simp only [hxs, ↓reduceIte]
      exact sum_syrGeomWtR hL
    · simp [hxs]
  have hrow_sum : ∀ x : ZMod p, ∑ y : ZMod p, syrModMatR p 3 L x y = 1 := by
    intro x
    unfold syrModMatR
    simp only [Matrix.of_apply]
    rw [Finset.sum_comm]
    have hrow : ∀ v ∈ Finset.Icc 1 L,
        (∑ y : ZMod p,
          if (((3 : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v = y) then
            ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)
          else 0) = ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) := by
      intro v _
      simp
    simp only [Nat.cast_ofNat] at hrow ⊢
    rw [Finset.sum_congr rfl hrow]
    exact sum_syrGeomWtR hL
  have hcol_sum : ∀ y : ZMod p, ∑ x : ZMod p, syrModMatR p 3 L x y = 1 := by
    intro y
    unfold syrModMatR
    simp only [Matrix.of_apply, Nat.cast_ofNat]
    rw [Finset.sum_comm]
    have hterm : ∀ v ∈ Finset.Icc 1 L,
        (∑ x : ZMod p,
          if (((3 : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v = y) then
            ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)
          else 0) = ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) := by
      intro v _
      have hbij := zmod_affine_bijective h3 h2 v
      obtain ⟨x₀, hx₀⟩ := hbij.2 y
      have huniq : ∀ x : ZMod p,
          (((3 : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v = y) ↔ x = x₀ := by
        intro x
        constructor
        · intro hx; exact hbij.1 (hx.trans hx₀.symm)
        · intro hx; subst hx; exact hx₀
      simp_rw [huniq]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm]
    exact sum_syrGeomWtR hL
  have hspike_sum : ∑ z : ZMod p, spikeVec p z = 0 := by
    unfold spikeVec
    have h1 : (∑ z : ZMod p, if z = 0 then (1 : ℝ) else 0) = 1 := by simp
    rw [Finset.sum_sub_distrib, h1,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one_div_cancel hp_ne, sub_self]
  have hnorm_formula : ∀ a : ZMod p,
      ∑ x : ZMod p, ((if x = a then (1 : ℝ) else 0) - 1 / (p : ℝ)) ^ 2 = 1 - 1 / (p : ℝ) := by
    intro a
    have hsq : ∀ x : ZMod p,
        ((if x = a then (1 : ℝ) else 0) - 1 / (p : ℝ)) ^ 2 =
          (if x = a then 1 - 2 / (p : ℝ) else 0) + (1 / (p : ℝ)) ^ 2 := by
      intro x
      by_cases hx : x = a
      · simp [hx]; ring
      · simp [hx]
    simp only [hsq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp [hp_ne]
    ring
  have hspike_norm : ∑ z : ZMod p, (spikeVec p z) ^ 2 = 1 - 1 / (p : ℝ) :=
    hnorm_formula 0
  have hspike_pos : 0 < ∑ z : ZMod p, (spikeVec p z) ^ 2 := by
    rw [hspike_norm]
    have h1lt : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
    have hdiv_lt : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by positivity)]; exact h1lt
    linarith
  have hC_mul : Matrix.mulVec (syrCenteredR p 3 L) (spikeVec p) =
      fun x => (if x = xStar p then 1 else 0) - 1 / (p : ℝ) := by
    ext x
    unfold syrCenteredR
    rw [Matrix.sub_mulVec, Pi.sub_apply]
    have hJ : Matrix.mulVec ((1 / (p : ℝ)) • Matrix.of (fun _ _ => (1 : ℝ))) (spikeVec p) x = 0 := by
      simp [Matrix.mulVec, dotProduct, ← Finset.mul_sum, hspike_sum]
    have hP : Matrix.mulVec (syrModMatR p 3 L) (spikeVec p) x =
        (if x = xStar p then 1 else 0) - 1 / (p : ℝ) := by
      simp only [Matrix.mulVec, dotProduct, spikeVec, mul_sub, Finset.sum_sub_distrib]
      have hd0 : (∑ z : ZMod p, syrModMatR p 3 L x z * if z = 0 then (1 : ℝ) else 0) =
          syrModMatR p 3 L x 0 := by
        simp [mul_ite]
      have hd1 : (∑ z : ZMod p, syrModMatR p 3 L x z * (1 / (p : ℝ))) = 1 / (p : ℝ) := by
        rw [← Finset.sum_mul, hrow_sum x, one_mul]
      rw [hd0, hd1, hcol_0 x]
    rw [hP, hJ, sub_zero]
  have hnorm_pres : ∑ x : ZMod p, (Matrix.mulVec (syrCenteredR p 3 L) (spikeVec p) x) ^ 2 =
      ∑ z : ZMod p, (spikeVec p z) ^ 2 := by
    rw [hC_mul, hnorm_formula (xStar p), hspike_norm]
  have hgram : Matrix.mulVec (Matrix.transpose (syrCenteredR p 3 L) * syrCenteredR p 3 L)
      (spikeVec p) = spikeVec p := by
    rw [← Matrix.mulVec_mulVec, hC_mul]
    ext z
    unfold syrCenteredR
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, mul_one]
    have hx_sum : ∑ x : ZMod p, ((if x = xStar p then (1 : ℝ) else 0) - 1 / (p : ℝ)) = 0 := by
      have h1 : (∑ x : ZMod p, if x = xStar p then (1 : ℝ) else 0) = 1 := by simp
      rw [Finset.sum_sub_distrib, h1,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one_div_cancel hp_ne, sub_self]
    have hterm :
        (∑ x : ZMod p,
          (syrModMatR p 3 L x z - 1 / (p : ℝ)) *
            ((if x = xStar p then (1 : ℝ) else 0) - 1 / (p : ℝ))) =
          (∑ x : ZMod p, syrModMatR p 3 L x z * ((if x = xStar p then (1 : ℝ) else 0) - 1 / (p : ℝ))) -
            (1 / (p : ℝ)) * ∑ x : ZMod p, ((if x = xStar p then (1 : ℝ) else 0) - 1 / (p : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hterm, hx_sum, mul_zero, sub_zero]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hp0 : (∑ x : ZMod p, syrModMatR p 3 L x z * (if x = xStar p then (1 : ℝ) else 0)) =
        syrModMatR p 3 L (xStar p) z := by
      simp [mul_ite]
    have hp1 : (∑ x : ZMod p, syrModMatR p 3 L x z * (1 / (p : ℝ))) = 1 / (p : ℝ) := by
      rw [← Finset.sum_mul, hcol_sum z, one_mul]
    rw [hp0, hp1, hrow_xStar z]
    rfl
  exact ⟨hxStar, hrow_xStar, hcol_0, hspike_sum, hspike_pos, hC_mul, hnorm_pres, hgram⟩

/-! ## Part 3: Compressed Affine `D_t = o_a(t) - o_b(t) = 0` Cancellation Switch -/

/-- Single compressed Collatz step `(a x + s)/2` on odd `x`, `x / 2` on even `x`. -/
def compStep (a : ℕ) (s x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else ((a : ℤ) * x + s) / 2

/-- Trajectory state `(X_t, o_t, c_t)` starting at `(x0, 0, 0)`. -/
def compState (a : ℕ) (s x0 : ℤ) : ℕ → ℤ × ℕ × ℤ
  | 0 => (x0, 0, 0)
  | t + 1 =>
    let st := compState a s x0 t
    if st.1 % 2 = 0 then (st.1 / 2, st.2.1, st.2.2)
    else (((a : ℤ) * st.1 + s) / 2, st.2.1 + 1, (a : ℤ) * st.2.2 + (2 : ℤ) ^ t * s)

/-- **Exact Affine Invariant (`[EM1]`)**:
for any odd multiplier `a` and odd shift `s`, `2 ^ t * X_t = (a : ℤ) ^ o_t * x0 + c_t`. -/
theorem compState_invariant (a : ℕ) (s x0 : ℤ) (ha : a % 2 = 1) (hs : s % 2 = 1) (t : ℕ) :
    let st := compState a s x0 t
    (2 : ℤ) ^ t * st.1 = (a : ℤ) ^ st.2.1 * x0 + st.2.2 := by
  induction t with
  | zero => simp [compState]
  | succ t ih =>
    dsimp only [compState] at ih ⊢
    by_cases heven : (compState a s x0 t).1 % 2 = 0
    · simp only [heven, ↓reduceIte]
      have hdvd : (2 : ℤ) ∣ (compState a s x0 t).1 := Int.dvd_of_emod_eq_zero heven
      calc
        (2 : ℤ) ^ (t + 1) * ((compState a s x0 t).1 / 2)
            = (2 : ℤ) ^ t * (2 * ((compState a s x0 t).1 / 2)) := by rw [pow_succ]; ring
        _ = (2 : ℤ) ^ t * (compState a s x0 t).1 := by rw [Int.mul_ediv_cancel' hdvd]
        _ = (a : ℤ) ^ (compState a s x0 t).2.1 * x0 + (compState a s x0 t).2.2 := ih
    · simp only [heven, ↓reduceIte]
      have hmod1 : (compState a s x0 t).1 % 2 = 1 := by omega
      have hprod : (((a : ℤ) * (compState a s x0 t).1 + s) % 2) = 0 := by
        have ha' : (a : ℤ) % 2 = 1 := by exact_mod_cast ha
        rw [Int.add_emod, Int.mul_emod, ha', hmod1, hs]
        norm_num
      have hdvd : (2 : ℤ) ∣ ((a : ℤ) * (compState a s x0 t).1 + s) :=
        Int.dvd_of_emod_eq_zero hprod
      calc
        (2 : ℤ) ^ (t + 1) * (((a : ℤ) * (compState a s x0 t).1 + s) / 2)
            = (2 : ℤ) ^ t * (2 * (((a : ℤ) * (compState a s x0 t).1 + s) / 2)) := by
                rw [pow_succ]; ring
        _ = (2 : ℤ) ^ t * ((a : ℤ) * (compState a s x0 t).1 + s) := by
              rw [Int.mul_ediv_cancel' hdvd]
        _ = (a : ℤ) * ((2 : ℤ) ^ t * (compState a s x0 t).1) + (2 : ℤ) ^ t * s := by ring
        _ = (a : ℤ) * ((a : ℤ) ^ (compState a s x0 t).2.1 * x0 + (compState a s x0 t).2.2) +
              (2 : ℤ) ^ t * s := by rw [ih]
        _ = (a : ℤ) ^ ((compState a s x0 t).2.1 + 1) * x0 +
              ((a : ℤ) * (compState a s x0 t).2.2 + (2 : ℤ) ^ t * s) := by
              rw [pow_succ']; ring

/-- **Two-Trajectory Gap Identity (`[EM1] + [EP1]`)**:
`2^t (Y_t - X_t) = (a^{o_b} - a^{o_a}) x0 + a^{o_b} (y0 - x0) + (c_b - c_a)`. -/
theorem compState_pair_gap (a : ℕ) (s x0 y0 : ℤ) (ha : a % 2 = 1) (hs : s % 2 = 1) (t : ℕ) :
    let sa := compState a s x0 t
    let sb := compState a s y0 t
    (2 : ℤ) ^ t * (sb.1 - sa.1) =
      ((a : ℤ) ^ sb.2.1 - (a : ℤ) ^ sa.2.1) * x0 +
        (a : ℤ) ^ sb.2.1 * (y0 - x0) + (sb.2.2 - sa.2.2) := by
  have ha_inv := compState_invariant a s x0 ha hs t
  have hb_inv := compState_invariant a s y0 ha hs t
  dsimp only at ha_inv hb_inv ⊢
  calc
    (2 : ℤ) ^ t * ((compState a s y0 t).1 - (compState a s x0 t).1)
        = (2 : ℤ) ^ t * (compState a s y0 t).1 - (2 : ℤ) ^ t * (compState a s x0 t).1 := by ring
    _ = ((a : ℤ) ^ (compState a s y0 t).2.1 * y0 + (compState a s y0 t).2.2) -
          ((a : ℤ) ^ (compState a s x0 t).2.1 * x0 + (compState a s x0 t).2.2) := by
          rw [hb_inv, ha_inv]
    _ = ((a : ℤ) ^ (compState a s y0 t).2.1 - (a : ℤ) ^ (compState a s x0 t).2.1) * x0 +
          (a : ℤ) ^ (compState a s y0 t).2.1 * (y0 - x0) +
          ((compState a s y0 t).2.2 - (compState a s x0 t).2.2) := by ring

/-- **`D_t = 0` Exact `x0`-Annihilation Law (`[EM1]`)**:
whenever `o_a = o_b = o`, all dependence on `x0` vanishes identically! -/
theorem compState_gap_of_dt_zero (a : ℕ) (s x0 y0 : ℤ) (ha : a % 2 = 1) (hs : s % 2 = 1) (t : ℕ)
    (hdt : (compState a s x0 t).2.1 = (compState a s y0 t).2.1) :
    let sa := compState a s x0 t
    let sb := compState a s y0 t
    (2 : ℤ) ^ t * (sb.1 - sa.1) = (a : ℤ) ^ sa.2.1 * (y0 - x0) + (sb.2.2 - sa.2.2) := by
  have hpair := compState_pair_gap a s x0 y0 ha hs t
  dsimp only at hpair ⊢
  rw [← hdt, sub_self, zero_mul, zero_add] at hpair
  exact hpair

/-- Closed-form sum representation of the affine carry `c_t`. -/
theorem compCarry_eq_sum (a : ℕ) (s x0 : ℤ) (t : ℕ) :
    (compState a s x0 t).2.2 =
      s * ∑ u ∈ Finset.range t,
        if (compState a s x0 u).1 % 2 = 0 then 0
        else (a : ℤ) ^ ((compState a s x0 t).2.1 - (compState a s x0 (u + 1)).2.1) * (2 : ℤ) ^ u := by
  induction t with
  | zero => simp [compState]
  | succ t ih =>
    have hmono : ∀ u ∈ Finset.range t,
        (compState a s x0 (u + 1)).2.1 ≤ (compState a s x0 t).2.1 := by
      intro u hu
      have hut : u + 1 ≤ t := Finset.mem_range.mp hu
      have hstep : ∀ k m : ℕ, k ≤ m → (compState a s x0 k).2.1 ≤ (compState a s x0 m).2.1 := by
        intro k m hkm
        induction m with
        | zero => simp [show k = 0 by omega]
        | succ m ihm =>
          rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
          · exact le_rfl
          · have hk := ihm (Nat.le_of_lt_succ hlt)
            dsimp only [compState]
            split_ifs <;> dsimp only <;> omega
      exact hstep (u + 1) t hut
    by_cases heven : (compState a s x0 t).1 % 2 = 0
    · have ho_eq : (compState a s x0 (t + 1)).2.1 = (compState a s x0 t).2.1 := by
        simp [compState, heven]
      have hc_eq : (compState a s x0 (t + 1)).2.2 = (compState a s x0 t).2.2 := by
        simp [compState, heven]
      rw [hc_eq, ih, Finset.sum_range_succ, heven]
      simp only [↓reduceIte, add_zero, ho_eq]
    · have ho_eq : (compState a s x0 (t + 1)).2.1 = (compState a s x0 t).2.1 + 1 := by
        simp [compState, heven]
      have hc_eq : (compState a s x0 (t + 1)).2.2 =
          (a : ℤ) * (compState a s x0 t).2.2 + (2 : ℤ) ^ t * s := by
        simp [compState, heven]
      rw [hc_eq, ih, Finset.sum_range_succ]
      simp only [heven, ↓reduceIte, ho_eq, Nat.sub_self, pow_zero, one_mul]
      have hpow_shift : ∀ u ∈ Finset.range t,
          (if (compState a s x0 u).1 % 2 = 0 then (0 : ℤ)
           else (a : ℤ) ^ ((compState a s x0 t).2.1 + 1 - (compState a s x0 (u + 1)).2.1) * (2 : ℤ) ^ u) =
            (a : ℤ) *
              (if (compState a s x0 u).1 % 2 = 0 then (0 : ℤ)
               else (a : ℤ) ^ ((compState a s x0 t).2.1 - (compState a s x0 (u + 1)).2.1) * (2 : ℤ) ^ u) := by
        intro u hu
        have hm := hmono u hu
        split_ifs
        · ring
        · rw [show (compState a s x0 t).2.1 + 1 - (compState a s x0 (u + 1)).2.1 =
              ((compState a s x0 t).2.1 - (compState a s x0 (u + 1)).2.1) + 1 by omega, pow_succ']
          ring
      rw [Finset.sum_congr rfl hpow_shift, ← Finset.mul_sum]
      ring

/-- **Uniform `O(1)` Carry Bound Along Subcritical Suffixes (`[EN1]`)**:
whenever every suffix odd-ratio satisfies `a^{o_t - o_{u+1}} / 2^{t - 1 - u} ≤ ρ^{t - 1 - u}`
(`0 ≤ ρ < 1`), the normalized carry `|(c_t : ℝ) / 2^t| ≤ |(s : ℝ)| / (2 * (1 - ρ))` uniformly in
`t` and `x0`. -/
theorem compCarry_norm_bound_of_suffix_ratio (a : ℕ) (s x0 : ℤ) (t : ℕ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hsuf : ∀ u ∈ Finset.range t,
      ((a : ℝ) ^ ((compState a s x0 t).2.1 - (compState a s x0 (u + 1)).2.1)) /
        (2 : ℝ) ^ (t - 1 - u) ≤ ρ ^ (t - 1 - u)) :
    |((compState a s x0 t).2.2 : ℝ) / (2 : ℝ) ^ t| ≤ |(s : ℝ)| / (2 * (1 - ρ)) := by
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  rw [compCarry_eq_sum]
  push_cast
  rw [mul_div_assoc, abs_mul, Finset.sum_div]
  have hterm :
      |∑ u ∈ Finset.range t,
        (if (compState a s x0 u).1 % 2 = 0 then (0 : ℝ)
         else (a : ℝ) ^ ((compState a s x0 t).2.1 - (compState a s x0 (u + 1)).2.1) * (2 : ℝ) ^ u) /
          (2 : ℝ) ^ t| ≤
        ∑ u ∈ Finset.range t, (1 / 2 : ℝ) * ρ ^ (t - 1 - u) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun u hu => ?_
    have hut : u < t := Finset.mem_range.mp hu
    by_cases hev : (compState a s x0 u).1 % 2 = 0
    · simp only [hev, ↓reduceIte, zero_div, abs_zero]
      positivity
    · simp only [hev, ↓reduceIte]
      have hpow_t : (2 : ℝ) ^ t = 2 * (2 : ℝ) ^ u * (2 : ℝ) ^ (t - 1 - u) := by
        have hadd : u + (t - 1 - u) + 1 = t := by omega
        calc
          (2 : ℝ) ^ t = (2 : ℝ) ^ (u + (t - 1 - u) + 1) := by rw [hadd]
          _ = 2 * (2 : ℝ) ^ u * (2 : ℝ) ^ (t - 1 - u) := by rw [pow_succ, pow_add]; ring
      have hnn : 0 ≤ (a : ℝ) ^ ((compState a s x0 t).2.1 - (compState a s x0 (u + 1)).2.1) *
          (2 : ℝ) ^ u / (2 : ℝ) ^ t := by positivity
      rw [abs_of_nonneg hnn, hpow_t]
      have hu_eq :
          (a : ℝ) ^ ((compState a s x0 t).2.1 - (compState a s x0 (u + 1)).2.1) * (2 : ℝ) ^ u /
              (2 * (2 : ℝ) ^ u * (2 : ℝ) ^ (t - 1 - u)) =
            (1 / 2 : ℝ) *
              ((a : ℝ) ^ ((compState a s x0 t).2.1 - (compState a s x0 (u + 1)).2.1) /
                (2 : ℝ) ^ (t - 1 - u)) := by
        have h2u : (2 : ℝ) ^ u ≠ 0 := by positivity
        field_simp [h2u]
      rw [hu_eq]
      exact mul_le_mul_of_nonneg_left (hsuf u hu) (by norm_num)
  have hgeom : (∑ u ∈ Finset.range t, (1 / 2 : ℝ) * ρ ^ (t - 1 - u)) ≤ 1 / (2 * (1 - ρ)) := by
    rw [← Finset.mul_sum]
    have hrev : (∑ u ∈ Finset.range t, ρ ^ (t - 1 - u)) = ∑ k ∈ Finset.range t, ρ ^ k := by
      refine Finset.sum_bij (fun u _ => t - 1 - u) ?_ ?_ ?_ ?_
      · intro u hu; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hu; omega)
      · intro a ha b hb hab
        have ha' := Finset.mem_range.mp ha
        have hb' := Finset.mem_range.mp hb
        omega
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        exact ⟨t - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hrev]
    have hmul := geom_sum_mul ρ t
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hsum_eq : ∑ k ∈ Finset.range t, ρ ^ k = (1 - ρ ^ t) / (1 - ρ) := by
      rw [eq_div_iff (ne_of_gt h1ρ)]
      nlinarith [hmul]
    have hle : (1 - ρ ^ t) / (1 - ρ) ≤ 1 / (1 - ρ) := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt h1ρ)
      linarith [pow_nonneg hρ0 t]
    calc
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range t, ρ ^ k
          = (1 / 2 : ℝ) * ((1 - ρ ^ t) / (1 - ρ)) := by rw [hsum_eq]
      _ ≤ (1 / 2 : ℝ) * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left hle (by norm_num)
      _ = 1 / (2 * (1 - ρ)) := by rw [one_div_mul_one_div]
  calc
    |(s : ℝ)| * |∑ u ∈ Finset.range t,
        (if (compState a s x0 u).1 % 2 = 0 then (0 : ℝ)
         else (a : ℝ) ^ ((compState a s x0 t).2.1 - (compState a s x0 (u + 1)).2.1) * (2 : ℝ) ^ u) /
          (2 : ℝ) ^ t|
        ≤ |(s : ℝ)| * ∑ u ∈ Finset.range t, (1 / 2 : ℝ) * ρ ^ (t - 1 - u) :=
          mul_le_mul_of_nonneg_left hterm (abs_nonneg _)
    _ ≤ |(s : ℝ)| * (1 / (2 * (1 - ρ))) := mul_le_mul_of_nonneg_left hgeom (abs_nonneg _)
    _ = |(s : ℝ)| / (2 * (1 - ρ)) := by ring

/-- Balanced `a = 3` contraction: whenever `2 * o ≤ t`, `((3 : ℝ)^o / 2^t) * |d| ≤ (3/4)^{t/2} * |d|`. -/
theorem balanced_gap_contraction_a3 {o t : ℕ} (ho : 2 * o ≤ t) (d : ℝ) :
    ((3 : ℝ) ^ o / (2 : ℝ) ^ t) * |d| ≤ (3 / 4 : ℝ) ^ (t / 2) * |d| := by
  have h1 : o ≤ t / 2 := by omega
  have h2 : 2 * (t / 2) ≤ t := by omega
  have hnum : (3 : ℝ) ^ o ≤ (3 : ℝ) ^ (t / 2) :=
    pow_le_pow_right₀ (by norm_num) h1
  have hden : ((4 : ℝ) ^ (t / 2)) ≤ (2 : ℝ) ^ t := by
    calc (4 : ℝ) ^ (t / 2) = (2 ^ 2 : ℝ) ^ (t / 2) := by norm_num
      _ = (2 : ℝ) ^ (2 * (t / 2)) := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) h2
  have hfrac : (3 : ℝ) ^ o / (2 : ℝ) ^ t ≤ (3 / 4 : ℝ) ^ (t / 2) := by
    calc (3 : ℝ) ^ o / (2 : ℝ) ^ t
        ≤ (3 : ℝ) ^ (t / 2) / (2 : ℝ) ^ t := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (3 : ℝ) ^ (t / 2) / (4 : ℝ) ^ (t / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (3 / 4 : ℝ) ^ (t / 2) := by rw [div_pow]
  exact mul_le_mul_of_nonneg_right hfrac (abs_nonneg d)

/-- **`D_t ≠ 0` Linear `X_0`-Explosion Contrast**:
when `a ≥ 2` and `o_a ≠ o_b`, the mismatch multiplier satisfies
`|(a : ℤ) ^ o_b - (a : ℤ) ^ o_a| ≥ (a - 1 : ℤ) * (a : ℤ) ^ min o_a o_b`. -/
theorem compState_imbalance_lower_bound {a o_a o_b : ℕ} (ha : 2 ≤ a) (hne : o_a ≠ o_b) :
    ((a : ℤ) - 1) * (a : ℤ) ^ min o_a o_b ≤ |(a : ℤ) ^ o_b - (a : ℤ) ^ o_a| := by
  have helper : ∀ p q : ℕ, p < q → ((a : ℤ) - 1) * (a : ℤ) ^ p ≤ (a : ℤ) ^ q - (a : ℤ) ^ p := by
    intro p q hpq
    have hsplit : q = p + (q - p) := by omega
    have hk : 1 ≤ q - p := by omega
    have hap : (a : ℤ) ≤ (a : ℤ) ^ (q - p) := by
      calc (a : ℤ) = (a : ℤ) ^ 1 := (pow_one _).symm
        _ ≤ (a : ℤ) ^ (q - p) := by exact_mod_cast Nat.pow_le_pow_right (by omega) hk
    have hpos : (0 : ℤ) ≤ (a : ℤ) ^ p := by positivity
    calc
      ((a : ℤ) - 1) * (a : ℤ) ^ p
          ≤ ((a : ℤ) ^ (q - p) - 1) * (a : ℤ) ^ p :=
            mul_le_mul_of_nonneg_right (by linarith) hpos
      _ = (a : ℤ) ^ (p + (q - p)) - (a : ℤ) ^ p := by rw [pow_add]; ring
      _ = (a : ℤ) ^ q - (a : ℤ) ^ p := by rw [← hsplit]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left (le_of_lt hlt), abs_of_nonneg (by
        have : (a : ℤ) ^ o_a ≤ (a : ℤ) ^ o_b := by exact_mod_cast Nat.pow_le_pow_right (by omega) (le_of_lt hlt)
        linarith)]
    exact helper o_a o_b hlt
  · rw [min_eq_right (le_of_lt hgt), abs_sub_comm, abs_of_nonneg (by
        have : (a : ℤ) ^ o_b ≤ (a : ℤ) ^ o_a := by exact_mod_cast Nat.pow_le_pow_right (by omega) (le_of_lt hgt)
        linarith)]
    exact helper o_b o_a hgt

/-- Concrete `p = 5` deterministic preimage `x_* = 3 mod 5` & exact unit singular norm spike. -/
theorem syrCenteredR_gram_spike_5 :
    xStar 5 = 3 ∧
      (∀ x : ZMod 5, syrModMatR 5 3 4 x 0 = if x = 3 then 1 else 0) ∧
      0 < ∑ z : ZMod 5, (spikeVec 5 z) ^ 2 ∧
      (∑ x : ZMod 5, (Matrix.mulVec (syrCenteredR 5 3 4) (spikeVec 5) x) ^ 2 =
        ∑ z : ZMod 5, (spikeVec 5 z) ^ 2) := by
  have hpr5 : Nat.Prime 5 := by decide
  have hc3 : Nat.Coprime 3 5 := by decide
  have hc2 : Nat.Coprime 2 5 := by decide
  have h5 := @syrCenteredR_gram_spike_norm 5 4 ⟨hpr5⟩ (by norm_num) (by norm_num) hc3 hc2
  have hx5 : xStar 5 = 3 := by
    unfold xStar
    have h3u : IsUnit (3 : ZMod 5) := (ZMod.isUnit_iff_coprime 3 5).mpr hc3
    have hinv : (3 : ZMod 5)⁻¹ = 2 := by
      have hmul : (3 : ZMod 5) * 2 = 1 := by decide
      have him : (3 : ZMod 5)⁻¹ * (3 : ZMod 5) = 1 := ZMod.inv_mul_of_unit (3 : ZMod 5) h3u
      calc (3 : ZMod 5)⁻¹ = (3 : ZMod 5)⁻¹ * ((3 : ZMod 5) * 2) := by rw [hmul, mul_one]
        _ = ((3 : ZMod 5)⁻¹ * (3 : ZMod 5)) * 2 := by ring
        _ = 2 := by rw [him, one_mul]
    have hneg : -(2 : ZMod 5) = 3 := by decide
    rw [hinv, hneg]
  refine ⟨hx5, ?_, h5.2.2.2.2.1, h5.2.2.2.2.2.2.1⟩
  intro x
  simpa [hx5] using h5.2.2.1 x

/-- Concrete `p = 7` deterministic preimage `x_* = 2 mod 7` & exact unit singular norm spike. -/
theorem syrCenteredR_gram_spike_7 :
    xStar 7 = 2 ∧
      (∀ x : ZMod 7, syrModMatR 7 3 3 x 0 = if x = 2 then 1 else 0) ∧
      0 < ∑ z : ZMod 7, (spikeVec 7 z) ^ 2 ∧
      (∑ x : ZMod 7, (Matrix.mulVec (syrCenteredR 7 3 3) (spikeVec 7) x) ^ 2 =
        ∑ z : ZMod 7, (spikeVec 7 z) ^ 2) := by
  have hpr7 : Nat.Prime 7 := by decide
  have hc3 : Nat.Coprime 3 7 := by decide
  have hc2 : Nat.Coprime 2 7 := by decide
  have h7 := @syrCenteredR_gram_spike_norm 7 3 ⟨hpr7⟩ (by norm_num) (by norm_num) hc3 hc2
  have hx7 : xStar 7 = 2 := by
    unfold xStar
    have h3u : IsUnit (3 : ZMod 7) := (ZMod.isUnit_iff_coprime 3 7).mpr hc3
    have hinv : (3 : ZMod 7)⁻¹ = 5 := by
      have hmul : (3 : ZMod 7) * 5 = 1 := by decide
      have him : (3 : ZMod 7)⁻¹ * (3 : ZMod 7) = 1 := ZMod.inv_mul_of_unit (3 : ZMod 7) h3u
      calc (3 : ZMod 7)⁻¹ = (3 : ZMod 7)⁻¹ * ((3 : ZMod 7) * 5) := by rw [hmul, mul_one]
        _ = ((3 : ZMod 7)⁻¹ * (3 : ZMod 7)) * 5 := by ring
        _ = 5 := by rw [him, one_mul]
    have hneg : -(5 : ZMod 7) = 2 := by decide
    rw [hinv, hneg]
  refine ⟨hx7, ?_, h7.2.2.2.2.1, h7.2.2.2.2.2.2.1⟩
  intro x
  simpa [hx7] using h7.2.2.1 x

/-! ## Part 4: Master Capstone -/

/-- **Master Capstone (`[EL1] + [EM1] + [EN1] + [EO1] + [EP1] + [EQ1]`)**:
unifies:
1. Unconditional `ℤ / p ℤ` doubly-stochastic symmetry, exact DFT block-shift support
   `[m] ↦ [m · a] (mod ⟨2⟩)`, multiplicative character conjugation `D C_hat = ψ a • C_hat D`,
   odd-trace vanishing & `±λ` / `ζ_d`-fold spectral rotations (`p ∈ {7, 17, 31, 41, 43, 73}`,
   `5x+1 mod 7`) vs `3 ∈ ⟨2⟩` non-vanishing (`p = 5, 23`).
2. General block-triangular nilpotent spectral isomorphism `(fromBlocks A B 0 N).charpoly = A.charpoly * X^r`,
   explicit `10 × 10` `(ℤ/4ℤ)^× × ℤ/5ℤ` skew conjugation (`Spec^*(syrJoint4x5) = Spec^*(P5Q)`), exact
   `P5Int.charpoly = (X - 15)(X^4 + 2 X^3 - 120 X^2 + 3375)`, and universal `σ_2(P_p) ≥ 1` unit
   Gram spike via `x_* = -3⁻¹ mod p`.
3. Compressed affine `D_t = o_a(t) - o_b(t) = 0` exact `X_0`-cancellation switch, `O(1)` subcritical
   carry bound, balanced `(3/4)^{t/2}` contraction, and `D_t ≠ 0` `(a - 1) · a^{min} · |X_0|` separation. -/
theorem fourier_coset_rotational_symmetry_and_binary_cancellation_master :
    ((∀ m : ℕ, Matrix.trace (syrCenteredC 7 3 3 ^ (2 * m + 1)) = 0) ∧
     (∀ m : ℕ, Matrix.trace (syrCenteredC 17 3 8 ^ (2 * m + 1)) = 0) ∧
     (∀ k ∈ Finset.Icc 1 5, Matrix.trace (syrCenteredC 31 3 5 ^ k) = 0) ∧
     (Matrix.trace (syrCenteredC 43 3 14 ^ 1) = 0 ∧ Matrix.trace (syrCenteredC 43 3 14 ^ 2) = 0) ∧
     (Matrix.trace (syrCenteredC 73 3 9 ^ 1) = 0 ∧
      Matrix.trace (syrCenteredC 73 3 9 ^ 2) = 0 ∧
      Matrix.trace (syrCenteredC 73 3 9 ^ 3) = 0) ∧
     Matrix.trace (syrCenteredC 5 3 4) = -(2 / 15 : ℂ) ∧
     Matrix.trace (syrCenteredC 23 3 11) = -(8 / 2047 : ℂ)) ∧
    (P5Int.charpoly =
      (Polynomial.X - 15) *
        (Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 - 120 * Polynomial.X ^ 2 + 3375) ∧
     syrJoint4x5.charpoly = P5Q.charpoly * Polynomial.X ^ 5 ∧
     (∀ k : ℕ, 1 ≤ k → Matrix.trace (syrJoint4x5 ^ k) = Matrix.trace (P5Q ^ k)) ∧
     (∑ x : ZMod 5, (Matrix.mulVec (syrCenteredR 5 3 4) (spikeVec 5) x) ^ 2 =
       ∑ z : ZMod 5, (spikeVec 5 z) ^ 2) ∧
     (∑ x : ZMod 7, (Matrix.mulVec (syrCenteredR 7 3 3) (spikeVec 7) x) ^ 2 =
       ∑ z : ZMod 7, (spikeVec 7 z) ^ 2)) ∧
    ((∀ (a : ℕ) (s x0 y0 : ℤ) (_ : a % 2 = 1) (_ : s % 2 = 1) (t : ℕ),
        (compState a s x0 t).2.1 = (compState a s y0 t).2.1 →
        (2 : ℤ) ^ t * ((compState a s y0 t).1 - (compState a s x0 t).1) =
          (a : ℤ) ^ (compState a s x0 t).2.1 * (y0 - x0) +
            ((compState a s y0 t).2.2 - (compState a s x0 t).2.2)) ∧
     (∀ (o t : ℕ) (_ : 2 * o ≤ t) (d : ℝ),
        ((3 : ℝ) ^ o / (2 : ℝ) ^ t) * |d| ≤ (3 / 4 : ℝ) ^ (t / 2) * |d|) ∧
     (∀ (a o_a o_b : ℕ) (_ : 2 ≤ a) (_ : o_a ≠ o_b),
        ((a : ℤ) - 1) * (a : ℤ) ^ min o_a o_b ≤ |(a : ℤ) ^ o_b - (a : ℤ) ^ o_a|)) := by
  refine ⟨⟨syrCenteredC_p7_neg_pairing.1, syrCenteredC_p17_neg_pairing.1,
      syrCenteredC_p31_sixFold_rot.1, syrCenteredC_p43_threeFold_rot.1,
      syrCenteredC_p73_fourFold_rot.1, syrCenteredC_contrast_p5_p23.2.1,
      syrCenteredC_contrast_p5_p23.2.2.2.2.1⟩,
    ⟨P5Int_charpoly, syrJoint4x5_skew_spectral_isomorphism.2.2.1,
      syrJoint4x5_skew_spectral_isomorphism.2.2.2.1,
      syrCenteredR_gram_spike_5.2.2.2, syrCenteredR_gram_spike_7.2.2.2⟩,
    ⟨fun a s x0 y0 ha hs t hdt => compState_gap_of_dt_zero a s x0 y0 ha hs t hdt,
     fun o t ho d => balanced_gap_contraction_a3 ho d,
     fun a oa ob ha hne => compState_imbalance_lower_bound ha hne⟩⟩

end FourierCosetRotationalSymmetryAndBinaryStepCancellation

end Collatz

end
