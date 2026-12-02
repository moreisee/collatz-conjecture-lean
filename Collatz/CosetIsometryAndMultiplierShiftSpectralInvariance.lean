module

public import Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coset Isometry, `(a, s)`-Invariance of `C_p^2`, and DFT Low-Frequency Dephasing

This module formalizes the finite operator-algebraic, spectral-invariance, coset-isometry,
and pseudospectral-cutoff theorems from `[ES1]`, `[ET1]`, `[EW1]`, and `[EX1]`:

1. **Part 1 — Atomic Operator Factorization `P_p(a, s) = D_a * S_s * P_0`**:
   - Decomposes the general `(a x + s) / 2^v (mod p)` Syracuse Markov operator `syrOp p a s L`
     over `ZMod p → ℝ` into the product of multiplier permutation `mulPerm p a` (`D_a`),
     translation permutation `transPerm p s` (`S_s`), and pure dyadic scaling `dyadKernel p L` (`P_0`).
   - Proves orthogonality (`D_a^T D_a = 1`, `S_s^T S_s = 1`), exact commutativity
     `D_a * P_0 = P_0 * D_a`, preservation of `allOnesJ`, centered factorization
     `syrCentOp p a s L = D_a * S_s * (P_0 - J)`, and shift conjugation `S_s = D_{s⁻¹} * S_1 * D_s`.

2. **Part 2 — Universal `k = 1` and `k = 2` `(a, s)`-Invariance (`[ET1]`)**:
   - Proves `(C_p(a, s))^T C_p(a, s) = (P_0 - J)^T (P_0 - J)` (`k = 1` Gram invariance for all `p ∤ a`).
   - Proves `((C_p(a, s))^2)^T (C_p(a, s))^2 = D_s^T ((C_p(1, 1)^2)^T C_p(1, 1)^2) D_s` for all
     `p ∤ a s`, forcing identical characteristic polynomial, identical all-order Gram traces, and
     identical singular spectrum across `(a, s)` (`1x+1 == 3x+1 == 5x+1 == 3x-1` at `k = 2`).
   - Verifies exact `p = 5` (`Tr(G_2) = 892 / 2025`) and `p = 7` (`Tr(G_2) = 46 / 49`) invariance
     alongside explicit `k = 4` symmetry-breaking (`Tr(G_4(3, 1)) ≠ Tr(G_4(5, 1))` on `p = 7` and
     `Tr(G_4(1, 1)) ≠ Tr(G_4(3, 1))` on `p = 5`).

3. **Part 3 — `V_{coset} ∩ 1^⊥` Unit-Singular Isometry & `[𝔽_p^× : ⟨2⟩]` Dimension (`[ES1]`)**:
   - Proves that on `V_{coset} ∩ 1^⊥` (`u (2 x) = u x` and `∑ x, u x = 0`), `dyadKernel` acts as
     the identity and `syrCentOp p a s L *ᵥ u = (D_a * S_s) *ᵥ u = fun x => u (a * x + s)`,
     preserving the `L^2` norm identically and giving exact `1`-eigenvectors of `C_p^T C_p`.
   - Constructs an explicit `Module.Basis` indexed by `(ZMod p)ˣ ⧸ ⟨2⟩` proving
     `Module.finrank ℝ (cosetOrthSubmodule p) = (p - 1) / ord_p(2)`, evaluated explicitly at
     `p = 5` (`dim = 1`), `p = 7` (`dim = 2`), and `p = 31` (`dim = 6`).

4. **Part 4 — Contraction & Low-Frequency Dephasing Scaling (`[EW1] + [EX1]`)**:
   - Proves universal Cauchy–Schwarz Frobenius contraction `‖M *ᵥ v‖₂^2 ≤ Tr(M^T M) ‖v‖₂^2`,
     establishing strict `k = 2` global contraction on `p = 5` (`≤ 892/2025 < 1`) and `p = 7`
     (`≤ 46/49 < 1`).
   - Proves `‖1 - exp(i θ)‖ ≤ |θ|`, exact `+s`-shift DFT eigenmodes, low-frequency dephasing
     `‖(S_1 - 1) *ᵥ e_k‖₂^2 ≤ (2π k / p)^2 ‖e_k‖₂^2`, and the `k₀ ≪ √p` (`~ (1/2) log_2 p`)
     dyadic phase-coherence bound.

5. **Part 5 — Master Capstone**: `coset_isometry_and_multiplier_shift_spectral_invariance_master`.
-/

@[expose] public section

namespace Collatz

namespace CosetIsometryAndMultiplierShiftSpectralInvariance

open FourierCosetRotationalSymmetryAndBinaryStepCancellation

/-! ## Part 1: Atomic Operator Factorization `P_p(a, s) = D_a * S_s * P_0` -/

/-- Real geometric dyadic step weight `2 ^ (L - v) / (2 ^ L - 1)` for `1 ≤ v ≤ L`. -/
noncomputable def geomWtR (L v : ℕ) : ℝ :=
  ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)

theorem sum_geomWtR {L : ℕ} (hL : 0 < L) :
    ∑ v ∈ Finset.Icc 1 L, geomWtR L v = 1 := by
  unfold geomWtR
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

/-- Real rank-1 uniform stationary projector `J = (1 / p) • 1 1^T` on `ZMod p`. -/
noncomputable def allOnesJ (p : ℕ) : Matrix (ZMod p) (ZMod p) ℝ :=
  (1 / (p : ℝ)) • Matrix.of (fun _ _ => 1)

/-- General real Syracuse Markov kernel `P_p(a, s)` for `(a x + s) / 2^v (mod p)`. -/
noncomputable def syrOp (p : ℕ) (a s : ZMod p) (L : ℕ) : Matrix (ZMod p) (ZMod p) ℝ :=
  Matrix.of fun x y =>
    ∑ v ∈ Finset.Icc 1 L,
      if (a * x + s) * (2 : ZMod p)⁻¹ ^ v = y then geomWtR L v else 0

/-- Centered Syracuse operator `C_p(a, s) = P_p(a, s) - J_p`. -/
noncomputable def syrCentOp (p : ℕ) (a s : ZMod p) (L : ℕ) : Matrix (ZMod p) (ZMod p) ℝ :=
  syrOp p a s L - allOnesJ p

/-- Pure dyadic scaling Markov kernel `(P_0)_{x, y} = ∑_{v=1}^L w_v [x · 2^{-v} = y]`. -/
noncomputable def dyadKernel (p L : ℕ) : Matrix (ZMod p) (ZMod p) ℝ :=
  Matrix.of fun x y =>
    ∑ v ∈ Finset.Icc 1 L, if x * (2 : ZMod p)⁻¹ ^ v = y then geomWtR L v else 0

/-- Centered pure dyadic kernel `C_0 = P_0 - J`. -/
noncomputable def dyadCentered (p L : ℕ) : Matrix (ZMod p) (ZMod p) ℝ :=
  dyadKernel p L - allOnesJ p

/-- Translation permutation `(S_s u)(x) = u(x + s)` on `ZMod p`. -/
def transPerm (p : ℕ) [NeZero p] (s : ZMod p) : Matrix (ZMod p) (ZMod p) ℝ :=
  Matrix.of fun x y => if x + s = y then 1 else 0

/-- Multiplier scaling permutation `(D_a u)(x) = u(a * x)` on `ZMod p`. -/
def mulPerm (p : ℕ) [NeZero p] (a : ZMod p) : Matrix (ZMod p) (ZMod p) ℝ :=
  Matrix.of fun x y => if a * x = y then 1 else 0

/-- Euclidean Gram matrix `G(M) = M^T * M`. -/
def gramMat {n : Type*} [Fintype n] (M : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.transpose M * M

theorem syrOp_nat_eq_syrModMatR (p a L : ℕ) :
    syrOp p (a : ZMod p) 1 L = syrModMatR p a L := rfl

theorem syrCentOp_nat_eq_syrCenteredR (p a L : ℕ) :
    syrCentOp p (a : ZMod p) 1 L = syrCenteredR p a L := rfl

@[simp] theorem mulPerm_one (p : ℕ) [NeZero p] : mulPerm p 1 = 1 := by
  ext x y
  by_cases h : x = y <;> simp [mulPerm, Matrix.one_apply, h]

theorem mulPerm_mul (p : ℕ) [NeZero p] (a b : ZMod p) :
    mulPerm p a * mulPerm p b = mulPerm p (b * a) := by
  ext x y
  simp only [mulPerm, Matrix.mul_apply, Matrix.of_apply]
  have h1 :
      (∑ z : ZMod p, (if a * x = z then (1 : ℝ) else 0) * (if b * z = y then 1 else 0)) =
        if b * (a * x) = y then 1 else 0 := by
    rw [Finset.sum_eq_single (a * x)]
    · simp
    · intro z _ hz; simp [hz.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [h1, mul_assoc]

theorem mulPerm_mul_comm (p : ℕ) [NeZero p] (a b : ZMod p) :
    mulPerm p a * mulPerm p b = mulPerm p (a * b) := by
  rw [mulPerm_mul, mul_comm a b]

private theorem val_unit_inv_mul (p : ℕ) [NeZero p] {a : ZMod p} (ha : IsUnit a) :
    ((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * a = 1 := by
  calc ((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * a
      = ((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * (ha.unit : ZMod p) := by rw [ha.unit_spec]
    _ = ((ha.unit⁻¹ * ha.unit : (ZMod p)ˣ) : ZMod p) := (Units.val_mul _ _).symm
    _ = 1 := by rw [inv_mul_cancel, Units.val_one]

private theorem mul_val_unit_inv (p : ℕ) [NeZero p] {a : ZMod p} (ha : IsUnit a) :
    a * ((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
  rw [mul_comm, val_unit_inv_mul p ha]

theorem mulPerm_transpose_of_unit (p : ℕ) [NeZero p] {a : ZMod p} (ha : IsUnit a) :
    Matrix.transpose (mulPerm p a) = mulPerm p (ha.unit⁻¹ : (ZMod p)ˣ) := by
  ext x y
  simp only [Matrix.transpose_apply, mulPerm, Matrix.of_apply]
  have hiff : a * y = x ↔ ((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * x = y := by
    have hmul1 : ((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * a = 1 := val_unit_inv_mul p ha
    have hmul2 : a * ((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := mul_val_unit_inv p ha
    constructor
    · intro h
      calc ((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * x
          = ((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * (a * y) := by rw [h]
        _ = (((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * a) * y := by ring
        _ = y := by rw [hmul1, one_mul]
    · intro h
      calc a * y = a * (((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * x) := by rw [h]
        _ = (a * ((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p)) * x := by ring
        _ = x := by rw [hmul2, one_mul]
  simp only [hiff]

/-- Orthogonality of invertible multiplier permutation `D_a^T * D_a = 1` and `D_a * D_a^T = 1`. -/
theorem mulPerm_orthogonal (p : ℕ) [NeZero p] {a : ZMod p} (ha : IsUnit a) :
    Matrix.transpose (mulPerm p a) * mulPerm p a = 1 ∧
      mulPerm p a * Matrix.transpose (mulPerm p a) = 1 := by
  rw [mulPerm_transpose_of_unit p ha]
  refine ⟨?_, ?_⟩
  · rw [mulPerm_mul_comm, val_unit_inv_mul p ha, mulPerm_one]
  · rw [mulPerm_mul_comm, mul_val_unit_inv p ha, mulPerm_one]

@[simp] theorem transPerm_zero (p : ℕ) [NeZero p] : transPerm p 0 = 1 := by
  ext x y
  by_cases h : x = y <;> simp [transPerm, Matrix.one_apply, h]

theorem transPerm_mul (p : ℕ) [NeZero p] (s t : ZMod p) :
    transPerm p s * transPerm p t = transPerm p (s + t) := by
  ext x y
  simp only [transPerm, Matrix.mul_apply, Matrix.of_apply]
  have h1 :
      (∑ z : ZMod p, (if x + s = z then (1 : ℝ) else 0) * (if z + t = y then 1 else 0)) =
        if x + s + t = y then 1 else 0 := by
    rw [Finset.sum_eq_single (x + s)]
    · simp
    · intro z _ hz; simp [hz.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [h1, add_assoc]

theorem transPerm_transpose (p : ℕ) [NeZero p] (s : ZMod p) :
    Matrix.transpose (transPerm p s) = transPerm p (-s) := by
  ext x y
  simp only [Matrix.transpose_apply, transPerm, Matrix.of_apply]
  have hiff : y + s = x ↔ x + -s = y := by
    constructor <;> intro h <;> rw [← h] <;> ring
  simp only [hiff]

/-- Orthogonality of translation permutation `S_s^T * S_s = 1` and `S_s * S_s^T = 1`. -/
theorem transPerm_orthogonal (p : ℕ) [NeZero p] (s : ZMod p) :
    Matrix.transpose (transPerm p s) * transPerm p s = 1 ∧
      transPerm p s * Matrix.transpose (transPerm p s) = 1 := by
  rw [transPerm_transpose]
  refine ⟨?_, ?_⟩
  · rw [transPerm_mul, neg_add_cancel, transPerm_zero]
  · rw [transPerm_mul, add_neg_cancel, transPerm_zero]

/-- **Exact Shift Conjugation `S_s = D_{s⁻¹} * S_1 * D_s`** for any unit `s : ZMod p`. -/
theorem transPerm_conj_eq_transPerm_one (p : ℕ) [NeZero p] {s : ZMod p} (hs : IsUnit s) :
    transPerm p s = mulPerm p (hs.unit⁻¹ : (ZMod p)ˣ) * transPerm p 1 * mulPerm p s := by
  have hs1 : ((hs.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * s = 1 := val_unit_inv_mul p hs
  have hs2 : s * ((hs.unit⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := mul_val_unit_inv p hs
  ext x y
  simp only [Matrix.mul_apply, mulPerm, transPerm, Matrix.of_apply]
  have hL :
      (∑ z : ZMod p,
        (∑ w : ZMod p,
          (if ((hs.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * x = w then (1 : ℝ) else 0) *
            (if w + 1 = z then 1 else 0)) *
          (if s * z = y then 1 else 0)) =
        if s * (((hs.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * x + 1) = y then 1 else 0 := by
    rw [Finset.sum_eq_single (((hs.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * x + 1)]
    · rw [Finset.sum_eq_single (((hs.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * x)]
      · simp
      · intro w _ hw; simp [hw.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro z _ hz
      have h0 :
          (∑ w : ZMod p,
            (if ((hs.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * x = w then (1 : ℝ) else 0) *
              (if w + 1 = z then 1 else 0)) = 0 := by
        rw [Finset.sum_eq_single (((hs.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * x)]
        · simp [hz.symm]
        · intro w _ hw; simp [hw.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [h0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hL]
  have harg : s * (((hs.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * x + 1) = x + s := by
    calc s * (((hs.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * x + 1)
        = (s * ((hs.unit⁻¹ : (ZMod p)ˣ) : ZMod p)) * x + s := by ring
      _ = x + s := by rw [hs2, one_mul]
  rw [harg]

/-- **Commutation Law `D_a * P_0 = P_0 * D_a`** unconditionally for all `a : ZMod p` and `L`. -/
theorem mulPerm_comm_dyadKernel (p : ℕ) [NeZero p] (a : ZMod p) (L : ℕ) :
    mulPerm p a * dyadKernel p L = dyadKernel p L * mulPerm p a := by
  ext x y
  simp only [Matrix.mul_apply, mulPerm, dyadKernel, Matrix.of_apply]
  have hL :
      (∑ z : ZMod p, (if a * x = z then (1 : ℝ) else 0) *
        ∑ v ∈ Finset.Icc 1 L, if z * (2 : ZMod p)⁻¹ ^ v = y then geomWtR L v else 0) =
        ∑ v ∈ Finset.Icc 1 L, if (a * x) * (2 : ZMod p)⁻¹ ^ v = y then geomWtR L v else 0 := by
    rw [Finset.sum_eq_single (a * x)]
    · simp
    · intro z _ hz; simp [hz.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hR :
      (∑ z : ZMod p,
        (∑ v ∈ Finset.Icc 1 L, if x * (2 : ZMod p)⁻¹ ^ v = z then geomWtR L v else 0) *
          (if a * z = y then 1 else 0)) =
        ∑ v ∈ Finset.Icc 1 L, if (a * x) * (2 : ZMod p)⁻¹ ^ v = y then geomWtR L v else 0 := by
    have hswap :
        (∑ z : ZMod p,
          (∑ v ∈ Finset.Icc 1 L, if x * (2 : ZMod p)⁻¹ ^ v = z then geomWtR L v else 0) *
            (if a * z = y then 1 else 0)) =
          ∑ v ∈ Finset.Icc 1 L, ∑ z : ZMod p,
            if x * (2 : ZMod p)⁻¹ ^ v = z then (if a * z = y then geomWtR L v else 0) else 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> simp
    rw [hswap]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single (x * (2 : ZMod p)⁻¹ ^ v)]
    · simp [mul_assoc]
    · intro z _ hz; simp [hz.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hL, hR]

theorem mulPerm_mul_allOnesJ (p : ℕ) [NeZero p] (a : ZMod p) :
    mulPerm p a * allOnesJ p = allOnesJ p := by
  ext x y
  simp only [Matrix.mul_apply, mulPerm, allOnesJ, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    mul_one]
  rw [Finset.sum_eq_single (a * x)]
  · simp
  · intro z _ hz; simp [hz.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem allOnesJ_mul_mulPerm (p : ℕ) [NeZero p] {a : ZMod p} (ha : IsUnit a) :
    allOnesJ p * mulPerm p a = allOnesJ p := by
  ext x y
  simp only [Matrix.mul_apply, mulPerm, allOnesJ, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    mul_one]
  have himg : ((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * a = 1 := val_unit_inv_mul p ha
  have himg2 : a * ((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := mul_val_unit_inv p ha
  rw [Finset.sum_eq_single (((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * y)]
  · have haeq : a * (((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * y) = y := by
      calc a * (((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * y)
          = (a * ((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p)) * y := by ring
        _ = y := by rw [himg2, one_mul]
    simp [haeq]
  · intro z _ hz
    have hne : a * z ≠ y := by
      intro heq
      apply hz
      calc z = (((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * a) * z := by rw [himg, one_mul]
        _ = ((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * (a * z) := by ring
        _ = ((ha.unit⁻¹ : (ZMod p)ˣ) : ZMod p) * y := by rw [heq]
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem transPerm_mul_allOnesJ (p : ℕ) [NeZero p] (s : ZMod p) :
    transPerm p s * allOnesJ p = allOnesJ p := by
  ext x y
  simp only [Matrix.mul_apply, transPerm, allOnesJ, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    mul_one]
  rw [Finset.sum_eq_single (x + s)]
  · simp
  · intro z _ hz; simp [hz.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem allOnesJ_mul_transPerm (p : ℕ) [NeZero p] (s : ZMod p) :
    allOnesJ p * transPerm p s = allOnesJ p := by
  ext x y
  simp only [Matrix.mul_apply, transPerm, allOnesJ, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    mul_one]
  rw [Finset.sum_eq_single (y - s)]
  · simp [sub_add_cancel]
  · intro z _ hz
    have hne : z + s ≠ y := fun h => hz (by rw [← h, add_sub_cancel_right])
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem allOnesJ_mul_allOnesJ (p : ℕ) [NeZero p] :
    allOnesJ p * allOnesJ p = allOnesJ p := by
  ext x y
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [Matrix.mul_apply, allOnesJ, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp [hp]

theorem allOnesJ_transpose (p : ℕ) : Matrix.transpose (allOnesJ p) = allOnesJ p := by
  ext x y
  simp [allOnesJ]

theorem mulPerm_comm_dyadCentered (p : ℕ) [NeZero p] {a : ZMod p} (ha : IsUnit a) (L : ℕ) :
    mulPerm p a * dyadCentered p L = dyadCentered p L * mulPerm p a := by
  unfold dyadCentered
  rw [Matrix.mul_sub, Matrix.sub_mul, mulPerm_comm_dyadKernel p a L,
    mulPerm_mul_allOnesJ p a, allOnesJ_mul_mulPerm p ha]

/-- **Exact Atomic Factorization `P_p(a, s) = D_a * S_s * P_0`** unconditionally for all `a, s`. -/
theorem syrOp_eq_mulPerm_mul_transPerm_mul_dyadKernel (p : ℕ) [NeZero p] (a s : ZMod p) (L : ℕ) :
    syrOp p a s L = mulPerm p a * transPerm p s * dyadKernel p L := by
  ext x y
  simp only [syrOp, Matrix.mul_apply, mulPerm, transPerm, dyadKernel, Matrix.of_apply]
  rw [Finset.sum_eq_single (a * x + s)]
  · rw [Finset.sum_eq_single (a * x)]
    · simp
    · intro w _ hw; simp [hw.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro z _ hz
    have h0 :
        (∑ w : ZMod p,
          (if a * x = w then (1 : ℝ) else 0) * (if w + s = z then 1 else 0)) = 0 := by
      rw [Finset.sum_eq_single (a * x)]
      · simp [hz.symm]
      · intro w _ hw; simp [hw.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [h0, zero_mul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Exact Centered Factorization `C_p(a, s) = D_a * S_s * C_0` (`[ET1]`)**. -/
theorem syrCentOp_eq_mulPerm_mul_transPerm_mul_dyadCentered (p : ℕ) [NeZero p]
    (a s : ZMod p) (L : ℕ) :
    syrCentOp p a s L = mulPerm p a * transPerm p s * dyadCentered p L := by
  unfold syrCentOp dyadCentered
  rw [Matrix.mul_sub, ← syrOp_eq_mulPerm_mul_transPerm_mul_dyadKernel,
    Matrix.mul_assoc, transPerm_mul_allOnesJ, mulPerm_mul_allOnesJ]

/-! ## Part 2: Universal `k = 1` & `k = 2` `(a, s)`-Invariance of Singular Spectrum (`[ET1]`) -/

/-- **Universal `k = 1` Gram Invariance (`[ET1]`)**:
for ALL `a, s : ZMod p` with `IsUnit a`, `C_p(a, s)^T C_p(a, s) = C_0^T C_0`, preserving all
single-step Euclidean norms unconditionally across multipliers and shifts. -/
theorem syrCentOp_gram_one_eq (p : ℕ) [NeZero p] {a : ZMod p} (ha : IsUnit a)
    (s : ZMod p) (L : ℕ) :
    gramMat (syrCentOp p a s L) = gramMat (dyadCentered p L) ∧
      (∀ v : ZMod p → ℝ,
        ∑ x : ZMod p, (Matrix.mulVec (syrCentOp p a s L) v x) ^ 2 =
          ∑ x : ZMod p, (Matrix.mulVec (dyadCentered p L) v x) ^ 2) := by
  have hU_orth :
      Matrix.transpose (mulPerm p a * transPerm p s) * (mulPerm p a * transPerm p s) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.transpose (mulPerm p a)),
      (mulPerm_orthogonal p ha).1, Matrix.one_mul, (transPerm_orthogonal p s).1]
  have hgram : gramMat (syrCentOp p a s L) = gramMat (dyadCentered p L) := by
    unfold gramMat
    rw [syrCentOp_eq_mulPerm_mul_transPerm_mul_dyadCentered, Matrix.transpose_mul,
      Matrix.mul_assoc (Matrix.transpose (dyadCentered p L)),
      ← Matrix.mul_assoc (Matrix.transpose (mulPerm p a * transPerm p s)),
      hU_orth, Matrix.one_mul]
  refine ⟨hgram, ?_⟩
  intro v
  have hquad : ∀ M : Matrix (ZMod p) (ZMod p) ℝ,
      (∑ x : ZMod p, (Matrix.mulVec M v x) ^ 2) =
        dotProduct v (Matrix.mulVec (gramMat M) v) := by
    intro M
    unfold gramMat dotProduct
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    have hex :
        (∑ x : ZMod p, (∑ y : ZMod p, M x y * v y) ^ 2) =
          ∑ x : ZMod p, ∑ y : ZMod p, ∑ z : ZMod p, (M x y * v y) * (M x z * v z) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    rw [hex, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by ring
  rw [hquad (syrCentOp p a s L), hquad (dyadCentered p L), hgram]

/-- **Universal `k = 2` Structural Factorization (`[ET1]`)**:
`C_p(a, s)^2 = U * (C_0 * S_1 * C_0) * D_s` where `U = D_a * S_s * D_a * D_{s⁻¹}` is orthogonal. -/
theorem syrCentOp_sq_factor (p : ℕ) [NeZero p] {a s : ZMod p}
    (ha : IsUnit a) (hs : IsUnit s) (L : ℕ) :
    let U := mulPerm p a * transPerm p s * mulPerm p a * mulPerm p (hs.unit⁻¹ : (ZMod p)ˣ)
    Matrix.transpose U * U = 1 ∧
      syrCentOp p a s L ^ 2 = U * (dyadCentered p L * transPerm p 1 * dyadCentered p L) * mulPerm p s := by
  let U := mulPerm p a * transPerm p s * mulPerm p a * mulPerm p (hs.unit⁻¹ : (ZMod p)ˣ)
  have huinv : IsUnit ((hs.unit⁻¹ : (ZMod p)ˣ) : ZMod p) := Units.isUnit _
  have hU_orth : Matrix.transpose U * U = 1 := by
    dsimp only [U]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.transpose (mulPerm p a)) (mulPerm p a),
      (mulPerm_orthogonal p ha).1, Matrix.one_mul]
    rw [← Matrix.mul_assoc (Matrix.transpose (transPerm p s)) (transPerm p s),
      (transPerm_orthogonal p s).1, Matrix.one_mul]
    rw [← Matrix.mul_assoc (Matrix.transpose (mulPerm p a)) (mulPerm p a),
      (mulPerm_orthogonal p ha).1, Matrix.one_mul]
    exact (mulPerm_orthogonal p huinv).1
  have hsq :
      syrCentOp p a s L ^ 2 =
        U * (dyadCentered p L * transPerm p 1 * dyadCentered p L) * mulPerm p s := by
    calc syrCentOp p a s L ^ 2
        = syrCentOp p a s L * syrCentOp p a s L := pow_two _
      _ = (mulPerm p a * transPerm p s * dyadCentered p L) *
            (mulPerm p a * transPerm p s * dyadCentered p L) := by
              rw [syrCentOp_eq_mulPerm_mul_transPerm_mul_dyadCentered]
      _ = mulPerm p a * transPerm p s * (dyadCentered p L * mulPerm p a) *
            transPerm p s * dyadCentered p L := by
              simp only [Matrix.mul_assoc]
      _ = mulPerm p a * transPerm p s * (mulPerm p a * dyadCentered p L) *
            (mulPerm p (hs.unit⁻¹ : (ZMod p)ˣ) * transPerm p 1 * mulPerm p s) *
              dyadCentered p L := by
              rw [← mulPerm_comm_dyadCentered p ha L, ← transPerm_conj_eq_transPerm_one p hs]
      _ = mulPerm p a * transPerm p s * mulPerm p a *
            (dyadCentered p L * mulPerm p (hs.unit⁻¹ : (ZMod p)ˣ)) *
              transPerm p 1 * (mulPerm p s * dyadCentered p L) := by
              simp only [Matrix.mul_assoc]
      _ = mulPerm p a * transPerm p s * mulPerm p a *
            (mulPerm p (hs.unit⁻¹ : (ZMod p)ˣ) * dyadCentered p L) *
              transPerm p 1 * (dyadCentered p L * mulPerm p s) := by
              rw [← mulPerm_comm_dyadCentered p huinv L, mulPerm_comm_dyadCentered p hs L]
      _ = U * (dyadCentered p L * transPerm p 1 * dyadCentered p L) * mulPerm p s := by
              dsimp only [U]; simp only [Matrix.mul_assoc]
  exact ⟨hU_orth, hsq⟩

/-- **Universal `k = 2` `(a, s)`-Invariance of Gram Spectrum (`[ET1]`)**:
for ALL `a, s : ZMod p` with `IsUnit a` and `IsUnit s`:
1. `gramMat (C_p(a, s)^2) = D_s^T * gramMat (C_p(1, 1)^2) * D_s`,
2. When `s = 1`, `gramMat (C_p(a, 1)^2) = gramMat (C_p(1, 1)^2)` identically,
3. `charpoly (gramMat (C_p(a, s)^2)) = charpoly (gramMat (C_p(1, 1)^2))` (identical singular values!),
4. `trace ((gramMat (C_p(a, s)^2)) ^ m) = trace ((gramMat (C_p(1, 1)^2)) ^ m)` for all `m`. -/
theorem syrCentOp_gram_two_invariant (p : ℕ) [NeZero p] {a s : ZMod p}
    (ha : IsUnit a) (hs : IsUnit s) (L : ℕ) :
    gramMat (syrCentOp p a s L ^ 2) =
      Matrix.transpose (mulPerm p s) * gramMat (syrCentOp p 1 1 L ^ 2) * mulPerm p s ∧
      gramMat (syrCentOp p a 1 L ^ 2) = gramMat (syrCentOp p 1 1 L ^ 2) ∧
      (gramMat (syrCentOp p a s L ^ 2)).charpoly = (gramMat (syrCentOp p 1 1 L ^ 2)).charpoly ∧
      (∀ m : ℕ,
        Matrix.trace (gramMat (syrCentOp p a s L ^ 2) ^ m) =
          Matrix.trace (gramMat (syrCentOp p 1 1 L ^ 2) ^ m)) := by
  have hcore : ∀ (b t : ZMod p) (hb : IsUnit b) (ht : IsUnit t),
      gramMat (syrCentOp p b t L ^ 2) =
        Matrix.transpose (mulPerm p t) *
          gramMat (dyadCentered p L * transPerm p 1 * dyadCentered p L) * mulPerm p t := by
    intro b t hb ht
    obtain ⟨hU, hsq⟩ := syrCentOp_sq_factor p hb ht L
    let U := mulPerm p b * transPerm p t * mulPerm p b * mulPerm p (ht.unit⁻¹ : (ZMod p)ˣ)
    let M0 := dyadCentered p L * transPerm p 1 * dyadCentered p L
    have hU' : Matrix.transpose U * U = 1 := hU
    have hsq' : syrCentOp p b t L ^ 2 = U * M0 * mulPerm p t := hsq
    unfold gramMat
    rw [hsq', Matrix.transpose_mul, Matrix.transpose_mul]
    calc
      Matrix.transpose (mulPerm p t) * (Matrix.transpose M0 * Matrix.transpose U) *
          (U * M0 * mulPerm p t)
          = Matrix.transpose (mulPerm p t) *
              (Matrix.transpose M0 * ((Matrix.transpose U * U) * M0)) * mulPerm p t := by
                simp only [Matrix.mul_assoc]
      _ = Matrix.transpose (mulPerm p t) * (Matrix.transpose M0 * M0) * mulPerm p t := by
            rw [hU', Matrix.one_mul]
  have h_as := hcore a s ha hs
  have h_11 := hcore 1 1 isUnit_one isUnit_one
  simp only [mulPerm_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at h_11
  have hconj :
      gramMat (syrCentOp p a s L ^ 2) =
        Matrix.transpose (mulPerm p s) * gramMat (syrCentOp p 1 1 L ^ 2) * mulPerm p s := by
    rw [h_as, h_11]
  have hs1 : gramMat (syrCentOp p a 1 L ^ 2) = gramMat (syrCentOp p 1 1 L ^ 2) := by
    rw [hcore a 1 ha isUnit_one, h_11]
    simp [mulPerm_one, Matrix.transpose_one]
  have hDs := mulPerm_orthogonal p hs
  have hcp := charpoly_conj (Matrix.transpose (mulPerm p s)) (gramMat (syrCentOp p 1 1 L ^ 2))
    (mulPerm p s) hDs.1 hDs.2
  rw [← hconj] at hcp
  have htr : ∀ m : ℕ,
      Matrix.trace (gramMat (syrCentOp p a s L ^ 2) ^ m) =
        Matrix.trace (gramMat (syrCentOp p 1 1 L ^ 2) ^ m) := by
    have hpow : ∀ m : ℕ,
        gramMat (syrCentOp p a s L ^ 2) ^ m =
          Matrix.transpose (mulPerm p s) * (gramMat (syrCentOp p 1 1 L ^ 2) ^ m) * mulPerm p s := by
      intro m
      induction m with
      | zero => simp [hDs.1]
      | succ m ih =>
        rw [pow_succ _ m, ih, hconj]
        calc
          (Matrix.transpose (mulPerm p s) * gramMat (syrCentOp p 1 1 L ^ 2) ^ m * mulPerm p s) *
              (Matrix.transpose (mulPerm p s) * gramMat (syrCentOp p 1 1 L ^ 2) * mulPerm p s)
              = Matrix.transpose (mulPerm p s) * gramMat (syrCentOp p 1 1 L ^ 2) ^ m *
                  (mulPerm p s * Matrix.transpose (mulPerm p s)) *
                  gramMat (syrCentOp p 1 1 L ^ 2) * mulPerm p s := by
                    simp only [Matrix.mul_assoc]
          _ = Matrix.transpose (mulPerm p s) * (gramMat (syrCentOp p 1 1 L ^ 2) ^ m *
                gramMat (syrCentOp p 1 1 L ^ 2)) * mulPerm p s := by
                  rw [hDs.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Matrix.transpose (mulPerm p s) * gramMat (syrCentOp p 1 1 L ^ 2) ^ (m + 1) *
                mulPerm p s := by
                  rw [pow_succ _ m]
    intro m
    rw [hpow m, Matrix.trace_mul_comm (Matrix.transpose (mulPerm p s) * _) (mulPerm p s),
      ← Matrix.mul_assoc, hDs.2, Matrix.one_mul]
  exact ⟨hconj, hs1, hcp, htr⟩

/-! ### Exact `p = 5` & `p = 7` `k = 2` Invariance and `k = 4` Symmetry-Breaking (`[ET1]`) -/

private theorem real_mat_pow_scaled {n : Type*} [Fintype n] [DecidableEq n]
    (d : ℝ) (hd : d ≠ 0) (A : Matrix n n ℤ) (k : ℕ) :
    (Matrix.of fun i j => (A i j : ℝ) / d) ^ k =
      Matrix.of fun i j => ((A ^ k) i j : ℝ) / d ^ k := by
  induction k with
  | zero =>
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have hnum :
        (∑ r : n, ((A ^ k) i r : ℝ) / d ^ k * ((A r j : ℝ) / d)) =
          ((∑ r : n, ((A ^ k) i r * A r j : ℤ) : ℝ)) / (d ^ k * d) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast
      have hdk : d ^ k ≠ 0 := pow_ne_zero k hd
      field_simp [hdk, hd]
    rw [hnum]
    push_cast
    rfl

private theorem real_gram_trace_scaled {n : Type*} [Fintype n] [DecidableEq n]
    (d : ℝ) (hd : d ≠ 0) (M : Matrix n n ℤ) :
    Matrix.trace (gramMat (Matrix.of fun i j => (M i j : ℝ) / d)) =
      ((∑ i : n, ∑ j : n, M i j * M i j : ℤ) : ℝ) / d ^ 2 := by
  unfold gramMat Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp [hd]

private def syrIntMat (p L c : ℕ) (a s inv2 : ZMod p) : Matrix (ZMod p) (ZMod p) ℤ :=
  Matrix.of fun x y =>
    ((∑ v ∈ Finset.Icc 1 L,
      if (a * x + s) * inv2 ^ v = y then (2 ^ (L - v) : ℕ) else 0 : ℕ) : ℤ) - c

private theorem syrCentOp_eq_scaled_of_intMat (p L c : ℕ) [NeZero p] (a s inv2 : ZMod p)
    (M : Matrix (ZMod p) (ZMod p) ℤ) (h2 : (2 : ZMod p)⁻¹ = inv2)
    (hc : 2 ^ L - 1 = c * p) (hL : 0 < L)
    (hM : syrIntMat p L c a s inv2 = M) :
    syrCentOp p a s L = Matrix.of fun i j : ZMod p => (M i j : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) := by
  ext i j
  have h1lt : 1 < 2 ^ L := Nat.one_lt_pow (by omega) (by norm_num)
  have hd_ne : ((2 ^ L - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 ^ L - 1 ≠ 0)
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hcp : ((2 ^ L - 1 : ℕ) : ℝ) = (c : ℝ) * (p : ℝ) := by exact_mod_cast hc
  have hME := congrArg (fun N => N i j) hM
  simp only [syrIntMat, Matrix.of_apply] at hME
  simp only [syrCentOp, syrOp, allOnesJ, geomWtR, Matrix.sub_apply, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul, mul_one, h2]
  rw [← hME]
  have hsum :
      (∑ v ∈ Finset.Icc 1 L,
        if (a * i + s) * inv2 ^ v = j then ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) else 0) =
        (((∑ v ∈ Finset.Icc 1 L,
          if (a * i + s) * inv2 ^ v = j then (2 ^ (L - v) : ℕ) else 0 : ℕ) : ℝ)) /
          ((2 ^ L - 1 : ℕ) : ℝ) := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [hsum]
  push_cast
  field_simp [hd_ne, hp_ne]
  rw [hcp]
  ring

private theorem zmod_two_inv_eq {p : ℕ} [NeZero p] (h2 : Nat.Coprime 2 p) (inv2 : ZMod p)
    (hm : (2 : ZMod p) * inv2 = 1) : (2 : ZMod p)⁻¹ = inv2 := by
  have hu : IsUnit (2 : ZMod p) := by
    simpa using (ZMod.isUnit_iff_coprime 2 p).mpr h2
  have him := ZMod.inv_mul_of_unit (2 : ZMod p) hu
  calc (2 : ZMod p)⁻¹ = (2 : ZMod p)⁻¹ * ((2 : ZMod p) * inv2) := by rw [hm, mul_one]
    _ = ((2 : ZMod p)⁻¹ * (2 : ZMod p)) * inv2 := by ring
    _ = inv2 := by rw [him, one_mul]

private def c5_11_m1 : Matrix (ZMod 5) (ZMod 5) ℤ :=
  ![![-3, -2, -1, 5, 1],
    ![-3, 5, -2, 1, -1],
    ![-3, -1, 1, -2, 5],
    ![-3, 1, 5, -1, -2],
    ![12, -3, -3, -3, -3]]

private def c5_11_m2 : Matrix (ZMod 5) (ZMod 5) ℤ :=
  ![![15, -1, 28, -23, -19],
    ![-15, 37, -1, -4, -17],
    ![75, -17, -19, -31, -8],
    ![-30, 11, 7, -17, 29],
    ![-45, -30, -15, 75, 15]]

private def c5_31_m1 : Matrix (ZMod 5) (ZMod 5) ℤ :=
  ![![-3, -2, -1, 5, 1],
    ![-3, 1, 5, -1, -2],
    ![-3, 5, -2, 1, -1],
    ![12, -3, -3, -3, -3],
    ![-3, -1, 1, -2, 5]]

private def c5_31_m2 : Matrix (ZMod 5) (ZMod 5) ℤ :=
  ![![75, -17, -19, -31, -8],
    ![-15, 37, -1, -4, -17],
    ![15, -1, 28, -23, -19],
    ![-45, -30, -15, 75, 15],
    ![-30, 11, 7, -17, 29]]

private def c7_11_m1 : Matrix (ZMod 7) (ZMod 7) ℤ :=
  ![![-1, 0, 1, -1, 3, -1, -1],
    ![-1, 3, 0, -1, 1, -1, -1],
    ![-1, -1, -1, 0, -1, 3, 1],
    ![-1, 1, 3, -1, 0, -1, -1],
    ![-1, -1, -1, 1, -1, 0, 3],
    ![-1, -1, -1, 3, -1, 1, 0],
    ![6, -1, -1, -1, -1, -1, -1]]

private def c7_11_m2 : Matrix (ZMod 7) (ZMod 7) ℤ :=
  ![![-7, -3, -6, 3, -5, 5, 13],
    ![-7, 9, -3, -2, 1, -1, 3],
    ![7, -5, -3, 9, -6, 1, -3],
    ![-7, 1, -5, -1, -3, 10, 5],
    ![21, -3, 1, -3, -5, -5, -6],
    ![0, 1, 9, 1, -3, -3, -5],
    ![-7, 0, 7, -7, 21, -7, -7]]

private def c7_31_m1 : Matrix (ZMod 7) (ZMod 7) ℤ :=
  ![![-1, 0, 1, -1, 3, -1, -1],
    ![-1, 1, 3, -1, 0, -1, -1],
    ![6, -1, -1, -1, -1, -1, -1],
    ![-1, -1, -1, 0, -1, 3, 1],
    ![-1, -1, -1, 3, -1, 1, 0],
    ![-1, 3, 0, -1, 1, -1, -1],
    ![-1, -1, -1, 1, -1, 0, 3]]

private def c7_31_m2 : Matrix (ZMod 7) (ZMod 7) ℤ :=
  ![![7, -5, -3, 9, -6, 1, -3],
    ![21, -3, 1, -3, -5, -5, -6],
    ![-7, 0, 7, -7, 21, -7, -7],
    ![-7, 9, -3, -2, 1, -1, 3],
    ![-7, 1, -5, -1, -3, 10, 5],
    ![0, 1, 9, 1, -3, -3, -5],
    ![-7, -3, -6, 3, -5, 5, 13]]

private def c7_51_m1 : Matrix (ZMod 7) (ZMod 7) ℤ :=
  ![![-1, 0, 1, -1, 3, -1, -1],
    ![-1, -1, -1, 3, -1, 1, 0],
    ![-1, 1, 3, -1, 0, -1, -1],
    ![-1, 3, 0, -1, 1, -1, -1],
    ![6, -1, -1, -1, -1, -1, -1],
    ![-1, -1, -1, 1, -1, 0, 3],
    ![-1, -1, -1, 0, -1, 3, 1]]

private def c7_51_m2 : Matrix (ZMod 7) (ZMod 7) ℤ :=
  ![![21, -3, 1, -3, -5, -5, -6],
    ![-7, 9, -3, -2, 1, -1, 3],
    ![0, 1, 9, 1, -3, -3, -5],
    ![7, -5, -3, 9, -6, 1, -3],
    ![-7, 0, 7, -7, 21, -7, -7],
    ![-7, 1, -5, -1, -3, 10, 5],
    ![-7, -3, -6, 3, -5, 5, 13]]

private theorem c5_11_sq_eq : c5_11_m1 ^ 2 = c5_11_m2 := by
  rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem c5_31_sq_eq : c5_31_m1 ^ 2 = c5_31_m2 := by
  rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem c7_11_sq_eq : c7_11_m1 ^ 2 = c7_11_m2 := by
  rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem c7_31_sq_eq : c7_31_m1 ^ 2 = c7_31_m2 := by
  rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem c7_51_sq_eq : c7_51_m1 ^ 2 = c7_51_m2 := by
  rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem frob_c5_11_m2 :
    ∑ i : ZMod 5, ∑ j : ZMod 5, c5_11_m2 i j * c5_11_m2 i j = 22300 := by decide

private theorem frob_c5_11_m4 :
    ∑ i : ZMod 5, ∑ j : ZMod 5, (c5_11_m2 ^ 2) i j * (c5_11_m2 ^ 2) i j = 88280500 := by
  have h1 : ∀ i j : ZMod 5, (c5_11_m2 ^ 2) i j = ∑ r : ZMod 5, c5_11_m2 i r * c5_11_m2 r j := by
    intro i j; rw [pow_two]; rfl
  simp_rw [h1]
  decide

private theorem frob_c5_31_m4 :
    ∑ i : ZMod 5, ∑ j : ZMod 5, (c5_31_m2 ^ 2) i j * (c5_31_m2 ^ 2) i j = 222140500 := by
  have h1 : ∀ i j : ZMod 5, (c5_31_m2 ^ 2) i j = ∑ r : ZMod 5, c5_31_m2 i r * c5_31_m2 r j := by
    intro i j; rw [pow_two]; rfl
  simp_rw [h1]
  decide

private theorem frob_c7_11_m2 :
    ∑ i : ZMod 7, ∑ j : ZMod 7, c7_11_m2 i j * c7_11_m2 i j = 2254 := by decide

private theorem frob_c7_31_m2 :
    ∑ i : ZMod 7, ∑ j : ZMod 7, c7_31_m2 i j * c7_31_m2 i j = 2254 := by decide

private theorem frob_c7_51_m2 :
    ∑ i : ZMod 7, ∑ j : ZMod 7, c7_51_m2 i j * c7_51_m2 i j = 2254 := by decide

private theorem frob_c7_31_m4 :
    ∑ i : ZMod 7, ∑ j : ZMod 7, (c7_31_m2 ^ 2) i j * (c7_31_m2 ^ 2) i j = 447958 := by
  have h1 : ∀ i j : ZMod 7, (c7_31_m2 ^ 2) i j = ∑ r : ZMod 7, c7_31_m2 i r * c7_31_m2 r j := by
    intro i j; rw [pow_two]; rfl
  simp_rw [h1]
  decide

private theorem frob_c7_51_m4 :
    ∑ i : ZMod 7, ∑ j : ZMod 7, (c7_51_m2 ^ 2) i j * (c7_51_m2 ^ 2) i j = 1726662 := by
  have h1 : ∀ i j : ZMod 7, (c7_51_m2 ^ 2) i j = ∑ r : ZMod 7, c7_51_m2 i r * c7_51_m2 r j := by
    intro i j; rw [pow_two]; rfl
  simp_rw [h1]
  decide

private theorem zmod5_inv2 : (2 : ZMod 5)⁻¹ = 3 :=
  zmod_two_inv_eq (by decide) 3 (by decide)

private theorem zmod7_inv2 : (2 : ZMod 7)⁻¹ = 4 :=
  zmod_two_inv_eq (by decide) 4 (by decide)

private theorem syrCentOp_5_11_eq :
    syrCentOp 5 1 1 4 = Matrix.of fun i j : ZMod 5 => (c5_11_m1 i j : ℝ) / ((2 ^ 4 - 1 : ℕ) : ℝ) := by
  refine syrCentOp_eq_scaled_of_intMat 5 4 3 1 1 3 c5_11_m1 zmod5_inv2 (by decide) (by omega) ?_
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem syrCentOp_5_31_eq :
    syrCentOp 5 3 1 4 = Matrix.of fun i j : ZMod 5 => (c5_31_m1 i j : ℝ) / ((2 ^ 4 - 1 : ℕ) : ℝ) := by
  refine syrCentOp_eq_scaled_of_intMat 5 4 3 3 1 3 c5_31_m1 zmod5_inv2 (by decide) (by omega) ?_
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem syrCentOp_7_11_eq :
    syrCentOp 7 1 1 3 = Matrix.of fun i j : ZMod 7 => (c7_11_m1 i j : ℝ) / ((2 ^ 3 - 1 : ℕ) : ℝ) := by
  refine syrCentOp_eq_scaled_of_intMat 7 3 1 1 1 4 c7_11_m1 zmod7_inv2 (by decide) (by omega) ?_
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem syrCentOp_7_31_eq :
    syrCentOp 7 3 1 3 = Matrix.of fun i j : ZMod 7 => (c7_31_m1 i j : ℝ) / ((2 ^ 3 - 1 : ℕ) : ℝ) := by
  refine syrCentOp_eq_scaled_of_intMat 7 3 1 3 1 4 c7_31_m1 zmod7_inv2 (by decide) (by omega) ?_
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem syrCentOp_7_51_eq :
    syrCentOp 7 5 1 3 = Matrix.of fun i j : ZMod 7 => (c7_51_m1 i j : ℝ) / ((2 ^ 3 - 1 : ℕ) : ℝ) := by
  refine syrCentOp_eq_scaled_of_intMat 7 3 1 5 1 4 c7_51_m1 zmod7_inv2 (by decide) (by omega) ?_
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- **Exact `p = 5` & `p = 7` `k = 2` Gram Trace Invariance + `k = 4` Symmetry-Breaking (`[ET1]`)**:
- On `p = 5` (`L = 4`), `Tr(G_2(a, s)) = 892 / 2025` for all `5 ∤ a s`, whereas
  `Tr(G_4(1, 1)) = 706244 / 20503125 ≠ 1777124 / 20503125 = Tr(G_4(3, 1))`.
- On `p = 7` (`L = 3`), `Tr(G_2(a, s)) = 46 / 49` for all `7 ∤ a s` (including `1x+1`, `3x+1`, `5x+1`),
  whereas `Tr(G_4(3, 1)) = 447958 / 5764801 ≠ 1726662 / 5764801 = Tr(G_4(5, 1))`. -/
theorem syrCentOp_p5_p7_gram2_invariant_and_gram4_split :
    (∀ {a s : ZMod 5}, IsUnit a → IsUnit s →
      Matrix.trace (gramMat (syrCentOp 5 a s 4 ^ 2)) = (892 / 2025 : ℝ)) ∧
    Matrix.trace (gramMat (syrCentOp 5 1 1 4 ^ 4)) = (706244 / 20503125 : ℝ) ∧
    Matrix.trace (gramMat (syrCentOp 5 3 1 4 ^ 4)) = (1777124 / 20503125 : ℝ) ∧
    Matrix.trace (gramMat (syrCentOp 5 1 1 4 ^ 4)) ≠
      Matrix.trace (gramMat (syrCentOp 5 3 1 4 ^ 4)) ∧
    (∀ {a s : ZMod 7}, IsUnit a → IsUnit s →
      Matrix.trace (gramMat (syrCentOp 7 a s 3 ^ 2)) = (46 / 49 : ℝ)) ∧
    Matrix.trace (gramMat (syrCentOp 7 3 1 3 ^ 4)) = (447958 / 5764801 : ℝ) ∧
    Matrix.trace (gramMat (syrCentOp 7 5 1 3 ^ 4)) = (1726662 / 5764801 : ℝ) ∧
    Matrix.trace (gramMat (syrCentOp 7 3 1 3 ^ 4)) ≠
      Matrix.trace (gramMat (syrCentOp 7 5 1 3 ^ 4)) := by
  have hd5 : ((2 ^ 4 - 1 : ℕ) : ℝ) ≠ 0 := by norm_num
  have hd7 : ((2 ^ 3 - 1 : ℕ) : ℝ) ≠ 0 := by norm_num
  have h5_11_2 : syrCentOp 5 1 1 4 ^ 2 =
      Matrix.of fun i j : ZMod 5 => (c5_11_m2 i j : ℝ) / ((2 ^ 4 - 1 : ℕ) : ℝ) ^ 2 := by
    rw [syrCentOp_5_11_eq, real_mat_pow_scaled ((2 ^ 4 - 1 : ℕ) : ℝ) hd5 c5_11_m1 2, c5_11_sq_eq]
  have h5_tr2_11 : Matrix.trace (gramMat (syrCentOp 5 1 1 4 ^ 2)) = (892 / 2025 : ℝ) := by
    rw [h5_11_2, real_gram_trace_scaled (((2 ^ 4 - 1 : ℕ) : ℝ) ^ 2) (pow_ne_zero 2 hd5), frob_c5_11_m2]
    norm_num
  have h5_all2 : ∀ {a s : ZMod 5}, IsUnit a → IsUnit s →
      Matrix.trace (gramMat (syrCentOp 5 a s 4 ^ 2)) = (892 / 2025 : ℝ) := by
    intro a s ha hs
    have hi := (syrCentOp_gram_two_invariant 5 ha hs 4).2.2.2 1
    simpa [pow_one, h5_tr2_11] using hi
  have h5_tr4_11 : Matrix.trace (gramMat (syrCentOp 5 1 1 4 ^ 4)) = (706244 / 20503125 : ℝ) := by
    have hp4 : c5_11_m1 ^ 4 = c5_11_m2 ^ 2 := by
      rw [← c5_11_sq_eq, ← pow_mul]
    have h4 : syrCentOp 5 1 1 4 ^ 4 =
        Matrix.of fun i j : ZMod 5 => ((c5_11_m2 ^ 2) i j : ℝ) / ((2 ^ 4 - 1 : ℕ) : ℝ) ^ 4 := by
      rw [syrCentOp_5_11_eq, real_mat_pow_scaled ((2 ^ 4 - 1 : ℕ) : ℝ) hd5 c5_11_m1 4, hp4]
    rw [h4, real_gram_trace_scaled (((2 ^ 4 - 1 : ℕ) : ℝ) ^ 4) (pow_ne_zero 4 hd5), frob_c5_11_m4]
    norm_num
  have h5_tr4_31 : Matrix.trace (gramMat (syrCentOp 5 3 1 4 ^ 4)) = (1777124 / 20503125 : ℝ) := by
    have hp4 : c5_31_m1 ^ 4 = c5_31_m2 ^ 2 := by
      rw [← c5_31_sq_eq, ← pow_mul]
    have h4 : syrCentOp 5 3 1 4 ^ 4 =
        Matrix.of fun i j : ZMod 5 => ((c5_31_m2 ^ 2) i j : ℝ) / ((2 ^ 4 - 1 : ℕ) : ℝ) ^ 4 := by
      rw [syrCentOp_5_31_eq, real_mat_pow_scaled ((2 ^ 4 - 1 : ℕ) : ℝ) hd5 c5_31_m1 4, hp4]
    rw [h4, real_gram_trace_scaled (((2 ^ 4 - 1 : ℕ) : ℝ) ^ 4) (pow_ne_zero 4 hd5), frob_c5_31_m4]
    norm_num
  have h7_11_2 : syrCentOp 7 1 1 3 ^ 2 =
      Matrix.of fun i j : ZMod 7 => (c7_11_m2 i j : ℝ) / ((2 ^ 3 - 1 : ℕ) : ℝ) ^ 2 := by
    rw [syrCentOp_7_11_eq, real_mat_pow_scaled ((2 ^ 3 - 1 : ℕ) : ℝ) hd7 c7_11_m1 2, c7_11_sq_eq]
  have h7_tr2_11 : Matrix.trace (gramMat (syrCentOp 7 1 1 3 ^ 2)) = (46 / 49 : ℝ) := by
    rw [h7_11_2, real_gram_trace_scaled (((2 ^ 3 - 1 : ℕ) : ℝ) ^ 2) (pow_ne_zero 2 hd7), frob_c7_11_m2]
    norm_num
  have h7_all2 : ∀ {a s : ZMod 7}, IsUnit a → IsUnit s →
      Matrix.trace (gramMat (syrCentOp 7 a s 3 ^ 2)) = (46 / 49 : ℝ) := by
    intro a s ha hs
    have hi := (syrCentOp_gram_two_invariant 7 ha hs 3).2.2.2 1
    simpa [pow_one, h7_tr2_11] using hi
  have h7_tr4_31 : Matrix.trace (gramMat (syrCentOp 7 3 1 3 ^ 4)) = (447958 / 5764801 : ℝ) := by
    have hp4 : c7_31_m1 ^ 4 = c7_31_m2 ^ 2 := by
      rw [← c7_31_sq_eq, ← pow_mul]
    have h4 : syrCentOp 7 3 1 3 ^ 4 =
        Matrix.of fun i j : ZMod 7 => ((c7_31_m2 ^ 2) i j : ℝ) / ((2 ^ 3 - 1 : ℕ) : ℝ) ^ 4 := by
      rw [syrCentOp_7_31_eq, real_mat_pow_scaled ((2 ^ 3 - 1 : ℕ) : ℝ) hd7 c7_31_m1 4, hp4]
    rw [h4, real_gram_trace_scaled (((2 ^ 3 - 1 : ℕ) : ℝ) ^ 4) (pow_ne_zero 4 hd7), frob_c7_31_m4]
    norm_num
  have h7_tr4_51 : Matrix.trace (gramMat (syrCentOp 7 5 1 3 ^ 4)) = (1726662 / 5764801 : ℝ) := by
    have hp4 : c7_51_m1 ^ 4 = c7_51_m2 ^ 2 := by
      rw [← c7_51_sq_eq, ← pow_mul]
    have h4 : syrCentOp 7 5 1 3 ^ 4 =
        Matrix.of fun i j : ZMod 7 => ((c7_51_m2 ^ 2) i j : ℝ) / ((2 ^ 3 - 1 : ℕ) : ℝ) ^ 4 := by
      rw [syrCentOp_7_51_eq, real_mat_pow_scaled ((2 ^ 3 - 1 : ℕ) : ℝ) hd7 c7_51_m1 4, hp4]
    rw [h4, real_gram_trace_scaled (((2 ^ 3 - 1 : ℕ) : ℝ) ^ 4) (pow_ne_zero 4 hd7), frob_c7_51_m4]
    norm_num
  refine ⟨h5_all2, h5_tr4_11, h5_tr4_31, ?_, h7_all2, h7_tr4_31, h7_tr4_51, ?_⟩
  · rw [h5_tr4_11, h5_tr4_31]; norm_num
  · rw [h7_tr4_31, h7_tr4_51]; norm_num

/-- Explicit `k = 2` Gram `charpoly` and trace equality across `1x+1`, `3x+1`, `5x+1` on `p = 5, 7`. -/
theorem syrCentOp_p5_p7_charpoly_invariant :
    ((gramMat (syrCentOp 5 1 1 4 ^ 2)).charpoly =
      (gramMat (syrCentOp 5 3 1 4 ^ 2)).charpoly) ∧
    ((gramMat (syrCentOp 7 1 1 3 ^ 2)).charpoly =
      (gramMat (syrCentOp 7 3 1 3 ^ 2)).charpoly) ∧
    ((gramMat (syrCentOp 7 3 1 3 ^ 2)).charpoly =
      (gramMat (syrCentOp 7 5 1 3 ^ 2)).charpoly) := by
  have h5_3 : IsUnit (3 : ZMod 5) := by simpa using (ZMod.isUnit_iff_coprime 3 5).mpr (by decide)
  have h7_3 : IsUnit (3 : ZMod 7) := by simpa using (ZMod.isUnit_iff_coprime 3 7).mpr (by decide)
  have h7_5 : IsUnit (5 : ZMod 7) := by simpa using (ZMod.isUnit_iff_coprime 5 7).mpr (by decide)
  have c53 := (syrCentOp_gram_two_invariant 5 h5_3 isUnit_one 4).2.2.1
  have c73 := (syrCentOp_gram_two_invariant 7 h7_3 isUnit_one 3).2.2.1
  have c75 := (syrCentOp_gram_two_invariant 7 h7_5 isUnit_one 3).2.2.1
  exact ⟨c53.symm, c73.symm, c73.trans c75.symm⟩

/-! ## Part 3: Exact `V_{coset} ∩ 1^⊥` Unit-Singular Isometry & `[𝔽_p^× : ⟨2⟩]` Dimension (`[ES1]`) -/

/-- A function `u : ZMod p → ℝ` is `⟨2⟩`-coset constant iff `u (2 * x) = u x` everywhere. -/
def CosetConstant (p : ℕ) (u : ZMod p → ℝ) : Prop :=
  ∀ x : ZMod p, u (2 * x) = u x

theorem cosetConstant_pow {p : ℕ} {u : ZMod p → ℝ} (hu : CosetConstant p u)
    (x : ZMod p) (v : ℕ) : u ((2 : ZMod p) ^ v * x) = u x := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ', mul_assoc, hu, ih]

theorem cosetConstant_inv_pow {p : ℕ} [NeZero p] (h2 : Nat.Coprime 2 p)
    {u : ZMod p → ℝ} (hu : CosetConstant p u) (x : ZMod p) (v : ℕ) :
    u (x * (2 : ZMod p)⁻¹ ^ v) = u x := by
  have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr h2
  have hmul : (2 : ZMod p) ^ v * (x * (2 : ZMod p)⁻¹ ^ v) = x := by
    have h2mul : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu2
    calc (2 : ZMod p) ^ v * (x * (2 : ZMod p)⁻¹ ^ v)
        = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ v * x := by rw [mul_pow]; ring
      _ = x := by rw [h2mul, one_pow, one_mul]
  calc u (x * (2 : ZMod p)⁻¹ ^ v)
      = u ((2 : ZMod p) ^ v * (x * (2 : ZMod p)⁻¹ ^ v)) := (cosetConstant_pow hu _ v).symm
    _ = u x := by rw [hmul]

/-- **Pure Dyadic Identity on `V_{coset}`**: `P_0 *ᵥ u = u` for every `u ∈ V_{coset}`. -/
theorem dyadKernel_mulVec_of_cosetConstant (p : ℕ) [NeZero p] (hL : 0 < L)
    (h2 : Nat.Coprime 2 p) {u : ZMod p → ℝ} (hu : CosetConstant p u) :
    Matrix.mulVec (dyadKernel p L) u = u := by
  ext x
  simp only [Matrix.mulVec, dotProduct, dyadKernel, Matrix.of_apply]
  have hswap :
      (∑ y : ZMod p, (∑ v ∈ Finset.Icc 1 L, if x * (2 : ZMod p)⁻¹ ^ v = y then geomWtR L v else 0) * u y) =
        ∑ v ∈ Finset.Icc 1 L, ∑ y : ZMod p,
          if x * (2 : ZMod p)⁻¹ ^ v = y then geomWtR L v * u y else 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  rw [hswap]
  have hterm : ∀ v ∈ Finset.Icc 1 L,
      (∑ y : ZMod p, if x * (2 : ZMod p)⁻¹ ^ v = y then geomWtR L v * u y else 0) =
        geomWtR L v * u x := by
    intro v _
    rw [Finset.sum_eq_single (x * (2 : ZMod p)⁻¹ ^ v)]
    · simp [cosetConstant_inv_pow h2 hu x v]
    · intro y _ hy; simp [hy.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_geomWtR hL, one_mul]

/-- **Exact `V_{coset} ∩ 1^⊥` Unit-Singular Isometry Theorem (`[ES1]`)**:
for every `u ∈ V_{coset} ∩ 1^⊥` (`CosetConstant p u ∧ ∑ x, u x = 0`):
1. `C_p(a, s) *ᵥ u = (D_a * S_s) *ᵥ u = fun x => u (a * x + s)`,
2. Whenever `IsUnit a`, `∑ x, (C_p(a, s) *ᵥ u x)^2 = ∑ x, (u x)^2` (isometric!),
3. Whenever `IsUnit a`, `gramMat (C_p(a, s)) *ᵥ u = u` (exact `1`-eigenvector of `C_p^T C_p`!). -/
theorem syrCentOp_mulVec_of_cosetConstant_orth (p : ℕ) [NeZero p] {a : ZMod p}
    (s : ZMod p) {L : ℕ} (hL : 0 < L) (h2 : Nat.Coprime 2 p)
    {u : ZMod p → ℝ} (hu : CosetConstant p u) (horth : ∑ x : ZMod p, u x = 0) :
    Matrix.mulVec (syrCentOp p a s L) u = (fun x => u (a * x + s)) ∧
      (IsUnit a →
        (∑ x : ZMod p, (Matrix.mulVec (syrCentOp p a s L) u x) ^ 2 = ∑ x : ZMod p, (u x) ^ 2) ∧
          Matrix.mulVec (gramMat (syrCentOp p a s L)) u = u) := by
  have hC0 : Matrix.mulVec (dyadCentered p L) u = u := by
    unfold dyadCentered
    rw [Matrix.sub_mulVec, dyadKernel_mulVec_of_cosetConstant p hL h2 hu]
    have hJ : Matrix.mulVec (allOnesJ p) u = 0 := by
      ext x
      simp [allOnesJ, Matrix.mulVec, dotProduct, ← Finset.mul_sum, horth]
    rw [hJ, sub_zero]
  have hmul : Matrix.mulVec (syrCentOp p a s L) u = fun x => u (a * x + s) := by
    rw [syrCentOp_eq_mulPerm_mul_transPerm_mul_dyadCentered, ← Matrix.mulVec_mulVec, hC0]
    ext x
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, mulPerm, transPerm, Matrix.of_apply]
    rw [Finset.sum_eq_single (a * x + s)]
    · rw [Finset.sum_eq_single (a * x)]
      · simp
      · intro w _ hw; simp [hw.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro z _ hz
      have h0 :
          (∑ w : ZMod p, (if a * x = w then (1 : ℝ) else 0) * (if w + s = z then 1 else 0)) = 0 := by
        rw [Finset.sum_eq_single (a * x)]
        · simp [hz.symm]
        · intro w _ hw; simp [hw.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [h0, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  refine ⟨hmul, fun ha => ?_⟩
  have hnorm :
      (∑ x : ZMod p, (Matrix.mulVec (syrCentOp p a s L) u x) ^ 2) = ∑ x : ZMod p, (u x) ^ 2 := by
    rw [hmul]
    let ua := ha.unit
    have hbij : Function.Bijective (fun x : ZMod p => a * x + s) := by
      refine Function.bijective_iff_has_inverse.mpr
        ⟨fun y => ((ua⁻¹ : (ZMod p)ˣ) : ZMod p) * (y - s), ?_, ?_⟩
      · intro x
        have him : ((ua⁻¹ : (ZMod p)ˣ) : ZMod p) * a = 1 := val_unit_inv_mul p ha
        calc ((ua⁻¹ : (ZMod p)ˣ) : ZMod p) * (a * x + s - s)
            = (((ua⁻¹ : (ZMod p)ˣ) : ZMod p) * a) * x := by ring
          _ = x := by rw [him, one_mul]
      · intro y
        have him : a * ((ua⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := mul_val_unit_inv p ha
        calc a * (((ua⁻¹ : (ZMod p)ˣ) : ZMod p) * (y - s)) + s
            = (a * ((ua⁻¹ : (ZMod p)ˣ) : ZMod p)) * (y - s) + s := by ring
          _ = y := by rw [him, one_mul, sub_add_cancel]
    exact Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)
  have heig : Matrix.mulVec (gramMat (syrCentOp p a s L)) u = u := by
    rw [(syrCentOp_gram_one_eq p ha s L).1]
    unfold gramMat
    rw [← Matrix.mulVec_mulVec, hC0]
    ext x
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hrow1 : ∀ y : ZMod p, ∑ z : ZMod p, dyadCentered p L z y = 0 := by
      intro y
      unfold dyadCentered
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib]
      have hKcol : ∑ z : ZMod p, dyadKernel p L z y = 1 := by
        unfold dyadKernel
        simp only [Matrix.of_apply]
        rw [Finset.sum_comm]
        have hcol : ∀ v ∈ Finset.Icc 1 L,
            (∑ z : ZMod p, if z * (2 : ZMod p)⁻¹ ^ v = y then geomWtR L v else 0) = geomWtR L v := by
          intro v _
          have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr h2
          have hu2v : IsUnit ((2 : ZMod p) ^ v) := hu2.pow v
          have h2inv : (2 : ZMod p)⁻¹ ^ v * (2 : ZMod p) ^ v = 1 := by
            rw [← mul_pow, ZMod.inv_mul_of_unit _ hu2, one_pow]
          rw [Finset.sum_eq_single (y * (2 : ZMod p) ^ v)]
          · have hmul : (y * (2 : ZMod p) ^ v) * (2 : ZMod p)⁻¹ ^ v = y := by
              calc (y * (2 : ZMod p) ^ v) * (2 : ZMod p)⁻¹ ^ v
                  = y * ((2 : ZMod p)⁻¹ ^ v * (2 : ZMod p) ^ v) := by ring
                _ = y := by rw [h2inv, mul_one]
            simp [hmul]
          · intro z _ hz
            have hne : z * (2 : ZMod p)⁻¹ ^ v ≠ y := by
              intro heq
              apply hz
              calc z = z * ((2 : ZMod p)⁻¹ ^ v * (2 : ZMod p) ^ v) := by rw [h2inv, mul_one]
                _ = (z * (2 : ZMod p)⁻¹ ^ v) * (2 : ZMod p) ^ v := by ring
                _ = y * (2 : ZMod p) ^ v := by rw [heq]
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [Finset.sum_congr rfl hcol, sum_geomWtR hL]
      have hJcol : ∑ z : ZMod p, allOnesJ p z y = 1 := by
        have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
        simp only [allOnesJ, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
          Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        exact mul_one_div_cancel hp
      rw [hKcol, hJcol, sub_self]
    have hC0_col : ∑ z : ZMod p, dyadCentered p L z x * u z = u x := by
      have hswap :
          (∑ z : ZMod p, dyadCentered p L z x * u z) =
            ∑ z : ZMod p, (dyadKernel p L z x - 1 / (p : ℝ)) * u z := by
        simp [dyadCentered, allOnesJ]
      have hK_x : ∑ z : ZMod p, dyadKernel p L z x * u z = u x := by
        unfold dyadKernel
        simp only [Matrix.of_apply]
        have hswapK :
            (∑ z : ZMod p,
              (∑ v ∈ Finset.Icc 1 L, if z * (2 : ZMod p)⁻¹ ^ v = x then geomWtR L v else 0) * u z) =
              ∑ v ∈ Finset.Icc 1 L, ∑ z : ZMod p,
                if z * (2 : ZMod p)⁻¹ ^ v = x then geomWtR L v * u z else 0 := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => ?_
          split_ifs <;> simp
        rw [hswapK]
        have htermK : ∀ v ∈ Finset.Icc 1 L,
            (∑ z : ZMod p, if z * (2 : ZMod p)⁻¹ ^ v = x then geomWtR L v * u z else 0) =
              geomWtR L v * u x := by
          intro v _
          have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr h2
          have h2inv : (2 : ZMod p)⁻¹ ^ v * (2 : ZMod p) ^ v = 1 := by
            rw [← mul_pow, ZMod.inv_mul_of_unit _ hu2, one_pow]
          rw [Finset.sum_eq_single (x * (2 : ZMod p) ^ v)]
          · have hmul : (x * (2 : ZMod p) ^ v) * (2 : ZMod p)⁻¹ ^ v = x := by
              calc (x * (2 : ZMod p) ^ v) * (2 : ZMod p)⁻¹ ^ v
                  = x * ((2 : ZMod p)⁻¹ ^ v * (2 : ZMod p) ^ v) := by ring
                _ = x := by rw [h2inv, mul_one]
            simp only [hmul, ↓reduceIte]
            rw [mul_comm x ((2 : ZMod p) ^ v), cosetConstant_pow hu x v]
          · intro z _ hz
            have hne : z * (2 : ZMod p)⁻¹ ^ v ≠ x := by
              intro heq
              apply hz
              calc z = z * ((2 : ZMod p)⁻¹ ^ v * (2 : ZMod p) ^ v) := by rw [h2inv, mul_one]
                _ = (z * (2 : ZMod p)⁻¹ ^ v) * (2 : ZMod p) ^ v := by ring
                _ = x * (2 : ZMod p) ^ v := by rw [heq]
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [Finset.sum_congr rfl htermK, ← Finset.sum_mul, sum_geomWtR hL, one_mul]
      calc ∑ z : ZMod p, dyadCentered p L z x * u z
          = ∑ z : ZMod p, (dyadKernel p L z x * u z - allOnesJ p z x * u z) := by
              refine Finset.sum_congr rfl fun z _ => by simp [dyadCentered, sub_mul]
        _ = (∑ z : ZMod p, dyadKernel p L z x * u z) - ∑ z : ZMod p, (1 / (p : ℝ)) * u z := by
              rw [Finset.sum_sub_distrib]
              refine congrArg (_ - ·) (Finset.sum_congr rfl fun z _ => by simp [allOnesJ])
        _ = u x - (1 / (p : ℝ)) * ∑ z : ZMod p, u z := by rw [hK_x, ← Finset.mul_sum]
        _ = u x := by rw [horth, mul_zero, sub_zero]
    exact hC0_col
  exact ⟨hnorm, heig⟩

/-! ### Exact Dimension `dim(V_{coset} ∩ 1^⊥) = [𝔽_p^× : ⟨2⟩] = (p - 1) / ord_p(2)` -/

/-- Multiplicative subgroup `⟨2⟩ ≤ (ZMod p)ˣ`. -/
noncomputable def twoPowSubgroup (p : ℕ) [Fact p.Prime] (h2 : Nat.Coprime 2 p) :
    Subgroup (ZMod p)ˣ :=
  Subgroup.zpowers ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit

/-- Quotient index `d = [(ZMod p)ˣ : ⟨2⟩] = (p - 1) / ord_p(2)`. -/
noncomputable def cosetIndex (p : ℕ) [Fact p.Prime] (h2 : Nat.Coprime 2 p) : ℕ :=
  (twoPowSubgroup p h2).index

theorem cosetIndex_eq_quotient_and_div (p : ℕ) [Fact p.Prime] (h2 : Nat.Coprime 2 p) :
    let u2 := ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit
    cosetIndex p h2 = Nat.card ((ZMod p)ˣ ⧸ twoPowSubgroup p h2) ∧
      cosetIndex p h2 * orderOf u2 = p - 1 ∧
      cosetIndex p h2 = (p - 1) / orderOf u2 := by
  let u2 := ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit
  have hlag := Subgroup.index_mul_card (twoPowSubgroup p h2)
  have hH : Nat.card ↥(twoPowSubgroup p h2) = orderOf u2 := Nat.card_zpowers u2
  have hG : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient p, Nat.totient_prime Fact.out]
  have hmul : cosetIndex p h2 * orderOf u2 = p - 1 := by
    change (twoPowSubgroup p h2).index * orderOf u2 = p - 1
    rw [← hH, ← hG]
    exact hlag
  have hpos : 0 < orderOf u2 := orderOf_pos u2
  have hdiv : cosetIndex p h2 = (p - 1) / orderOf u2 := by
    rw [← hmul, Nat.mul_div_cancel _ hpos]
  exact ⟨Subgroup.index_eq_card (twoPowSubgroup p h2), hmul, hdiv⟩

/-- Submodule `V_{coset} ∩ 1^⊥ ⊆ (ZMod p → ℝ)`. -/
def cosetOrthSubmodule (p : ℕ) [NeZero p] : Submodule ℝ (ZMod p → ℝ) where
  carrier := {u | CosetConstant p u ∧ ∑ x : ZMod p, u x = 0}
  zero_mem' := ⟨fun _ => rfl, by simp⟩
  add_mem' := by
    intro u v hu hv
    refine ⟨fun x => ?_, ?_⟩
    · simp only [Pi.add_apply, hu.1 x, hv.1 x]
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hu.2, hv.2, add_zero]
  smul_mem' := by
    intro c u hu
    refine ⟨fun x => ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hu.1 x]
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu.2, mul_zero]

section CosetBasis

open Classical in
/-- Coset membership predicate `x ≠ 0 ∧ [x] = c` in `(ZMod p)ˣ ⧸ ⟨2⟩`. -/
noncomputable def inCosetPred (p : ℕ) [Fact p.Prime] (h2 : Nat.Coprime 2 p)
    (c : (ZMod p)ˣ ⧸ twoPowSubgroup p h2) (x : ZMod p) : Prop :=
  ∃ hx : x ≠ 0, QuotientGroup.mk (Ne.isUnit hx).unit = c

open Classical in
/-- Explicit basis vector `b_c ∈ V_{coset} ∩ 1^⊥` indexed by `c : (ZMod p)ˣ ⧸ ⟨2⟩`. -/
noncomputable def cosetBasisFun (p : ℕ) [Fact p.Prime] (h2 : Nat.Coprime 2 p)
    (c : (ZMod p)ˣ ⧸ twoPowSubgroup p h2) (x : ZMod p) : ℝ :=
  let ord := orderOf ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit
  if c = 1 then
    if x = 0 then (ord : ℝ)
    else if inCosetPred p h2 1 x then -1 else 0
  else
    if inCosetPred p h2 c x then 1
    else if inCosetPred p h2 1 x then -1 else 0

private theorem val_u2_eq {p : ℕ} (h2 : Nat.Coprime 2 p) :
    (((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit : ZMod p) = 2 := by
  rw [IsUnit.unit_spec, Nat.cast_ofNat]

open Classical in
private theorem inCosetPred_two_mul {p : ℕ} [Fact p.Prime] (h2 : Nat.Coprime 2 p)
    (c : (ZMod p)ˣ ⧸ twoPowSubgroup p h2) (x : ZMod p) :
    inCosetPred p h2 c (2 * x) ↔ inCosetPred p h2 c x := by
  let u2 := ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit
  have hu2_val : (u2 : ZMod p) = 2 := val_u2_eq h2
  have h2ne : (2 : ZMod p) ≠ 0 := by rw [← hu2_val]; exact u2.ne_zero
  constructor
  · rintro ⟨h2x, hmk⟩
    have hx : x ≠ 0 := fun h0 => h2x (by rw [h0, mul_zero])
    refine ⟨hx, ?_⟩
    rw [← hmk]
    apply QuotientGroup.eq.mpr
    have heq : (Ne.isUnit h2x).unit = u2 * (Ne.isUnit hx).unit := by
      apply Units.ext
      rw [Units.val_mul, hu2_val, IsUnit.unit_spec, IsUnit.unit_spec]
    have hcalc :
        ((Ne.isUnit hx).unit)⁻¹ * (Ne.isUnit h2x).unit = u2 := by
      rw [heq]
      calc ((Ne.isUnit hx).unit)⁻¹ * (u2 * (Ne.isUnit hx).unit)
          = ((Ne.isUnit hx).unit⁻¹ * (Ne.isUnit hx).unit) * u2 := by
              rw [mul_comm u2 _, ← mul_assoc]
        _ = u2 := by rw [inv_mul_cancel, one_mul]
    rw [hcalc]
    exact Subgroup.mem_zpowers u2
  · rintro ⟨hx, hmk⟩
    have h2x : 2 * x ≠ 0 := mul_ne_zero h2ne hx
    refine ⟨h2x, ?_⟩
    rw [← hmk]
    apply QuotientGroup.eq.mpr
    have heq : (Ne.isUnit h2x).unit = u2 * (Ne.isUnit hx).unit := by
      apply Units.ext
      rw [Units.val_mul, hu2_val, IsUnit.unit_spec, IsUnit.unit_spec]
    have hcalc :
        ((Ne.isUnit h2x).unit)⁻¹ * (Ne.isUnit hx).unit = u2⁻¹ := by
      rw [heq, mul_inv_rev]
      calc ((Ne.isUnit hx).unit)⁻¹ * u2⁻¹ * (Ne.isUnit hx).unit
          = ((Ne.isUnit hx).unit⁻¹ * (Ne.isUnit hx).unit) * u2⁻¹ := by
              rw [mul_assoc, mul_comm u2⁻¹ _, ← mul_assoc]
        _ = u2⁻¹ := by rw [inv_mul_cancel, one_mul]
    rw [hcalc]
    exact inv_mem (Subgroup.mem_zpowers u2)

open Classical in
theorem inCosetPred_filter_card {p : ℕ} [Fact p.Prime] (h2 : Nat.Coprime 2 p)
    (c : (ZMod p)ˣ ⧸ twoPowSubgroup p h2) :
    (Finset.univ.filter (inCosetPred p h2 c)).card =
      orderOf ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit := by
  let u2 := ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit
  rcases QuotientGroup.mk_surjective c with ⟨g, rfl⟩
  let H := twoPowSubgroup p h2
  have hbij : (Finset.univ.filter (inCosetPred p h2 (QuotientGroup.mk g))).card = Fintype.card H := by
    refine Finset.card_bij'
      (fun x hx =>
        let hx0 : x ≠ 0 := (Finset.mem_filter.mp hx).2.elim fun h _ => h
        have hrel : g⁻¹ * (Ne.isUnit hx0).unit ∈ H := by
          have hmk : QuotientGroup.mk (Ne.isUnit hx0).unit = QuotientGroup.mk g :=
            (Finset.mem_filter.mp hx).2.elim fun _ hmk => hmk
          exact QuotientGroup.eq.mp hmk.symm
        ⟨g⁻¹ * (Ne.isUnit hx0).unit, hrel⟩)
      (fun h _ => ((g * h.1 : (ZMod p)ˣ) : ZMod p)) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro h _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (g * h.1).ne_zero, ?_⟩
      apply QuotientGroup.eq.mpr
      have hu_eq : (Ne.isUnit (g * h.1).ne_zero).unit = g * h.1 := by
        apply Units.ext; rw [IsUnit.unit_spec]
      have hcalc : (Ne.isUnit (g * h.1).ne_zero).unit⁻¹ * g = h.1⁻¹ := by
        rw [hu_eq, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      rw [hcalc]
      exact inv_mem h.2
    · intro x hx
      let hx0 : x ≠ 0 := (Finset.mem_filter.mp hx).2.elim fun h _ => h
      calc ((g * (g⁻¹ * (Ne.isUnit hx0).unit) : (ZMod p)ˣ) : ZMod p)
          = ((Ne.isUnit hx0).unit : ZMod p) := by rw [mul_inv_cancel_left]
        _ = x := IsUnit.unit_spec _
    · intro h _
      apply Subtype.ext
      have hu_eq : (Ne.isUnit (g * h.1).ne_zero).unit = g * h.1 := by
        apply Units.ext; rw [IsUnit.unit_spec]
      simp only [hu_eq, inv_mul_cancel_left]
  rw [hbij, ← Nat.card_eq_fintype_card]
  exact Nat.card_zpowers u2

open Classical in
theorem inCosetPred_unique {p : ℕ} [Fact p.Prime] (h2 : Nat.Coprime 2 p)
    {c₁ c₂ : (ZMod p)ˣ ⧸ twoPowSubgroup p h2} {x : ZMod p}
    (h1 : inCosetPred p h2 c₁ x) (h2p : inCosetPred p h2 c₂ x) : c₁ = c₂ := by
  obtain ⟨hx1, hmk1⟩ := h1
  obtain ⟨hx2, hmk2⟩ := h2p
  rw [← hmk1, ← hmk2]

open Classical in
theorem cosetBasisFun_mem (p : ℕ) [Fact p.Prime] [NeZero p] (h2 : Nat.Coprime 2 p)
    (c : (ZMod p)ˣ ⧸ twoPowSubgroup p h2) :
    cosetBasisFun p h2 c ∈ cosetOrthSubmodule p := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold cosetBasisFun
    have h0 : 2 * x = 0 ↔ x = 0 := by
      let u2 := ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit
      have hu2_val : (u2 : ZMod p) = 2 := val_u2_eq h2
      have h2ne : (2 : ZMod p) ≠ 0 := by rw [← hu2_val]; exact u2.ne_zero
      simp [mul_eq_zero, h2ne]
    simp only [h0, inCosetPred_two_mul]
  · unfold cosetBasisFun
    by_cases hc : c = 1
    · subst hc
      simp only [↓reduceIte]
      have hsplit :
          (∑ x : ZMod p,
            if x = 0 then (orderOf ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit : ℝ)
            else if inCosetPred p h2 1 x then -1 else 0) =
            (∑ x : ZMod p, if x = 0 then
              (orderOf ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit : ℝ) else 0) +
              ∑ x : ZMod p, if inCosetPred p h2 1 x then (-1 : ℝ) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx0 : x = 0
        · subst hx0
          have hnot : ¬inCosetPred p h2 1 0 := fun ⟨h, _⟩ => h rfl
          simp [hnot]
        · by_cases h1 : inCosetPred p h2 1 x <;> simp [hx0, h1]
      rw [hsplit]
      have hfst :
          (∑ x : ZMod p, if x = 0 then
            (orderOf ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit : ℝ) else 0) =
            (orderOf ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit : ℝ) := by simp
      have hsnd :
          (∑ x : ZMod p, if inCosetPred p h2 1 x then (-1 : ℝ) else 0) =
            -((orderOf ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit : ℝ)) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          inCosetPred_filter_card]
        ring
      rw [hfst, hsnd, add_neg_cancel]
    · simp only [hc, ↓reduceIte]
      have hsplit :
          (∑ x : ZMod p, if inCosetPred p h2 c x then (1 : ℝ)
            else if inCosetPred p h2 1 x then -1 else 0) =
            (∑ x : ZMod p, if inCosetPred p h2 c x then (1 : ℝ) else 0) +
              ∑ x : ZMod p, if inCosetPred p h2 1 x then (-1 : ℝ) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hcx : inCosetPred p h2 c x
        · have hnot1 : ¬inCosetPred p h2 1 x := fun h1 => hc (inCosetPred_unique h2 hcx h1)
          simp [hcx, hnot1]
        · by_cases h1x : inCosetPred p h2 1 x <;> simp [hcx, h1x]
      rw [hsplit]
      have h1c : (∑ x : ZMod p, if inCosetPred p h2 c x then (1 : ℝ) else 0) =
          (orderOf ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          inCosetPred_filter_card, mul_one]
      have h11 : (∑ x : ZMod p, if inCosetPred p h2 1 x then (-1 : ℝ) else 0) =
          -((orderOf ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit : ℝ)) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          inCosetPred_filter_card]
        ring
      rw [h1c, h11, add_neg_cancel]

open Classical in
theorem cosetConstant_eq_on_coset {p : ℕ} [Fact p.Prime] (h2 : Nat.Coprime 2 p)
    {f : ZMod p → ℝ} (hf : CosetConstant p f) {c : (ZMod p)ˣ ⧸ twoPowSubgroup p h2}
    {x y : ZMod p} (hx : inCosetPred p h2 c x) (hy : inCosetPred p h2 c y) : f x = f y := by
  obtain ⟨hx0, hmkx⟩ := hx
  obtain ⟨hy0, hmky⟩ := hy
  have hrel : (Ne.isUnit hx0).unit⁻¹ * (Ne.isUnit hy0).unit ∈ twoPowSubgroup p h2 :=
    QuotientGroup.eq.mp (hmkx.trans hmky.symm)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hrel
  let u2 := ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit
  have hu2v : (u2 : ZMod p) = 2 := val_u2_eq h2
  have hinv2 : (2 : ZMod p)⁻¹ * 2 = 1 := by
    rw [← hu2v]
    exact ZMod.inv_mul_of_unit _ u2.isUnit
  have hf_inv : ∀ z : ZMod p, f (2⁻¹ * z) = f z := by
    intro z
    calc f (2⁻¹ * z)
        = f (2 * (2⁻¹ * z)) := (hf (2⁻¹ * z)).symm
      _ = f ((2⁻¹ * 2) * z) := by ring_nf
      _ = f z := by rw [hinv2, one_mul]
  have hzpow : ∀ (m : ℤ) (z : ZMod p), f (((u2 ^ m : (ZMod p)ˣ) : ZMod p) * z) = f z := by
    intro m
    induction m using Int.induction_on with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [zpow_add, zpow_one, Units.val_mul, hu2v, mul_comm _ 2, mul_assoc, hf, ih]
    | pred k ih =>
      intro z
      have hu2inv : ((u2⁻¹ : (ZMod p)ˣ) : ZMod p) = 2⁻¹ := by
        have h1 : (2 : ZMod p) * ((u2⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
          rw [← hu2v, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        calc ((u2⁻¹ : (ZMod p)ˣ) : ZMod p)
            = ((2 : ZMod p)⁻¹ * 2) * ((u2⁻¹ : (ZMod p)ˣ) : ZMod p) := by rw [hinv2, one_mul]
          _ = (2 : ZMod p)⁻¹ * ((2 : ZMod p) * ((u2⁻¹ : (ZMod p)ˣ) : ZMod p)) := by ring
          _ = 2⁻¹ := by rw [h1, mul_one]
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, hu2inv, mul_comm _ 2⁻¹,
        mul_assoc, hf_inv, ih]
  have hy_eq : y = ((u2 ^ n : (ZMod p)ˣ) : ZMod p) * x := by
    calc y = ((Ne.isUnit hy0).unit : ZMod p) := (IsUnit.unit_spec _).symm
      _ = (((Ne.isUnit hx0).unit * ((Ne.isUnit hx0).unit⁻¹ * (Ne.isUnit hy0).unit) : (ZMod p)ˣ) :
            ZMod p) := by rw [mul_inv_cancel_left]
      _ = (((Ne.isUnit hx0).unit * (u2 ^ n) : (ZMod p)ˣ) : ZMod p) := by rw [hn]
      _ = ((u2 ^ n : (ZMod p)ˣ) : ZMod p) * x := by
            rw [Units.val_mul, IsUnit.unit_spec, mul_comm]
  rw [hy_eq, hzpow]

open Classical in
/-- Explicit `Module.Basis ((ZMod p)ˣ ⧸ ⟨2⟩) ℝ (cosetOrthSubmodule p)` (`[ES1]`). -/
noncomputable def cosetOrthBasis (p : ℕ) [Fact p.Prime] [NeZero p] (h2 : Nat.Coprime 2 p) :
    Module.Basis ((ZMod p)ˣ ⧸ twoPowSubgroup p h2) ℝ (cosetOrthSubmodule p) := by
  let b : ((ZMod p)ˣ ⧸ twoPowSubgroup p h2) → cosetOrthSubmodule p :=
    fun c => ⟨cosetBasisFun p h2 c, cosetBasisFun_mem p h2 c⟩
  have hord_pos : 0 < orderOf ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit := orderOf_pos _
  have hord_ne : (orderOf ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit : ℝ) ≠ 0 := by positivity
  refine Module.Basis.mk (v := b) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro g hg c
    have hpt : ∀ x : ZMod p,
        ∑ c' : (ZMod p)ˣ ⧸ twoPowSubgroup p h2, g c' * cosetBasisFun p h2 c' x = 0 := by
      intro x
      have h0 := congrArg (fun u : cosetOrthSubmodule p => (u : ZMod p → ℝ) x) hg
      have hsum :
          ((∑ c' : (ZMod p)ˣ ⧸ twoPowSubgroup p h2, g c' • b c' : cosetOrthSubmodule p) :
              ZMod p → ℝ) x =
            ∑ c' : (ZMod p)ˣ ⧸ twoPowSubgroup p h2, g c' * cosetBasisFun p h2 c' x := by
        change (Submodule.subtype (cosetOrthSubmodule p)
          (∑ c' : (ZMod p)ˣ ⧸ twoPowSubgroup p h2, g c' • b c')) x = _
        rw [map_sum (Submodule.subtype (cosetOrthSubmodule p))]
        simp only [Finset.sum_apply, Submodule.coe_subtype, SetLike.val_smul, Pi.smul_apply,
          smul_eq_mul, b]
      rwa [hsum] at h0
    have hg1 : g 1 = 0 := by
      have h0 := hpt 0
      have hval : ∀ c' : (ZMod p)ˣ ⧸ twoPowSubgroup p h2,
          cosetBasisFun p h2 c' 0 =
            if c' = 1 then (orderOf ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit : ℝ) else 0 := by
        intro c'
        unfold cosetBasisFun
        by_cases hc' : c' = 1
        · simp [hc']
        · have hnotc : ¬inCosetPred p h2 c' 0 := fun ⟨h, _⟩ => h rfl
          have hnot1 : ¬inCosetPred p h2 1 0 := fun ⟨h, _⟩ => h rfl
          simp [hc', hnotc, hnot1]
      simp_rw [hval] at h0
      rw [Finset.sum_eq_single 1] at h0
      · simp only [↓reduceIte] at h0
        exact (mul_eq_zero.mp h0).resolve_right hord_ne
      · intro c' _ hc'; simp [hc']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    by_cases hc1 : c = 1
    · subst hc1; exact hg1
    · obtain ⟨rep, hrep⟩ := QuotientGroup.mk_surjective c
      have hprep := hpt (rep : ZMod p)
      have hin : inCosetPred p h2 c (rep : ZMod p) := by
        refine ⟨rep.ne_zero, ?_⟩
        have hueq : (Ne.isUnit rep.ne_zero).unit = rep := by
          apply Units.ext; rw [IsUnit.unit_spec]
        rw [hueq, hrep]
      rw [Finset.sum_eq_single c] at hprep
      · have hbc : cosetBasisFun p h2 c (rep : ZMod p) = 1 := by
          unfold cosetBasisFun
          simp [hc1, hin]
        rw [hbc, mul_one] at hprep
        exact hprep
      · intro c' _ hc'
        by_cases hc'1 : c' = 1
        · subst hc'1; rw [hg1, zero_mul]
        · have hnotc' : ¬inCosetPred p h2 c' (rep : ZMod p) :=
            fun h => hc' (inCosetPred_unique h2 h hin)
          have hnot1 : ¬inCosetPred p h2 1 (rep : ZMod p) :=
            fun h => hc1 (inCosetPred_unique h2 hin h)
          unfold cosetBasisFun
          simp [hc'1, hnotc', hnot1]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro u _
    let coeff : (ZMod p)ˣ ⧸ twoPowSubgroup p h2 → ℝ := fun c =>
      if c = 1 then (u : ZMod p → ℝ) 0 / (orderOf ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit : ℝ)
      else (u : ZMod p → ℝ) ((Quotient.out c : (ZMod p)ˣ) : ZMod p)
    let diff : cosetOrthSubmodule p :=
      u - ∑ c : (ZMod p)ˣ ⧸ twoPowSubgroup p h2, coeff c • b c
    have hdiff_coe : ∀ z : ZMod p, (diff : ZMod p → ℝ) z = (u : ZMod p → ℝ) z -
        ∑ c' : (ZMod p)ˣ ⧸ twoPowSubgroup p h2, coeff c' * cosetBasisFun p h2 c' z := by
      intro z
      dsimp only [diff]
      rw [AddSubgroupClass.coe_sub, Pi.sub_apply]
      congr 1
      change (Submodule.subtype (cosetOrthSubmodule p)
        (∑ c' : (ZMod p)ˣ ⧸ twoPowSubgroup p h2, coeff c' • b c')) z = _
      rw [map_sum (Submodule.subtype (cosetOrthSubmodule p))]
      simp only [Finset.sum_apply, Submodule.coe_subtype, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul, b]
    have hdiff_mem : ∀ c : (ZMod p)ˣ ⧸ twoPowSubgroup p h2,
        c ≠ 1 → ∀ x : ZMod p, inCosetPred p h2 c x → (diff : ZMod p → ℝ) x = 0 := by
      intro c hc x hx
      have hx0 : x ≠ 0 := hx.1
      have hsum_val :
          (∑ c' : (ZMod p)ˣ ⧸ twoPowSubgroup p h2, coeff c' * cosetBasisFun p h2 c' x) =
            coeff c := by
        rw [Finset.sum_eq_single c]
        · have hbc : cosetBasisFun p h2 c x = 1 := by
            unfold cosetBasisFun
            simp [hc, hx]
          rw [hbc, mul_one]
        · intro c' _ hc'
          have hbc' : cosetBasisFun p h2 c' x = 0 := by
            unfold cosetBasisFun
            have hnot1 : ¬inCosetPred p h2 1 x := fun h1 => hc (inCosetPred_unique h2 hx h1)
            by_cases hc'1 : c' = 1
            · simp [hc'1, hx0, hnot1]
            · have hnotc' : ¬inCosetPred p h2 c' x := fun h => hc' (inCosetPred_unique h2 h hx)
              simp [hc'1, hnotc', hnot1]
          rw [hbc', mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hout : inCosetPred p h2 c ((Quotient.out c : (ZMod p)ˣ) : ZMod p) := by
        refine ⟨(Quotient.out c).ne_zero, ?_⟩
        have hueq : (Ne.isUnit (Quotient.out c).ne_zero).unit = Quotient.out c := by
          apply Units.ext; rw [IsUnit.unit_spec]
        rw [hueq]
        exact Quotient.out_eq' c
      have hu_eq : (u : ZMod p → ℝ) x = coeff c := by
        simp only [coeff, hc, ↓reduceIte]
        exact cosetConstant_eq_on_coset h2 u.2.1 hx hout
      rw [hdiff_coe x, hsum_val, hu_eq, sub_self]
    have hdiff_0 : (diff : ZMod p → ℝ) 0 = 0 := by
      have hsum0 :
          (∑ c' : (ZMod p)ˣ ⧸ twoPowSubgroup p h2, coeff c' * cosetBasisFun p h2 c' 0) =
            (u : ZMod p → ℝ) 0 := by
        rw [Finset.sum_eq_single 1]
        · have hb1 : cosetBasisFun p h2 1 0 =
              (orderOf ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit : ℝ) := by
            unfold cosetBasisFun; simp
          simp only [coeff, ↓reduceIte, hb1]
          field_simp [hord_ne]
        · intro c' _ hc'
          have hnotc' : ¬inCosetPred p h2 c' 0 := fun ⟨h, _⟩ => h rfl
          have hnot1 : ¬inCosetPred p h2 1 0 := fun ⟨h, _⟩ => h rfl
          unfold cosetBasisFun
          simp [hc', hnotc', hnot1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hdiff_coe 0, hsum0, sub_self]
    have hdiff_zero : diff = 0 := by
      let rep1 : ZMod p := ((Quotient.out (1 : (ZMod p)ˣ ⧸ twoPowSubgroup p h2) : (ZMod p)ˣ) : ZMod p)
      have hin1 : inCosetPred p h2 1 rep1 := by
        refine ⟨(Quotient.out (1 : (ZMod p)ˣ ⧸ twoPowSubgroup p h2)).ne_zero, ?_⟩
        have hueq : (Ne.isUnit (Quotient.out (1 : (ZMod p)ˣ ⧸ twoPowSubgroup p h2)).ne_zero).unit =
            Quotient.out (1 : (ZMod p)ˣ ⧸ twoPowSubgroup p h2) := by
          apply Units.ext; rw [IsUnit.unit_spec]
        rw [hueq]
        exact Quotient.out_eq' (1 : (ZMod p)ˣ ⧸ twoPowSubgroup p h2)
      have hsupp : ∀ x : ZMod p, (diff : ZMod p → ℝ) x =
          if inCosetPred p h2 1 x then (diff : ZMod p → ℝ) rep1 else 0 := by
        intro x
        by_cases hx0 : x = 0
        · subst hx0
          have hnot1 : ¬inCosetPred p h2 1 0 := fun ⟨h, _⟩ => h rfl
          simp [hnot1, hdiff_0]
        · let cx : (ZMod p)ˣ ⧸ twoPowSubgroup p h2 := QuotientGroup.mk (Ne.isUnit hx0).unit
          have hinx : inCosetPred p h2 cx x := ⟨hx0, rfl⟩
          by_cases hcx : cx = 1
          · have hx1 : inCosetPred p h2 1 x := hcx ▸ hinx
            simp only [hx1, ↓reduceIte]
            exact cosetConstant_eq_on_coset h2 diff.2.1 hx1 hin1
          · have hnot1 : ¬inCosetPred p h2 1 x := fun h1 => hcx (inCosetPred_unique h2 hinx h1)
            simp [hnot1, hdiff_mem cx hcx x hinx]
      have hsum_zero : ∑ x : ZMod p, (diff : ZMod p → ℝ) x = 0 := diff.2.2
      rw [Finset.sum_congr rfl fun x _ => hsupp x] at hsum_zero
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        inCosetPred_filter_card] at hsum_zero
      have hrep1_zero : (diff : ZMod p → ℝ) rep1 = 0 :=
        (mul_eq_zero.mp hsum_zero).resolve_left hord_ne
      apply Subtype.ext
      ext x
      rw [hsupp x, hrep1_zero]
      simp
    have hu_eq : u = ∑ c : (ZMod p)ˣ ⧸ twoPowSubgroup p h2, coeff c • b c :=
      sub_eq_zero.mp hdiff_zero
    rw [hu_eq]
    exact Submodule.sum_mem _ fun c _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

/-- **Exact Dimension Formula (`[ES1]`)**:
`dim(V_{coset} ∩ 1^⊥) = [(ZMod p)ˣ : ⟨2⟩] = (p - 1) / ord_p(2)` for every odd prime `p`. -/
theorem finrank_cosetOrthSubmodule (p : ℕ) [Fact p.Prime] [NeZero p] (h2 : Nat.Coprime 2 p) :
    Module.finrank ℝ (cosetOrthSubmodule p) =
      (p - 1) / orderOf (((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit) := by
  classical
  have h1 := Module.finrank_eq_card_basis (cosetOrthBasis p h2)
  have h2c := (cosetIndex_eq_quotient_and_div p h2)
  rw [h1, ← Nat.card_eq_fintype_card, ← h2c.1, h2c.2.2]

end CosetBasis

private theorem orderOf_two_mod_prime_helper {p L : ℕ} [Fact p.Prime] (h2 : Nat.Coprime 2 p)
    (hL : 0 < L) (hpow : (2 : ZMod p) ^ L = 1)
    (hlt : ∀ m : ℕ, m < L → 0 < m → (2 : ZMod p) ^ m ≠ 1) :
    orderOf (((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit) = L := by
  let u2 := ((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit
  have hu2v : (u2 : ZMod p) = 2 := val_u2_eq h2
  rw [orderOf_eq_iff hL]
  refine ⟨?_, ?_⟩
  · apply Units.ext; rw [Units.val_pow_eq_pow_val, hu2v, Units.val_one]; exact hpow
  · intro m hm hm0 hmeq
    apply hlt m hm hm0
    have hval := congrArg (Units.val : (ZMod p)ˣ → ZMod p) hmeq
    simpa [Units.val_pow_eq_pow_val, hu2v] using hval

/-- **Concrete `V_{coset} ∩ 1^⊥` Dimensions**: `dim = 1` (`p = 5`), `dim = 2` (`p = 7`), `dim = 6` (`p = 31`). -/
theorem finrank_cosetOrthSubmodule_p5_p7_p31 :
    Module.finrank ℝ (cosetOrthSubmodule 5) = 1 ∧
      Module.finrank ℝ (cosetOrthSubmodule 7) = 2 ∧
      Module.finrank ℝ (cosetOrthSubmodule 31) = 6 := by
  have hp5 : Nat.Prime 5 := by decide
  have hc5 : Nat.Coprime 2 5 := by decide
  have h5_pow : (2 : ZMod 5) ^ 4 = 1 := by decide
  have h5_lt : ∀ m : ℕ, m < 4 → 0 < m → (2 : ZMod 5) ^ m ≠ 1 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hc7 : Nat.Coprime 2 7 := by decide
  have h7_pow : (2 : ZMod 7) ^ 3 = 1 := by decide
  have h7_lt : ∀ m : ℕ, m < 3 → 0 < m → (2 : ZMod 7) ^ m ≠ 1 := by decide
  have hp31 : Nat.Prime 31 := by decide
  have hc31 : Nat.Coprime 2 31 := by decide
  have h31_pow : (2 : ZMod 31) ^ 5 = 1 := by decide
  have h31_lt : ∀ m : ℕ, m < 5 → 0 < m → (2 : ZMod 31) ^ m ≠ 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · have hdim := @finrank_cosetOrthSubmodule 5 ⟨hp5⟩ inferInstance hc5
    have hord := @orderOf_two_mod_prime_helper 5 4 ⟨hp5⟩ hc5 (by norm_num) h5_pow h5_lt
    rw [hdim, hord]
  · have hdim := @finrank_cosetOrthSubmodule 7 ⟨hp7⟩ inferInstance hc7
    have hord := @orderOf_two_mod_prime_helper 7 3 ⟨hp7⟩ hc7 (by norm_num) h7_pow h7_lt
    rw [hdim, hord]
  · have hdim := @finrank_cosetOrthSubmodule 31 ⟨hp31⟩ inferInstance hc31
    have hord := @orderOf_two_mod_prime_helper 31 5 ⟨hp31⟩ hc31 (by norm_num) h31_pow h31_lt
    rw [hdim, hord]

/-! ## Part 4: Contraction & Low-Frequency Dephasing Scaling (`[EW1] + [EX1]`) -/

/-- **Universal Frobenius Contraction Inequality**:
`‖M *ᵥ v‖₂^2 ≤ Tr(M^T * M) * ‖v‖₂^2` for any real matrix `M` and vector `v`. -/
theorem matrix_mulVec_sq_le_trace_gram {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (v : n → ℝ) :
    (∑ x : n, (Matrix.mulVec M v x) ^ 2) ≤
      Matrix.trace (gramMat M) * ∑ y : n, (v y) ^ 2 := by
  have hcs : ∀ x : n, (Matrix.mulVec M v x) ^ 2 ≤
      (∑ y : n, M x y ^ 2) * ∑ y : n, (v y) ^ 2 := by
    intro x
    simpa [Matrix.mulVec, dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M x) v
  have hsum : (∑ x : n, (Matrix.mulVec M v x) ^ 2) ≤
      (∑ x : n, ∑ y : n, M x y ^ 2) * ∑ y : n, (v y) ^ 2 := by
    calc (∑ x : n, (Matrix.mulVec M v x) ^ 2)
        ≤ ∑ x : n, (∑ y : n, M x y ^ 2) * ∑ y : n, (v y) ^ 2 :=
            Finset.sum_le_sum fun x _ => hcs x
      _ = (∑ x : n, ∑ y : n, M x y ^ 2) * ∑ y : n, (v y) ^ 2 := (Finset.sum_mul _ _ _).symm
  have htr : Matrix.trace (gramMat M) = ∑ x : n, ∑ y : n, M x y ^ 2 := by
    unfold gramMat Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [htr]
  exact hsum

/-- **Strict `k = 2` Global `L^2` Contraction on `p = 5` & `p = 7` (`[EW1]`)**:
for ALL `a, s` coprime to `p`, the `+1` shift destroys the `V_{coset}` unit isometry by `k = 2`:
`‖C_5^2 v‖₂^2 ≤ (892 / 2025) ‖v‖₂^2` and `‖C_7^2 v‖₂^2 ≤ (46 / 49) ‖v‖₂^2`. -/
theorem syrCentOp_sq_strict_contraction_p5_p7 :
    (∀ {a s : ZMod 5}, IsUnit a → IsUnit s → ∀ v : ZMod 5 → ℝ,
      (∑ x : ZMod 5, (Matrix.mulVec (syrCentOp 5 a s 4 ^ 2) v x) ^ 2) ≤
        (892 / 2025 : ℝ) * ∑ y : ZMod 5, (v y) ^ 2) ∧
    (∀ {a s : ZMod 7}, IsUnit a → IsUnit s → ∀ v : ZMod 7 → ℝ,
      (∑ x : ZMod 7, (Matrix.mulVec (syrCentOp 7 a s 3 ^ 2) v x) ^ 2) ≤
        (46 / 49 : ℝ) * ∑ y : ZMod 7, (v y) ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro a s ha hs v
    have htr := syrCentOp_p5_p7_gram2_invariant_and_gram4_split.1 ha hs
    calc (∑ x : ZMod 5, (Matrix.mulVec (syrCentOp 5 a s 4 ^ 2) v x) ^ 2)
        ≤ Matrix.trace (gramMat (syrCentOp 5 a s 4 ^ 2)) * ∑ y : ZMod 5, (v y) ^ 2 :=
            matrix_mulVec_sq_le_trace_gram _ v
      _ = (892 / 2025 : ℝ) * ∑ y : ZMod 5, (v y) ^ 2 := by rw [htr]
  · intro a s ha hs v
    have htr := syrCentOp_p5_p7_gram2_invariant_and_gram4_split.2.2.2.2.1 ha hs
    calc (∑ x : ZMod 7, (Matrix.mulVec (syrCentOp 7 a s 3 ^ 2) v x) ^ 2)
        ≤ Matrix.trace (gramMat (syrCentOp 7 a s 3 ^ 2)) * ∑ y : ZMod 7, (v y) ^ 2 :=
            matrix_mulVec_sq_le_trace_gram _ v
      _ = (46 / 49 : ℝ) * ∑ y : ZMod 7, (v y) ^ 2 := by rw [htr]

/-- **Analytic Arc-Chord Inequality**: `‖1 - exp(i θ)‖ ≤ |θ|` for every `θ : ℝ`. -/
theorem norm_one_sub_exp_ofReal_mul_I_le (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ |θ| := by
  have hsq : ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      4 * Real.sin (θ / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.exp_mul_I]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.cos_ofReal_re,
      Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im,
      Complex.I_im, mul_one, sub_zero, add_zero, Complex.sub_im, Complex.one_im, Complex.add_im,
      Complex.cos_ofReal_im, Complex.mul_im, zero_add]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hcos2 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using Real.cos_two_mul (θ / 2)
    have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
    linarith [hsc, hcos2, hsc2]
  have hsin_le : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    have hab : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    nlinarith [sq_abs (Real.sin (θ / 2)), sq_abs (θ / 2), abs_nonneg (Real.sin (θ / 2)),
      abs_nonneg (θ / 2)]
  have hsq_le : ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hsq, sq_abs]
    linarith
  have hn0 : 0 ≤ ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ := norm_nonneg _
  have ha0 : 0 ≤ |θ| := abs_nonneg _
  exact (sq_le_sq₀ hn0 ha0).mp hsq_le

/-- Complex translation operator `S_s^ℂ` on `ZMod p`. -/
def transPermC (p : ℕ) [NeZero p] (s : ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun x y => if x + s = y then 1 else 0

/-- Every additive frequency character `e_k` is an exact eigenmode of `(S_s^ℂ)` with
eigenvalue `zmodChar p k s = exp(2π i (k · s) / p)`. -/
theorem transPermC_mulVec_char (p : ℕ) [NeZero p] (s k : ZMod p) :
    Matrix.mulVec (transPermC p s) (fun y => zmodChar p k y) =
      zmodChar p k s • (fun x => zmodChar p k x) := by
  ext x
  simp only [Matrix.mulVec, dotProduct, transPermC, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (x + s)]
  · simp [zmodChar_add_right, mul_comm]
  · intro y _ hy; simp [hy.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **DFT Low-Frequency Dephasing Bound (`[EW1] + [EX1]`)**:
on mode `k < p`, `(S_1^ℂ - 1) *ᵥ e_k` has amplitude bounded linearly by `2π k / p`, forcing
low-frequency packets `|k₀| ≪ √p` to remain coherent across `t ~ (1 / 2) log_2 p` dyadic doublings
(`2^t * k ≤ p / (4π) ⟹ ‖(S_1^ℂ - 1) *ᵥ e_{2^t k}‖_2^2 ≤ (1/4) ‖e_{2^t k}‖_2^2`). -/
theorem dft_low_freq_dephasing_and_sqrt_horizon (p : ℕ) [NeZero p] (hp : 2 ≤ p) (k : ℕ) (hk : k < p) :
    (∀ x : ZMod p,
      ‖Matrix.mulVec (transPermC p 1 - 1) (fun y => zmodChar p (k : ZMod p) y) x‖ ≤
        (2 * Real.pi * (k : ℝ) / (p : ℝ)) * ‖zmodChar p (k : ZMod p) x‖) ∧
    (∑ x : ZMod p,
      ‖Matrix.mulVec (transPermC p 1 - 1) (fun y => zmodChar p (k : ZMod p) y) x‖ ^ 2 ≤
        (2 * Real.pi * (k : ℝ) / (p : ℝ)) ^ 2 * ∑ x : ZMod p, ‖zmodChar p (k : ZMod p) x‖ ^ 2) ∧
    (∀ (k0 t : ℕ), 2 ^ t * k0 = k → 2 * Real.pi * (k : ℝ) / (p : ℝ) ≤ 1 / 2 →
      ∑ x : ZMod p,
        ‖Matrix.mulVec (transPermC p 1 - 1)
          (fun y => zmodChar p ((2 ^ t * k0 : ℕ) : ZMod p) y) x‖ ^ 2 ≤
          (1 / 4 : ℝ) *
            ∑ x : ZMod p, ‖zmodChar p ((2 ^ t * k0 : ℕ) : ZMod p) x‖ ^ 2) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hval_k : ((k : ZMod p) * 1).val = k := by
    rw [mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  have heval : ∀ x : ZMod p,
      Matrix.mulVec (transPermC p 1 - 1) (fun y => zmodChar p (k : ZMod p) y) x =
        (Complex.exp (((2 * Real.pi * (k : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) - 1) *
          zmodChar p (k : ZMod p) x := by
    intro x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, transPermC_mulVec_char, Pi.smul_apply,
      smul_eq_mul, show zmodChar p (k : ZMod p) 1 * zmodChar p (k : ZMod p) x -
        zmodChar p (k : ZMod p) x =
          (zmodChar p (k : ZMod p) 1 - 1) * zmodChar p (k : ZMod p) x by ring]
    congr 1
    unfold zmodChar zmodOmega
    rw [hval_k, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hdiff_norm :
      ‖Complex.exp (((2 * Real.pi * (k : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) - 1‖ ≤
        2 * Real.pi * (k : ℝ) / (p : ℝ) := by
    rw [norm_sub_rev]
    have hle := norm_one_sub_exp_ofReal_mul_I_le (2 * Real.pi * (k : ℝ) / (p : ℝ))
    have hnonneg : 0 ≤ 2 * Real.pi * (k : ℝ) / (p : ℝ) := by positivity
    simpa [abs_of_nonneg hnonneg] using hle
  have hpt : ∀ x : ZMod p,
      ‖Matrix.mulVec (transPermC p 1 - 1) (fun y => zmodChar p (k : ZMod p) y) x‖ ≤
        (2 * Real.pi * (k : ℝ) / (p : ℝ)) * ‖zmodChar p (k : ZMod p) x‖ := by
    intro x
    rw [heval x, norm_mul]
    exact mul_le_mul_of_nonneg_right hdiff_norm (norm_nonneg _)
  have hl2 :
      (∑ x : ZMod p,
        ‖Matrix.mulVec (transPermC p 1 - 1) (fun y => zmodChar p (k : ZMod p) y) x‖ ^ 2) ≤
        (2 * Real.pi * (k : ℝ) / (p : ℝ)) ^ 2 * ∑ x : ZMod p, ‖zmodChar p (k : ZMod p) x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 := hpt x
    have hnn : 0 ≤ ‖Matrix.mulVec (transPermC p 1 - 1) (fun y => zmodChar p (k : ZMod p) y) x‖ :=
      norm_nonneg _
    have h2 : 0 ≤ (2 * Real.pi * (k : ℝ) / (p : ℝ)) * ‖zmodChar p (k : ZMod p) x‖ := by positivity
    calc ‖Matrix.mulVec (transPermC p 1 - 1) (fun y => zmodChar p (k : ZMod p) y) x‖ ^ 2
        ≤ ((2 * Real.pi * (k : ℝ) / (p : ℝ)) * ‖zmodChar p (k : ZMod p) x‖) ^ 2 :=
            (sq_le_sq₀ hnn h2).mpr h1
      _ = (2 * Real.pi * (k : ℝ) / (p : ℝ)) ^ 2 * ‖zmodChar p (k : ZMod p) x‖ ^ 2 := by ring
  refine ⟨hpt, hl2, fun k0 t hpow hhalf => ?_⟩
  subst hpow
  have hsq : (2 * Real.pi * ((2 ^ t * k0 : ℕ) : ℝ) / (p : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) := by
    have hnn : 0 ≤ 2 * Real.pi * ((2 ^ t * k0 : ℕ) : ℝ) / (p : ℝ) := by positivity
    have hle := (sq_le_sq₀ hnn (by norm_num)).mpr hhalf
    calc (2 * Real.pi * ((2 ^ t * k0 : ℕ) : ℝ) / (p : ℝ)) ^ 2
        ≤ (1 / 2 : ℝ) ^ 2 := hle
      _ = 1 / 4 := by norm_num
  exact le_trans hl2 (mul_le_mul_of_nonneg_right hsq
    (Finset.sum_nonneg fun x _ => sq_nonneg _))

/-! ## Part 5: Master Capstone -/

/-- **Master Capstone (`[ES1] + [ET1] + [EW1] + [EX1]`)**:
unifies:
1. Exact atomic operator factorization `P_p(a, s) = D_a * S_s * P_0`, `C_p(a, s) = D_a * S_s * C_0`,
   orthogonality `D_a^T D_a = 1`, `S_s^T S_s = 1`, commutation `D_a * P_0 = P_0 * D_a`, and
   shift conjugation `S_s = D_{s⁻¹} * S_1 * D_s`.
2. Universal `k = 1` and `k = 2` `(a, s)`-invariance of Gram spectra across all `p ∤ a s`,
   verified explicitly on `p = 5` (`Tr(G_2) = 892 / 2025`) and `p = 7` (`Tr(G_2) = 46 / 49`) with
   strict `k = 4` symmetry-breaking (`Tr(G_4(3, 1)) ≠ Tr(G_4(5, 1))`).
3. Exact `V_{coset} ∩ 1^⊥` unit-singular isometry `C_p(a, s) *ᵥ u = fun x => u (a * x + s)` and
   exact quotient dimension formula `dim(V_{coset} ∩ 1^⊥) = (p - 1) / ord_p(2)` (`p = 5 → 1`,
   `p = 7 → 2`, `p = 31 → 6`).
4. Global Frobenius contraction on `p = 5, 7` and low-frequency DFT dephasing bound
   `‖1 - exp(i θ)‖ ≤ |θ|` explaining the `(1 / 2) log_2 p` dyadic cutoff horizon. -/
theorem coset_isometry_and_multiplier_shift_spectral_invariance_master :
    (∀ (p : ℕ) [NeZero p] (a s : ZMod p) (L : ℕ),
      syrOp p a s L = mulPerm p a * transPerm p s * dyadKernel p L ∧
      syrCentOp p a s L = mulPerm p a * transPerm p s * dyadCentered p L) ∧
    (∀ (p : ℕ) [NeZero p] (a s : ZMod p) (L : ℕ), IsUnit a → IsUnit s →
      gramMat (syrCentOp p a s L) = gramMat (dyadCentered p L) ∧
      (gramMat (syrCentOp p a s L ^ 2)).charpoly = (gramMat (syrCentOp p 1 1 L ^ 2)).charpoly) ∧
    (∀ {a s : ZMod 5}, IsUnit a → IsUnit s →
      Matrix.trace (gramMat (syrCentOp 5 a s 4 ^ 2)) = (892 / 2025 : ℝ)) ∧
    Matrix.trace (gramMat (syrCentOp 5 1 1 4 ^ 4)) ≠
      Matrix.trace (gramMat (syrCentOp 5 3 1 4 ^ 4)) ∧
    (∀ {a s : ZMod 7}, IsUnit a → IsUnit s →
      Matrix.trace (gramMat (syrCentOp 7 a s 3 ^ 2)) = (46 / 49 : ℝ)) ∧
    Matrix.trace (gramMat (syrCentOp 7 3 1 3 ^ 4)) ≠
      Matrix.trace (gramMat (syrCentOp 7 5 1 3 ^ 4)) ∧
    (∀ (p : ℕ) [NeZero p] (a s : ZMod p) (L : ℕ), 0 < L → Nat.Coprime 2 p → IsUnit a →
      ∀ (u : ZMod p → ℝ), CosetConstant p u → (∑ x : ZMod p, u x = 0) →
        Matrix.mulVec (syrCentOp p a s L) u = (fun x => u (a * x + s)) ∧
        ∑ x : ZMod p, (Matrix.mulVec (syrCentOp p a s L) u x) ^ 2 = ∑ x : ZMod p, (u x) ^ 2) ∧
    (∀ (p : ℕ) [Fact p.Prime] [NeZero p] (h2 : Nat.Coprime 2 p),
      Module.finrank ℝ (cosetOrthSubmodule p) =
        (p - 1) / orderOf (((ZMod.isUnit_iff_coprime 2 p).mpr h2).unit)) ∧
    (Module.finrank ℝ (cosetOrthSubmodule 5) = 1 ∧
      Module.finrank ℝ (cosetOrthSubmodule 7) = 2 ∧
      Module.finrank ℝ (cosetOrthSubmodule 31) = 6) ∧
    (∀ {a s : ZMod 7}, IsUnit a → IsUnit s → ∀ v : ZMod 7 → ℝ,
      (∑ x : ZMod 7, (Matrix.mulVec (syrCentOp 7 a s 3 ^ 2) v x) ^ 2) ≤
        (46 / 49 : ℝ) * ∑ y : ZMod 7, (v y) ^ 2) ∧
    (∀ θ : ℝ, ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ |θ|) := by
  refine ⟨fun p _ a s L => ⟨syrOp_eq_mulPerm_mul_transPerm_mul_dyadKernel p a s L,
      syrCentOp_eq_mulPerm_mul_transPerm_mul_dyadCentered p a s L⟩,
    fun p _ a s L ha hs =>
      ⟨(syrCentOp_gram_one_eq p ha s L).1, (syrCentOp_gram_two_invariant p ha hs L).2.2.1⟩,
    syrCentOp_p5_p7_gram2_invariant_and_gram4_split.1,
    syrCentOp_p5_p7_gram2_invariant_and_gram4_split.2.2.2.1,
    syrCentOp_p5_p7_gram2_invariant_and_gram4_split.2.2.2.2.1,
    syrCentOp_p5_p7_gram2_invariant_and_gram4_split.2.2.2.2.2.2.2,
    fun p _ a s L hL h2 ha u hu horth =>
      ⟨(syrCentOp_mulVec_of_cosetConstant_orth p s hL h2 hu horth).1,
       ((syrCentOp_mulVec_of_cosetConstant_orth p s hL h2 hu horth).2 ha).1⟩,
    fun p _ _ h2 => finrank_cosetOrthSubmodule p h2,
    finrank_cosetOrthSubmodule_p5_p7_p31,
    syrCentOp_sq_strict_contraction_p5_p7.2,
    norm_one_sub_exp_ofReal_mul_I_le⟩

end CosetIsometryAndMultiplierShiftSpectralInvariance

end Collatz

end
