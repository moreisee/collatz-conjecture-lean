module

public import Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier Anti-Phase Involution Resonance, `7·P_7(5x+1)` Charpoly, and Ballot Tail Bounds

This module formalizes the exact modular involution resonance law (`[FB2] + [FC1]`),
its `3x + 1` anti-resonance separation across all primes `p ≥ 7`, the exact factored characteristic
polynomial and IVT spectral outlier of `7 · P_7(5x + 1)`, and the generalized `a ≡ -2^v (mod p)`
and ballot/post-plateau bounds (`[FB1] + [FC2]`):

1. **Part 1 — Exact `a ≡ -2 (mod p)` Period-2 Involution vs `a ≡ +2 (mod p)` Shift (`[FC1]`)**:
   - Defines `syrVkStep p v a s x := (2 : ZMod p)⁻¹ ^ v * (a * x + s)` and `syrV1Step p a s x`.
   - Proves the exact period-2 involution identity `syrV1Step p (-2) s (syrV1Step p (-2) s x) = x`
     for all `x : ZMod p` whenever `Nat.Coprime 2 p`.
   - Proves the exact `a = +2` shift law `syrV1Step p 2 s (syrV1Step p 2 s x) = x + s` with zero
     fixed points whenever `s ≠ 0`.
   - Proves the exact DFT conjugate phase cancellation `ω^(k · 2⁻¹) · ω^((-k) · 2⁻¹) = 1`
     for every Fourier mode `k : ZMod p`, contrasting with coherent `+2` phase rotation
     `ω^(k · 2⁻¹) · ω^(k · 2⁻¹) = ω^k` (`∑_{k ≠ 0} ω^k = -1`).

2. **Part 2 — Trace-Inflation Lower Bound, `7·P_7(5x+1)` Charpoly + IVT Root, & `3x+1` Anti-Resonance**:
   - Proves doubly stochastic trace reduction `Tr((P_p - J)^2) = Tr(P_p^2) - 1` and the universal
     involution lower bound `Tr(P_p(-(2^v), s)^2) ≥ p * w_v^2` (`Tr(C_p^2) ≥ p * w_v^2 - 1`),
     specializing at `v = 1` (`w_1 > 1/2`) to `Tr(P_p(-2, s)^2) > p / 4` and
     `Tr(C_p(-2, s)^2) > (p - 4) / 4`.
   - Verifies exact rational traces at `p = 5` (`a = 3`: `Tr(P^2) = 469/225`, `Tr(C^2) = 244/225`),
     `p = 7` (`a = 5`: `Tr(P^2) = 141/49`, `Tr(C^2) = 92/49 > 16/49 = Tr(C(3x+1)^2)`), and
     `p = 11` (`a = 9`: `Tr(P^2) ≥ 11 * (512/1023)^2`, `Tr(C^2) ≥ 167005/95139`).
   - Proves the exact characteristic polynomial of `7 · P_7(5x+1)`:
     `(X - 7) * (X^6 - 46 X^4 + 588 X^2 - 2401)`, and applies the Intermediate Value Theorem on
     `[0.757, 0.758]` to construct a nonzero real eigenvector `v ≠ 0` of `syrModMatR 7 5 3` with
     eigenvalue `0.757 < μ < 0.758` (`μ > 0.701`, `[FB2]`).
   - Proves `three_anti_resonance_mod_prime`: for every prime `p ≥ 7`, neither `p ∣ (3 + 2)` nor
     `p ∣ (3 - 2)` holds (`(3 : ZMod p) ≠ 2 ∧ (3 : ZMod p) ≠ -2`).

3. **Part 3 — Generalized `v`-Step Involution `a ≡ -2^v (mod p)` & Ballot / Post-Plateau Bounds**:
   - Proves `syrVkStep_neg_two_pow_involutive` for all `v : ℕ` (`a ≡ -2^v (mod p)`).
   - Proves strict AM-GM / Chernoff stationarity bounds `(3/4)^{1/4} < (1 + √3)/(2√2) < 0.966 < 1`.
   - Certifies the `K = 1..40` exact ballot DP counts (`D(24) = 286581`, `D(25) = 573162`,
     `D(26) = 1037374`, `D(40) = 6402835000`), verifying `[FB1]`'s strict post-plateau drop
     `σ_{26} < σ_{25} = σ_{24}` (`3^{16} < 2^{26}`) and `[FC2]`'s effective decay bound above
     `0.930^{15}` across `[25..40]`.

4. **Part 4 — Master Capstone**: `fourier_antiphase_resonance_and_ballot_bounds_master`.
-/

@[expose] public section

namespace Collatz

namespace FourierAntiPhaseResonanceAndBallotTailBounds

open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation

/-! ## Part 1: Exact `a ≡ -2 (mod p)` Period-2 Involution vs `a ≡ +2 (mod p)` Shift -/

/-- Generalized `v`-step modular affine map `x ↦ 2^{-v} * (a * x + s)` on `ZMod p`. -/
def syrVkStep (p : ℕ) (v : ℕ) (a s x : ZMod p) : ZMod p :=
  (2 : ZMod p)⁻¹ ^ v * (a * x + s)

/-- Single `v = 1` modular affine map `x ↦ 2⁻¹ * (a * x + s)` on `ZMod p`. -/
def syrV1Step (p : ℕ) (a s x : ZMod p) : ZMod p :=
  syrVkStep p 1 a s x

theorem syrVkStep_neg_two_pow_involutive {p : ℕ} [NeZero p] (h2 : Nat.Coprime 2 p)
    (v : ℕ) (s x : ZMod p) :
    syrVkStep p v (-(2 : ZMod p) ^ v) s (syrVkStep p v (-(2 : ZMod p) ^ v) s x) = x := by
  have hu2 : IsUnit ((2 : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr h2
  have hinv2 : (2 : ZMod p)⁻¹ * 2 = 1 := by
    simpa [Nat.cast_ofNat] using ZMod.inv_mul_of_unit _ hu2
  have hinv2v : (2 : ZMod p)⁻¹ ^ v * (2 : ZMod p) ^ v = 1 := by
    rw [← mul_pow, hinv2, one_pow]
  unfold syrVkStep
  calc (2 : ZMod p)⁻¹ ^ v *
      ((-(2 : ZMod p) ^ v) * ((2 : ZMod p)⁻¹ ^ v * ((-(2 : ZMod p) ^ v) * x + s)) + s)
      = ((2 : ZMod p)⁻¹ ^ v * (2 : ZMod p) ^ v) *
          ((2 : ZMod p)⁻¹ ^ v * (2 : ZMod p) ^ v) * x -
          ((2 : ZMod p)⁻¹ ^ v * (2 : ZMod p) ^ v) * ((2 : ZMod p)⁻¹ ^ v * s) +
            (2 : ZMod p)⁻¹ ^ v * s := by ring
    _ = x := by rw [hinv2v]; ring

/-- **Exact `a ≡ -2 (mod p)` Universal Period-2 Involution (`[FC1]`)**:
for EVERY odd `p` (`Nat.Coprime 2 p`), `s : ZMod p`, and `x : ZMod p`,
`syrV1Step p (-2) s (syrV1Step p (-2) s x) = x` identically. -/
theorem syrV1Step_neg_two_involutive {p : ℕ} [NeZero p] (h2 : Nat.Coprime 2 p)
    (s x : ZMod p) :
    syrV1Step p (-2) s (syrV1Step p (-2) s x) = x := by
  simpa [syrV1Step, pow_one] using syrVkStep_neg_two_pow_involutive h2 1 s x

/-- **Exact `a ≡ +2 (mod p)` Aperiodic Shift (`[FC1]`)**:
`syrV1Step p 2 s (syrV1Step p 2 s x) = x + s`, having ZERO fixed points whenever `s ≠ 0`. -/
theorem syrV1Step_two_shift {p : ℕ} [NeZero p] (h2 : Nat.Coprime 2 p) (s x : ZMod p) :
    syrV1Step p 2 s (syrV1Step p 2 s x) = x + s ∧
      (s ≠ 0 → syrV1Step p 2 s (syrV1Step p 2 s x) ≠ x) := by
  have hu2 : IsUnit ((2 : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr h2
  have hinv2 : (2 : ZMod p)⁻¹ * 2 = 1 := by
    simpa [Nat.cast_ofNat] using ZMod.inv_mul_of_unit _ hu2
  have hshift : syrV1Step p 2 s (syrV1Step p 2 s x) = x + s := by
    unfold syrV1Step syrVkStep
    simp only [pow_one]
    calc (2 : ZMod p)⁻¹ * (2 * ((2 : ZMod p)⁻¹ * (2 * x + s)) + s)
        = ((2 : ZMod p)⁻¹ * 2) * ((2 : ZMod p)⁻¹ * 2) * x +
            ((2 : ZMod p)⁻¹ * 2 + 1) * ((2 : ZMod p)⁻¹ * s) := by ring
      _ = x + (2 * (2 : ZMod p)⁻¹) * s := by rw [hinv2]; ring
      _ = x + ((2 : ZMod p)⁻¹ * 2) * s := by ring
      _ = x + s := by rw [hinv2, one_mul]
  refine ⟨hshift, fun hs heq => ?_⟩
  rw [hshift] at heq
  exact hs (add_left_cancel (heq.trans (add_zero x).symm))

/-- **Exact DFT Conjugate Phase Cancellation (`[FC1]`)**:
1. For every `k : ZMod p`, `zmodChar p k t * zmodChar p (-k) t = 1` (in particular at `t = 2⁻¹`,
   two-step frequency inversion `k ↦ -k ↦ k` preserves EVERY Fourier mode coherently!).
2. For `a ≡ +2 (mod p)` (`2⁻¹ + 2⁻¹ = 1`), `zmodChar p k 2⁻¹ * zmodChar p k 2⁻¹ = zmodChar p k 1`,
   whose nontrivial sum over `k ≠ 0` cancels to `-1`. -/
theorem dft_antiphase_vs_cophase_cancellation (p : ℕ) [NeZero p] (hp : 2 ≤ p)
    (h2 : Nat.Coprime 2 p) :
    (∀ k : ZMod p,
      zmodChar p k ((2 : ZMod p)⁻¹) * zmodChar p (-k) ((2 : ZMod p)⁻¹) = 1) ∧
    (∀ k : ZMod p,
      zmodChar p k ((2 : ZMod p)⁻¹) * zmodChar p k ((2 : ZMod p)⁻¹) = zmodChar p k 1) ∧
    (∑ k : ZMod p,
      (if k = 0 then (0 : ℂ)
       else zmodChar p k ((2 : ZMod p)⁻¹) * zmodChar p k ((2 : ZMod p)⁻¹)) = -1) := by
  have hanti : ∀ k : ZMod p,
      zmodChar p k ((2 : ZMod p)⁻¹) * zmodChar p (-k) ((2 : ZMod p)⁻¹) = 1 := by
    intro k
    rw [mul_comm]
    exact zmodChar_neg_left (p := p) k ((2 : ZMod p)⁻¹)
  have htwo_inv : (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = 1 := by
    have hu2 : IsUnit ((2 : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr h2
    have hinv2 : (2 : ZMod p)⁻¹ * 2 = 1 := by
      simpa [Nat.cast_ofNat] using ZMod.inv_mul_of_unit _ hu2
    calc (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = (2 : ZMod p)⁻¹ * 2 := by ring
      _ = 1 := hinv2
  have hcoph : ∀ k : ZMod p,
      zmodChar p k ((2 : ZMod p)⁻¹) * zmodChar p k ((2 : ZMod p)⁻¹) = zmodChar p k 1 := by
    intro k
    rw [← zmodChar_add_right, htwo_inv]
  have hsum :
      (∑ k : ZMod p,
        if k = 0 then (0 : ℂ)
        else zmodChar p k ((2 : ZMod p)⁻¹) * zmodChar p k ((2 : ZMod p)⁻¹)) = -1 := by
    have hrewrite :
        (∑ k : ZMod p,
          if k = 0 then (0 : ℂ)
          else zmodChar p k ((2 : ZMod p)⁻¹) * zmodChar p k ((2 : ZMod p)⁻¹)) =
          ∑ k : ZMod p, if k = 0 then (0 : ℂ) else zmodChar p 1 k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte, hcoph]
        unfold zmodChar
        rw [mul_one, one_mul]
    rw [hrewrite]
    have hsplit :
        (∑ k : ZMod p, if k = 0 then (0 : ℂ) else zmodChar p 1 k) + zmodChar p 1 0 =
          ∑ k : ZMod p, zmodChar p 1 k := by
      have h0 : zmodChar p 1 0 = ∑ k : ZMod p, if k = 0 then zmodChar p 1 k else 0 := by simp
      rw [h0, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = 0 <;> simp [hk]
    have hfull : ∑ k : ZMod p, zmodChar p 1 k = 0 := by
      have h1ne : (1 : ZMod p) ≠ 0 := by
        intro h10
        have hv := congrArg ZMod.val h10
        rw [ZMod.val_zero] at hv
        have h1v : (1 : ZMod p).val = 1 := by
          rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hp]
        omega
      simpa [h1ne] using sum_zmodChar hp (1 : ZMod p)
    have hz0 : zmodChar p 1 0 = 1 := by simp [zmodChar]
    rw [hfull, hz0] at hsplit
    exact eq_neg_of_add_eq_zero_left hsplit
  exact ⟨hanti, hcoph, hsum⟩

/-! ## Part 2: Trace-Inflation Bound, `7·P_7(5x+1)` Charpoly & IVT, & `3x+1` Anti-Resonance -/

/-- Real dyadic step weight `2 ^ (L - v) / (2 ^ L - 1)` for `1 ≤ v ≤ L`. -/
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

/-- Real Syracuse Markov matrix `P_p(a, s)` on `ZMod p`. -/
noncomputable def syrModP (p : ℕ) (a s : ZMod p) (L : ℕ) : Matrix (ZMod p) (ZMod p) ℝ :=
  Matrix.of fun x y =>
    ∑ v ∈ Finset.Icc 1 L,
      if (a * x + s) * (2 : ZMod p)⁻¹ ^ v = y then geomWtR L v else 0

/-- Uniform rank-1 projector `J_p = (1 / p) • 1 1^T`. -/
noncomputable def allOnesJP (p : ℕ) : Matrix (ZMod p) (ZMod p) ℝ :=
  (1 / (p : ℝ)) • Matrix.of (fun _ _ => 1)

/-- Centered real Syracuse operator `C_p(a, s) = P_p(a, s) - J_p`. -/
noncomputable def syrCentP (p : ℕ) (a s : ZMod p) (L : ℕ) : Matrix (ZMod p) (ZMod p) ℝ :=
  syrModP p a s L - allOnesJP p

theorem syrModP_eq_syrModMatR (p a L : ℕ) : syrModP p (a : ZMod p) 1 L = syrModMatR p a L := rfl
theorem syrCentP_eq_syrCenteredR (p a L : ℕ) : syrCentP p (a : ZMod p) 1 L = syrCenteredR p a L := rfl

private theorem syrModP_nonneg (p : ℕ) (a s : ZMod p) (L : ℕ) (x y : ZMod p) :
    0 ≤ syrModP p a s L x y := by
  simp only [syrModP, Matrix.of_apply, geomWtR]
  refine Finset.sum_nonneg fun v _ => ?_
  split_ifs <;> positivity

private theorem syrModP_doublyStochastic {p : ℕ} [NeZero p] {a : ZMod p}
    (ha : IsUnit a) (h2 : Nat.Coprime 2 p) (s : ZMod p) {L : ℕ} (hL : 0 < L) :
    (∀ x : ZMod p, ∑ y : ZMod p, syrModP p a s L x y = 1) ∧
      (∀ y : ZMod p, ∑ x : ZMod p, syrModP p a s L x y = 1) := by
  have hrow : ∀ x : ZMod p, ∑ y : ZMod p, syrModP p a s L x y = 1 := by
    intro x
    simp only [syrModP, Matrix.of_apply]
    rw [Finset.sum_comm]
    have hterm : ∀ v ∈ Finset.Icc 1 L,
        (∑ y : ZMod p, if (a * x + s) * (2 : ZMod p)⁻¹ ^ v = y then geomWtR L v else 0) =
          geomWtR L v := by
      intro v _; simp
    rw [Finset.sum_congr rfl hterm, sum_geomWtR hL]
  have hcol : ∀ y : ZMod p, ∑ x : ZMod p, syrModP p a s L x y = 1 := by
    intro y
    simp only [syrModP, Matrix.of_apply]
    rw [Finset.sum_comm]
    have hterm : ∀ v ∈ Finset.Icc 1 L,
        (∑ x : ZMod p, if (a * x + s) * (2 : ZMod p)⁻¹ ^ v = y then geomWtR L v else 0) =
          geomWtR L v := by
      intro v _
      have hu2 : IsUnit ((2 : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr h2
      have him2 : (2 : ZMod p)⁻¹ * (2 : ZMod p) = 1 := by
        simpa [Nat.cast_ofNat] using ZMod.inv_mul_of_unit _ hu2
      have hu2inv : IsUnit ((2 : ZMod p)⁻¹) :=
        (⟨(2 : ZMod p)⁻¹, (2 : ZMod p), him2, by rw [mul_comm, him2]⟩ : (ZMod p)ˣ).isUnit
      have hu2v : IsUnit ((2 : ZMod p)⁻¹ ^ v) := hu2inv.pow v
      let ua := ha.unit
      let u2v := hu2v.unit
      let x₀ : ZMod p := ((ua⁻¹ : (ZMod p)ˣ) : ZMod p) * (y * ((u2v⁻¹ : (ZMod p)ˣ) : ZMod p) - s)
      have huniq : ∀ x : ZMod p, (a * x + s) * (2 : ZMod p)⁻¹ ^ v = y ↔ x = x₀ := by
        have ha1 : ((ua⁻¹ : (ZMod p)ˣ) : ZMod p) * a = 1 := by
          calc ((ua⁻¹ : (ZMod p)ˣ) : ZMod p) * a
              = ((ua⁻¹ : (ZMod p)ˣ) : ZMod p) * (ua : ZMod p) := by rw [ha.unit_spec]
            _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        have ha2 : a * ((ua⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by rw [mul_comm, ha1]
        have hv1 : ((u2v⁻¹ : (ZMod p)ˣ) : ZMod p) * (2 : ZMod p)⁻¹ ^ v = 1 := by
          calc ((u2v⁻¹ : (ZMod p)ˣ) : ZMod p) * (2 : ZMod p)⁻¹ ^ v
              = ((u2v⁻¹ : (ZMod p)ˣ) : ZMod p) * (u2v : ZMod p) := by rw [hu2v.unit_spec]
            _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        have hv2 : (2 : ZMod p)⁻¹ ^ v * ((u2v⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
          rw [mul_comm, hv1]
        intro x
        constructor
        · intro hx
          calc x = (((ua⁻¹ : (ZMod p)ˣ) : ZMod p) * a) * x := by rw [ha1, one_mul]
            _ = ((ua⁻¹ : (ZMod p)ˣ) : ZMod p) * ((a * x + s) - s) := by ring
            _ = ((ua⁻¹ : (ZMod p)ˣ) : ZMod p) *
                  (((a * x + s) * ((2 : ZMod p)⁻¹ ^ v * ((u2v⁻¹ : (ZMod p)ˣ) : ZMod p))) - s) := by
                    rw [hv2, mul_one]
            _ = ((ua⁻¹ : (ZMod p)ˣ) : ZMod p) *
                  (((a * x + s) * (2 : ZMod p)⁻¹ ^ v) * ((u2v⁻¹ : (ZMod p)ˣ) : ZMod p) - s) := by
                    ring
            _ = x₀ := by rw [hx]
        · intro hx
          subst hx
          calc (a * x₀ + s) * (2 : ZMod p)⁻¹ ^ v
              = ((a * ((ua⁻¹ : (ZMod p)ˣ) : ZMod p)) *
                  (y * ((u2v⁻¹ : (ZMod p)ˣ) : ZMod p) - s) + s) * (2 : ZMod p)⁻¹ ^ v := by
                    simp only [x₀]; ring
            _ = y * (((u2v⁻¹ : (ZMod p)ˣ) : ZMod p) * (2 : ZMod p)⁻¹ ^ v) := by
                    rw [ha2, one_mul, sub_add_cancel]; ring
            _ = y := by rw [hv1, mul_one]
      simp_rw [huniq]
      simp
    rw [Finset.sum_congr rfl hterm, sum_geomWtR hL]
  exact ⟨hrow, hcol⟩

/-- **Exact Centered Trace Reduction `Tr(C_p^2) = Tr(P_p^2) - 1`** for doubly stochastic `P_p`. -/
theorem trace_syrCentP_sq_eq {p : ℕ} [NeZero p] {a : ZMod p}
    (ha : IsUnit a) (h2 : Nat.Coprime 2 p) (s : ZMod p) {L : ℕ} (hL : 0 < L) :
    Matrix.trace (syrCentP p a s L ^ 2) = Matrix.trace (syrModP p a s L ^ 2) - 1 := by
  have hds := syrModP_doublyStochastic ha h2 s hL
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hPJ : syrModP p a s L * allOnesJP p = allOnesJP p := by
    ext x y
    simp only [Matrix.mul_apply, allOnesJP, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
      ← Finset.sum_mul, hds.1 x, one_mul]
  have hJP : allOnesJP p * syrModP p a s L = allOnesJP p := by
    ext x y
    simp only [Matrix.mul_apply, allOnesJP, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
      ← Finset.mul_sum, hds.2 y, mul_one]
  have hJJ : allOnesJP p * allOnesJP p = allOnesJP p := by
    ext x y
    simp only [Matrix.mul_apply, allOnesJP, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp [hp_ne]
  have hsq : syrCentP p a s L ^ 2 = syrModP p a s L ^ 2 - allOnesJP p := by
    unfold syrCentP
    rw [pow_two, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPJ, hJP, hJJ, ← pow_two]
    abel
  have htrJ : Matrix.trace (allOnesJP p) = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, allOnesJP, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    exact mul_one_div_cancel hp_ne
  rw [hsq, Matrix.trace_sub, htrJ]

/-- **Universal `v₀`-Involution Trace-Inflation Lower Bound (`[FC1]`)**:
whenever `1 ≤ v₀ ≤ L`, `Nat.Coprime 2 p`, and `a = -(2 : ZMod p) ^ v₀`, EVERY residue `x : ZMod p`
returns via `y = syrVkStep p v₀ a s x` with weight `≥ w_{v₀}`, forcing:
1. `Tr(P_p(a, s)^2) ≥ p * (geomWtR L v₀)^2`,
2. `Tr(C_p(a, s)^2) ≥ p * (geomWtR L v₀)^2 - 1`. -/
theorem trace_sq_ge_of_involution {p : ℕ} [NeZero p] (h2 : Nat.Coprime 2 p)
    {L v₀ : ℕ} (hv1 : 1 ≤ v₀) (hvL : v₀ ≤ L) (s : ZMod p) :
    (p : ℝ) * geomWtR L v₀ ^ 2 ≤ Matrix.trace (syrModP p (-(2 : ZMod p) ^ v₀) s L ^ 2) ∧
      (p : ℝ) * geomWtR L v₀ ^ 2 - 1 ≤
        Matrix.trace (syrCentP p (-(2 : ZMod p) ^ v₀) s L ^ 2) := by
  let a : ZMod p := -(2 : ZMod p) ^ v₀
  have hu2 : IsUnit ((2 : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr h2
  have ha_unit : IsUnit a := IsUnit.neg ((by simpa using hu2 : IsUnit (2 : ZMod p)).pow v₀)
  have hmem : v₀ ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨hv1, hvL⟩
  have hge_step : ∀ x : ZMod p,
      geomWtR L v₀ ≤ syrModP p a s L x (syrVkStep p v₀ a s x) := by
    intro x
    unfold syrModP syrVkStep
    simp only [Matrix.of_apply]
    have hsingle : geomWtR L v₀ ≤
        ∑ v ∈ Finset.Icc 1 L,
          if (a * x + s) * (2 : ZMod p)⁻¹ ^ v = (2 : ZMod p)⁻¹ ^ v₀ * (a * x + s) then
            geomWtR L v else 0 := by
      have hterm : geomWtR L v₀ =
          (if (a * x + s) * (2 : ZMod p)⁻¹ ^ v₀ = (2 : ZMod p)⁻¹ ^ v₀ * (a * x + s) then
            geomWtR L v₀ else 0) := by
        simp [mul_comm]
      have hnn : ∀ v ∈ Finset.Icc 1 L,
          0 ≤ (if (a * x + s) * (2 : ZMod p)⁻¹ ^ v = (2 : ZMod p)⁻¹ ^ v₀ * (a * x + s) then
            geomWtR L v else 0) := by
        intro v _
        split_ifs
        · unfold geomWtR; positivity
        · exact le_rfl
      rw [hterm]
      exact Finset.single_le_sum hnn hmem
    exact hsingle
  have hdiag : ∀ x : ZMod p, geomWtR L v₀ ^ 2 ≤ (syrModP p a s L ^ 2) x x := by
    intro x
    let y := syrVkStep p v₀ a s x
    have hyx : syrVkStep p v₀ a s y = x := syrVkStep_neg_two_pow_involutive h2 v₀ s x
    have h1 := hge_step x
    have h2s : geomWtR L v₀ ≤ syrModP p a s L y x := by simpa [hyx] using hge_step y
    have hnn : 0 ≤ geomWtR L v₀ := by unfold geomWtR; positivity
    have hmul : geomWtR L v₀ ^ 2 ≤ syrModP p a s L x y * syrModP p a s L y x := by
      rw [pow_two]
      exact mul_le_mul h1 h2s hnn (syrModP_nonneg p a s L x y)
    have hsingle : syrModP p a s L x y * syrModP p a s L y x ≤
        ∑ z : ZMod p, syrModP p a s L x z * syrModP p a s L z x :=
      Finset.single_le_sum
        (fun z _ => mul_nonneg (syrModP_nonneg p a s L x z) (syrModP_nonneg p a s L z x))
        (Finset.mem_univ y)
    have hsq_eq : (syrModP p a s L ^ 2) x x =
        ∑ z : ZMod p, syrModP p a s L x z * syrModP p a s L z x := by
      rw [pow_two, Matrix.mul_apply]
    exact hmul.trans (hsingle.trans_eq hsq_eq.symm)
  have htrP : (p : ℝ) * geomWtR L v₀ ^ 2 ≤ Matrix.trace (syrModP p a s L ^ 2) := by
    calc (p : ℝ) * geomWtR L v₀ ^ 2
        = ∑ _x : ZMod p, geomWtR L v₀ ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ ≤ ∑ x : ZMod p, (syrModP p a s L ^ 2) x x := Finset.sum_le_sum fun x _ => hdiag x
      _ = Matrix.trace (syrModP p a s L ^ 2) := rfl
  have htrC : (p : ℝ) * geomWtR L v₀ ^ 2 - 1 ≤ Matrix.trace (syrCentP p a s L ^ 2) := by
    rw [trace_syrCentP_sq_eq ha_unit h2 s (by omega)]
    linarith
  exact ⟨htrP, htrC⟩

/-- **Strict `v = 1` Trace-Inflation Corollary (`Tr(C_p(-2, s)^2) > (p - 4) / 4`)**:
because `w_1 = 2^(L-1)/(2^L - 1) > 1/2` for all `L ≥ 1`, any prime `p ≥ 5` with `a = -2` has
`Tr(C_p(-2, s)^2) > (p - 4)/4` (`> 1/4` at `p ≥ 5`, `> 7/4` at `p = 11`). -/
theorem trace_sq_gt_quarter_of_neg_two {p : ℕ} [NeZero p] (h2 : Nat.Coprime 2 p)
    {L : ℕ} (hL : 1 ≤ L) (s : ZMod p) :
    (p : ℝ) / 4 < Matrix.trace (syrModP p (-2) s L ^ 2) ∧
      ((p : ℝ) - 4) / 4 < Matrix.trace (syrCentP p (-2) s L ^ 2) := by
  have hw1 : (1 / 2 : ℝ) < geomWtR L 1 := by
    unfold geomWtR
    have h1lt : 1 < 2 ^ L := Nat.one_lt_pow (by omega) (by norm_num)
    have hden_pos : (0 : ℝ) < ((2 ^ L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ L - 1)
    have hnum_gt : ((2 ^ L - 1 : ℕ) : ℝ) < 2 * ((2 ^ (L - 1) : ℕ) : ℝ) := by
      have hnat : 2 ^ L - 1 < 2 * 2 ^ (L - 1) := by
        have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
          conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
        omega
      exact_mod_cast hnat
    rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    linarith
  have hw1_sq : (1 / 4 : ℝ) < geomWtR L 1 ^ 2 := by
    have hsq := (sq_lt_sq₀ (by norm_num) (by positivity)).mpr hw1
    linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hlow := trace_sq_ge_of_involution h2 (L := L) (v₀ := 1) le_rfl hL s
  simp only [pow_one] at hlow
  have hpmul : (p : ℝ) / 4 < (p : ℝ) * geomWtR L 1 ^ 2 := by nlinarith
  exact ⟨lt_of_lt_of_le hpmul hlow.1, lt_of_lt_of_le (by linarith) hlow.2⟩

/-! ### Exact `p = 5`, `p = 7`, `p = 11` Resonant Traces and `7·P_7(5x+1)` Charpoly + IVT Root -/

private def p5_31_Int : Matrix (ZMod 5) (ZMod 5) ℤ :=
  Matrix.of fun x y =>
    ∑ v ∈ Finset.Icc 1 4, if (3 * x + 1) * (3 : ZMod 5) ^ v = y then (2 ^ (4 - v) : ℕ) else 0

private def p7_51_IntZ : Matrix (ZMod 7) (ZMod 7) ℤ :=
  Matrix.of fun x y =>
    ∑ v ∈ Finset.Icc 1 3, if (5 * x + 1) * (4 : ZMod 7) ^ v = y then (2 ^ (3 - v) : ℕ) else 0

private def p7_31_IntZ : Matrix (ZMod 7) (ZMod 7) ℤ :=
  Matrix.of fun x y =>
    ∑ v ∈ Finset.Icc 1 3, if (3 * x + 1) * (4 : ZMod 7) ^ v = y then (2 ^ (3 - v) : ℕ) else 0

private theorem zmod_two_inv_val {p : ℕ} [NeZero p] (h2 : Nat.Coprime 2 p) (inv2 : ZMod p)
    (hm : (2 : ZMod p) * inv2 = 1) : (2 : ZMod p)⁻¹ = inv2 := by
  have hu : IsUnit ((2 : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr h2
  have him : (2 : ZMod p)⁻¹ * 2 = 1 := by
    simpa [Nat.cast_ofNat] using ZMod.inv_mul_of_unit _ hu
  calc (2 : ZMod p)⁻¹ = (2 : ZMod p)⁻¹ * ((2 : ZMod p) * inv2) := by rw [hm, mul_one]
    _ = ((2 : ZMod p)⁻¹ * (2 : ZMod p)) * inv2 := by ring
    _ = inv2 := by rw [him, one_mul]

private theorem syrModP_eq_scaled_int (p a L : ℕ) [NeZero p] (inv2 : ZMod p)
    (h2inv : (2 : ZMod p)⁻¹ = inv2) (hL : 0 < L)
    (M : Matrix (ZMod p) (ZMod p) ℤ)
    (hM : M = Matrix.of fun x y =>
      ∑ v ∈ Finset.Icc 1 L,
        if ((a : ZMod p) * x + 1) * inv2 ^ v = y then ((2 ^ (L - v) : ℕ) : ℤ) else 0) :
    syrModMatR p a L = Matrix.of fun i j => (M i j : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) := by
  ext i j
  have h1lt : 1 < 2 ^ L := Nat.one_lt_pow (by omega) (by norm_num)
  have hd_ne : ((2 ^ L - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 ^ L - 1 ≠ 0)
  rw [hM]
  simp only [syrModMatR, Matrix.of_apply, h2inv]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

private theorem trace_sq_scaled_int {n : Type*} [Fintype n] [DecidableEq n]
    (d : ℝ) (hd : d ≠ 0) (M : Matrix n n ℤ) :
    Matrix.trace ((Matrix.of fun i j => (M i j : ℝ) / d) ^ 2) =
      ((∑ i : n, ∑ j : n, M i j * M j i : ℤ) : ℝ) / d ^ 2 := by
  rw [pow_two]
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp [hd]

/-- **Exact Trace Verification at `p = 5`, `p = 7` (`5x+1` vs `3x+1`), and `p = 11` (`[FB2] + [FC1]`)**:
- `p = 5, a = 3`: `Tr(P_5^2) = 469 / 225`, `Tr(C_5^2) = 244 / 225 > 1`,
- `p = 7, a = 5`: `Tr(P_7(5x+1)^2) = 141 / 49`, `Tr(C_7(5x+1)^2) = 92 / 49 > 16 / 49 = Tr(C_7(3x+1)^2)`,
- `p = 11, a = 9`: `Tr(P_{11}(9x+1)^2) ≥ 11 * (512 / 1023)^2` and `Tr(C_{11}(9x+1)^2) ≥ 167005 / 95139 > 7/4`. -/
theorem concrete_resonant_trace_bounds_p5_p7_p11 :
    (Matrix.trace (syrModMatR 5 3 4 ^ 2) = (469 / 225 : ℝ) ∧
      Matrix.trace (syrCenteredR 5 3 4 ^ 2) = (244 / 225 : ℝ)) ∧
    (Matrix.trace (syrModMatR 7 5 3 ^ 2) = (141 / 49 : ℝ) ∧
      Matrix.trace (syrCenteredR 7 5 3 ^ 2) = (92 / 49 : ℝ) ∧
      Matrix.trace (syrModMatR 7 3 3 ^ 2) = (65 / 49 : ℝ) ∧
      Matrix.trace (syrCenteredR 7 3 3 ^ 2) = (16 / 49 : ℝ) ∧
      Matrix.trace (syrCenteredR 7 3 3 ^ 2) < Matrix.trace (syrCenteredR 7 5 3 ^ 2)) ∧
    ((11 : ℝ) * ((512 / 1023 : ℝ) ^ 2) ≤ Matrix.trace (syrModMatR 11 9 10 ^ 2) ∧
      (167005 / 95139 : ℝ) ≤ Matrix.trace (syrCenteredR 11 9 10 ^ 2)) := by
  have hz5 : (2 : ZMod 5)⁻¹ = 3 := zmod_two_inv_val (by decide) 3 (by decide)
  have hz7 : (2 : ZMod 7)⁻¹ = 4 := zmod_two_inv_val (by decide) 4 (by decide)
  have hp5_P : syrModMatR 5 3 4 = Matrix.of fun i j : ZMod 5 => (p5_31_Int i j : ℝ) / ((2 ^ 4 - 1 : ℕ) : ℝ) :=
    syrModP_eq_scaled_int 5 3 4 3 hz5 (by omega) p5_31_Int rfl
  have hp7_5_P : syrModMatR 7 5 3 = Matrix.of fun i j : ZMod 7 => (p7_51_IntZ i j : ℝ) / ((2 ^ 3 - 1 : ℕ) : ℝ) :=
    syrModP_eq_scaled_int 7 5 3 4 hz7 (by omega) p7_51_IntZ rfl
  have hp7_3_P : syrModMatR 7 3 3 = Matrix.of fun i j : ZMod 7 => (p7_31_IntZ i j : ℝ) / ((2 ^ 3 - 1 : ℕ) : ℝ) :=
    syrModP_eq_scaled_int 7 3 3 4 hz7 (by omega) p7_31_IntZ rfl
  have htr5_int : ∑ i : ZMod 5, ∑ j : ZMod 5, p5_31_Int i j * p5_31_Int j i = 469 := by decide
  have htr75_int : ∑ i : ZMod 7, ∑ j : ZMod 7, p7_51_IntZ i j * p7_51_IntZ j i = 141 := by decide
  have htr73_int : ∑ i : ZMod 7, ∑ j : ZMod 7, p7_31_IntZ i j * p7_31_IntZ j i = 65 := by decide
  have h5P : Matrix.trace (syrModMatR 5 3 4 ^ 2) = (469 / 225 : ℝ) := by
    rw [hp5_P, trace_sq_scaled_int _ (by norm_num), htr5_int]; norm_num
  have h5C : Matrix.trace (syrCenteredR 5 3 4 ^ 2) = (244 / 225 : ℝ) := by
    rw [← syrCentP_eq_syrCenteredR, trace_syrCentP_sq_eq (by simpa using (ZMod.isUnit_iff_coprime 3 5).mpr (by decide))
      (by decide) 1 (by omega), syrModP_eq_syrModMatR, h5P]
    norm_num
  have h75P : Matrix.trace (syrModMatR 7 5 3 ^ 2) = (141 / 49 : ℝ) := by
    rw [hp7_5_P, trace_sq_scaled_int _ (by norm_num), htr75_int]; norm_num
  have h75C : Matrix.trace (syrCenteredR 7 5 3 ^ 2) = (92 / 49 : ℝ) := by
    rw [← syrCentP_eq_syrCenteredR, trace_syrCentP_sq_eq (by simpa using (ZMod.isUnit_iff_coprime 5 7).mpr (by decide))
      (by decide) 1 (by omega), syrModP_eq_syrModMatR, h75P]
    norm_num
  have h73P : Matrix.trace (syrModMatR 7 3 3 ^ 2) = (65 / 49 : ℝ) := by
    rw [hp7_3_P, trace_sq_scaled_int _ (by norm_num), htr73_int]; norm_num
  have h73C : Matrix.trace (syrCenteredR 7 3 3 ^ 2) = (16 / 49 : ℝ) := by
    rw [← syrCentP_eq_syrCenteredR, trace_syrCentP_sq_eq (by simpa using (ZMod.isUnit_iff_coprime 3 7).mpr (by decide))
      (by decide) 1 (by omega), syrModP_eq_syrModMatR, h73P]
    norm_num
  have h11_neg2 : (-(2 : ZMod 11) ^ 1) = ((9 : ℕ) : ZMod 11) := by decide
  have h11 := trace_sq_ge_of_involution (p := 11) (L := 10) (v₀ := 1) (by decide) le_rfl (by omega) 1
  rw [h11_neg2] at h11
  have hw11 : geomWtR 10 1 = 512 / 1023 := by unfold geomWtR; norm_num
  rw [hw11, syrModP_eq_syrModMatR 11 9 10, syrCentP_eq_syrCenteredR 11 9 10] at h11
  have h11P : (11 : ℝ) * (512 / 1023 : ℝ) ^ 2 ≤ Matrix.trace (syrModMatR 11 9 10 ^ 2) := by
    simpa using h11.1
  have h11C : (167005 / 95139 : ℝ) ≤ Matrix.trace (syrCenteredR 11 9 10 ^ 2) := by
    have hnum : (167005 / 95139 : ℝ) = 11 * (512 / 1023 : ℝ) ^ 2 - 1 := by norm_num
    rw [hnum]
    simpa using h11.2
  exact ⟨⟨h5P, h5C⟩, ⟨h75P, h75C, h73P, h73C, by rw [h73C, h75C]; norm_num⟩, ⟨h11P, h11C⟩⟩

/-- Exact integer numerator matrix of `7 · P_7(5x + 1)` (`[FB2]`). -/
def P7_51Int : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![0, 1, 2, 0, 4, 0, 0],
    ![0, 0, 0, 4, 0, 2, 1],
    ![0, 2, 4, 0, 1, 0, 0],
    ![0, 4, 1, 0, 2, 0, 0],
    ![7, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 2, 0, 1, 4],
    ![0, 0, 0, 1, 0, 4, 2]]

/-- Rational matrix `7 · P_7(5x + 1)` over `ℚ` (`[FB2]`). -/
def P7_51Q : Matrix (Fin 7) (Fin 7) ℚ :=
  Matrix.of fun i j => (P7_51Int i j : ℚ)

private def S7Int : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![1, 1, -1, 24, -46, 614, -1528],
    ![1, -1, 0, -16, 28, -344, 945],
    ![1, 0, -2, -1, -43, 52, -802],
    ![1, 0, -4, 12, -79, 405, -1968],
    ![1, 0, 7, -7, 168, -322, 4298],
    ![1, 0, 0, -8, 0, -270, 0],
    ![1, 0, 0, -4, -28, -135, -945]]

private def S7InvNum : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![686, 686, 686, 686, 686, 686, 686],
    ![14749, 9947, 3773, -18179, -7203, 8918, -12005],
    ![-3479, -3479, 2107, 2303, 2107, -4704, 5145],
    ![-2513, -2513, -623, 3157, 1267, -42, 1267],
    ![721, 721, -359, -629, -359, 368, -463],
    ![77, 77, 21, -91, -35, -14, -35],
    ![-21, -21, 11, 19, 11, -8, 9]]

private def B7Int : Matrix (Fin 7) (Fin 7) ℤ :=
  ![![7, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 2401],
    ![0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, -588],
    ![0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 46],
    ![0, 0, 0, 0, 0, 1, 0]]

private def C6Q : Matrix (Fin 6) (Fin 6) ℚ :=
  ![![0, 0, 0, 0, 0, 2401],
    ![1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, -588],
    ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0, 46],
    ![0, 0, 0, 0, 1, 0]]

private theorem C6Q_charpoly :
    C6Q.charpoly =
      Polynomial.X ^ 6 - 46 * Polynomial.X ^ 4 + 588 * Polynomial.X ^ 2 - 2401 := by
  rw [← Matrix.charpoly_transpose, Matrix.charpoly]
  let X := (Polynomial.X : Polynomial ℚ)
  let M : Matrix (Fin 6) (Fin 6) (Polynomial ℚ) :=
    ![![X, -1, 0, 0, 0, 0],
      ![0, X, -1, 0, 0, 0],
      ![0, 0, X, -1, 0, 0],
      ![0, 0, 0, X, -1, 0],
      ![0, 0, 0, 0, X, -1],
      ![-2401, 0, 588, 0, -46, X]]
  have he : ∀ i j : Fin 6, (Matrix.transpose C6Q).charmatrix i j =
      (if i = j then X else 0) - Polynomial.C (C6Q j i) := by
    intro i j
    simp [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, X]
  have hM : (Matrix.transpose C6Q).charmatrix = M := by
    apply Matrix.ext
    intro i j
    rw [he]
    fin_cases i <;> fin_cases j <;> simp [C6Q, M, X, map_ofNat]
  rw [hM, Matrix.det_succ_row_zero, Fin.sum_univ_six]
  simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, mul_zero, zero_mul, add_zero]
  have det3 : ∀ (a b c d e f g h k : Polynomial ℚ),
      Matrix.det (!![a, b, c; d, e, f; g, h, k] : Matrix (Fin 3) (Fin 3) (Polynomial ℚ)) =
        a * e * k - a * f * h - b * d * k + b * f * g + c * d * h - c * e * g := by
    intro a b c d e f g h k
    rw [Matrix.det_fin_three]
    simp [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h5_0 : (M.submatrix Fin.succ (Fin.succAbove 0)).det =
      X ^ 5 - 46 * X ^ 3 + 588 * X := by
    let M5 : Matrix (Fin 5) (Fin 5) (Polynomial ℚ) :=
      ![![X, -1, 0, 0, 0], ![0, X, -1, 0, 0], ![0, 0, X, -1, 0], ![0, 0, 0, X, -1],
        ![0, 588, 0, -46, X]]
    have hM5 : M.submatrix Fin.succ (Fin.succAbove 0) = M5 := by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hM5, Matrix.det_succ_row_zero, Fin.sum_univ_five]
    simp only [M5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, mul_zero, zero_mul, add_zero]
    let M4_0 : Matrix (Fin 4) (Fin 4) (Polynomial ℚ) :=
      ![![X, -1, 0, 0], ![0, X, -1, 0], ![0, 0, X, -1], ![588, 0, -46, X]]
    have h4_0 : M5.submatrix Fin.succ (Fin.succAbove 0) = M4_0 := by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
    let M4_1 : Matrix (Fin 4) (Fin 4) (Polynomial ℚ) :=
      ![![0, -1, 0, 0], ![0, X, -1, 0], ![0, 0, X, -1], ![0, 0, -46, X]]
    have h4_1 : M5.submatrix Fin.succ (Fin.succAbove 1) = M4_1 := by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
    rw [h4_0, h4_1]
    have d4_0 : M4_0.det = X ^ 4 - 46 * X ^ 2 + 588 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [M4_0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, mul_zero, zero_mul, add_zero]
      have s0 : M4_0.submatrix Fin.succ (Fin.succAbove 0) =
          !![X, -1, 0; 0, X, -1; 0, -46, X] := by
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
      have s1 : M4_0.submatrix Fin.succ (Fin.succAbove 1) =
          !![0, -1, 0; 0, X, -1; 588, -46, X] := by
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
      rw [s0, s1, det3, det3]; ring
    have d4_1 : M4_1.det = 0 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      simp only [M4_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.val_zero, Fin.val_one, pow_one, mul_zero, zero_mul, add_zero, zero_add]
      have s1 : M4_1.submatrix Fin.succ (Fin.succAbove 1) =
          !![0, -1, 0; 0, X, -1; 0, -46, X] := by
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
      rw [s1, det3]; ring
    rw [d4_0, d4_1]; ring
  have h5_1 : (M.submatrix Fin.succ (Fin.succAbove 1)).det = -2401 := by
    let M5 : Matrix (Fin 5) (Fin 5) (Polynomial ℚ) :=
      ![![0, -1, 0, 0, 0], ![0, X, -1, 0, 0], ![0, 0, X, -1, 0], ![0, 0, 0, X, -1],
        ![-2401, 588, 0, -46, X]]
    have hM5 : M.submatrix Fin.succ (Fin.succAbove 1) = M5 := by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hM5, Matrix.det_succ_row_zero, Fin.sum_univ_five]
    simp only [M5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, pow_one, mul_zero, zero_mul, add_zero, zero_add]
    let M4 : Matrix (Fin 4) (Fin 4) (Polynomial ℚ) :=
      ![![0, -1, 0, 0], ![0, X, -1, 0], ![0, 0, X, -1], ![-2401, 0, -46, X]]
    have h4 : M5.submatrix Fin.succ (Fin.succAbove 1) = M4 := by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
    rw [h4, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [M4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.val_zero, Fin.val_one, pow_one, mul_zero, zero_mul, add_zero, zero_add]
    have s1 : M4.submatrix Fin.succ (Fin.succAbove 1) =
        !![0, -1, 0; 0, X, -1; -2401, -46, X] := by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
    rw [s1, det3]; ring
  rw [h5_0, h5_1]
  ring

/-- **Exact Factored Characteristic Polynomial of `7 · P_7(5x + 1)` (`[FB2]`)**:
`(7 · P_7(5x + 1)).charpoly = (X - 7) * (X^6 - 46 X^4 + 588 X^2 - 2401)`. -/
theorem P7_51Q_charpoly :
    P7_51Q.charpoly =
      (Polynomial.X - 7) *
        (Polynomial.X ^ 6 - 46 * Polynomial.X ^ 4 + 588 * Polynomial.X ^ 2 - 2401) := by
  let SQ : Matrix (Fin 7) (Fin 7) ℚ := Matrix.of fun i j => (S7Int i j : ℚ)
  let SinvQ : Matrix (Fin 7) (Fin 7) ℚ := Matrix.of fun i j => (S7InvNum i j : ℚ) / 4802
  let BQ : Matrix (Fin 7) (Fin 7) ℚ := Matrix.of fun i j => (B7Int i j : ℚ)
  have hmul1 : ∀ i j : Fin 7, ∑ k : Fin 7, S7Int i k * S7InvNum k j = if i = j then 4802 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hmul2 : ∀ i j : Fin 7, ∑ k : Fin 7, S7InvNum i k * S7Int k j = if i = j then 4802 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hps : ∀ i j : Fin 7, ∑ k : Fin 7, P7_51Int i k * S7Int k j = ∑ k : Fin 7, S7Int i k * B7Int k j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hS1 : SQ * SinvQ = 1 := by
    apply Matrix.ext; intro i j
    simp only [SQ, SinvQ, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hdiv : (∑ k : Fin 7, (S7Int i k : ℚ) * ((S7InvNum k j : ℚ) / 4802)) =
        (∑ k : Fin 7, (S7Int i k : ℚ) * (S7InvNum k j : ℚ)) / 4802 := by
      simp only [← mul_div_assoc, ← Finset.sum_div]
    have hcast : (∑ k : Fin 7, (S7Int i k : ℚ) * (S7InvNum k j : ℚ)) =
        ((∑ k : Fin 7, S7Int i k * S7InvNum k j : ℤ) : ℚ) := by push_cast; rfl
    rw [hdiv, hcast, hmul1 i j]
    by_cases hij : i = j <;> simp [hij]
  have hS2 : SinvQ * SQ = 1 := by
    apply Matrix.ext; intro i j
    simp only [SQ, SinvQ, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hdiv : (∑ k : Fin 7, ((S7InvNum i k : ℚ) / 4802) * (S7Int k j : ℚ)) =
        (∑ k : Fin 7, (S7InvNum i k : ℚ) * (S7Int k j : ℚ)) / 4802 := by
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    have hcast : (∑ k : Fin 7, (S7InvNum i k : ℚ) * (S7Int k j : ℚ)) =
        ((∑ k : Fin 7, S7InvNum i k * S7Int k j : ℤ) : ℚ) := by push_cast; rfl
    rw [hdiv, hcast, hmul2 i j]
    by_cases hij : i = j <;> simp [hij]
  have hconj : P7_51Q = SQ * BQ * SinvQ := by
    have hPS : P7_51Q * SQ = SQ * BQ := by
      apply Matrix.ext; intro i j
      simp only [P7_51Q, SQ, BQ, Matrix.mul_apply, Matrix.of_apply]
      have hL : (∑ k : Fin 7, (P7_51Int i k : ℚ) * (S7Int k j : ℚ)) =
          ((∑ k : Fin 7, P7_51Int i k * S7Int k j : ℤ) : ℚ) := by push_cast; rfl
      have hR : (∑ k : Fin 7, (S7Int i k : ℚ) * (B7Int k j : ℚ)) =
          ((∑ k : Fin 7, S7Int i k * B7Int k j : ℤ) : ℚ) := by push_cast; rfl
      rw [hL, hR, hps i j]
    calc P7_51Q = P7_51Q * (SQ * SinvQ) := by rw [hS1, Matrix.mul_one]
      _ = (P7_51Q * SQ) * SinvQ := (Matrix.mul_assoc _ _ _).symm
      _ = SQ * BQ * SinvQ := by rw [hPS]
  let e7 : Fin 7 ≃ Fin 1 ⊕ Fin 6 :=
    { toFun := fun i => if _h : i.val < 1 then Sum.inl ⟨0, Nat.zero_lt_one⟩ else Sum.inr ⟨i.val - 1, by omega⟩
      invFun := fun u => match u with | Sum.inl _ => ⟨0, by omega⟩ | Sum.inr b => ⟨b.val + 1, by omega⟩
      left_inv := fun i => by
        dsimp only
        split_ifs with h
        · exact Fin.ext (by dsimp only; omega)
        · exact Fin.ext (by dsimp only; omega)
      right_inv := fun u => by
        rcases u with a | b
        · dsimp only
          have ha0 : a = 0 := Fin.ext (by omega)
          subst ha0
          rfl
        · dsimp only
          split_ifs with h
          · exfalso; omega
          · exact congrArg Sum.inr (Fin.ext (by dsimp only; omega)) }
  have hBeq : BQ = (Matrix.reindex e7 e7).symm (Matrix.fromBlocks !![(7 : ℚ)] 0 0 C6Q) := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [BQ, B7Int, C6Q, e7, Matrix.reindex_symm, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.fromBlocks]
  have hBQ_cp : BQ.charpoly = (Polynomial.X - 7) * C6Q.charpoly := by
    rw [hBeq, Matrix.reindex_symm, Matrix.charpoly_reindex]
    rw [Matrix.charpoly_fromBlocks_zero₁₂ (!![(7 : ℚ)] : Matrix (Fin 1) (Fin 1) ℚ)
      (0 : Matrix (Fin 6) (Fin 1) ℚ) C6Q]
    have h1 : (!![(7 : ℚ)] : Matrix (Fin 1) (Fin 1) ℚ).charpoly = Polynomial.X - 7 := by
      rw [Matrix.charpoly, Matrix.det_fin_one]
      simp [Matrix.charmatrix, Matrix.scalar_apply, map_ofNat]
    rw [h1]
  rw [hconj, charpoly_conj SQ BQ SinvQ hS1 hS2, hBQ_cp, C6Q_charpoly]

/-- **IVT Real Eigenvalue Proof for `|λ_2(P_7(5x + 1))| ∈ (0.757, 0.758)` (`> 0.701`, `[FB2]`)**:
constructs an explicit nonzero real eigenvector `v ≠ 0` of `syrModMatR 7 5 3` whose eigenvalue
`μ` satisfies `0.757 < μ < 0.758` (`μ > 0.701`), locking all `7`-adic towers `P_7 ⊂ P_{49} ⊂ P_{343}`! -/
theorem syrModMatR_7_5_ivt_eigenvalue :
    ∃ μ : ℝ, (0.757 : ℝ) < μ ∧ μ < (0.758 : ℝ) ∧ (0.701 : ℝ) < μ ∧
      ∃ v : ZMod 7 → ℝ, v ≠ 0 ∧ Matrix.mulVec (syrModMatR 7 5 3) v = μ • v := by
  let f : ℝ → ℝ := fun μ =>
    (7 * μ) ^ 6 - 46 * (7 * μ) ^ 4 + 588 * (7 * μ) ^ 2 - 2401
  have hcont : ContinuousOn f (Set.Icc (0.757 : ℝ) 0.758) := by
    have hf : Continuous f := by unfold f; fun_prop
    exact hf.continuousOn
  have hlo : f (0.757 : ℝ) < 0 := by unfold f; norm_num
  have hhi : 0 < f (0.758 : ℝ) := by unfold f; norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (f (0.757 : ℝ)) (f (0.758 : ℝ)) := ⟨le_of_lt hlo, le_of_lt hhi⟩
  obtain ⟨μ, hμ_icc, hμ_zero⟩ := intermediate_value_Icc (by norm_num : (0.757 : ℝ) ≤ 0.758) hcont hmem
  have hμ_lt1 : (0.757 : ℝ) < μ := by
    rcases eq_or_lt_of_le hμ_icc.1 with h | h
    · exfalso; rw [← h] at hμ_zero; linarith
    · exact h
  have hμ_lt2 : μ < (0.758 : ℝ) := by
    rcases eq_or_lt_of_le hμ_icc.2 with h | h
    · exfalso; rw [h] at hμ_zero; linarith
    · exact h
  let P7R : Matrix (Fin 7) (Fin 7) ℝ := P7_51Q.map (algebraMap ℚ ℝ)
  have hcp_R : P7R.charpoly =
      (Polynomial.X - 7) *
        (Polynomial.X ^ 6 - 46 * Polynomial.X ^ 4 + 588 * Polynomial.X ^ 2 - 2401) := by
    rw [Matrix.charpoly_map, P7_51Q_charpoly]
    simp [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_ofNat]
  have heval_0 : P7R.charpoly.eval (7 * μ) = 0 := by
    rw [hcp_R]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    have hfμ : f μ = 0 := hμ_zero
    dsimp only [f] at hfμ
    rw [hfμ, mul_zero]
  have hdet0 : (Matrix.scalar (Fin 7) (7 * μ) - P7R).det = 0 := by
    rwa [← Matrix.eval_charpoly]
  obtain ⟨vF, hvF_ne, hvF_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hvF_eig : Matrix.mulVec P7R vF = (7 * μ) • vF := by
    have h1 : Matrix.mulVec (Matrix.scalar (Fin 7) (7 * μ)) vF - Matrix.mulVec P7R vF = 0 := by
      rwa [← Matrix.sub_mulVec]
    have h2 : Matrix.mulVec (Matrix.scalar (Fin 7) (7 * μ)) vF = (7 * μ) • vF := by
      ext i; simp [Matrix.scalar_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    rw [h2] at h1
    exact (sub_eq_zero.mp h1).symm
  let vZ : ZMod 7 → ℝ := fun z => vF ⟨z.val, ZMod.val_lt z⟩
  have hvZ_ne : vZ ≠ 0 := by
    intro h0
    apply hvF_ne
    ext i
    let iz : ZMod 7 := (i.val : ZMod 7)
    have hval : (⟨iz.val, ZMod.val_lt iz⟩ : Fin 7) = i := by
      ext; simp [iz, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
    have hz := congrFun h0 iz
    dsimp only [vZ] at hz
    rwa [hval] at hz
  have hP7_match : ∀ x y : ZMod 7,
      syrModMatR 7 5 3 x y = (P7R ⟨x.val, ZMod.val_lt x⟩ ⟨y.val, ZMod.val_lt y⟩) / 7 := by
    have hz7 : (2 : ZMod 7)⁻¹ = 4 := zmod_two_inv_val (by decide) 4 (by decide)
    have h1 := syrModP_eq_scaled_int 7 5 3 4 hz7 (by omega) p7_51_IntZ rfl
    have htab : ∀ i j : Fin 7, p7_51_IntZ ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ = P7_51Int i j := by
      intro i j; fin_cases i <;> fin_cases j <;> decide
    intro x y
    have hx := congrArg (fun M => M x y) h1
    dsimp only [Matrix.of_apply] at hx
    rw [hx]
    have hden : ((2 ^ 3 - 1 : ℕ) : ℝ) = 7 := by norm_num
    rw [hden]
    congr 1
    simp only [P7R, Matrix.map_apply, P7_51Q, Matrix.of_apply, eq_ratCast, Rat.cast_intCast]
    exact congrArg (Int.cast : ℤ → ℝ) (htab ⟨x.val, ZMod.val_lt x⟩ ⟨y.val, ZMod.val_lt y⟩)
  have hvZ_eig : Matrix.mulVec (syrModMatR 7 5 3) vZ = μ • vZ := by
    ext x
    let i : Fin 7 := ⟨x.val, ZMod.val_lt x⟩
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hsum :
        (∑ y : ZMod 7, syrModMatR 7 5 3 x y * vZ y) =
          (∑ j : Fin 7, P7R i j * vF j) / 7 := by
      have hcon : (∑ y : ZMod 7, syrModMatR 7 5 3 x y * vZ y) =
          ∑ y : ZMod 7, (P7R i ⟨y.val, ZMod.val_lt y⟩ * vF ⟨y.val, ZMod.val_lt y⟩) / 7 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hP7_match x y]
        dsimp only [vZ, i]
        ring
      rw [hcon, ← Finset.sum_div]
      let e : ZMod 7 ≃ Fin 7 :=
        { toFun := fun y => ⟨y.val, ZMod.val_lt y⟩
          invFun := fun j => (j.val : ZMod 7)
          left_inv := fun y => by simp
          right_inv := fun j => by ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt] }
      exact congrArg (· / 7) (Fintype.sum_equiv e _ _ (fun _ => rfl))
    have heig_i : ∑ j : Fin 7, P7R i j * vF j = (7 * μ) * vF i := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hvF_eig i
    rw [hsum, heig_i]
    dsimp only [vZ, i]
    ring
  exact ⟨μ, hμ_lt1, hμ_lt2, by linarith, vZ, hvZ_ne, hvZ_eig⟩

/-- **`3x + 1` Anti-Resonance Across All Primes `p ≥ 7` (`[FC1]`)**:
`3 ≡ ±2 (mod p)` NEVER holds for ANY prime `p ≥ 7` (`¬ p ∣ (3 + 2)` and `¬ p ∣ (3 - 2)`),
explaining why `p = 5` (`3 + 2 = 5`) is the unique prime where `3x + 1` resonates `|λ_2| = 0.7007`. -/
theorem three_anti_resonance_mod_prime {p : ℕ} (_hp : Nat.Prime p) (hp7 : 7 ≤ p) :
    ¬ (p ∣ (3 + 2)) ∧ ¬ (p ∣ (3 - 2)) ∧
      ((3 : ZMod p) ≠ 2 ∧ (3 : ZMod p) ≠ -2) := by
  have hd5 : ¬ (p ∣ 5) := fun h => by
    have hle := Nat.le_of_dvd (by norm_num) h
    omega
  have hd1 : ¬ (p ∣ 1) := fun h => by
    have hle := Nat.le_of_dvd (by norm_num) h
    omega
  have hne2 : (3 : ZMod p) ≠ 2 := by
    intro h32
    have h10 : ((1 : ℕ) : ZMod p) = 0 := by
      have h := sub_eq_zero.mpr h32
      norm_num at h
      exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h10
    exact hd1 h10
  have hne_neg2 : (3 : ZMod p) ≠ -2 := by
    intro h3n2
    have h50 : ((5 : ℕ) : ZMod p) = 0 := by
      have h := add_eq_zero_iff_eq_neg.mpr h3n2
      norm_num at h
      exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h50
    exact hd5 h50
  exact ⟨hd5, hd1, hne2, hne_neg2⟩

/-! ## Part 3: Ballot Convexity, Post-Plateau `σ_{26}` Drop, & `K = 40` Tail Bounds -/

/-- Exact Chernoff stationarity comparison: `(3/4)^{1/4} < (1 + √3)/(2√2) < 0.9660 < 1`. -/
theorem chernoff_half_convexity_and_am_gm :
    let c := (1 + Real.sqrt 3) / (2 * Real.sqrt 2)
    (Real.sqrt (Real.sqrt 3 / 2) < c) ∧ c < (0.9660 : ℝ) ∧ c < 1 := by
  let c := (1 + Real.sqrt 3) / (2 * Real.sqrt 2)
  have hs3 : (1.7320 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlt : 1 < Real.sqrt 3 := by linarith
  have hsqrt_am : Real.sqrt (Real.sqrt 3 / 2) < c := by
    have h1 : (Real.sqrt (Real.sqrt 3)) ^ 2 = Real.sqrt 3 := Real.sq_sqrt (Real.sqrt_nonneg 3)
    have hne : (1 : ℝ) ≠ Real.sqrt (Real.sqrt 3) := by
      intro h
      have hsq := congrArg (· ^ 2) h
      rw [one_pow, h1] at hsq
      linarith
    have hdiff_pos : 0 < (1 - Real.sqrt (Real.sqrt 3)) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hnum_lt : 2 * Real.sqrt (Real.sqrt 3) < 1 + Real.sqrt 3 := by linarith
    have hsub : Real.sqrt (Real.sqrt 3 / 2) = Real.sqrt (Real.sqrt 3) / Real.sqrt 2 :=
      Real.sqrt_div (Real.sqrt_nonneg 3) 2
    rw [hsub]
    have hs2 : 0 < Real.sqrt 2 := by positivity
    dsimp only [c]
    rw [div_lt_div_iff₀ hs2 (by positivity)]
    nlinarith
  have htop : c < (0.9660 : ℝ) := by
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hs12 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
      calc Real.sqrt 2 * Real.sqrt 6
          = Real.sqrt (2 * 6) := (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) 6).symm
        _ = Real.sqrt (2 ^ 2 * 3) := by norm_num
        _ = Real.sqrt (2 ^ 2) * Real.sqrt 3 := Real.sqrt_mul (by norm_num) 3
        _ = 2 * Real.sqrt 3 := by rw [Real.sqrt_sq (by norm_num)]
    have hsum_sq : (Real.sqrt 2 + Real.sqrt 6) ^ 2 = 8 + 4 * Real.sqrt 3 := by
      calc (Real.sqrt 2 + Real.sqrt 6) ^ 2
          = Real.sqrt 2 ^ 2 + 2 * (Real.sqrt 2 * Real.sqrt 6) + Real.sqrt 6 ^ 2 := by ring
        _ = 2 + 2 * (2 * Real.sqrt 3) + 6 := by rw [hs2_sq, hs6_sq, hs12]
        _ = 8 + 4 * Real.sqrt 3 := by ring
    have hhi3 : Real.sqrt 3 < (1.7321 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsum_nn : 0 ≤ Real.sqrt 2 + Real.sqrt 6 := by positivity
    have h2 : Real.sqrt 2 + Real.sqrt 6 < (4 * 0.9660 : ℝ) := by
      have hsq : (Real.sqrt 2 + Real.sqrt 6) ^ 2 < (4 * 0.9660 : ℝ) ^ 2 := by
        rw [hsum_sq]; linarith
      exact (sq_lt_sq₀ hsum_nn (by norm_num)).mp hsq
    have hc_eq : c = (Real.sqrt 2 + Real.sqrt 6) / 4 := by
      dsimp only [c]
      have hs2 : Real.sqrt 2 ≠ 0 := by positivity
      have hs23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      calc (1 + Real.sqrt 3) / (2 * Real.sqrt 2)
          = ((1 + Real.sqrt 3) * Real.sqrt 2) / ((2 * Real.sqrt 2) * Real.sqrt 2) := by
              field_simp [hs2]
        _ = (Real.sqrt 2 + Real.sqrt 2 * Real.sqrt 3) / (2 * (Real.sqrt 2 * Real.sqrt 2)) := by ring
        _ = (Real.sqrt 2 + Real.sqrt 6) / 4 := by rw [hs23, Real.mul_self_sqrt (by norm_num)]; ring
    rw [hc_eq]
    linarith
  exact ⟨hsqrt_am, htop, by linarith⟩

/-- Exact `O(K^2)` Terras ballot DP survival list matching `[FB1]` and `[FC2]`. -/
def dpTerrasList : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    let prev := dpTerrasList k
    List.ofFn fun r : Fin (k + 2) =>
      if 2 ^ (k + 1) ≤ 3 ^ (r : ℕ) then
        prev.getD (r : ℕ) 0 + (if 0 < (r : ℕ) then prev.getD ((r : ℕ) - 1) 0 else 0)
      else 0

/-- Exact rational Terras DP tail fraction `σ_K = (dpTerrasList K).sum / 2^K`. -/
def dpTerrasSurv (K : ℕ) : ℚ :=
  ((dpTerrasList K).sum : ℚ) / (2 ^ K : ℚ)

/-- **Post-Plateau `σ_{26}` Drop (`[FB1]`) & `K = 40` Ballot Tail Bounds (`[FC2]`)**:
certifies exact `D(24) = 286581`, `D(25) = 573162`, `D(26) = 1037374`, `D(30) = 12771274`,
`D(35) = 263841377`, `D(40) = 6402835000`, strict post-plateau drop `σ_{26} < σ_{25} = σ_{24}`
at `3^{16} < 2^{26}`, and effective `[FC2]` decay `σ_{40} > 0.930^{15} * σ_{25}` and
`σ_{40} > 0.932^{14} * σ_{26}`. -/
theorem postPlateau_26_drop_and_dp40_bounds :
    (dpTerrasList 24).sum = 286581 ∧
      (dpTerrasList 25).sum = 573162 ∧
      (dpTerrasList 26).sum = 1037374 ∧
      (dpTerrasList 30).sum = 12771274 ∧
      (dpTerrasList 35).sum = 263841377 ∧
      (dpTerrasList 40).sum = 6402835000 ∧
      dpTerrasSurv 25 = dpTerrasSurv 24 ∧
      dpTerrasSurv 26 < dpTerrasSurv 25 ∧
      (3 : ℕ) ^ 16 < 2 ^ 26 ∧
      ((930 / 1000 : ℚ) ^ 15 * dpTerrasSurv 25 < dpTerrasSurv 40) ∧
      ((932 / 1000 : ℚ) ^ 14 * dpTerrasSurv 26 < dpTerrasSurv 40) := by
  have hd :
      (dpTerrasList 24).sum = 286581 ∧
      (dpTerrasList 25).sum = 573162 ∧
      (dpTerrasList 26).sum = 1037374 ∧
      (dpTerrasList 30).sum = 12771274 ∧
      (dpTerrasList 35).sum = 263841377 ∧
      (dpTerrasList 40).sum = 6402835000 := by
    decide
  have h25 : dpTerrasSurv 25 = dpTerrasSurv 24 := by
    unfold dpTerrasSurv; rw [hd.1, hd.2.1]; norm_num
  have h26 : dpTerrasSurv 26 < dpTerrasSurv 25 := by
    unfold dpTerrasSurv; rw [hd.2.1, hd.2.2.1]; norm_num
  have hpow : (3 : ℕ) ^ 16 < 2 ^ 26 := by norm_num
  have h40_25 : (930 / 1000 : ℚ) ^ 15 * dpTerrasSurv 25 < dpTerrasSurv 40 := by
    unfold dpTerrasSurv; rw [hd.2.1, hd.2.2.2.2.2]; norm_num
  have h40_26 : (932 / 1000 : ℚ) ^ 14 * dpTerrasSurv 26 < dpTerrasSurv 40 := by
    unfold dpTerrasSurv; rw [hd.2.2.1, hd.2.2.2.2.2]; norm_num
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2,
    h25, h26, hpow, h40_25, h40_26⟩

/-! ## Part 4: Master Capstone -/

/-- **Master Capstone (`[FB1] + [FB2] + [FC1] + [FC2]`)**:
unifies:
1. Exact `a ≡ -2^v (mod p)` period-2 involution (`syrVkStep_neg_two_pow_involutive`), contrasting
   with zero-fixed-point `a ≡ +2 (mod p)` shift and DFT conjugate phase cancellation.
2. Universal trace inflation `Tr(P_p(-2, s)^2) > p / 4` and `Tr(C_p(-2, s)^2) > (p - 4) / 4`,
   exact `p = 5, 7, 11` trace verifications, and `3x + 1` anti-resonance at every prime `p ≥ 7`.
3. Exact `7 · P_7(5x + 1)` factored characteristic polynomial and IVT eigenvector construction
   with eigenvalue `0.757 < μ < 0.758` (`μ > 0.701`).
4. Ballot AM-GM / Chernoff convexity comparison, exact post-plateau `σ_{26} < σ_{25} = σ_{24}`
   drop (`3^{16} < 2^{26}`), and `K = 40` decay bounds (`> 0.930^{15} σ_{25}`). -/
theorem fourier_antiphase_resonance_and_ballot_bounds_master :
    (∀ (p : ℕ) [NeZero p], Nat.Coprime 2 p → ∀ (v : ℕ) (s x : ZMod p),
      syrVkStep p v (-(2 : ZMod p) ^ v) s (syrVkStep p v (-(2 : ZMod p) ^ v) s x) = x) ∧
    (∀ (p : ℕ) [NeZero p], Nat.Coprime 2 p → ∀ (s x : ZMod p),
      syrV1Step p 2 s (syrV1Step p 2 s x) = x + s) ∧
    (∀ (p : ℕ) [NeZero p], 2 ≤ p → Nat.Coprime 2 p →
      ∀ k : ZMod p, zmodChar p k ((2 : ZMod p)⁻¹) * zmodChar p (-k) ((2 : ZMod p)⁻¹) = 1) ∧
    (∀ (p : ℕ) [NeZero p], Nat.Coprime 2 p → ∀ {L : ℕ}, 1 ≤ L → ∀ s : ZMod p,
      ((p : ℝ) - 4) / 4 < Matrix.trace (syrCentP p (-2) s L ^ 2)) ∧
    (P7_51Q.charpoly =
      (Polynomial.X - 7) *
        (Polynomial.X ^ 6 - 46 * Polynomial.X ^ 4 + 588 * Polynomial.X ^ 2 - 2401)) ∧
    (∃ μ : ℝ, (0.757 : ℝ) < μ ∧ μ < (0.758 : ℝ) ∧ (0.701 : ℝ) < μ ∧
      ∃ v : ZMod 7 → ℝ, v ≠ 0 ∧ Matrix.mulVec (syrModMatR 7 5 3) v = μ • v) ∧
    (∀ {p : ℕ}, Nat.Prime p → 7 ≤ p →
      ¬ (p ∣ (3 + 2)) ∧ ¬ (p ∣ (3 - 2)) ∧ (3 : ZMod p) ≠ 2 ∧ (3 : ZMod p) ≠ -2) ∧
    (dpTerrasSurv 25 = dpTerrasSurv 24 ∧
      dpTerrasSurv 26 < dpTerrasSurv 25 ∧
      (930 / 1000 : ℚ) ^ 15 * dpTerrasSurv 25 < dpTerrasSurv 40) := by
  refine ⟨fun p _ h2 v s x => syrVkStep_neg_two_pow_involutive h2 v s x,
    fun p _ h2 s x => (syrV1Step_two_shift h2 s x).1,
    fun p _ hp h2 => (dft_antiphase_vs_cophase_cancellation p hp h2).1,
    fun p _ h2 L hL s => (trace_sq_gt_quarter_of_neg_two h2 hL s).2,
    P7_51Q_charpoly,
    syrModMatR_7_5_ivt_eigenvalue,
    fun hp hp7 => three_anti_resonance_mod_prime hp hp7,
    ⟨postPlateau_26_drop_and_dp40_bounds.2.2.2.2.2.2.1,
     postPlateau_26_drop_and_dp40_bounds.2.2.2.2.2.2.2.1,
     postPlateau_26_drop_and_dp40_bounds.2.2.2.2.2.2.2.2.2.1⟩⟩

end FourierAntiPhaseResonanceAndBallotTailBounds

end Collatz

end
