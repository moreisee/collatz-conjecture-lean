module

public import Collatz.Core
public import Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modular Eigenvalue Inheritance, Terras Stopping-Time Plateaus, and Multi-Point Coalescence

This module formalizes four clean structural theorems motivated by `[EY1]`, `[EZ1]`, `[FA1]`,
and `[FA2]`:

1. **Part 1 — Universal Divisibility Eigenvalue Inheritance (`m ∣ n → Spec(P_m) ⊆ Spec(P_n)`)**:
   - Defines the general field-valued Syracuse modular Markov operator `syrModOp K m a s L w`,
     uniform rank-1 projector `allOnesJK K m`, centered operator `syrCentModOp K m a s L w`,
     and quotient pullback matrix `projPullback K hdiv : Matrix (ZMod n) (ZMod m) K` induced by
     `ZMod.castHom hdiv (ZMod m)` for any `m ∣ n`.
   - Proves surjectivity/injectivity (`projPullback_mulVec_eq_zero`), exact dyadic inverse
     compatibility `castHom_two_inv`, exact Markov lumpability intertwining
     `P_n * Π = Π * P_m`, power intertwining `P_n^k * Π = Π * P_m^k`, centered intertwining
     `C_n * Π = Π * C_m` (via exact fiber cardinality `#{z : ZMod n | φ z = y} = n / m`),
     and `1^⊥`-preservation.
   - Deduces unconditional eigenvalue inheritance `Spec(P_m) ⊆ Spec(P_n)` and
     `Spec(C_m) ⊆ Spec(C_n)` (connecting directly to committed `syrModMatR` and `syrCenteredR`),
     instantiated on `5 ∣ 25`, `7 ∣ 49 ∣ 343`, `5 ∣ 35`, `7 ∣ 77`, `11 ∣ 77`, and `13 ∣ 169`
     (`[EY1] + [EZ1] + [FA2]`).

2. **Part 2 — General Terras Stopping-Time Plateau Theorem (`[FA1]`)**:
   - Formalizes `K`-step symbolic compressed parity words `w : Fin K → Bool`, prefix odd count
     `wordOddPrefix`, survival predicate `TerrasSurvives`, exact count `symbolicTerrasCount K`,
     and tail survival fraction `symbolicTerrasSurv K`.
   - Proves the general gap plateau theorem `terras_plateau_of_gap`: whenever `3^r < 2^K` and
     `2^(K + 1) < 3^(r + 1)`, every `K`-step survivor extends to BOTH `false` and `true` at step
     `K + 1`, forcing `symbolicTerrasSurv (K + 1) = symbolicTerrasSurv K` (`(2,1), (5,3), (8,5),
     (10,6), (13,8), (16,10), (18,11), (21,13), (24,15)`).
   - Certifies an exact `O(K^2)` DP vector `terrasVec K` matching `symbolicTerrasCount K` at
     every `K`, verifying `σ_0..σ_{11}` and the `[FA1]` plateau `σ_{24} = σ_{25} = 286581 / 2^24`.

3. **Part 3 — Exact Finite-Sum Chernoff Bound `(√2 + √6) / 4` (`[FA1]`)**:
   - Defines `terrasChernoffHalf := (1 + √3) / (2 √2) = (√2 + √6) / 4`, proves
     `0.9659 < terrasChernoffHalf < 0.9660`, proves the exact finite exponential sum identity
     `∑ w : Fin K → Bool, √(3^odd(w) / 2^K) = (2 * terrasChernoffHalf)^K`, and deduces the
     elementary Chernoff upper bounds `|{w | 2^K ≤ 3^odd(w)}| ≤ (2 * terrasChernoffHalf)^K` and
     `symbolicTerrasSurv K ≤ terrasChernoffHalf^K` without any infinite sums or measure spaces.

4. **Part 4 — Multi-Point Coalescence Equal-Odd-Count Necessity (`[EY1] + [EZ1]`)**:
   - Proves `compConst t n + 2^t ≤ 3^t` for all `t, n : ℕ`, deduces that any coalescing pair
     `compIter t a = compIter t b` with `3^t ≤ a ≤ b ≤ 2 * a` necessarily satisfies
     `compOddCount t a = compOddCount t b`, and proves simultaneous `m`-orbit affine difference
     cancellation canceling initial scale identically across `(x, x+1, ..., x+m-1)`.

5. **Part 5 — Master Capstone**: `terras_stopping_plateaus_and_modular_inheritance_master`.
-/

@[expose] public section

namespace Collatz

namespace TerrasStoppingPlateausAndModularEigenvalueInheritance

open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation

/-! ## Part 1: Universal Divisibility Eigenvalue Inheritance (`m ∣ n → Spec(P_m) ⊆ Spec(P_n)`) -/

/-- General field-valued Syracuse modular Markov operator `P_m(a, s)` on `ZMod m`
with step weights `w : ℕ → K` supported on `1 ≤ v ≤ L`. -/
noncomputable def syrModOp (K : Type*) [Field K] (m : ℕ) (a s : ZMod m) (L : ℕ)
    (w : ℕ → K) : Matrix (ZMod m) (ZMod m) K :=
  Matrix.of fun x y =>
    ∑ v ∈ Finset.Icc 1 L,
      if (a * x + s) * (2 : ZMod m)⁻¹ ^ v = y then w v else 0

/-- Uniform rank-1 stationary projector `J_m = (1 / m) • 1 1^T` over `K`. -/
noncomputable def allOnesJK (K : Type*) [Field K] (m : ℕ) : Matrix (ZMod m) (ZMod m) K :=
  (1 / (m : K)) • Matrix.of (fun _ _ => 1)

/-- Centered Syracuse operator `C_m(a, s) = P_m(a, s) - J_m` over `K`. -/
noncomputable def syrCentModOp (K : Type*) [Field K] (m : ℕ) (a s : ZMod m) (L : ℕ)
    (w : ℕ → K) : Matrix (ZMod m) (ZMod m) K :=
  syrModOp K m a s L w - allOnesJK K m

/-- Quotient pullback / Markov lumpability operator `Π : K^{ZMod m} → K^{ZMod n}`
defined by `(Π *ᵥ v)(x) = v(x mod m)` for `m ∣ n`. -/
def projPullback (K : Type*) [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    (hdiv : m ∣ n) : Matrix (ZMod n) (ZMod m) K :=
  Matrix.of fun x y => if ZMod.castHom hdiv (ZMod m) x = y then 1 else 0

theorem syrModOp_real_eq_syrModMatR (m a L : ℕ) :
    syrModOp ℝ m (a : ZMod m) 1 L
        (fun v => ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)) =
      syrModMatR m a L := rfl

theorem syrCentModOp_real_eq_syrCenteredR (m a L : ℕ) :
    syrCentModOp ℝ m (a : ZMod m) 1 L
        (fun v => ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)) =
      syrCenteredR m a L := rfl

theorem projPullback_mulVec (K : Type*) [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    (hdiv : m ∣ n) (v : ZMod m → K) :
    Matrix.mulVec (projPullback K hdiv) v = fun x => v (ZMod.castHom hdiv (ZMod m) x) := by
  ext x
  simp only [Matrix.mulVec, dotProduct, projPullback, Matrix.of_apply]
  rw [Finset.sum_eq_single (ZMod.castHom hdiv (ZMod m) x)]
  · simp
  · intro y _ hy
    have hneq : (x.cast : ZMod m) ≠ y := by simpa [ZMod.castHom_apply] using hy.symm
    simp [hneq]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem projPullback_mulVec_eq_zero (K : Type*) [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    (hdiv : m ∣ n) {v : ZMod m → K} (hv : Matrix.mulVec (projPullback K hdiv) v = 0) :
    v = 0 := by
  rw [projPullback_mulVec] at hv
  ext y
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective hdiv y
  have hpx := congrFun hv x
  simpa [hx] using hpx

theorem projPullback_mulVec_ne_zero (K : Type*) [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    (hdiv : m ∣ n) {v : ZMod m → K} (hv : v ≠ 0) :
    Matrix.mulVec (projPullback K hdiv) v ≠ 0 :=
  fun h0 => hv (projPullback_mulVec_eq_zero K hdiv h0)

theorem castHom_two_inv {m n : ℕ} [NeZero m] [NeZero n]
    (hdiv : m ∣ n) (h2n : Nat.Coprime 2 n) :
    ZMod.castHom hdiv (ZMod m) ((2 : ZMod n)⁻¹) = (2 : ZMod m)⁻¹ := by
  have h2m : Nat.Coprime 2 m := h2n.of_dvd_right hdiv
  have hu2n : IsUnit ((2 : ℕ) : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr h2n
  have hu2m : IsUnit ((2 : ℕ) : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr h2m
  have hmuln : (2 : ZMod n) * (2 : ZMod n)⁻¹ = 1 := by
    simpa [Nat.cast_ofNat] using ZMod.mul_inv_of_unit _ hu2n
  have hmulm : (2 : ZMod m)⁻¹ * (2 : ZMod m) = 1 := by
    simpa [Nat.cast_ofNat] using ZMod.inv_mul_of_unit _ hu2m
  let φ := ZMod.castHom hdiv (ZMod m)
  have hφ : (2 : ZMod m) * φ ((2 : ZMod n)⁻¹) = 1 := by
    have h1 := congrArg φ hmuln
    simpa [φ, map_mul, map_one, map_ofNat] using h1
  calc φ ((2 : ZMod n)⁻¹)
      = ((2 : ZMod m)⁻¹ * (2 : ZMod m)) * φ ((2 : ZMod n)⁻¹) := by rw [hmulm, one_mul]
    _ = (2 : ZMod m)⁻¹ * ((2 : ZMod m) * φ ((2 : ZMod n)⁻¹)) := by ring
    _ = (2 : ZMod m)⁻¹ := by rw [hφ, mul_one]

/-- **Exact Markov Lumpability Intertwining `P_n * Π = Π * P_m`**:
for ANY `m ∣ n` with `Nat.Coprime 2 n`, the quotient pullback `Π` intertwines `P_m` and `P_n`
over any field `K` and any weight schedule `w`. -/
theorem syrModOp_mul_projPullback (K : Type*) [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    (hdiv : m ∣ n) (h2n : Nat.Coprime 2 n) (a s : ZMod n) (L : ℕ) (w : ℕ → K) :
    syrModOp K n a s L w * projPullback K hdiv =
      projPullback K hdiv *
        syrModOp K m (ZMod.castHom hdiv (ZMod m) a) (ZMod.castHom hdiv (ZMod m) s) L w := by
  let φ := ZMod.castHom hdiv (ZMod m)
  have h2inv : φ ((2 : ZMod n)⁻¹) = (2 : ZMod m)⁻¹ := castHom_two_inv hdiv h2n
  ext x y
  simp only [Matrix.mul_apply, syrModOp, projPullback, Matrix.of_apply]
  have hL :
      (∑ z : ZMod n,
        (∑ v ∈ Finset.Icc 1 L, if (a * x + s) * (2 : ZMod n)⁻¹ ^ v = z then w v else 0) *
          (if φ z = y then (1 : K) else 0)) =
        ∑ v ∈ Finset.Icc 1 L,
          if (φ a * φ x + φ s) * (2 : ZMod m)⁻¹ ^ v = y then w v else 0 := by
    have hswap :
        (∑ z : ZMod n,
          (∑ v ∈ Finset.Icc 1 L, if (a * x + s) * (2 : ZMod n)⁻¹ ^ v = z then w v else 0) *
            (if φ z = y then (1 : K) else 0)) =
          ∑ v ∈ Finset.Icc 1 L, ∑ z : ZMod n,
            if (a * x + s) * (2 : ZMod n)⁻¹ ^ v = z then
              (if φ z = y then w v else 0)
            else 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => ?_
      by_cases h1 : (a * x + s) * (2 : ZMod n)⁻¹ ^ v = z <;>
        by_cases h2 : φ z = y <;> simp [h1, h2]
    rw [hswap]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single ((a * x + s) * (2 : ZMod n)⁻¹ ^ v)]
    · have hφeq : φ ((a * x + s) * (2 : ZMod n)⁻¹ ^ v) =
          (φ a * φ x + φ s) * (2 : ZMod m)⁻¹ ^ v := by
        simp only [map_mul, map_add, map_pow, h2inv]
      simp [hφeq]
    · intro z _ hz; simp [hz.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hR :
      (∑ z : ZMod m,
        (if φ x = z then (1 : K) else 0) *
          ∑ v ∈ Finset.Icc 1 L, if (φ a * z + φ s) * (2 : ZMod m)⁻¹ ^ v = y then w v else 0) =
        ∑ v ∈ Finset.Icc 1 L,
          if (φ a * φ x + φ s) * (2 : ZMod m)⁻¹ ^ v = y then w v else 0 := by
    rw [Finset.sum_eq_single (φ x)]
    · simp
    · intro z _ hz; simp [hz.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hL, hR]

theorem syrModOp_pow_mul_projPullback (K : Type*) [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    (hdiv : m ∣ n) (h2n : Nat.Coprime 2 n) (a s : ZMod n) (L : ℕ) (w : ℕ → K) (k : ℕ) :
    syrModOp K n a s L w ^ k * projPullback K hdiv =
      projPullback K hdiv *
        syrModOp K m (ZMod.castHom hdiv (ZMod m) a) (ZMod.castHom hdiv (ZMod m) s) L w ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, syrModOp_mul_projPullback K hdiv h2n,
      ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]

private theorem zmod_castHom_fiber_card {m n : ℕ} [NeZero m] [NeZero n] (hdiv : m ∣ n)
    (y : ZMod m) :
    (Finset.univ.filter fun z : ZMod n => ZMod.castHom hdiv (ZMod m) z = y).card = n / m := by
  have hdiv' : m ∣ n := hdiv
  obtain ⟨k, hnk⟩ := hdiv'
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hk_eq : n / m = k := by
    rw [hnk, Nat.mul_div_cancel_left _ hm_pos]
  rw [hk_eq, ← Finset.card_range k]
  have hcast : ∀ z : ZMod n, ZMod.castHom hdiv (ZMod m) z = ((z.val : ℕ) : ZMod m) := by
    intro z
    have hz : z = ((z.val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val z).symm
    conv_lhs => rw [hz]
    exact map_natCast (ZMod.castHom hdiv (ZMod m)) z.val
  refine (Finset.card_bij (fun q _ => ((y.val + m * q : ℕ) : ZMod n)) ?_ ?_ ?_).symm
  · intro q hq
    have hqk : q < k := Finset.mem_range.mp hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hcast]
    have hlt : y.val + m * q < n := by
      have hy : y.val < m := ZMod.val_lt y
      rw [hnk]
      nlinarith
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_self, zero_mul, add_zero]
  · intro q₁ hq₁ q₂ hq₂ heq
    have h1 : y.val + m * q₁ < n := by
      have hy := ZMod.val_lt y; have hqk := Finset.mem_range.mp hq₁; rw [hnk]; nlinarith
    have h2 : y.val + m * q₂ < n := by
      have hy := ZMod.val_lt y; have hqk := Finset.mem_range.mp hq₂; rw [hnk]; nlinarith
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
    exact Nat.mul_left_cancel hm_pos (Nat.add_left_cancel hval)
  · intro z hz
    have hzy : ZMod.castHom hdiv (ZMod m) z = y := (Finset.mem_filter.mp hz).2
    rw [hcast] at hzy
    have hyval : y.val = z.val % m := by
      rw [← hzy, ZMod.val_natCast]
    refine ⟨z.val / m, Finset.mem_range.mpr ?_, ?_⟩
    · have hzlt : z.val < m * k := hnk ▸ ZMod.val_lt z
      exact Nat.div_lt_of_lt_mul hzlt
    · rw [hyval, Nat.mod_add_div, ZMod.natCast_zmod_val]

theorem allOnesJK_mul_projPullback (K : Type*) [Field K] [CharZero K] {m n : ℕ}
    [NeZero m] [NeZero n] (hdiv : m ∣ n) :
    allOnesJK K n * projPullback K hdiv = projPullback K hdiv * allOnesJK K m := by
  ext x y
  simp only [Matrix.mul_apply, allOnesJK, projPullback, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, mul_one]
  have hL :
      (∑ z : ZMod n, (1 / (n : K)) * if ZMod.castHom hdiv (ZMod m) z = y then (1 : K) else 0) =
        ((n / m : ℕ) : K) / (n : K) := by
    have hpush :
        (∑ z : ZMod n, (1 / (n : K)) * if ZMod.castHom hdiv (ZMod m) z = y then (1 : K) else 0) =
          (1 / (n : K)) *
            ∑ z : ZMod n, if ZMod.castHom hdiv (ZMod m) z = y then (1 : K) else 0 := by
      rw [← Finset.mul_sum]
    rw [hpush, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      zmod_castHom_fiber_card hdiv y]
    ring
  have hR : (∑ z : ZMod m, (if ZMod.castHom hdiv (ZMod m) x = z then (1 : K) else 0) *
      (1 / (m : K))) = 1 / (m : K) := by
    rw [Finset.sum_eq_single (ZMod.castHom hdiv (ZMod m) x)]
    · simp
    · intro z _ hz
      have hneq : (x.cast : ZMod m) ≠ z := by simpa [ZMod.castHom_apply] using hz.symm
      simp [hneq]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hL, hR]
  obtain ⟨k, hnk⟩ := hdiv
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hk_eq : n / m = k := by
    rw [hnk]; exact Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero (NeZero.ne m))
  have hcast : (n : K) = (m : K) * (k : K) := by exact_mod_cast hnk
  rw [hk_eq]
  field_simp [hm0, hn0]
  rw [hcast]
  ring

theorem syrCentModOp_mul_projPullback (K : Type*) [Field K] [CharZero K] {m n : ℕ}
    [NeZero m] [NeZero n] (hdiv : m ∣ n) (h2n : Nat.Coprime 2 n) (a s : ZMod n) (L : ℕ)
    (w : ℕ → K) :
    syrCentModOp K n a s L w * projPullback K hdiv =
      projPullback K hdiv *
        syrCentModOp K m (ZMod.castHom hdiv (ZMod m) a) (ZMod.castHom hdiv (ZMod m) s) L w := by
  unfold syrCentModOp
  rw [Matrix.sub_mul, Matrix.mul_sub, syrModOp_mul_projPullback K hdiv h2n,
    allOnesJK_mul_projPullback K hdiv]

theorem projPullback_sum_eq_zero (K : Type*) [Field K] [CharZero K] {m n : ℕ}
    [NeZero m] [NeZero n] (hdiv : m ∣ n) {v : ZMod m → K} (hv : ∑ y : ZMod m, v y = 0) :
    ∑ x : ZMod n, Matrix.mulVec (projPullback K hdiv) v x = 0 := by
  rw [projPullback_mulVec]
  have hgroup :
      (∑ x : ZMod n, v (ZMod.castHom hdiv (ZMod m) x)) =
        ∑ y : ZMod m, ∑ x ∈ Finset.univ.filter (fun z : ZMod n => ZMod.castHom hdiv (ZMod m) z = y),
          v (ZMod.castHom hdiv (ZMod m) x) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun z : ZMod n => ZMod.castHom hdiv (ZMod m) z)
      (fun x => v (ZMod.castHom hdiv (ZMod m) x))]
  rw [hgroup]
  have hterm : ∀ y : ZMod m,
      (∑ x ∈ Finset.univ.filter (fun z : ZMod n => ZMod.castHom hdiv (ZMod m) z = y),
        v (ZMod.castHom hdiv (ZMod m) x)) = ((n / m : ℕ) : K) * v y := by
    intro y
    have hcon :
        (∑ x ∈ Finset.univ.filter (fun z : ZMod n => ZMod.castHom hdiv (ZMod m) z = y),
          v (ZMod.castHom hdiv (ZMod m) x)) =
          ∑ x ∈ Finset.univ.filter (fun z : ZMod n => ZMod.castHom hdiv (ZMod m) z = y), v y := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [hcon, Finset.sum_const, nsmul_eq_mul, zmod_castHom_fiber_card hdiv y]
  rw [Finset.sum_congr rfl fun y _ => hterm y, ← Finset.mul_sum, hv, mul_zero]

/-- **Universal Divisibility Spectrum Inheritance `Spec(P_m) ⊆ Spec(P_n)` (`[EY1] + [EZ1] + [FA2]`)**:
any nonzero eigenvector `v` of `P_m(a mod m, s mod m)` with eigenvalue `μ : K` lifts via
`Π *ᵥ v` to a nonzero eigenvector of `P_n(a, s)` with the exact same eigenvalue `μ`. -/
theorem syrModOp_eigen_inherits (K : Type*) [Field K] {m n : ℕ} [NeZero m] [NeZero n]
    (hdiv : m ∣ n) (h2n : Nat.Coprime 2 n) (a s : ZMod n) (L : ℕ) (w : ℕ → K)
    {v : ZMod m → K} {μ : K} (hv_ne : v ≠ 0)
    (heig : Matrix.mulVec (syrModOp K m (ZMod.castHom hdiv (ZMod m) a)
      (ZMod.castHom hdiv (ZMod m) s) L w) v = μ • v) :
    Matrix.mulVec (syrModOp K n a s L w) (Matrix.mulVec (projPullback K hdiv) v) =
      μ • Matrix.mulVec (projPullback K hdiv) v ∧
      Matrix.mulVec (projPullback K hdiv) v ≠ 0 := by
  refine ⟨?_, projPullback_mulVec_ne_zero K hdiv hv_ne⟩
  calc Matrix.mulVec (syrModOp K n a s L w) (Matrix.mulVec (projPullback K hdiv) v)
      = Matrix.mulVec (syrModOp K n a s L w * projPullback K hdiv) v := Matrix.mulVec_mulVec _ _ _
    _ = Matrix.mulVec (projPullback K hdiv * syrModOp K m (ZMod.castHom hdiv (ZMod m) a)
          (ZMod.castHom hdiv (ZMod m) s) L w) v := by rw [syrModOp_mul_projPullback K hdiv h2n]
    _ = Matrix.mulVec (projPullback K hdiv) (μ • v) := by
          rw [← Matrix.mulVec_mulVec, heig]
    _ = μ • Matrix.mulVec (projPullback K hdiv) v := Matrix.mulVec_smul _ _ _

/-- **Centered Operator Inheritance `Spec(C_m) ⊆ Spec(C_n)` & `1^⊥` Preservation (`[EY1] + [FA2]`)**. -/
theorem syrCentModOp_eigen_inherits (K : Type*) [Field K] [CharZero K] {m n : ℕ}
    [NeZero m] [NeZero n] (hdiv : m ∣ n) (h2n : Nat.Coprime 2 n) (a s : ZMod n) (L : ℕ)
    (w : ℕ → K) {v : ZMod m → K} {μ : K} (hv_ne : v ≠ 0) (hv_orth : ∑ y : ZMod m, v y = 0)
    (heig : Matrix.mulVec (syrCentModOp K m (ZMod.castHom hdiv (ZMod m) a)
      (ZMod.castHom hdiv (ZMod m) s) L w) v = μ • v) :
    Matrix.mulVec (syrCentModOp K n a s L w) (Matrix.mulVec (projPullback K hdiv) v) =
      μ • Matrix.mulVec (projPullback K hdiv) v ∧
      Matrix.mulVec (projPullback K hdiv) v ≠ 0 ∧
      ∑ x : ZMod n, Matrix.mulVec (projPullback K hdiv) v x = 0 := by
  refine ⟨?_, projPullback_mulVec_ne_zero K hdiv hv_ne, projPullback_sum_eq_zero K hdiv hv_orth⟩
  calc Matrix.mulVec (syrCentModOp K n a s L w) (Matrix.mulVec (projPullback K hdiv) v)
      = Matrix.mulVec (syrCentModOp K n a s L w * projPullback K hdiv) v :=
          Matrix.mulVec_mulVec _ _ _
    _ = Matrix.mulVec (projPullback K hdiv * syrCentModOp K m (ZMod.castHom hdiv (ZMod m) a)
          (ZMod.castHom hdiv (ZMod m) s) L w) v := by
          rw [syrCentModOp_mul_projPullback K hdiv h2n]
    _ = Matrix.mulVec (projPullback K hdiv) (μ • v) := by rw [← Matrix.mulVec_mulVec, heig]
    _ = μ • Matrix.mulVec (projPullback K hdiv) v := Matrix.mulVec_smul _ _ _

/-- Direct specialization to the committed `syrModMatR` and `syrCenteredR` operators (`s = 1`). -/
theorem syrModMatR_and_centered_eigen_inherits {m n : ℕ} [NeZero m] [NeZero n]
    (hdiv : m ∣ n) (h2n : Nat.Coprime 2 n) (a L : ℕ) {v : ZMod m → ℝ} {μ : ℝ}
    (hv_ne : v ≠ 0) (heig : Matrix.mulVec (syrModMatR m a L) v = μ • v) :
    Matrix.mulVec (syrModMatR n a L) (Matrix.mulVec (projPullback ℝ hdiv) v) =
      μ • Matrix.mulVec (projPullback ℝ hdiv) v ∧
      Matrix.mulVec (projPullback ℝ hdiv) v ≠ 0 := by
  have ha : ZMod.castHom hdiv (ZMod m) (a : ZMod n) = (a : ZMod m) := map_natCast _ a
  have hs : ZMod.castHom hdiv (ZMod m) (1 : ZMod n) = (1 : ZMod m) := map_one _
  let w : ℕ → ℝ := fun v => ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)
  have heig' :
      Matrix.mulVec (syrModOp ℝ m (ZMod.castHom hdiv (ZMod m) (a : ZMod n))
        (ZMod.castHom hdiv (ZMod m) (1 : ZMod n)) L w) v = μ • v := by
    rw [ha, hs]
    exact heig
  exact syrModOp_eigen_inherits ℝ hdiv h2n (a : ZMod n) 1 L w hv_ne heig'

/-- **Concrete Prime-Power & Product Divisibility Towers (`[EY1] + [EZ1] + [FA2]`)**:
certifies spectrum inheritance along `5 ∣ 25`, `7 ∣ 49`, `49 ∣ 343`, `7 ∣ 343`, `5 ∣ 35`,
`7 ∣ 77`, `11 ∣ 77`, and `13 ∣ 169` for ALL `(a, s, L, w)` over ANY field `K` (including `ℂ`). -/
theorem concrete_divisibility_inheritance_towers (K : Type*) [Field K] :
    (∀ (a s : ZMod 25) (L : ℕ) (w : ℕ → K) {v : ZMod 5 → K} {μ : K}, v ≠ 0 →
      Matrix.mulVec (syrModOp K 5 (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5) a)
        (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5) s) L w) v = μ • v →
      Matrix.mulVec (syrModOp K 25 a s L w)
        (Matrix.mulVec (projPullback K (by decide : 5 ∣ 25)) v) =
          μ • Matrix.mulVec (projPullback K (by decide : 5 ∣ 25)) v) ∧
    (∀ (a s : ZMod 49) (L : ℕ) (w : ℕ → K) {v : ZMod 7 → K} {μ : K}, v ≠ 0 →
      Matrix.mulVec (syrModOp K 7 (ZMod.castHom (by decide : 7 ∣ 49) (ZMod 7) a)
        (ZMod.castHom (by decide : 7 ∣ 49) (ZMod 7) s) L w) v = μ • v →
      Matrix.mulVec (syrModOp K 49 a s L w)
        (Matrix.mulVec (projPullback K (by decide : 7 ∣ 49)) v) =
          μ • Matrix.mulVec (projPullback K (by decide : 7 ∣ 49)) v) ∧
    (∀ (a s : ZMod 343) (L : ℕ) (w : ℕ → K) {v : ZMod 49 → K} {μ : K}, v ≠ 0 →
      Matrix.mulVec (syrModOp K 49 (ZMod.castHom (by decide : 49 ∣ 343) (ZMod 49) a)
        (ZMod.castHom (by decide : 49 ∣ 343) (ZMod 49) s) L w) v = μ • v →
      Matrix.mulVec (syrModOp K 343 a s L w)
        (Matrix.mulVec (projPullback K (by decide : 49 ∣ 343)) v) =
          μ • Matrix.mulVec (projPullback K (by decide : 49 ∣ 343)) v) ∧
    (∀ (a s : ZMod 343) (L : ℕ) (w : ℕ → K) {v : ZMod 7 → K} {μ : K}, v ≠ 0 →
      Matrix.mulVec (syrModOp K 7 (ZMod.castHom (by decide : 7 ∣ 343) (ZMod 7) a)
        (ZMod.castHom (by decide : 7 ∣ 343) (ZMod 7) s) L w) v = μ • v →
      Matrix.mulVec (syrModOp K 343 a s L w)
        (Matrix.mulVec (projPullback K (by decide : 7 ∣ 343)) v) =
          μ • Matrix.mulVec (projPullback K (by decide : 7 ∣ 343)) v) ∧
    (∀ (a s : ZMod 35) (L : ℕ) (w : ℕ → K) {v : ZMod 5 → K} {μ : K}, v ≠ 0 →
      Matrix.mulVec (syrModOp K 5 (ZMod.castHom (by decide : 5 ∣ 35) (ZMod 5) a)
        (ZMod.castHom (by decide : 5 ∣ 35) (ZMod 5) s) L w) v = μ • v →
      Matrix.mulVec (syrModOp K 35 a s L w)
        (Matrix.mulVec (projPullback K (by decide : 5 ∣ 35)) v) =
          μ • Matrix.mulVec (projPullback K (by decide : 5 ∣ 35)) v) ∧
    (∀ (a s : ZMod 77) (L : ℕ) (w : ℕ → K) {v : ZMod 7 → K} {μ : K}, v ≠ 0 →
      Matrix.mulVec (syrModOp K 7 (ZMod.castHom (by decide : 7 ∣ 77) (ZMod 7) a)
        (ZMod.castHom (by decide : 7 ∣ 77) (ZMod 7) s) L w) v = μ • v →
      Matrix.mulVec (syrModOp K 77 a s L w)
        (Matrix.mulVec (projPullback K (by decide : 7 ∣ 77)) v) =
          μ • Matrix.mulVec (projPullback K (by decide : 7 ∣ 77)) v) ∧
    (∀ (a s : ZMod 77) (L : ℕ) (w : ℕ → K) {v : ZMod 11 → K} {μ : K}, v ≠ 0 →
      Matrix.mulVec (syrModOp K 11 (ZMod.castHom (by decide : 11 ∣ 77) (ZMod 11) a)
        (ZMod.castHom (by decide : 11 ∣ 77) (ZMod 11) s) L w) v = μ • v →
      Matrix.mulVec (syrModOp K 77 a s L w)
        (Matrix.mulVec (projPullback K (by decide : 11 ∣ 77)) v) =
          μ • Matrix.mulVec (projPullback K (by decide : 11 ∣ 77)) v) ∧
    (∀ (a s : ZMod 169) (L : ℕ) (w : ℕ → K) {v : ZMod 13 → K} {μ : K}, v ≠ 0 →
      Matrix.mulVec (syrModOp K 13 (ZMod.castHom (by decide : 13 ∣ 169) (ZMod 13) a)
        (ZMod.castHom (by decide : 13 ∣ 169) (ZMod 13) s) L w) v = μ • v →
      Matrix.mulVec (syrModOp K 169 a s L w)
        (Matrix.mulVec (projPullback K (by decide : 13 ∣ 169)) v) =
          μ • Matrix.mulVec (projPullback K (by decide : 13 ∣ 169)) v) := by
  refine ⟨fun a s L w {v _} hv heig => (syrModOp_eigen_inherits K (by decide : 5 ∣ 25) (by decide) a s L w hv heig).1,
    fun a s L w {v _} hv heig => (syrModOp_eigen_inherits K (by decide : 7 ∣ 49) (by decide) a s L w hv heig).1,
    fun a s L w {v _} hv heig => (syrModOp_eigen_inherits K (by decide : 49 ∣ 343) (by decide) a s L w hv heig).1,
    fun a s L w {v _} hv heig => (syrModOp_eigen_inherits K (by decide : 7 ∣ 343) (by decide) a s L w hv heig).1,
    fun a s L w {v _} hv heig => (syrModOp_eigen_inherits K (by decide : 5 ∣ 35) (by decide) a s L w hv heig).1,
    fun a s L w {v _} hv heig => (syrModOp_eigen_inherits K (by decide : 7 ∣ 77) (by decide) a s L w hv heig).1,
    fun a s L w {v _} hv heig => (syrModOp_eigen_inherits K (by decide : 11 ∣ 77) (by decide) a s L w hv heig).1,
    fun a s L w {v _} hv heig => (syrModOp_eigen_inherits K (by decide : 13 ∣ 169) (by decide) a s L w hv heig).1⟩

/-! ## Part 2: General Terras Stopping-Time Plateau Theorem (`[FA1]`) -/

/-- Number of odd steps (`true`) among the first `j` positions of a `K`-bit symbolic parity word. -/
def wordOddPrefix {K : ℕ} (j : ℕ) (w : Fin K → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin K => (i : ℕ) < j ∧ w i = true).card

/-- Total odd step count of a `K`-bit symbolic parity word `w : Fin K → Bool`. -/
def wordOddCount {K : ℕ} (w : Fin K → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin K => w i = true).card

theorem wordOddPrefix_self {K : ℕ} (w : Fin K → Bool) :
    wordOddPrefix K w = wordOddCount w := by
  unfold wordOddPrefix wordOddCount
  congr 1
  ext i
  simp

theorem wordOddCount_le {K : ℕ} (w : Fin K → Bool) : wordOddCount w ≤ K := by
  unfold wordOddCount
  simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin K)) (fun i => w i = true))

/-- Symbolic Terras survival predicate up to horizon `K`:
for every intermediate index `1 ≤ j ≤ K`, `2^j ≤ 3^(o_j(w))` (no drop below starting scale yet). -/
def TerrasSurvives (K : ℕ) (w : Fin K → Bool) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ K → 2 ^ j ≤ 3 ^ wordOddPrefix j w

instance instDecidableTerrasSurvives (K : ℕ) : DecidablePred (TerrasSurvives K) := by
  intro w
  unfold TerrasSurvives
  infer_instance

/-- Total number of surviving `K`-step symbolic compressed parity words. -/
def symbolicTerrasCount (K : ℕ) : ℕ :=
  (Finset.univ.filter (TerrasSurvives K)).card

/-- Exact symbolic Terras stopping-time tail fraction `σ_K = D(K) / 2^K`. -/
def symbolicTerrasSurv (K : ℕ) : ℚ :=
  (symbolicTerrasCount K : ℚ) / (2 ^ K : ℚ)

/-- Splitting equivalence `(Fin (K + 1) → Bool) ≃ (Fin K → Bool) × Bool`. -/
def finSuccBoolEquiv (K : ℕ) : (Fin (K + 1) → Bool) ≃ (Fin K → Bool) × Bool where
  toFun w := (Fin.init w, w (Fin.last K))
  invFun p := Fin.snoc p.1 p.2
  left_inv w := Fin.snoc_init_self w
  right_inv p := by
    apply Prod.ext
    · exact @Fin.init_snoc K (fun _ => Bool) p.2 p.1
    · exact @Fin.snoc_last K (fun _ => Bool) p.2 p.1

theorem wordOddPrefix_snoc_le {K j : ℕ} (hj : j ≤ K) (w : Fin K → Bool) (b : Bool) :
    wordOddPrefix j (Fin.snoc (α := fun _ => Bool) w b) = wordOddPrefix j w := by
  unfold wordOddPrefix
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  have hlast : ((Fin.last K : Fin (K + 1)) : ℕ) = K := Fin.val_last K
  have h0 :
      (if ((Fin.last K : Fin (K + 1)) : ℕ) < j ∧
          Fin.snoc (α := fun _ => Bool) w b (Fin.last K) = true then 1 else 0) = 0 := by
    rw [hlast]
    have hnot : ¬(K < j) := by omega
    simp [hnot]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsn : Fin.snoc (α := fun _ => Bool) w b i.castSucc = w i :=
    @Fin.snoc_castSucc K (fun _ => Bool) b w i
  simp [hsn]

theorem wordOddPrefix_snoc_succ {K : ℕ} (w : Fin K → Bool) (b : Bool) :
    wordOddPrefix (K + 1) (Fin.snoc (α := fun _ => Bool) w b) =
      wordOddCount w + (if b = true then 1 else 0) := by
  unfold wordOddPrefix wordOddCount
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_castSucc, @Fin.snoc_last K (fun _ => Bool) b w]
  have hrest :
      (∑ i : Fin K,
        if ((i.castSucc : Fin (K + 1)) : ℕ) < K + 1 ∧
            Fin.snoc (α := fun _ => Bool) w b i.castSucc = true then 1 else 0) =
        ∑ i : Fin K, if w i = true then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsn : Fin.snoc (α := fun _ => Bool) w b i.castSucc = w i :=
      @Fin.snoc_castSucc K (fun _ => Bool) b w i
    simp [hsn]
  rw [hrest, Fin.val_last]
  simp

theorem wordOddCount_snoc {K : ℕ} (w : Fin K → Bool) (b : Bool) :
    wordOddCount (Fin.snoc w b) = wordOddCount w + (if b = true then 1 else 0) := by
  rw [← wordOddPrefix_self, wordOddPrefix_snoc_succ]

theorem terrasSurvives_snoc_iff {K : ℕ} (w : Fin K → Bool) (b : Bool) :
    TerrasSurvives (K + 1) (Fin.snoc w b) ↔
      TerrasSurvives K w ∧ 2 ^ (K + 1) ≤ 3 ^ (wordOddCount w + (if b = true then 1 else 0)) := by
  constructor
  · intro h
    refine ⟨fun j hj1 hjK => ?_, ?_⟩
    · have hj := h j hj1 (by omega)
      rwa [wordOddPrefix_snoc_le hjK] at hj
    · have hK := h (K + 1) (by omega) le_rfl
      rwa [wordOddPrefix_snoc_succ] at hK
  · rintro ⟨hw, hlast⟩ j hj1 hjK1
    by_cases hjK : j ≤ K
    · rw [wordOddPrefix_snoc_le hjK]
      exact hw j hj1 hjK
    · have hj_eq : j = K + 1 := by omega
      subst hj_eq
      rwa [wordOddPrefix_snoc_succ]

/-- **General Terras Stopping-Time Plateau Theorem (`[FA1]`)**:
whenever `(K, r)` satisfies the gap `3^r < 2^K` and `2^(K + 1) < 3^(r + 1)`, NO surviving `K`-step
word can drop for the first time at step `K + 1`: `D(K + 1) = 2 * D(K)` and `σ_{K + 1} = σ_K`. -/
theorem terras_plateau_of_gap {K r : ℕ} (hlo : 3 ^ r < 2 ^ K)
    (hhi : 2 ^ (K + 1) < 3 ^ (r + 1)) :
    symbolicTerrasCount (K + 1) = 2 * symbolicTerrasCount K ∧
      symbolicTerrasSurv (K + 1) = symbolicTerrasSurv K := by
  have hKpos : 1 ≤ K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    subst hK0
    have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by norm_num)
    omega
  have hext : ∀ (w : Fin K → Bool) (b : Bool),
      TerrasSurvives (K + 1) (Fin.snoc w b) ↔ TerrasSurvives K w := by
    intro w b
    rw [terrasSurvives_snoc_iff]
    refine ⟨fun h => h.1, fun hw => ⟨hw, ?_⟩⟩
    have hsurvK : 2 ^ K ≤ 3 ^ wordOddPrefix K w := hw K hKpos le_rfl
    rw [wordOddPrefix_self] at hsurvK
    have hlt3 : 3 ^ r < 3 ^ wordOddCount w := lt_of_lt_of_le hlo hsurvK
    have hr_lt : r < wordOddCount w := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).mp hlt3
    have hr1_le : r + 1 ≤ wordOddCount w + (if b = true then 1 else 0) := by omega
    have hmono : 3 ^ (r + 1) ≤ 3 ^ (wordOddCount w + (if b = true then 1 else 0)) :=
      Nat.pow_le_pow_right (by norm_num) hr1_le
    exact le_of_lt (lt_of_lt_of_le hhi hmono)
  have hcard : symbolicTerrasCount (K + 1) = 2 * symbolicTerrasCount K := by
    unfold symbolicTerrasCount
    have hbij :
        (Finset.univ.filter (TerrasSurvives (K + 1))).card =
          (Finset.univ.filter fun p : (Fin K → Bool) × Bool => TerrasSurvives K p.1).card := by
      refine Finset.card_bij (fun w _ => finSuccBoolEquiv K w) ?_ ?_ ?_
      · intro w hw
        have hsw : TerrasSurvives (K + 1) w := (Finset.mem_filter.mp hw).2
        have hw' : TerrasSurvives (K + 1) (Fin.snoc (Fin.init w) (w (Fin.last K))) := by
          rwa [Fin.snoc_init_self]
        rw [hext] at hw'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩
      · intro w₁ _ w₂ _ heq
        exact (finSuccBoolEquiv K).injective heq
      · intro p hp
        have hp' : TerrasSurvives K p.1 := (Finset.mem_filter.mp hp).2
        refine ⟨Fin.snoc p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · exact (hext p.1 p.2).mpr hp'
        · exact (finSuccBoolEquiv K).right_inv p
    rw [hbij]
    have hprod :
        (Finset.univ.filter fun p : (Fin K → Bool) × Bool => TerrasSurvives K p.1) =
          (Finset.univ.filter (TerrasSurvives K)) ×ˢ (Finset.univ : Finset Bool) := by
      ext ⟨u, b⟩
      simp
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_bool]
    ring
  refine ⟨hcard, ?_⟩
  unfold symbolicTerrasSurv
  rw [hcard, pow_succ']
  push_cast
  ring

/-- Polynomial-time (`O(K^2)`) DP vector of Terras survival counts stratified by `wordOddCount`. -/
def terrasVec : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    let prev := terrasVec k
    List.ofFn fun r : Fin (k + 2) =>
      if 2 ^ (k + 1) ≤ 3 ^ (r : ℕ) then
        prev.getD (r : ℕ) 0 + (if 0 < (r : ℕ) then prev.getD ((r : ℕ) - 1) 0 else 0)
      else 0

theorem terrasVec_spec (K : ℕ) :
    (terrasVec K).length = K + 1 ∧
      ∀ r : ℕ, (terrasVec K).getD r 0 =
        (Finset.univ.filter fun w : Fin K → Bool => TerrasSurvives K w ∧ wordOddCount w = r).card := by
  induction K with
  | zero =>
    refine ⟨rfl, fun r => ?_⟩
    cases r with
    | zero =>
      simp only [terrasVec, List.getD, List.getElem?_cons_zero, Option.getD_some]
      symm
      rw [Finset.card_eq_one]
      refine ⟨Fin.elim0, ?_⟩
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · intro hw; subst hw; refine ⟨fun j hj1 hj0 => by omega, ?_⟩
        simp [wordOddCount]
    | succ r =>
      simp only [terrasVec, List.getD, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ h
      have hle := wordOddCount_le w
      omega
  | succ k ih =>
    rcases ih with ⟨hlen, hcard⟩
    refine ⟨by simp [terrasVec], fun r => ?_⟩
    by_cases hr : r < k + 2
    · have hgetD :
          (terrasVec (k + 1)).getD r 0 =
            if 2 ^ (k + 1) ≤ 3 ^ r then
              (terrasVec k).getD r 0 + (if 0 < r then (terrasVec k).getD (r - 1) 0 else 0)
            else 0 := by
        change (List.ofFn fun s : Fin (k + 2) =>
          if 2 ^ (k + 1) ≤ 3 ^ (s : ℕ) then
            (terrasVec k).getD (s : ℕ) 0 +
              (if 0 < (s : ℕ) then (terrasVec k).getD ((s : ℕ) - 1) 0 else 0)
          else 0).getD r 0 = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp [hr]
      rw [hgetD]
      have hsplit_card :
          (Finset.univ.filter fun w : Fin (k + 1) → Bool =>
              TerrasSurvives (k + 1) w ∧ wordOddCount w = r).card =
            (Finset.univ.filter fun p : (Fin k → Bool) × Bool =>
              TerrasSurvives k p.1 ∧
                2 ^ (k + 1) ≤ 3 ^ (wordOddCount p.1 + (if p.2 = true then 1 else 0)) ∧
                  wordOddCount p.1 + (if p.2 = true then 1 else 0) = r).card := by
        refine Finset.card_bij (fun w _ => finSuccBoolEquiv k w) ?_ ?_ ?_
        · intro w hw
          have hsw := (Finset.mem_filter.mp hw).2
          have hw' : TerrasSurvives (k + 1) (Fin.snoc (Fin.init w) (w (Fin.last k))) := by
            simpa [Fin.snoc_init_self] using hsw.1
          have ho' : wordOddCount (Fin.snoc (Fin.init w) (w (Fin.last k))) = r := by
            simpa [Fin.snoc_init_self] using hsw.2
          rw [terrasSurvives_snoc_iff] at hw'
          rw [wordOddCount_snoc] at ho'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'.1, hw'.2, ho'⟩
        · intro w₁ _ w₂ _ heq; exact (finSuccBoolEquiv k).injective heq
        · intro p hp
          have hp' := (Finset.mem_filter.mp hp).2
          refine ⟨Fin.snoc p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
            (finSuccBoolEquiv k).right_inv p⟩
          · exact (terrasSurvives_snoc_iff p.1 p.2).mpr ⟨hp'.1, hp'.2.1⟩
          · rw [wordOddCount_snoc]; exact hp'.2.2
      rw [hsplit_card]
      by_cases hpow : 2 ^ (k + 1) ≤ 3 ^ r
      · simp only [hpow, ↓reduceIte]
        let embF : (Fin k → Bool) ↪ (Fin k → Bool) × Bool :=
          ⟨fun u => (u, false), fun _ _ h => (Prod.mk.inj h).1⟩
        let embT : (Fin k → Bool) ↪ (Fin k → Bool) × Bool :=
          ⟨fun u => (u, true), fun _ _ h => (Prod.mk.inj h).1⟩
        have hdisj :
            (Finset.univ.filter fun p : (Fin k → Bool) × Bool =>
              TerrasSurvives k p.1 ∧
                2 ^ (k + 1) ≤ 3 ^ (wordOddCount p.1 + (if p.2 = true then 1 else 0)) ∧
                  wordOddCount p.1 + (if p.2 = true then 1 else 0) = r) =
              ((Finset.univ.filter fun u : Fin k → Bool =>
                  TerrasSurvives k u ∧ wordOddCount u = r).map embF) ∪
              ((Finset.univ.filter fun u : Fin k → Bool =>
                  TerrasSurvives k u ∧ 0 < r ∧ wordOddCount u = r - 1).map embT) := by
          ext ⟨u, b⟩
          cases b
          · simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
              true_and, Bool.false_eq_true, ↓reduceIte, add_zero]
            constructor
            · intro h; exact Or.inl ⟨u, ⟨h.1, h.2.2⟩, rfl⟩
            · rintro (⟨u', hu', heq⟩ | ⟨u', _, heq⟩)
              · rcases Prod.mk.inj heq with ⟨rfl, _⟩
                exact ⟨hu'.1, hu'.2.symm ▸ hpow, hu'.2⟩
              · have hb : true = false := congrArg Prod.snd heq
                exact absurd hb.symm Bool.false_ne_true
          · simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
              true_and, ↓reduceIte]
            constructor
            · intro h
              have hr0 : 0 < r := by omega
              exact Or.inr ⟨u, ⟨h.1, hr0, by omega⟩, rfl⟩
            · rintro (⟨u', _, heq⟩ | ⟨u', hu', heq⟩)
              · have hb : false = true := congrArg Prod.snd heq
                exact absurd hb Bool.false_ne_true
              · rcases Prod.mk.inj heq with ⟨rfl, _⟩
                have heq' : wordOddCount u' + 1 = r := by omega
                exact ⟨hu'.1, heq'.symm ▸ hpow, heq'⟩
        have hdj : Disjoint
            ((Finset.univ.filter fun u : Fin k → Bool =>
                TerrasSurvives k u ∧ wordOddCount u = r).map embF)
            ((Finset.univ.filter fun u : Fin k → Bool =>
                TerrasSurvives k u ∧ 0 < r ∧ wordOddCount u = r - 1).map embT) := by
          rw [Finset.disjoint_left]
          intro ⟨u, b⟩ h1 h2
          simp only [Finset.mem_map] at h1 h2
          rcases h1 with ⟨u1, _, heq1⟩
          rcases h2 with ⟨u2, _, heq2⟩
          have hb : false = true := congrArg Prod.snd (heq1.trans heq2.symm)
          exact Bool.false_ne_true hb
        rw [hdisj, Finset.card_union_of_disjoint hdj, Finset.card_map, Finset.card_map, hcard r]
        by_cases hr0 : 0 < r
        · simp only [hr0, ↓reduceIte, true_and]
          rw [hcard (r - 1)]
        · have hz : r = 0 := by omega
          subst hz
          simp
      · simp only [hpow, ↓reduceIte]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨u, b⟩ _ ⟨_, h1, h2⟩
        rw [h2] at h1
        exact hpow h1
    · have hge : (terrasVec (k + 1)).length ≤ r := by simp [terrasVec]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ ⟨_, hw⟩
      have hle := wordOddCount_le w
      omega

private theorem list_sum_eq_fin_sum (l : List ℕ) : l.sum = ∑ i : Fin l.length, l[i] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
    rfl

theorem symbolicTerrasCount_eq_terrasVec_sum (K : ℕ) :
    symbolicTerrasCount K = (terrasVec K).sum := by
  have hspec := terrasVec_spec K
  have hlen : (terrasVec K).length = K + 1 := hspec.1
  have hsum_list :
      (terrasVec K).sum = ∑ r ∈ Finset.range (K + 1), (terrasVec K).getD r 0 := by
    rw [list_sum_eq_fin_sum]
    refine Finset.sum_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr (by omega)
    · intro i _ j _ hij; exact Fin.ext hij
    · intro r hr
      exact ⟨⟨r, by rw [hlen]; exact Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩
    · intro i _
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
      rfl
  rw [hsum_list]
  have hfiber :
      symbolicTerrasCount K =
        ∑ r ∈ Finset.range (K + 1),
          (Finset.univ.filter fun w : Fin K → Bool => TerrasSurvives K w ∧ wordOddCount w = r).card := by
    unfold symbolicTerrasCount
    have hfw :=
      Finset.card_eq_sum_card_fiberwise
        (f := wordOddCount (K := K))
        (s := Finset.univ.filter (TerrasSurvives K))
        (t := Finset.range (K + 1))
        (fun w _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (wordOddCount_le w)))
    rw [hfw]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfiber]
  refine Finset.sum_congr rfl fun r _ => (hspec.2 r).symm

/-- **Exact Terras Plateaus & Verified Survival Fractions (`[FA1]`)**:
certifies all nine stopping-time gap plateaus `(2, 1), (5, 3), (8, 5), (10, 6), (13, 8), (16, 10),
(18, 11), (21, 13), (24, 15)`, exact values `σ_0..σ_{11}`, and the `[FA1]` plateau
`σ_{24} = σ_{25} = 286581 / 16777216` (`< 0.017083`). -/
theorem terras_exact_plateaus_and_values :
    (symbolicTerrasSurv 0 = 1 ∧
      symbolicTerrasSurv 1 = 1 / 2 ∧
      symbolicTerrasSurv 2 = 1 / 4 ∧ symbolicTerrasSurv 3 = 1 / 4 ∧
      symbolicTerrasSurv 4 = 3 / 16 ∧
      symbolicTerrasSurv 5 = 1 / 8 ∧ symbolicTerrasSurv 6 = 1 / 8 ∧
      symbolicTerrasSurv 7 = 13 / 128 ∧
      symbolicTerrasSurv 8 = 19 / 256 ∧ symbolicTerrasSurv 9 = 19 / 256 ∧
      symbolicTerrasSurv 10 = 1 / 16 ∧ symbolicTerrasSurv 11 = 1 / 16) ∧
    (symbolicTerrasSurv 14 = symbolicTerrasSurv 13 ∧
      symbolicTerrasSurv 17 = symbolicTerrasSurv 16 ∧
      symbolicTerrasSurv 19 = symbolicTerrasSurv 18 ∧
      symbolicTerrasSurv 22 = symbolicTerrasSurv 21) ∧
    (symbolicTerrasCount 24 = 286581 ∧
      symbolicTerrasCount 25 = 573162 ∧
      symbolicTerrasSurv 24 = 286581 / 16777216 ∧
      symbolicTerrasSurv 25 = symbolicTerrasSurv 24 ∧
      symbolicTerrasSurv 24 < 17083 / 1000000) := by
  have hdp :
      (terrasVec 0).sum = 1 ∧ (terrasVec 1).sum = 1 ∧
      (terrasVec 2).sum = 1 ∧ (terrasVec 3).sum = 2 ∧
      (terrasVec 4).sum = 3 ∧ (terrasVec 5).sum = 4 ∧
      (terrasVec 6).sum = 8 ∧ (terrasVec 7).sum = 13 ∧
      (terrasVec 8).sum = 19 ∧ (terrasVec 9).sum = 38 ∧
      (terrasVec 10).sum = 64 ∧ (terrasVec 11).sum = 128 ∧
      (terrasVec 24).sum = 286581 ∧ (terrasVec 25).sum = 573162 := by
    decide
  have h13 : symbolicTerrasSurv 14 = symbolicTerrasSurv 13 :=
    (terras_plateau_of_gap (K := 13) (r := 8) (by norm_num) (by norm_num)).2
  have h16 : symbolicTerrasSurv 17 = symbolicTerrasSurv 16 :=
    (terras_plateau_of_gap (K := 16) (r := 10) (by norm_num) (by norm_num)).2
  have h18 : symbolicTerrasSurv 19 = symbolicTerrasSurv 18 :=
    (terras_plateau_of_gap (K := 18) (r := 11) (by norm_num) (by norm_num)).2
  have h21 : symbolicTerrasSurv 22 = symbolicTerrasSurv 21 :=
    (terras_plateau_of_gap (K := 21) (r := 13) (by norm_num) (by norm_num)).2
  have h24 : symbolicTerrasSurv 25 = symbolicTerrasSurv 24 :=
    (terras_plateau_of_gap (K := 24) (r := 15) (by norm_num) (by norm_num)).2
  have hs0 : symbolicTerrasSurv 0 = 1 := by
    unfold symbolicTerrasSurv; rw [symbolicTerrasCount_eq_terrasVec_sum, hdp.1]; norm_num
  have hs1 : symbolicTerrasSurv 1 = 1 / 2 := by
    unfold symbolicTerrasSurv; rw [symbolicTerrasCount_eq_terrasVec_sum, hdp.2.1]; norm_num
  have hs2 : symbolicTerrasSurv 2 = 1 / 4 := by
    unfold symbolicTerrasSurv; rw [symbolicTerrasCount_eq_terrasVec_sum, hdp.2.2.1]; norm_num
  have hs3 : symbolicTerrasSurv 3 = 1 / 4 := by
    unfold symbolicTerrasSurv; rw [symbolicTerrasCount_eq_terrasVec_sum, hdp.2.2.2.1]; norm_num
  have hs4 : symbolicTerrasSurv 4 = 3 / 16 := by
    unfold symbolicTerrasSurv; rw [symbolicTerrasCount_eq_terrasVec_sum, hdp.2.2.2.2.1]; norm_num
  have hs5 : symbolicTerrasSurv 5 = 1 / 8 := by
    unfold symbolicTerrasSurv; rw [symbolicTerrasCount_eq_terrasVec_sum, hdp.2.2.2.2.2.1]; norm_num
  have hs6 : symbolicTerrasSurv 6 = 1 / 8 := by
    unfold symbolicTerrasSurv; rw [symbolicTerrasCount_eq_terrasVec_sum, hdp.2.2.2.2.2.2.1]; norm_num
  have hs7 : symbolicTerrasSurv 7 = 13 / 128 := by
    unfold symbolicTerrasSurv; rw [symbolicTerrasCount_eq_terrasVec_sum, hdp.2.2.2.2.2.2.2.1]; norm_num
  have hs8 : symbolicTerrasSurv 8 = 19 / 256 := by
    unfold symbolicTerrasSurv; rw [symbolicTerrasCount_eq_terrasVec_sum, hdp.2.2.2.2.2.2.2.2.1]; norm_num
  have hs9 : symbolicTerrasSurv 9 = 19 / 256 := by
    unfold symbolicTerrasSurv; rw [symbolicTerrasCount_eq_terrasVec_sum, hdp.2.2.2.2.2.2.2.2.2.1]; norm_num
  have hs10 : symbolicTerrasSurv 10 = 1 / 16 := by
    unfold symbolicTerrasSurv; rw [symbolicTerrasCount_eq_terrasVec_sum, hdp.2.2.2.2.2.2.2.2.2.2.1]; norm_num
  have hs11 : symbolicTerrasSurv 11 = 1 / 16 := by
    unfold symbolicTerrasSurv; rw [symbolicTerrasCount_eq_terrasVec_sum, hdp.2.2.2.2.2.2.2.2.2.2.2.1]; norm_num
  have hc24 : symbolicTerrasCount 24 = 286581 := by
    rw [symbolicTerrasCount_eq_terrasVec_sum]; exact hdp.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc25 : symbolicTerrasCount 25 = 573162 := by
    rw [symbolicTerrasCount_eq_terrasVec_sum]; exact hdp.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hs24 : symbolicTerrasSurv 24 = 286581 / 16777216 := by
    unfold symbolicTerrasSurv; rw [hc24]; norm_num
  have hs24_lt : symbolicTerrasSurv 24 < 17083 / 1000000 := by
    rw [hs24]; norm_num
  exact ⟨⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11⟩,
    ⟨h13, h16, h18, h21⟩, ⟨hc24, hc25, hs24, h24, hs24_lt⟩⟩

/-! ## Part 3: Exact Finite-Sum Chernoff Bound `(√2 + √6) / 4` (`[FA1]`) -/

/-- Exact Terras Chernoff exponential constant `(1 + √3) / (2 √2) = (√2 + √6) / 4 = cos(π / 12)`. -/
noncomputable def terrasChernoffHalf : ℝ :=
  (1 + Real.sqrt 3) / (2 * Real.sqrt 2)

theorem terrasChernoffHalf_eq_sqrt2_sqrt6 :
    terrasChernoffHalf = (Real.sqrt 2 + Real.sqrt 6) / 4 := by
  unfold terrasChernoffHalf
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs26 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc (1 + Real.sqrt 3) / (2 * Real.sqrt 2)
      = ((1 + Real.sqrt 3) * Real.sqrt 2) / ((2 * Real.sqrt 2) * Real.sqrt 2) := by
          field_simp [hs2]
    _ = (Real.sqrt 2 + Real.sqrt 2 * Real.sqrt 3) / (2 * (Real.sqrt 2 * Real.sqrt 2)) := by ring
    _ = (Real.sqrt 2 + Real.sqrt 6) / 4 := by rw [hs26, hsq2]; ring

/-- Tight rational bracket `0.9659 < (√2 + √6) / 4 < 0.9660` (`[FA1]`). -/
theorem terrasChernoffHalf_bounds :
    (0.9659 : ℝ) < terrasChernoffHalf ∧ terrasChernoffHalf < (0.9660 : ℝ) := by
  rw [terrasChernoffHalf_eq_sqrt2_sqrt6]
  have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs6_nn : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  have hs3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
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
  have hlo3 : (1.7320 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi3 : Real.sqrt 3 < (1.7321 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsum_nn : 0 ≤ Real.sqrt 2 + Real.sqrt 6 := by positivity
  have h1 : (4 * 0.9659 : ℝ) < Real.sqrt 2 + Real.sqrt 6 := by
    have hsq : ((4 * 0.9659 : ℝ) ^ 2) < (Real.sqrt 2 + Real.sqrt 6) ^ 2 := by
      rw [hsum_sq]; linarith
    exact (sq_lt_sq₀ (by norm_num) hsum_nn).mp hsq
  have h2 : Real.sqrt 2 + Real.sqrt 6 < (4 * 0.9660 : ℝ) := by
    have hsq : (Real.sqrt 2 + Real.sqrt 6) ^ 2 < (4 * 0.9660 : ℝ) ^ 2 := by
      rw [hsum_sq]; linarith
    exact (sq_lt_sq₀ hsum_nn (by norm_num)).mp hsq
  exact ⟨by linarith, by linarith⟩

/-- Elementary finite-sum binomial identity over `2^K` binary parity words:
`∑_{w : Fin K → Bool} c^{odd(w)} = (1 + c)^K`. -/
theorem sum_boolWord_pow_wordOddCount (K : ℕ) (c : ℝ) :
    ∑ w : Fin K → Bool, c ^ wordOddCount w = (1 + c) ^ K := by
  induction K with
  | zero =>
    have h0 : ∀ w : Fin 0 → Bool, w = Fin.elim0 := fun w => funext fun i => Fin.elim0 i
    rw [Fintype.sum_eq_single Fin.elim0 (fun w hw => absurd (h0 w) hw)]
    simp [wordOddCount]
  | succ k ih =>
    have hsum :
        (∑ w : Fin (k + 1) → Bool, c ^ wordOddCount w) =
          ∑ p : (Fin k → Bool) × Bool, c ^ (wordOddCount p.1 + (if p.2 = true then 1 else 0)) := by
      refine Fintype.sum_equiv (finSuccBoolEquiv k) _ _ fun w => ?_
      have hw : w = Fin.snoc (Fin.init w) (w (Fin.last k)) := (Fin.snoc_init_self w).symm
      conv_lhs => rw [hw]
      rw [wordOddCount_snoc]
      rfl
    rw [hsum, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    have hex :
        (∑ u : Fin k → Bool, (c ^ (wordOddCount u + 1) + c ^ wordOddCount u)) =
          (∑ u : Fin k → Bool, c ^ wordOddCount u) * (1 + c) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [pow_succ]; ring
    simp only [↓reduceIte, Bool.false_eq_true, add_zero]
    rw [hex, ih, pow_succ]

private theorem real_sqrt_pow (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    Real.sqrt (a ^ n) = Real.sqrt a ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg ha k), ih, pow_succ]

/-- **Exact Finite Exponential Moment (`[FA1]`)**:
`∑_{w : Fin K → Bool} √(3^{odd(w)} / 2^K) = (2 * terrasChernoffHalf)^K` (`ZERO` measure theory). -/
theorem finite_terras_chernoff_identity (K : ℕ) :
    ∑ w : Fin K → Bool, Real.sqrt ((3 : ℝ) ^ wordOddCount w / (2 : ℝ) ^ K) =
      (2 * terrasChernoffHalf) ^ K := by
  have hterm : ∀ w : Fin K → Bool,
      Real.sqrt ((3 : ℝ) ^ wordOddCount w / (2 : ℝ) ^ K) =
        (Real.sqrt 2 ^ K)⁻¹ * (Real.sqrt 3) ^ wordOddCount w := by
    intro w
    rw [Real.sqrt_div (by positivity), real_sqrt_pow 3 (by norm_num),
      real_sqrt_pow 2 (by norm_num), div_eq_inv_mul]
  simp_rw [hterm, ← Finset.mul_sum, sum_boolWord_pow_wordOddCount]
  have hbase : 2 * terrasChernoffHalf = (Real.sqrt 2)⁻¹ * (1 + Real.sqrt 3) := by
    unfold terrasChernoffHalf
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs2]
  rw [hbase, mul_pow, inv_pow]

/-- **Finite Chernoff Cardinality & Tail Upper Bound (`[FA1]`)**:
1. `|{w : Fin K → Bool | 2^K ≤ 3^{odd(w)}}| ≤ (2 * terrasChernoffHalf)^K`,
2. For `K ≥ 1`, `(symbolicTerrasSurv K : ℝ) ≤ terrasChernoffHalf^K ≤ (0.9660)^K`. -/
theorem card_ge_two_pow_le_chernoff (K : ℕ) :
    ((Finset.univ.filter fun w : Fin K → Bool => 2 ^ K ≤ 3 ^ wordOddCount w).card : ℝ) ≤
      (2 * terrasChernoffHalf) ^ K := by
  have hle_sum :
      ((Finset.univ.filter fun w : Fin K → Bool => 2 ^ K ≤ 3 ^ wordOddCount w).card : ℝ) ≤
        ∑ w : Fin K → Bool, Real.sqrt ((3 : ℝ) ^ wordOddCount w / (2 : ℝ) ^ K) := by
    calc ((Finset.univ.filter fun w : Fin K → Bool => 2 ^ K ≤ 3 ^ wordOddCount w).card : ℝ)
        = ∑ _w ∈ Finset.univ.filter fun w : Fin K → Bool => 2 ^ K ≤ 3 ^ wordOddCount w,
            (1 : ℝ) := by simp
      _ ≤ ∑ w ∈ Finset.univ.filter fun w : Fin K → Bool => 2 ^ K ≤ 3 ^ wordOddCount w,
            Real.sqrt ((3 : ℝ) ^ wordOddCount w / (2 : ℝ) ^ K) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hnat : 2 ^ K ≤ 3 ^ wordOddCount w := (Finset.mem_filter.mp hw).2
          have hreal : (1 : ℝ) ≤ (3 : ℝ) ^ wordOddCount w / (2 : ℝ) ^ K := by
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
            have hr : (2 : ℝ) ^ K ≤ (3 : ℝ) ^ wordOddCount w := by exact_mod_cast hnat
            exact (one_le_div h2pos).mpr hr
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt ((3 : ℝ) ^ wordOddCount w / (2 : ℝ) ^ K) := Real.sqrt_le_sqrt hreal
      _ ≤ ∑ w : Fin K → Bool, Real.sqrt ((3 : ℝ) ^ wordOddCount w / (2 : ℝ) ^ K) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            Real.sqrt_nonneg _
  exact hle_sum.trans_eq (finite_terras_chernoff_identity K)

theorem symbolicTerrasSurv_le_chernoff {K : ℕ} (hK : 1 ≤ K) :
    (symbolicTerrasSurv K : ℝ) ≤ terrasChernoffHalf ^ K ∧
      (symbolicTerrasSurv K : ℝ) ≤ (0.9660 : ℝ) ^ K := by
  have hsub :
      (Finset.univ.filter (TerrasSurvives K)) ⊆
        Finset.univ.filter fun w : Fin K → Bool => 2 ^ K ≤ 3 ^ wordOddCount w := by
    intro w hw
    have hw' := (Finset.mem_filter.mp hw).2 K hK le_rfl
    rw [wordOddPrefix_self] at hw'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'⟩
  have hcnt :
      (symbolicTerrasCount K : ℝ) ≤ (2 * terrasChernoffHalf) ^ K := by
    have hc : (symbolicTerrasCount K : ℝ) ≤
        ((Finset.univ.filter fun w : Fin K → Bool => 2 ^ K ≤ 3 ^ wordOddCount w).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hc.trans (card_ge_two_pow_le_chernoff K)
  have hsurv : (symbolicTerrasSurv K : ℝ) ≤ terrasChernoffHalf ^ K := by
    have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    unfold symbolicTerrasSurv
    push_cast
    calc (symbolicTerrasCount K : ℝ) / (2 : ℝ) ^ K
        ≤ (2 * terrasChernoffHalf) ^ K / (2 : ℝ) ^ K := (div_le_div_iff_of_pos_right h2K).mpr hcnt
      _ = terrasChernoffHalf ^ K := by
          rw [mul_pow, mul_div_cancel_left₀ _ (ne_of_gt h2K)]
  have hbound : terrasChernoffHalf ^ K ≤ (0.9660 : ℝ) ^ K := by
    have hnn : 0 ≤ terrasChernoffHalf := by
      unfold terrasChernoffHalf; positivity
    exact pow_le_pow_left₀ hnn (le_of_lt terrasChernoffHalf_bounds.2) K
  exact ⟨hsurv, hsurv.trans hbound⟩

/-! ## Part 4: Multi-Point `m`-Orbit `o_i == o_j` Simultaneous Cancellation (`[EY1] + [EZ1]`) -/

/-- Exact uniform affine-constant bound `compConst t n + 2^t ≤ 3^t` for all `t, n : ℕ`. -/
theorem compConst_add_pow_le (t n : ℕ) : compConst t n + 2 ^ t ≤ 3 ^ t := by
  induction t generalizing n with
  | zero => simp [compConst]
  | succ k ih =>
    simp only [compConst]
    by_cases he : n % 2 = 0
    · simp only [he, ↓reduceIte]
      have h1 := ih (compStep n)
      calc 2 * compConst k (compStep n) + 2 ^ (k + 1)
          = 2 * (compConst k (compStep n) + 2 ^ k) := by rw [pow_succ']; ring
        _ ≤ 2 * 3 ^ k := by linarith
        _ ≤ 3 ^ (k + 1) := by rw [pow_succ']; omega
    · simp only [he, ↓reduceIte]
      have h1 := ih (compStep n)
      have ho : compOddCount k (compStep n) ≤ k := compOddCount_le k (compStep n)
      have h3 : 3 ^ compOddCount k (compStep n) ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) ho
      calc 3 ^ compOddCount k (compStep n) + 2 * compConst k (compStep n) + 2 ^ (k + 1)
          = 3 ^ compOddCount k (compStep n) + 2 * (compConst k (compStep n) + 2 ^ k) := by
              rw [pow_succ']; ring
        _ ≤ 3 ^ k + 2 * 3 ^ k := by linarith
        _ = 3 ^ (k + 1) := by rw [pow_succ']; ring

theorem compConst_lt_three_pow (t n : ℕ) : compConst t n < 3 ^ t := by
  have h1 := compConst_add_pow_le t n
  have h2 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  omega

/-- **Equal-Odd-Count Necessity Under Coalescence (`[EY1] + [EZ1]`)**:
whenever two compressed trajectories starting from `a ≤ b ≤ 2 * a` coalesce at time `t` with
initial scale `3^t ≤ a`, they NECESSARILY share the exact same odd-step count
`compOddCount t a = compOddCount t b`. -/
theorem compIter_eq_implies_compOddCount_eq {t a b : ℕ}
    (ha_scale : 3 ^ t ≤ a) (hab : a ≤ b) (hb_double : b ≤ 2 * a)
    (hcoal : compIter t a = compIter t b) :
    compOddCount t a = compOddCount t b := by
  have hA := comp_affine t a
  have hB := comp_affine t b
  change 2 ^ t * compIter t a = 3 ^ compOddCount t a * a + compConst t a at hA
  change 2 ^ t * compIter t b = 3 ^ compOddCount t b * b + compConst t b at hB
  rw [hcoal] at hA
  have hEq : 3 ^ compOddCount t a * a + compConst t a = 3 ^ compOddCount t b * b + compConst t b :=
    hA.symm.trans hB
  have hCa : compConst t a < 3 ^ t := compConst_lt_three_pow t a
  have hCb : compConst t b < 3 ^ t := compConst_lt_three_pow t b
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h3le : 3 * 3 ^ compOddCount t a ≤ 3 ^ compOddCount t b := by
      have hpow : 3 ^ (compOddCount t a + 1) ≤ 3 ^ compOddCount t b :=
        Nat.pow_le_pow_right (by norm_num) hlt
      rwa [pow_succ'] at hpow
    have h1 : 1 ≤ 3 ^ compOddCount t a := Nat.one_le_pow _ 3 (by norm_num)
    have hlow : 3 * (3 ^ compOddCount t a * a) ≤ 3 ^ compOddCount t b * b + compConst t b := by
      calc 3 * (3 ^ compOddCount t a * a)
          = (3 * 3 ^ compOddCount t a) * a := by ring
        _ ≤ 3 ^ compOddCount t b * a := Nat.mul_le_mul_right a h3le
        _ ≤ 3 ^ compOddCount t b * b := Nat.mul_le_mul_left _ hab
        _ ≤ 3 ^ compOddCount t b * b + compConst t b := Nat.le_add_right _ _
    have hCa_ge : 2 * (3 ^ compOddCount t a * a) ≤ compConst t a := by nlinarith
    have ha_le : a ≤ 3 ^ compOddCount t a * a := Nat.le_mul_of_pos_left a h1
    nlinarith
  · have h3le : 3 * 3 ^ compOddCount t b ≤ 3 ^ compOddCount t a := by
      have hpow : 3 ^ (compOddCount t b + 1) ≤ 3 ^ compOddCount t a :=
        Nat.pow_le_pow_right (by norm_num) hgt
      rwa [pow_succ'] at hpow
    have h1 : 1 ≤ 3 ^ compOddCount t b := Nat.one_le_pow _ 3 (by norm_num)
    have hbig : 3 ^ compOddCount t b * b + 3 ^ compOddCount t b * a ≤ 3 ^ compOddCount t a * a := by
      calc 3 ^ compOddCount t b * b + 3 ^ compOddCount t b * a
          ≤ 3 ^ compOddCount t b * (2 * a) + 3 ^ compOddCount t b * a := by
              nlinarith
        _ = 3 * 3 ^ compOddCount t b * a := by ring
        _ ≤ 3 ^ compOddCount t a * a := Nat.mul_le_mul_right a h3le
    have hCb_ge : 3 ^ compOddCount t b * a ≤ compConst t b := by omega
    have ha_le : a ≤ 3 ^ compOddCount t b * a := Nat.le_mul_of_pos_left a h1
    nlinarith

/-- **Multi-Point `m`-Orbit Simultaneous Affine Difference Cancellation (`[EY1] + [EZ1]`)**:
1. Whenever all `m` compressed trajectories `f : Fin m → ℕ` share odd count `o`, every pairwise
   difference satisfies `2^t (T^t(f i) - T^t(f j)) = 3^o (f i - f j) + (C_t(f i) - C_t(f j))`.
2. When all `m` consecutive points `(x, x+1, ..., x+m-1)` coalesce at time `t` with `3^t ≤ x`
   and `m - 1 ≤ x`, ALL `m` points MUST share one common `o`, canceling initial scale `x`
   identically across every pair `(i, j)`. -/
theorem multiPoint_equal_oddCount_cancellation {m t o : ℕ} (f : Fin m → ℕ)
    (hodd : ∀ i : Fin m, compOddCount t (f i) = o) :
    (∀ i j : Fin m,
      ((2 ^ t : ℕ) : ℤ) * ((compIter t (f i) : ℤ) - (compIter t (f j) : ℤ)) =
        ((3 ^ o : ℕ) : ℤ) * ((f i : ℤ) - (f j : ℤ)) +
          ((compConst t (f i) : ℤ) - (compConst t (f j) : ℤ))) ∧
    ((∃ c : ℕ, ∀ i : Fin m, compIter t (f i) = c) →
      ∀ i j : Fin m,
        ((compConst t (f i) : ℤ) - (compConst t (f j) : ℤ)) =
          ((3 ^ o : ℕ) : ℤ) * ((f j : ℤ) - (f i : ℤ))) := by
  have hpair : ∀ i j : Fin m,
      ((2 ^ t : ℕ) : ℤ) * ((compIter t (f i) : ℤ) - (compIter t (f j) : ℤ)) =
        ((3 ^ o : ℕ) : ℤ) * ((f i : ℤ) - (f j : ℤ)) +
          ((compConst t (f i) : ℤ) - (compConst t (f j) : ℤ)) := by
    intro i j
    have hi : ((2 ^ t : ℕ) : ℤ) * (compIter t (f i) : ℤ) =
        ((3 ^ o : ℕ) : ℤ) * (f i : ℤ) + (compConst t (f i) : ℤ) := by
      have h0 := comp_affine t (f i)
      rw [hodd i] at h0
      exact_mod_cast h0
    have hj : ((2 ^ t : ℕ) : ℤ) * (compIter t (f j) : ℤ) =
        ((3 ^ o : ℕ) : ℤ) * (f j : ℤ) + (compConst t (f j) : ℤ) := by
      have h0 := comp_affine t (f j)
      rw [hodd j] at h0
      exact_mod_cast h0
    linarith
  refine ⟨hpair, ?_⟩
  rintro ⟨c, hc⟩ i j
  have h := hpair i j
  rw [hc i, hc j, sub_self, mul_zero] at h
  linarith

theorem consecutive_mTuple_coalescence_forces_equal_oddCount {m t x c : ℕ}
    (hm : 0 < m) (hx_scale : 3 ^ t ≤ x) (hx_m : m - 1 ≤ x)
    (hcoal : ∀ i : Fin m, compIter t (x + i) = c) :
    ∃ o : ℕ, (∀ i : Fin m, compOddCount t (x + i) = o) ∧
      (∀ i j : Fin m,
        ((compConst t (x + i) : ℤ) - (compConst t (x + j) : ℤ)) =
          ((3 ^ o : ℕ) : ℤ) * ((j : ℤ) - (i : ℤ))) := by
  let i0 : Fin m := ⟨0, hm⟩
  let o := compOddCount t (x + i0)
  have hodd : ∀ i : Fin m, compOddCount t (x + i) = o := by
    intro i
    symm
    refine compIter_eq_implies_compOddCount_eq (by simp [i0, hx_scale]) (by simp [i0]) ?_ ?_
    · have hi : (i : ℕ) ≤ m - 1 := by omega
      simp [i0]
      omega
    · exact (hcoal i0).trans (hcoal i).symm
  refine ⟨o, hodd, ?_⟩
  have hcancel := (multiPoint_equal_oddCount_cancellation (fun i : Fin m => x + i) hodd).2 ⟨c, hcoal⟩
  intro i j
  have hij := hcancel i j
  push_cast at hij ⊢
  linarith [hij]

/-! ## Part 5: Master Capstone -/

/-- **Master Capstone (`[EY1] + [EZ1] + [FA1] + [FA2]`)**:
unifies:
1. Universal divisibility Markov lumpability `P_n * Π = Π * P_m` and spectrum inheritance
   `Spec(P_m) ⊆ Spec(P_n)` & `Spec(C_m) ⊆ Spec(C_n)` for all odd `m ∣ n`, including concrete
   `5 ∣ 25`, `7 ∣ 49 ∣ 343`, `5 ∣ 35`, `7 ∣ 77`, `11 ∣ 77`, `13 ∣ 169` towers.
2. General Terras gap plateau theorem `terras_plateau_of_gap`, exact stopping-time tail
   fractions `σ_0..σ_{11}`, and the `[FA1]` `24/25` plateau `σ_{24} = σ_{25} = 286581 / 2^{24}`.
3. Elementary finite-sum Chernoff identity `∑ √(3^o / 2^K) = (2 * terrasChernoffHalf)^K` with
   `0.9659 < (√2 + √6) / 4 < 0.9660` and `σ_K ≤ terrasChernoffHalf^K ≤ (0.9660)^K`.
4. Exact equal-odd-count necessity & simultaneous affine difference cancellation across arbitrary
   `m`-point coalescing tuples `(x, x+1, ..., x+m-1)`. -/
theorem terras_stopping_plateaus_and_modular_inheritance_master :
    (∀ (K : Type*) [Field K] {m n : ℕ} [NeZero m] [NeZero n]
      (hdiv : m ∣ n), Nat.Coprime 2 n → ∀ (a s : ZMod n) (L : ℕ) (w : ℕ → K),
      syrModOp K n a s L w * projPullback K hdiv =
        projPullback K hdiv *
          syrModOp K m (ZMod.castHom hdiv (ZMod m) a) (ZMod.castHom hdiv (ZMod m) s) L w) ∧
    (∀ {m n : ℕ} [NeZero m] [NeZero n] (hdiv : m ∣ n), Nat.Coprime 2 n → ∀ (a L : ℕ)
      {v : ZMod m → ℝ} {μ : ℝ}, v ≠ 0 → Matrix.mulVec (syrModMatR m a L) v = μ • v →
      Matrix.mulVec (syrModMatR n a L) (Matrix.mulVec (projPullback ℝ hdiv) v) =
        μ • Matrix.mulVec (projPullback ℝ hdiv) v ∧
        Matrix.mulVec (projPullback ℝ hdiv) v ≠ 0) ∧
    (∀ {K r : ℕ}, 3 ^ r < 2 ^ K → 2 ^ (K + 1) < 3 ^ (r + 1) →
      symbolicTerrasSurv (K + 1) = symbolicTerrasSurv K) ∧
    (symbolicTerrasCount 24 = 286581 ∧
      symbolicTerrasSurv 24 = 286581 / 16777216 ∧
      symbolicTerrasSurv 25 = symbolicTerrasSurv 24) ∧
    ((0.9659 : ℝ) < terrasChernoffHalf ∧ terrasChernoffHalf < (0.9660 : ℝ) ∧
      ∀ K : ℕ, 1 ≤ K →
        (symbolicTerrasSurv K : ℝ) ≤ terrasChernoffHalf ^ K ∧
        (symbolicTerrasSurv K : ℝ) ≤ (0.9660 : ℝ) ^ K) ∧
    (∀ {m t x c : ℕ}, 0 < m → 3 ^ t ≤ x → m - 1 ≤ x →
      (∀ i : Fin m, compIter t (x + i) = c) →
      ∃ o : ℕ, (∀ i : Fin m, compOddCount t (x + i) = o) ∧
        (∀ i j : Fin m,
          ((compConst t (x + i) : ℤ) - (compConst t (x + j) : ℤ)) =
            ((3 ^ o : ℕ) : ℤ) * ((j : ℤ) - (i : ℤ)))) := by
  refine ⟨fun K _ m n _ _ hdiv h2n a s L w => syrModOp_mul_projPullback K hdiv h2n a s L w,
    fun {m n _ _} hdiv h2n a L {v _} hv heig =>
      syrModMatR_and_centered_eigen_inherits hdiv h2n a L hv heig,
    fun hlo hhi => (terras_plateau_of_gap hlo hhi).2,
    ⟨terras_exact_plateaus_and_values.2.2.1,
      terras_exact_plateaus_and_values.2.2.2.2.1,
      terras_exact_plateaus_and_values.2.2.2.2.2.1⟩,
    ⟨terrasChernoffHalf_bounds.1, terrasChernoffHalf_bounds.2,
      fun K hK => symbolicTerrasSurv_le_chernoff hK⟩,
    fun hm hx hxm hcoal => consecutive_mTuple_coalescence_forces_equal_oddCount hm hx hxm hcoal⟩

end TerrasStoppingPlateausAndModularEigenvalueInheritance

end Collatz

end
