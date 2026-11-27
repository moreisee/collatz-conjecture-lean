module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.TwoAdic
public import Collatz.TwoAdicErgodicity
public import Collatz.MatthewsWattsMaps
public import Collatz.PadicMatthewsWattsErgodicity
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Exact Ruelle–Perron–Frobenius Transfer Operator, Real vs `2`-Adic Spectral Duality, Non-Positive Invariant Functional, Artin–Mazur Dynamical Zeta Functions, & Weighted Thermodynamic Pressure of Collatz

This self-contained module develops the exact spectral, `2`-adic, and dynamical-zeta theory of the
Collatz transfer operator using strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`), purely finite sums/products, and default compiler limits:

1. **Part 1 — Exact Finite-Level `k`-Step Nilpotency on `W_k = (ZMod (2^k) → ℚ)` & `ZMod (p^k) → ℚ`**:
   - Binary affine transfer operator `finTransfer2 a b k` (`(1/2)(f(2x) + f((2x - b) * a⁻¹))`) and
     `p`-adic Matthews–Watts transfer operator `finTransferMW M hdp k`.
   - Exact support compression (`finTransfer2_periodic_step`, `finTransferMW_periodic_step`),
     Haar-mean preservation (`finTransfer2_sum_eq`, `finTransferMW_sum_eq`), exact `k`-step
     averaging/nilpotency on mean-zero functions (`finTransfer2_iter_eq_avg`,
     `finTransfer2_nilpotent_mean_zero`, `finTransferMW_iter_eq_avg`), and exact index-`k`
     sharpness witnesses (`finTransfer2_nilpotent_sharp`, `finTransferMW_nilpotent_sharp`).
2. **Part 2 — Exact Polynomial Eigenbasis, Diagonalization & Non-Positivity Obstruction on `ℚ[X]`**:
   - Linear operator `polyTransfer a b : ℚ[X] →ₗ[ℚ] ℚ[X]`, upper-triangular action on monomials,
     strictly increasing eigenvalues `transferEig a d = 2^(d-1) (1 + a^(-d))` (`1, 4/3, 20/9, 112/27`
     for Collatz `a = 3`), unique monic eigenpolynomials `eigenPoly a b d`, full eigenbasis
     diagonalization, unique invariant functional `invFunctional a b` (`Λ(X) = b/2`,
     `Λ(X^2) = b^2 / (2(a^2 + 2))`), and exact **Negative-Variance / Non-Positivity Obstruction**
     `Λ((X - b/2)^2) = -(a b)^2 / (4(a^2 + 2)) < 0` (`-9/44` for Collatz `3x + 1`).
3. **Part 3 — Exact `2`-Adic Spectral Gap, `a mod 4` Dichotomy, Real vs `2`-Adic Duality & Fredholm Determinant**:
   - Exact `2`-adic valuations `padicValRat 2 (transferEig a d)` (`d` for even `d ≥ 2`,
     `d - 1 + v_2(a + 1)` for odd `d ≥ 1`), sharp `a mod 4` spectral-gap dichotomy
     (`1/4` iff `a ≡ 3 (mod 4)` vs `1/2` iff `a ≡ 1 (mod 4)`), Real exponential blowup vs
     uniform `ℤ_[2]` `2`-adic contraction (`real_vs_twoAdic_spectral_duality`), and exact
     finite-rank Fredholm determinant `∏_{d=0}^D (1 - λ_d(a) X)` with entire `ℚ_[2]` Cauchy bound.
4. **Part 4 — Exact Artin–Mazur Dynamical Zeta Functions & Collatz No-Cycle Rigidity**:
   - Exact periodic-point counts on `ℤ_[2]` and `ℤ_[p]`: `#Fix_{ℤ_[2]}(T^n) = 2^n`,
     `#Fix_{ℤ_[p]}(M^n) = p^n`, and **`#Fix_{ℤ_[2]}(C^n) = lucas n`** via cyclic Golden-Mean words,
     exact `PowerSeries ℚ` logarithmic-derivative zeta identities (`(1 - 2z)⁻¹`, `(1 - z - z²)⁻¹`,
     `(1 - pz)⁻¹`), Möbius primitive-orbit formulas, and exact **No-Nontrivial-Cycle ↔ Dynamical Zeta Rigidity**
     for both `T` (`(1 - z²)⁻¹`) and `C` (`(1 - z³)⁻¹`) on `ℕ^+`.
5. **Part 5 — Weighted Ruelle Operator `L_{q, s}`, Thermodynamic Pressure `P_q(s)` & Exact Martingale Zero `s_* = 1`**:
   - Weighted polynomial operator `weightedPolyTransfer w₀ w₁ q` with exact eigenvalues
     `w₀ · 2^d + w₁ · (2/q)^d`, exact thermodynamic pressure `ruellePressure q s = log((2^(-s) + (q/2)^s)/2)`,
     strict convexity, exact derivative `P_q'(0) = (1/2) log(q/4)` (`q = 3, 4, ≥ 5` drift trichotomy),
     and exact second zero `P_3(1) = 0` matching the Cramér–Lundberg martingale exponent `p_c = 1`.
-/

@[expose] public section

open scoped BigOperators Classical

/-!
===============================================================================
PART 1: EXACT FINITE-LEVEL `k`-STEP NILPOTENCY ON `W_k = (ZMod (2^k) → ℚ)` AND
        `p`-ADIC MATTHEWS–WATTS `W_{p, k} = (ZMod (p^k) → ℚ)`
===============================================================================
-/

section FinLevelNilpotency

/-- `p^j`-periodicity predicate on `ZMod (p^k) → ℚ`: characterizes functions in the coarsened
subspace `W_j ⊆ W_k` (`f (x + p^j) = f x` for all `x`). -/
def IsPeriodicModPow (p k j : ℕ) (f : ZMod (p ^ k) → ℚ) : Prop :=
  ∀ x : ZMod (p ^ k), f (x + ((p ^ j : ℕ) : ZMod (p ^ k))) = f x

/-- Helper: `IsPeriodicModPow p k j f` implies invariance under adding ANY multiple `u * p^j`. -/
theorem IsPeriodicModPow.add_mul {p k j : ℕ} [NeZero p] {f : ZMod (p ^ k) → ℚ}
    (hf : IsPeriodicModPow p k j f) (u : ZMod (p ^ k)) (x : ZMod (p ^ k)) :
    f (x + u * ((p ^ j : ℕ) : ZMod (p ^ k))) = f x := by
  have hnat : ∀ (n : ℕ) (y : ZMod (p ^ k)),
      f (y + (n : ZMod (p ^ k)) * ((p ^ j : ℕ) : ZMod (p ^ k))) = f y := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      have hstep := hf (y + (n : ZMod (p ^ k)) * ((p ^ j : ℕ) : ZMod (p ^ k)))
      rw [Nat.cast_succ, _root_.add_mul, one_mul, ← add_assoc, hstep, ih y]
  have hu : ((u.val : ℕ) : ZMod (p ^ k)) = u := ZMod.natCast_zmod_val u
  rw [← hu]
  exact hnat u.val x

/-- Every function on `ZMod (p^k)` is trivially `p^k`-periodic (`p^k = 0` in `ZMod (p^k)`). -/
theorem isPeriodicModPow_self (p k : ℕ) (f : ZMod (p ^ k) → ℚ) :
    IsPeriodicModPow p k k f := by
  intro x
  have hz : ((p ^ k : ℕ) : ZMod (p ^ k)) = 0 := ZMod.natCast_self (p ^ k)
  rw [hz, add_zero]

/-- `p^0 = 1`-periodicity on `ZMod (p^k)` forces `f` to be constant! -/
theorem isPeriodicModPow_zero_const {p k : ℕ} [NeZero p] {f : ZMod (p ^ k) → ℚ}
    (hf : IsPeriodicModPow p k 0 f) (x : ZMod (p ^ k)) :
    f x = f 0 := by
  have h := hf.add_mul x 0
  simp only [pow_zero, Nat.cast_one, mul_one, zero_add] at h
  exact h

/-- Finite-level `2`-adic affine transfer operator on `W_k = (ZMod (2^k) → ℚ)`:
`(finTransfer2 a b k f)(x) = (1/2) * (f (2 * x) + f ((2 * x - b) * a⁻¹))`. -/
def finTransfer2 (a b : ℤ) (k : ℕ) (f : ZMod (2 ^ k) → ℚ) (x : ZMod (2 ^ k)) : ℚ :=
  (1 / 2 : ℚ) * (f (2 * x) + f ((2 * x - (b : ZMod (2 ^ k))) * (a : ZMod (2 ^ k))⁻¹))

theorem finTransfer2_add (a b : ℤ) (k : ℕ) (f g : ZMod (2 ^ k) → ℚ) (x : ZMod (2 ^ k)) :
    finTransfer2 a b k (fun y => f y + g y) x = finTransfer2 a b k f x + finTransfer2 a b k g x := by
  unfold finTransfer2; ring

theorem finTransfer2_sub (a b : ℤ) (k : ℕ) (f g : ZMod (2 ^ k) → ℚ) (x : ZMod (2 ^ k)) :
    finTransfer2 a b k (fun y => f y - g y) x = finTransfer2 a b k f x - finTransfer2 a b k g x := by
  unfold finTransfer2; ring

theorem finTransfer2_smul (a b : ℤ) (k : ℕ) (c : ℚ) (f : ZMod (2 ^ k) → ℚ) (x : ZMod (2 ^ k)) :
    finTransfer2 a b k (fun y => c * f y) x = c * finTransfer2 a b k f x := by
  unfold finTransfer2; ring

theorem finTransfer2_const (a b : ℤ) (k : ℕ) (c : ℚ) (x : ZMod (2 ^ k)) :
    finTransfer2 a b k (fun _ => c) x = c := by
  unfold finTransfer2; ring

theorem finTransfer2_iter_const (a b : ℤ) (k m : ℕ) (c : ℚ) (x : ZMod (2 ^ k)) :
    ((finTransfer2 a b k)^[m] (fun _ => c)) x = c := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hfun : (finTransfer2 a b k)^[m] (fun _ => c) = fun _ => c := funext ih
    rw [hfun, finTransfer2_const]

theorem finTransfer2_iter_sub (a b : ℤ) (k m : ℕ) (f g : ZMod (2 ^ k) → ℚ) (x : ZMod (2 ^ k)) :
    ((finTransfer2 a b k)^[m] (fun y => f y - g y)) x =
      ((finTransfer2 a b k)^[m] f) x - ((finTransfer2 a b k)^[m] g) x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (finTransfer2 a b k)^[m] (fun y => f y - g y) =
        fun y => ((finTransfer2 a b k)^[m] f) y - ((finTransfer2 a b k)^[m] g) y := funext ih
    rw [hfun, finTransfer2_sub]

/-- **Exact Support Compression (`L_{a,b}(W_{j+1}) ⊆ W_j`)**:
applying `finTransfer2 a b k` drops the `2`-adic periodicity level from `2^(j + 1)` to `2^j`! -/
theorem finTransfer2_periodic_step (a b : ℤ) {k j : ℕ} {f : ZMod (2 ^ k) → ℚ}
    (hf : IsPeriodicModPow 2 k (j + 1) f) :
    IsPeriodicModPow 2 k j (finTransfer2 a b k f) := by
  intro x
  unfold finTransfer2
  have hpow : (2 : ZMod (2 ^ k)) * ((2 ^ j : ℕ) : ZMod (2 ^ k)) = ((2 ^ (j + 1) : ℕ) : ZMod (2 ^ k)) := by
    rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
  have h1 : 2 * (x + ((2 ^ j : ℕ) : ZMod (2 ^ k))) = 2 * x + ((2 ^ (j + 1) : ℕ) : ZMod (2 ^ k)) := by
    rw [mul_add, hpow]
  have h2 : (2 * (x + ((2 ^ j : ℕ) : ZMod (2 ^ k))) - (b : ZMod (2 ^ k))) * (a : ZMod (2 ^ k))⁻¹ =
      (2 * x - (b : ZMod (2 ^ k))) * (a : ZMod (2 ^ k))⁻¹ +
        (a : ZMod (2 ^ k))⁻¹ * ((2 ^ (j + 1) : ℕ) : ZMod (2 ^ k)) := by
    rw [h1]; ring
  rw [h2, h1, hf (2 * x), hf.add_mul (a : ZMod (2 ^ k))⁻¹]

theorem finTransfer2_iter_periodic (a b : ℤ) (k m : ℕ) (hm : m ≤ k) (f : ZMod (2 ^ k) → ℚ) :
    IsPeriodicModPow 2 k (k - m) ((finTransfer2 a b k)^[m] f) := by
  induction m with
  | zero => simpa using isPeriodicModPow_self 2 k f
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hprev := ih (by omega)
    have hsub : k - m = (k - (m + 1)) + 1 := by omega
    rw [hsub] at hprev
    exact finTransfer2_periodic_step a b hprev

private theorem castHom_eq_natCast_val {m n : ℕ} (hdvd : n ∣ m) [NeZero m] (y : ZMod m) :
    ZMod.castHom hdvd (ZMod n) y = ((y.val : ℕ) : ZMod n) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val y]
  exact map_natCast (ZMod.castHom hdvd (ZMod n)) y.val

private theorem isUnit_intCast_mod_of_coprime {a : ℤ} {d : ℕ}
    (hcop : Nat.Coprime a.natAbs d) :
    IsUnit (a : ZMod d) := by
  have hu_nat : IsUnit ((a.natAbs : ℕ) : ZMod d) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop
  rcases Int.natAbs_eq a with hpos | hneg
  · have hcast : (a : ZMod d) = ((a.natAbs : ℕ) : ZMod d) := by
      conv_lhs => rw [hpos]
      exact Int.cast_natCast a.natAbs
    rw [hcast]; exact hu_nat
  · have hcast : (a : ZMod d) = -((a.natAbs : ℕ) : ZMod d) := by
      conv_lhs => rw [hneg]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [hcast]; exact hu_nat.neg

/-- Helper: integer cast of an odd integer is a unit in `ZMod (2^k)`. -/
private theorem isUnit_intCast_mod_two_pow {a : ℤ} (ha : Odd a) (k : ℕ) :
    IsUnit (a : ZMod (2 ^ k)) := by
  have hcop : Nat.Coprime a.natAbs (2 ^ k) := by
    apply Nat.Coprime.pow_right
    rcases ha with ⟨t, rfl⟩
    have hmod : (2 * t + 1).natAbs % 2 = 1 := by omega
    exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hmod)
  exact isUnit_intCast_mod_of_coprime hcop

/-- **Exact Haar-Mean Preservation (`finTransfer2_sum_eq`)**:
for odd `a` and odd `b`, `∑ x : ZMod (2^k), finTransfer2 a b k f x = ∑ r : ZMod (2^k), f r`. -/
theorem finTransfer2_sum_eq {a b : ℤ} (ha : Odd a) (hb : Odd b) (k : ℕ)
    (f : ZMod (2 ^ k) → ℚ) :
    ∑ x : ZMod (2 ^ k), finTransfer2 a b k f x = ∑ r : ZMod (2 ^ k), f r := by
  cases k with
  | zero =>
    have h0 : ∀ x : ZMod (2 ^ 0), x = 0 := fun x => by
      have hlt : x.val < 1 := by simpa [pow_zero] using ZMod.val_lt x
      have hv : x.val = 0 := by omega
      rw [← ZMod.natCast_zmod_val x, hv, Nat.cast_zero]
    have hsum1 : ∀ g : ZMod (2 ^ 0) → ℚ, ∑ x : ZMod (2 ^ 0), g x = g 0 := fun g => by
      rw [Finset.sum_eq_single (0 : ZMod (2 ^ 0))]
      · intro x _ hx; exact absurd (h0 x) hx
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum1, hsum1]
    unfold finTransfer2
    rw [h0 (2 * 0), h0 ((0 - (b : ZMod (2 ^ 0))) * (a : ZMod (2 ^ 0))⁻¹)]
    ring
  | succ k =>
    have hP : 0 < 2 ^ k := Nat.two_pow_pos k
    have hunit_a : IsUnit (a : ZMod (2 ^ (k + 1))) := isUnit_intCast_mod_two_pow ha (k + 1)
    have ha_inv : (a : ZMod (2 ^ (k + 1))) * (a : ZMod (2 ^ (k + 1)))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ hunit_a
    -- Bijection `Fin (2^k) × Fin 2 ≃ ZMod (2^(k+1))` for `x ↦ (x % 2^k, x / 2^k)`:
    let eShift : Fin (2 ^ k) × Fin 2 ≃ ZMod (2 ^ (k + 1)) :=
      { toFun := fun p => ((p.1.val + p.2.val * 2 ^ k : ℕ) : ZMod (2 ^ (k + 1)))
        invFun := fun x =>
          (⟨x.val % 2 ^ k, Nat.mod_lt _ hP⟩,
           ⟨x.val / 2 ^ k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt x) (pow_succ 2 k))⟩)
        left_inv := fun ⟨u, d⟩ => by
          have hlt : u.val + d.val * 2 ^ k < 2 ^ (k + 1) := by
            have h1 := u.isLt; have h2 : d.val + 1 ≤ 2 := d.isLt
            have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
            have hmul : (d.val + 1) * 2 ^ k ≤ 2 * 2 ^ k := Nat.mul_le_mul_right _ h2
            rw [Nat.succ_mul] at hmul; omega
          apply Prod.ext <;> apply Fin.ext <;> dsimp only
          · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
          · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ hP,
              Nat.div_eq_of_lt u.isLt, zero_add]
        right_inv := fun x => by
          dsimp only
          have hdiv := Nat.mod_add_div x.val (2 ^ k)
          have heq : x.val % 2 ^ k + x.val / 2 ^ k * 2 ^ k = x.val := by linarith only [hdiv]
          rw [heq, ZMod.natCast_zmod_val] }
    have h2e : ∀ (u : Fin (2 ^ k)) (d : Fin 2),
        (2 : ZMod (2 ^ (k + 1))) * eShift (u, d) = ((2 * u.val : ℕ) : ZMod (2 ^ (k + 1))) := by
      intro u d
      change (2 : ZMod (2 ^ (k + 1))) * ((u.val + d.val * 2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) = _
      have hz : ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 1))) = 0 := ZMod.natCast_self _
      have hpow : (2 : ZMod (2 ^ (k + 1))) * ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by
        have h1 : ((2 : ℕ) : ZMod (2 ^ (k + 1))) * ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by
          rw [← Nat.cast_mul, ← pow_succ', hz]
        simpa only [Nat.cast_ofNat] using h1
      push_cast
      calc (2 : ZMod (2 ^ (k + 1))) * ((u.val : ZMod (2 ^ (k + 1))) + (d.val : ZMod (2 ^ (k + 1))) * (2 ^ k : ZMod (2 ^ (k + 1))))
          = 2 * (u.val : ZMod (2 ^ (k + 1))) + (d.val : ZMod (2 ^ (k + 1))) * (2 * ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1)))) := by push_cast; ring
        _ = 2 * (u.val : ZMod (2 ^ (k + 1))) := by rw [hpow, mul_zero, add_zero]
    -- Target bijection `Fin (2^k) × Fin 2 ≃ ZMod (2^(k+1))` pairing `2u` (even) and `(2u - b) * a⁻¹` (odd)!
    let ePar : Fin (2 ^ k) × Fin 2 ≃ ZMod (2 ^ (k + 1)) :=
      { toFun := fun p =>
          if p.2.val = 0 then ((2 * p.1.val : ℕ) : ZMod (2 ^ (k + 1)))
          else (((2 * p.1.val : ℕ) : ZMod (2 ^ (k + 1))) - (b : ZMod (2 ^ (k + 1)))) * (a : ZMod (2 ^ (k + 1)))⁻¹
        invFun := fun r =>
          if r.val % 2 = 0 then
            (⟨r.val / 2, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt r) (pow_succ' 2 k))⟩, 0)
          else
            (⟨(((a : ZMod (2 ^ (k + 1))) * r + (b : ZMod (2 ^ (k + 1)))).val) / 2,
              Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt _) (pow_succ' 2 k))⟩, 1)
        left_inv := fun ⟨u, d⟩ => by
          have h2u_lt : 2 * u.val < 2 ^ (k + 1) := by
            have := u.isLt; rw [pow_succ']; omega
          have hdvd2 : 2 ∣ 2 ^ (k + 1) := by rw [pow_succ']; exact dvd_mul_right 2 _
          fin_cases d
          · dsimp only [Fin.val_zero, ↓reduceIte]
            have hval : (((2 * u.val : ℕ) : ZMod (2 ^ (k + 1)))).val = 2 * u.val := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt h2u_lt]
            have hmod : (((2 * u.val : ℕ) : ZMod (2 ^ (k + 1)))).val % 2 = 0 := by rw [hval]; omega
            simp only [hmod, ↓reduceIte]
            apply Prod.ext
            · apply Fin.ext; dsimp only; rw [hval]; omega
            · rfl
          · dsimp only [Fin.val_one, show ¬ ((1 : ℕ) = 0) by decide, ↓reduceIte]
            set y : ZMod (2 ^ (k + 1)) :=
              (((2 * u.val : ℕ) : ZMod (2 ^ (k + 1))) - (b : ZMod (2 ^ (k + 1)))) * (a : ZMod (2 ^ (k + 1)))⁻¹
            have hay : (a : ZMod (2 ^ (k + 1))) * y + (b : ZMod (2 ^ (k + 1))) =
                ((2 * u.val : ℕ) : ZMod (2 ^ (k + 1))) := by
              dsimp only [y]
              calc (a : ZMod (2 ^ (k + 1))) * ((((2 * u.val : ℕ) : ZMod (2 ^ (k + 1))) - (b : ZMod (2 ^ (k + 1)))) * (a : ZMod (2 ^ (k + 1)))⁻¹) + (b : ZMod (2 ^ (k + 1)))
                  = (((2 * u.val : ℕ) : ZMod (2 ^ (k + 1))) - (b : ZMod (2 ^ (k + 1)))) * ((a : ZMod (2 ^ (k + 1))) * (a : ZMod (2 ^ (k + 1)))⁻¹) + (b : ZMod (2 ^ (k + 1))) := by ring
                _ = ((2 * u.val : ℕ) : ZMod (2 ^ (k + 1))) := by rw [ha_inv, mul_one, sub_add_cancel]
            have hy_odd : y.val % 2 = 1 := by
              have hproj := congrArg (ZMod.castHom hdvd2 (ZMod 2)) hay
              simp only [map_add, map_mul, map_intCast, map_natCast] at hproj
              have ha2 : (a : ZMod 2) = 1 := by
                rcases ha with ⟨t, rfl⟩; push_cast
                have h2z : (2 : ZMod 2) = 0 := by decide
                rw [h2z, zero_mul, zero_add]
              have hb2 : (b : ZMod 2) = 1 := by
                rcases hb with ⟨t, rfl⟩; push_cast
                have h2z : (2 : ZMod 2) = 0 := by decide
                rw [h2z, zero_mul, zero_add]
              have h2u2 : ((2 * u.val : ℕ) : ZMod 2) = 0 := by
                push_cast; have h2z : (2 : ZMod 2) = 0 := by decide
                rw [h2z, zero_mul]
              rw [ha2, hb2, h2u2, one_mul] at hproj
              have hy2 : ZMod.castHom hdvd2 (ZMod 2) y = 1 := by
                have h11 : (1 : ZMod 2) + 1 = 0 := by decide
                have hadd := congrArg (fun z : ZMod 2 => z + 1) hproj
                rw [add_assoc, h11, add_zero, zero_add] at hadd
                exact hadd
              rw [castHom_eq_natCast_val hdvd2 y] at hy2
              have hv := congrArg ZMod.val hy2
              rwa [ZMod.val_natCast] at hv
            have hne0 : ¬ (y.val % 2 = 0) := by omega
            change (if y.val % 2 = 0 then _ else _) = (u, 1)
            simp only [hne0, ↓reduceIte, show ¬ ((1 : ℕ) = 0) by decide, hay]
            apply Prod.ext
            · apply Fin.ext; dsimp only
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt h2u_lt]; omega
            · rfl
        right_inv := fun r => by
          have hdvd2 : 2 ∣ 2 ^ (k + 1) := by rw [pow_succ']; exact dvd_mul_right 2 _
          by_cases hr : r.val % 2 = 0
          · simp only [hr, ↓reduceIte, Fin.val_zero]
            have h2div : 2 * (r.val / 2) = r.val := by omega
            rw [h2div, ZMod.natCast_zmod_val]
          · simp only [hr, ↓reduceIte, Fin.val_one, show ¬ ((1 : ℕ) = 0) by decide]
            set s : ZMod (2 ^ (k + 1)) := (a : ZMod (2 ^ (k + 1))) * r + (b : ZMod (2 ^ (k + 1)))
            have hs_even : s.val % 2 = 0 := by
              have hr1 : r.val % 2 = 1 := by omega
              have hproj : ZMod.castHom hdvd2 (ZMod 2) s = 0 := by
                dsimp only [s]
                simp only [map_add, map_mul, map_intCast]
                have ha2 : (a : ZMod 2) = 1 := by
                  rcases ha with ⟨t, rfl⟩; push_cast
                  have h2z : (2 : ZMod 2) = 0 := by decide
                  rw [h2z, zero_mul, zero_add]
                have hb2 : (b : ZMod 2) = 1 := by
                  rcases hb with ⟨t, rfl⟩; push_cast
                  have h2z : (2 : ZMod 2) = 0 := by decide
                  rw [h2z, zero_mul, zero_add]
                have hr2 : ZMod.castHom hdvd2 (ZMod 2) r = 1 := by
                  rw [castHom_eq_natCast_val hdvd2 r, ← ZMod.natCast_mod, hr1]; simp
                rw [ha2, hb2, hr2]; decide
              rw [castHom_eq_natCast_val hdvd2 s] at hproj
              have hv := congrArg ZMod.val hproj
              rwa [ZMod.val_natCast, ZMod.val_zero] at hv
            have h2div : 2 * (s.val / 2) = s.val := by omega
            rw [h2div, ZMod.natCast_zmod_val]
            dsimp only [s]
            rw [add_sub_cancel_right, mul_comm (a : ZMod (2 ^ (k + 1))) r, mul_assoc, ha_inv, mul_one] }
    rw [← Equiv.sum_comp eShift, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp ePar, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    unfold finTransfer2
    rw [h2e u 0, h2e u 1]
    simp only [ePar, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, ↓reduceIte,
      show ¬ ((1 : ℕ) = 0) by decide]
    ring

theorem finTransfer2_iter_sum_eq {a b : ℤ} (ha : Odd a) (hb : Odd b) (k m : ℕ)
    (f : ZMod (2 ^ k) → ℚ) :
    ∑ x : ZMod (2 ^ k), ((finTransfer2 a b k)^[m] f) x = ∑ r : ZMod (2 ^ k), f r := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', finTransfer2_sum_eq ha hb k, ih]

/-- **Exact `k`-Step Averaging Theorem (`finTransfer2_iter_eq_avg`)**:
for every odd `a`, odd `b`, `k : ℕ`, and `f : ZMod (2^k) → ℚ`, after exactly `k` steps
`((finTransfer2 a b k)^[k] f) x = (1 / 2^k) * ∑ r : ZMod (2^k), f r` identically! -/
theorem finTransfer2_iter_eq_avg {a b : ℤ} (ha : Odd a) (hb : Odd b) (k : ℕ)
    (f : ZMod (2 ^ k) → ℚ) (x : ZMod (2 ^ k)) :
    ((finTransfer2 a b k)^[k] f) x = (1 / (2 : ℚ) ^ k) * ∑ r : ZMod (2 ^ k), f r := by
  have hper : IsPeriodicModPow 2 k 0 ((finTransfer2 a b k)^[k] f) := by
    simpa only [Nat.sub_self] using finTransfer2_iter_periodic a b k k le_rfl f
  have hconst : ∀ y : ZMod (2 ^ k), ((finTransfer2 a b k)^[k] f) y = ((finTransfer2 a b k)^[k] f) x :=
    fun y => by rw [isPeriodicModPow_zero_const hper y, isPeriodicModPow_zero_const hper x]
  have hsum := finTransfer2_iter_sum_eq ha hb k k f
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  have hne : ((2 ^ k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos k).ne'
  push_cast at hsum hne
  have h1 : (2 : ℚ) ^ k * ((finTransfer2 a b k)^[k] f) x = ∑ r : ZMod (2 ^ k), f r := hsum
  field_simp [hne]
  linarith only [h1]

/-- **Exact `k`-Step Nilpotency on Mean-Zero Functions `W_k^0`**:
if `∑ r : ZMod (2^k), f r = 0`, then `(finTransfer2 a b k)^[k] f = 0`. -/
theorem finTransfer2_nilpotent_mean_zero {a b : ℤ} (ha : Odd a) (hb : Odd b) (k : ℕ)
    {f : ZMod (2 ^ k) → ℚ} (hzero : ∑ r : ZMod (2 ^ k), f r = 0) :
    (finTransfer2 a b k)^[k] f = 0 := by
  funext x
  rw [finTransfer2_iter_eq_avg ha hb k f x, hzero, mul_zero]
  rfl

/-- **Exact Index-`k` Nilpotency Sharpness (`finTransfer2_nilpotent_sharp`)**:
for every `k ≥ 1`, `a, b : ℤ`, there exists a mean-zero `f ∈ W_k^0` with
`(finTransfer2 a b k)^[k - 1] f ≠ 0` (witnessed explicitly by `δ_0 - 2^(-k)` at `0`)! -/
theorem finTransfer2_nilpotent_sharp {a b : ℤ} (k : ℕ) (hk : 1 ≤ k) :
    ∃ f : ZMod (2 ^ k) → ℚ,
      (∑ r : ZMod (2 ^ k), f r = 0) ∧
      (finTransfer2 a b k)^[k - 1] f ≠ 0 := by
  let δ₀ : ZMod (2 ^ k) → ℚ := fun r => if r = 0 then 1 else 0
  let f : ZMod (2 ^ k) → ℚ := fun r => δ₀ r - (1 / (2 : ℚ) ^ k)
  have hmean : ∑ r : ZMod (2 ^ k), f r = 0 := by
    dsimp only [f, δ₀]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ (0 : ZMod (2 ^ k))]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hne : (2 : ℚ) ^ k ≠ 0 := by positivity
    push_cast; field_simp [hne]; ring
  have hnonneg : ∀ m : ℕ, ∀ x : ZMod (2 ^ k), 0 ≤ ((finTransfer2 a b k)^[m] δ₀) x := by
    intro m
    induction m with
    | zero =>
      intro x
      simp only [Function.iterate_zero, id_eq, δ₀]
      split_ifs <;> norm_num
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply']
      change 0 ≤ (1 / 2 : ℚ) * (((finTransfer2 a b k)^[m] δ₀) (2 * x) +
        ((finTransfer2 a b k)^[m] δ₀) ((2 * x - (b : ZMod (2 ^ k))) * (a : ZMod (2 ^ k))⁻¹))
      have h1 := ih (2 * x)
      have h2 := ih ((2 * x - (b : ZMod (2 ^ k))) * (a : ZMod (2 ^ k))⁻¹)
      linarith only [h1, h2]
  have hzero_lb : ∀ m : ℕ, (1 / 2 : ℚ) ^ m ≤ ((finTransfer2 a b k)^[m] δ₀) 0 := by
    intro m
    induction m with
    | zero => simp [δ₀]
    | succ m ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      change (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ m ≤ (1 / 2 : ℚ) * (((finTransfer2 a b k)^[m] δ₀) (2 * 0) +
        ((finTransfer2 a b k)^[m] δ₀) ((2 * 0 - (b : ZMod (2 ^ k))) * (a : ZMod (2 ^ k))⁻¹))
      have h20 : (2 : ZMod (2 ^ k)) * 0 = 0 := mul_zero 2
      rw [h20]
      have hnn := hnonneg m ((0 - (b : ZMod (2 ^ k))) * (a : ZMod (2 ^ k))⁻¹)
      linarith only [ih, hnn]
  refine ⟨f, hmean, ?_⟩
  intro hzero
  have hval : ((finTransfer2 a b k)^[k - 1] f) 0 = 0 := congrFun hzero 0
  have hsplit : ((finTransfer2 a b k)^[k - 1] f) 0 =
      ((finTransfer2 a b k)^[k - 1] δ₀) 0 - (1 / (2 : ℚ) ^ k) := by
    dsimp only [f]
    rw [finTransfer2_iter_sub, finTransfer2_iter_const]
  have hlb := hzero_lb (k - 1)
  have hpow_eq : (1 / 2 : ℚ) ^ (k - 1) = 2 * (1 / (2 : ℚ) ^ k) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk_eq, pow_succ']
    rw [one_div, inv_pow, one_div]
    have hne : (2 : ℚ) ^ (k - 1) ≠ 0 := by positivity
    field_simp [hne]
  have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ k := by positivity
  linarith only [hval, hsplit, hlb, hpow_eq, hpos]

/-! ### `p`-Adic Matthews–Watts Finite-Level Nilpotency Generalization on `ZMod (p^k) → ℚ` -/

/-- The `i`-th preimage branch of a `p`-branch Matthews–Watts map `M` (`M.d = p`) on `ZMod (p ^ k)`:
`mwPreBranch M hdp k i x = (p * x + M.r i) * (M.m i)⁻¹`. -/
def mwPreBranch (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (k : ℕ) (i : Fin p)
    (x : ZMod (p ^ k)) : ZMod (p ^ k) :=
  let i' : Fin M.d := ⟨i.val, hdp ▸ i.isLt⟩
  ((p : ZMod (p ^ k)) * x + (M.r i' : ZMod (p ^ k))) * (M.m i' : ZMod (p ^ k))⁻¹

/-- Finite-level `p`-adic Matthews–Watts transfer operator on `ZMod (p ^ k) → ℚ`:
`(finTransferMW M hdp k f)(x) = (1 / p) * ∑ i : Fin p, f (mwPreBranch M hdp k i x)`. -/
def finTransferMW (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (k : ℕ)
    (f : ZMod (p ^ k) → ℚ) (x : ZMod (p ^ k)) : ℚ :=
  (1 / (p : ℚ)) * ∑ i : Fin p, f (mwPreBranch M hdp k i x)

theorem finTransferMW_sub (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (k : ℕ)
    (f g : ZMod (p ^ k) → ℚ) (x : ZMod (p ^ k)) :
    finTransferMW M hdp k (fun y => f y - g y) x =
      finTransferMW M hdp k f x - finTransferMW M hdp k g x := by
  unfold finTransferMW
  rw [Finset.sum_sub_distrib, mul_sub]

theorem finTransferMW_const (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (k : ℕ)
    (c : ℚ) (x : ZMod (p ^ k)) :
    finTransferMW M hdp k (fun _ => c) x = c := by
  unfold finTransferMW
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := M.hd; omega)
  field_simp [hp_ne]

theorem finTransferMW_iter_const (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (k m : ℕ)
    (c : ℚ) (x : ZMod (p ^ k)) :
    ((finTransferMW M hdp k)^[m] (fun _ => c)) x = c := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hfun : (finTransferMW M hdp k)^[m] (fun _ => c) = fun _ => c := funext ih
    rw [hfun, finTransferMW_const]

theorem finTransferMW_iter_sub (M : MatthewsWattsMap) {p : ℕ} (hdp : M.d = p) (k m : ℕ)
    (f g : ZMod (p ^ k) → ℚ) (x : ZMod (p ^ k)) :
    ((finTransferMW M hdp k)^[m] (fun y => f y - g y)) x =
      ((finTransferMW M hdp k)^[m] f) x - ((finTransferMW M hdp k)^[m] g) x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (finTransferMW M hdp k)^[m] (fun y => f y - g y) =
        fun y => ((finTransferMW M hdp k)^[m] f) y - ((finTransferMW M hdp k)^[m] g) y := funext ih
    rw [hfun, finTransferMW_sub]

/-- **Support Compression for `finTransferMW`**: `L_{M_p}(W_{j+1}) ⊆ W_j`! -/
theorem finTransferMW_periodic_step (M : MatthewsWattsMap) {p : ℕ} [NeZero p] (hdp : M.d = p)
    {k j : ℕ} {f : ZMod (p ^ k) → ℚ} (hf : IsPeriodicModPow p k (j + 1) f) :
    IsPeriodicModPow p k j (finTransferMW M hdp k f) := by
  intro x
  unfold finTransferMW
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold mwPreBranch
  dsimp only
  have hpow : (p : ZMod (p ^ k)) * ((p ^ j : ℕ) : ZMod (p ^ k)) =
      ((p ^ (j + 1) : ℕ) : ZMod (p ^ k)) := by
    rw [pow_succ', Nat.cast_mul]
  let i' : Fin M.d := ⟨i.val, hdp ▸ i.isLt⟩
  have harg : ((p : ZMod (p ^ k)) * (x + ((p ^ j : ℕ) : ZMod (p ^ k))) + (M.r i' : ZMod (p ^ k))) *
        (M.m i' : ZMod (p ^ k))⁻¹ =
      ((p : ZMod (p ^ k)) * x + (M.r i' : ZMod (p ^ k))) * (M.m i' : ZMod (p ^ k))⁻¹ +
        (M.m i' : ZMod (p ^ k))⁻¹ * ((p ^ (j + 1) : ℕ) : ZMod (p ^ k)) := by
    rw [mul_add, hpow]; ring
  rw [harg, hf.add_mul]

theorem finTransferMW_iter_periodic (M : MatthewsWattsMap) {p : ℕ} [NeZero p] (hdp : M.d = p)
    (k m : ℕ) (hm : m ≤ k) (f : ZMod (p ^ k) → ℚ) :
    IsPeriodicModPow p k (k - m) ((finTransferMW M hdp k)^[m] f) := by
  induction m with
  | zero => simpa using isPeriodicModPow_self p k f
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hprev := ih (by omega)
    have hsub : k - m = (k - (m + 1)) + 1 := by omega
    rw [hsub] at hprev
    exact finTransferMW_periodic_step M hdp hprev

private theorem isUnit_intCast_mod_pow_of_coprime {a : ℤ} {d : ℕ}
    (hcop : Nat.Coprime a.natAbs d) (k : ℕ) :
    IsUnit (a : ZMod (d ^ k)) := by
  have hu_nat : IsUnit ((a.natAbs : ℕ) : ZMod (d ^ k)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hcop.pow_right k)
  rcases Int.natAbs_eq a with hpos | hneg
  · have hcast : (a : ZMod (d ^ k)) = ((a.natAbs : ℕ) : ZMod (d ^ k)) := by
      conv_lhs => rw [hpos]
      exact Int.cast_natCast a.natAbs
    rw [hcast]; exact hu_nat
  · have hcast : (a : ZMod (d ^ k)) = -((a.natAbs : ℕ) : ZMod (d ^ k)) := by
      conv_lhs => rw [hneg]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [hcast]; exact hu_nat.neg

/-- **Exact Haar-Mean Preservation for Coprime `p`-Branch Matthews–Watts Maps**:
`∑ x : ZMod (p ^ k), finTransferMW M hdp k f x = ∑ y : ZMod (p ^ k), f y`. -/
theorem finTransferMW_sum_eq {M : MatthewsWattsMap} {p : ℕ} [NeZero p] (hdp : M.d = p)
    (hcop : M.IsCoprime) (k : ℕ) (f : ZMod (p ^ k) → ℚ) :
    ∑ x : ZMod (p ^ k), finTransferMW M hdp k f x = ∑ y : ZMod (p ^ k), f y := by
  have hp_pos : 0 < p := by have := M.hd; omega
  cases k with
  | zero =>
    have h0 : ∀ x : ZMod (p ^ 0), x = 0 := fun x => by
      have hlt : x.val < 1 := by simpa [pow_zero] using ZMod.val_lt x
      have hv : x.val = 0 := by omega
      rw [← ZMod.natCast_zmod_val x, hv, Nat.cast_zero]
    have h1 : ∀ g : ZMod (p ^ 0) → ℚ, ∑ x : ZMod (p ^ 0), g x = g 0 := fun g => by
      rw [Finset.sum_eq_single (0 : ZMod (p ^ 0))]
      · intro x _ hx; exact absurd (h0 x) hx
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h1]
    have hzero : ∀ i : Fin p, mwPreBranch M hdp 0 i 0 = 0 := fun i => h0 _
    unfold finTransferMW
    simp_rw [hzero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
    field_simp [hp_ne]
  | succ k =>
    have hP : 0 < p ^ k := Nat.pow_pos hp_pos
    have hdvd : p ∣ p ^ (k + 1) := by rw [pow_succ']; exact dvd_mul_right p _
    let idx : Fin p → Fin M.d := fun i => ⟨i.val, hdp ▸ i.isLt⟩
    have hunit_m : ∀ i : Fin p, IsUnit (M.m (idx i) : ZMod (p ^ (k + 1))) := fun i => by
      have hc : Nat.Coprime (M.m (idx i)).natAbs p := hdp ▸ hcop (idx i)
      exact isUnit_intCast_mod_pow_of_coprime hc (k + 1)
    have hm_inv : ∀ i : Fin p, (M.m (idx i) : ZMod (p ^ (k + 1))) * (M.m (idx i) : ZMod (p ^ (k + 1)))⁻¹ = 1 :=
      fun i => ZMod.mul_inv_of_unit _ (hunit_m i)
    let eShift : Fin (p ^ k) × Fin p ≃ ZMod (p ^ (k + 1)) :=
      { toFun := fun q => ((q.1.val + q.2.val * p ^ k : ℕ) : ZMod (p ^ (k + 1)))
        invFun := fun x =>
          (⟨x.val % p ^ k, Nat.mod_lt _ hP⟩,
           ⟨x.val / p ^ k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt x) (pow_succ p k))⟩)
        left_inv := fun ⟨u, s⟩ => by
          have hlt : u.val + s.val * p ^ k < p ^ (k + 1) := by
            have h1 := u.isLt; have h2 : s.val + 1 ≤ p := s.isLt
            have hpow : p ^ (k + 1) = p * p ^ k := pow_succ' p k
            have hmul : (s.val + 1) * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right _ h2
            rw [Nat.succ_mul] at hmul; omega
          apply Prod.ext <;> apply Fin.ext <;> dsimp only
          · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
          · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ hP,
              Nat.div_eq_of_lt u.isLt, zero_add]
        right_inv := fun x => by
          dsimp only
          have hdiv := Nat.mod_add_div x.val (p ^ k)
          have heq : x.val % p ^ k + x.val / p ^ k * p ^ k = x.val := by linarith only [hdiv]
          rw [heq, ZMod.natCast_zmod_val] }
    have hpe : ∀ (u : Fin (p ^ k)) (s : Fin p),
        (p : ZMod (p ^ (k + 1))) * eShift (u, s) = ((p * u.val : ℕ) : ZMod (p ^ (k + 1))) := by
      intro u s
      change (p : ZMod (p ^ (k + 1))) * ((u.val + s.val * p ^ k : ℕ) : ZMod (p ^ (k + 1))) = _
      have hz : ((p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 1))) = 0 := ZMod.natCast_self _
      have hpow : (p : ZMod (p ^ (k + 1))) * ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) = 0 := by
        rw [← Nat.cast_mul, ← pow_succ', hz]
      push_cast
      calc (p : ZMod (p ^ (k + 1))) * ((u.val : ZMod (p ^ (k + 1))) + (s.val : ZMod (p ^ (k + 1))) * (p ^ k : ZMod (p ^ (k + 1))))
          = (p : ZMod (p ^ (k + 1))) * (u.val : ZMod (p ^ (k + 1))) +
              (s.val : ZMod (p ^ (k + 1))) * ((p : ZMod (p ^ (k + 1))) * ((p ^ k : ℕ) : ZMod (p ^ (k + 1)))) := by
            push_cast; ring
        _ = (p : ZMod (p ^ (k + 1))) * (u.val : ZMod (p ^ (k + 1))) := by rw [hpow, mul_zero, add_zero]
    let eBranch : Fin (p ^ k) × Fin p ≃ ZMod (p ^ (k + 1)) :=
      { toFun := fun q =>
          (((p * q.1.val : ℕ) : ZMod (p ^ (k + 1))) + (M.r (idx q.2) : ZMod (p ^ (k + 1)))) *
            (M.m (idx q.2) : ZMod (p ^ (k + 1)))⁻¹
        invFun := fun y =>
          let i : Fin p := ⟨y.val % p, Nat.mod_lt _ hp_pos⟩
          (⟨(((M.m (idx i) : ZMod (p ^ (k + 1))) * y - (M.r (idx i) : ZMod (p ^ (k + 1)))).val) / p,
            Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt _) (pow_succ' p k))⟩, i)
        left_inv := fun ⟨u, i⟩ => by
          set y : ZMod (p ^ (k + 1)) :=
            (((p * u.val : ℕ) : ZMod (p ^ (k + 1))) + (M.r (idx i) : ZMod (p ^ (k + 1)))) *
              (M.m (idx i) : ZMod (p ^ (k + 1)))⁻¹
          have hmy : (M.m (idx i) : ZMod (p ^ (k + 1))) * y - (M.r (idx i) : ZMod (p ^ (k + 1))) =
              ((p * u.val : ℕ) : ZMod (p ^ (k + 1))) := by
            dsimp only [y]
            calc (M.m (idx i) : ZMod (p ^ (k + 1))) * ((((p * u.val : ℕ) : ZMod (p ^ (k + 1))) + (M.r (idx i) : ZMod (p ^ (k + 1)))) * (M.m (idx i) : ZMod (p ^ (k + 1)))⁻¹) - (M.r (idx i) : ZMod (p ^ (k + 1)))
                = (((p * u.val : ℕ) : ZMod (p ^ (k + 1))) + (M.r (idx i) : ZMod (p ^ (k + 1)))) * ((M.m (idx i) : ZMod (p ^ (k + 1))) * (M.m (idx i) : ZMod (p ^ (k + 1)))⁻¹) - (M.r (idx i) : ZMod (p ^ (k + 1))) := by ring
              _ = ((p * u.val : ℕ) : ZMod (p ^ (k + 1))) := by rw [hm_inv i, mul_one, add_sub_cancel_right]
          have hy_mod : y.val % p = i.val := by
            have hproj := congrArg (ZMod.castHom hdvd (ZMod p)) hmy
            simp only [map_sub, map_mul, map_intCast, map_natCast] at hproj
            have hpu0 : ((p * u.val : ℕ) : ZMod p) = 0 := by
              rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
            rw [hpu0, sub_eq_zero] at hproj
            have hcong_z : (M.m (idx i) : ZMod p) * ((i.val : ℕ) : ZMod p) = (M.r (idx i) : ZMod p) := by
              have hdiv_d : (M.d : ℤ) ∣ (M.m (idx i) * ((idx i).val : ℤ) - M.r (idx i)) :=
                Int.dvd_of_emod_eq_zero (M.hcong (idx i))
              have hdiv_p : (p : ℤ) ∣ (M.m (idx i) * (i.val : ℤ) - M.r (idx i)) := by
                simpa only [hdp, idx] using hdiv_d
              have hz : ((M.m (idx i) * (i.val : ℤ) - M.r (idx i) : ℤ) : ZMod p) = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv_p
              push_cast at hz
              exact sub_eq_zero.mp hz
            rw [← hcong_z] at hproj
            have hunit_p : IsUnit (M.m (idx i) : ZMod p) :=
              isUnit_intCast_mod_of_coprime (hdp ▸ hcop (idx i))
            have hy_eq_i : ZMod.castHom hdvd (ZMod p) y = ((i.val : ℕ) : ZMod p) :=
              hunit_p.mul_left_cancel hproj
            rw [castHom_eq_natCast_val hdvd y] at hy_eq_i
            have hv := congrArg ZMod.val hy_eq_i
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt] at hv
          have hi_eq : (⟨y.val % p, Nat.mod_lt _ hp_pos⟩ : Fin p) = i := Fin.ext hy_mod
          apply Prod.ext
          · apply Fin.ext; dsimp only
            rw [hi_eq, hmy, ZMod.val_natCast]
            have hlt : p * u.val < p ^ (k + 1) := by
              have := u.isLt; rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left this hp_pos
            rw [Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left _ hp_pos]
          · exact hi_eq
        right_inv := fun y => by
          dsimp only
          set i : Fin p := ⟨y.val % p, Nat.mod_lt _ hp_pos⟩
          set s : ZMod (p ^ (k + 1)) :=
            (M.m (idx i) : ZMod (p ^ (k + 1))) * y - (M.r (idx i) : ZMod (p ^ (k + 1)))
          have hs_dvd : s.val % p = 0 := by
            have hproj : ZMod.castHom hdvd (ZMod p) s = 0 := by
              dsimp only [s]
              simp only [map_sub, map_mul, map_intCast]
              have hy_cast : ZMod.castHom hdvd (ZMod p) y = ((i.val : ℕ) : ZMod p) := by
                rw [castHom_eq_natCast_val hdvd y]; dsimp only [i]; rw [← ZMod.natCast_mod]
              rw [hy_cast]
              have hdiv_d : (M.d : ℤ) ∣ (M.m (idx i) * ((idx i).val : ℤ) - M.r (idx i)) :=
                Int.dvd_of_emod_eq_zero (M.hcong (idx i))
              have hdiv_p : (p : ℤ) ∣ (M.m (idx i) * (i.val : ℤ) - M.r (idx i)) := by
                simpa only [hdp, idx] using hdiv_d
              have hz : ((M.m (idx i) * (i.val : ℤ) - M.r (idx i) : ℤ) : ZMod p) = 0 :=
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv_p
              push_cast at hz; exact hz
            rw [castHom_eq_natCast_val hdvd s] at hproj
            have hv := congrArg ZMod.val hproj
            rwa [ZMod.val_natCast, ZMod.val_zero] at hv
          have hp_mul : p * (s.val / p) = s.val := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hs_dvd)
          rw [hp_mul, ZMod.natCast_zmod_val]
          dsimp only [s]
          rw [sub_add_cancel, mul_comm (M.m (idx i) : ZMod (p ^ (k + 1))) y, mul_assoc, hm_inv i, mul_one] }
    rw [← Equiv.sum_comp eShift, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp eBranch, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hconst_s : ∀ s : Fin p,
        finTransferMW M hdp (k + 1) f (eShift (u, s)) =
          (1 / (p : ℚ)) * ∑ i : Fin p, f (eBranch (u, i)) := by
      intro s
      unfold finTransferMW mwPreBranch
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only
      rw [hpe u s]
      rfl
    simp_rw [hconst_s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
    field_simp [hp_ne]

theorem finTransferMW_iter_sum_eq {M : MatthewsWattsMap} {p : ℕ} [NeZero p] (hdp : M.d = p)
    (hcop : M.IsCoprime) (k m : ℕ) (f : ZMod (p ^ k) → ℚ) :
    ∑ x : ZMod (p ^ k), ((finTransferMW M hdp k)^[m] f) x = ∑ y : ZMod (p ^ k), f y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', finTransferMW_sum_eq hdp hcop k, ih]

/-- **Exact `k`-Step Averaging & Nilpotency for Coprime `p`-Adic Matthews–Watts Maps**:
`((finTransferMW M hdp k)^[k] f) x = (1 / p ^ k) * ∑ y : ZMod (p ^ k), f y`. -/
theorem finTransferMW_iter_eq_avg {M : MatthewsWattsMap} {p : ℕ} [NeZero p] (hdp : M.d = p)
    (hcop : M.IsCoprime) (k : ℕ) (f : ZMod (p ^ k) → ℚ) (x : ZMod (p ^ k)) :
    ((finTransferMW M hdp k)^[k] f) x = (1 / (p : ℚ) ^ k) * ∑ y : ZMod (p ^ k), f y := by
  have hp_pos : 0 < p := by have := M.hd; omega
  have hper : IsPeriodicModPow p k 0 ((finTransferMW M hdp k)^[k] f) := by
    simpa only [Nat.sub_self] using finTransferMW_iter_periodic M hdp k k le_rfl f
  have hconst : ∀ y : ZMod (p ^ k), ((finTransferMW M hdp k)^[k] f) y = ((finTransferMW M hdp k)^[k] f) x :=
    fun y => by rw [isPeriodicModPow_zero_const hper y, isPeriodicModPow_zero_const hper x]
  have hsum := finTransferMW_iter_sum_eq hdp hcop k k f
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  have hne : (p : ℚ) ^ k ≠ 0 := by
    have : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_pos; positivity
  push_cast at hsum
  field_simp [hne]
  linarith only [hsum]

theorem finTransferMW_nilpotent_mean_zero {M : MatthewsWattsMap} {p : ℕ} [NeZero p] (hdp : M.d = p)
    (hcop : M.IsCoprime) (k : ℕ) {f : ZMod (p ^ k) → ℚ} (hzero : ∑ y : ZMod (p ^ k), f y = 0) :
    (finTransferMW M hdp k)^[k] f = 0 := by
  funext x
  rw [finTransferMW_iter_eq_avg hdp hcop k f x, hzero, mul_zero]
  rfl

/-- **Exact Index-`k` Sharpness for `finTransferMW`**: for every `k ≥ 1`, there exists mean-zero
`f` on `ZMod (p ^ k)` with `(finTransferMW M hdp k)^[k - 1] f ≠ 0`. -/
theorem finTransferMW_nilpotent_sharp (M : MatthewsWattsMap) {p : ℕ} [NeZero p] (hdp : M.d = p)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ f : ZMod (p ^ k) → ℚ,
      (∑ y : ZMod (p ^ k), f y = 0) ∧
      (finTransferMW M hdp k)^[k - 1] f ≠ 0 := by
  have hp_pos : 0 < p := by have := M.hd; omega
  let i0 : Fin p := ⟨0, hp_pos⟩
  let y₀ : ZMod (p ^ k) := (mwPreBranch M hdp k i0)^[k - 1] 0
  let δ : ZMod (p ^ k) → ℚ := fun y => if y = y₀ then 1 else 0
  let f : ZMod (p ^ k) → ℚ := fun y => δ y - (1 / (p : ℚ) ^ k)
  have hmean : ∑ y : ZMod (p ^ k), f y = 0 := by
    dsimp only [f, δ]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ y₀]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hne : (p : ℚ) ^ k ≠ 0 := by
      have : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_pos; positivity
    push_cast; field_simp [hne]; ring
  have hnonneg : ∀ m : ℕ, ∀ x : ZMod (p ^ k), 0 ≤ ((finTransferMW M hdp k)^[m] δ) x := by
    intro m
    induction m with
    | zero =>
      intro x
      simp only [Function.iterate_zero, id_eq, δ]
      split_ifs <;> norm_num
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply']
      change 0 ≤ (1 / (p : ℚ)) * ∑ i : Fin p, ((finTransferMW M hdp k)^[m] δ) (mwPreBranch M hdp k i x)
      exact mul_nonneg (by have : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_pos; positivity)
        (Finset.sum_nonneg fun i _ => ih _)
  have hlb : ∀ m : ℕ, ∀ x : ZMod (p ^ k),
      (1 / (p : ℚ)) ^ m * δ ((mwPreBranch M hdp k i0)^[m] x) ≤ ((finTransferMW M hdp k)^[m] δ) x := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply (mwPreBranch M hdp k i0),
        Function.iterate_succ_apply' (finTransferMW M hdp k), pow_succ']
      have hstep : (1 / (p : ℚ)) * ((finTransferMW M hdp k)^[m] δ) (mwPreBranch M hdp k i0 x) ≤
          finTransferMW M hdp k ((finTransferMW M hdp k)^[m] δ) x := by
        unfold finTransferMW
        apply mul_le_mul_of_nonneg_left _ (by have : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_pos; positivity)
        exact Finset.single_le_sum (fun i _ => hnonneg m (mwPreBranch M hdp k i x)) (Finset.mem_univ i0)
      have hmul := mul_le_mul_of_nonneg_left (ih (mwPreBranch M hdp k i0 x))
        (by have : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_pos; positivity : (0 : ℚ) ≤ 1 / (p : ℚ))
      linarith only [hstep, hmul]
  refine ⟨f, hmean, ?_⟩
  intro hzero
  have hval : ((finTransferMW M hdp k)^[k - 1] f) 0 = 0 := congrFun hzero 0
  have hsplit : ((finTransferMW M hdp k)^[k - 1] f) 0 =
      ((finTransferMW M hdp k)^[k - 1] δ) 0 - (1 / (p : ℚ) ^ k) := by
    dsimp only [f]
    rw [finTransferMW_iter_sub, finTransferMW_iter_const]
  have h0 := hlb (k - 1) 0
  have hδ1 : δ ((mwPreBranch M hdp k i0)^[k - 1] 0) = 1 := by simp [δ, y₀]
  rw [hδ1, mul_one] at h0
  have hpow_eq : (1 / (p : ℚ)) ^ (k - 1) = (p : ℚ) * (1 / (p : ℚ) ^ k) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk_eq, pow_succ']
    rw [one_div, inv_pow, one_div]
    have hne : (p : ℚ) ^ (k - 1) ≠ 0 := by
      have : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_pos; positivity
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
    field_simp [hne, hp_ne]
  have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by have := M.hd; exact_mod_cast (by omega : 2 ≤ p)
  have hpos : (0 : ℚ) < 1 / (p : ℚ) ^ k := by
    have : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_pos; positivity
  nlinarith only [hval, hsplit, h0, hpow_eq, hp_ge2, hpos]

end FinLevelNilpotency

/-!
===============================================================================
PART 2: EXACT POLYNOMIAL EIGENBASIS, DIAGONALIZATION & NON-POSITIVITY
        OBSTRUCTION ON `ℚ[X]`
===============================================================================
-/

section PolynomialEigenbasisAndNonPositivity

open Polynomial

/-- Polynomial transfer operator `L_{a,b} : ℚ[X] →ₗ[ℚ] ℚ[X]` defined by
`(L_{a,b} P)(X) = (1/2) * (P(2 X) + P((2 X - b) / a))`. -/
noncomputable def polyTransfer (a b : ℚ) : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ where
  toFun P := (1 / 2 : ℚ) • (P.comp (C 2 * X) + P.comp (C (2 / a) * X - C (b / a)))
  map_add' P Q := by
    simp only [Polynomial.add_comp, smul_add]
    abel
  map_smul' c P := by
    simp only [Polynomial.smul_comp, RingHom.id_apply, smul_add]
    rw [smul_comm c (1 / 2 : ℚ), smul_comm c (1 / 2 : ℚ)]

theorem polyTransfer_eval (a b : ℚ) (P : Polynomial ℚ) (x : ℚ) :
    (polyTransfer a b P).eval x = (1 / 2 : ℚ) * (P.eval (2 * x) + P.eval ((2 * x - b) / a)) := by
  unfold polyTransfer
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_smul, smul_eq_mul,
    Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  have h : 2 / a * x - b / a = (2 * x - b) / a := by ring
  rw [h]

private theorem poly_coeff_smul (c : ℚ) (P : Polynomial ℚ) (k : ℕ) :
    (c • P).coeff k = c * P.coeff k := by
  rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]

private theorem poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  exact map_sum (Polynomial.lcoeff ℚ k) f s

theorem polyTransfer_one (a b : ℚ) : polyTransfer a b 1 = 1 := by
  apply Polynomial.funext; intro x
  rw [polyTransfer_eval]
  simp only [Polynomial.eval_one]
  norm_num

/-- Exact degree-`d` eigenvalue of `polyTransfer a b`:
`transferEig a d = (1 / 2) * (2^d + (2 / a)^d) = 2^(d - 1) * (1 + a^(-d))`. -/
def transferEig (a : ℚ) (d : ℕ) : ℚ :=
  (1 / 2 : ℚ) * ((2 : ℚ) ^ d + (2 / a) ^ d)

theorem transferEig_zero (a : ℚ) : transferEig a 0 = 1 := by
  unfold transferEig; norm_num

theorem transferEig_collatz_values :
    transferEig 3 0 = 1 ∧
    transferEig 3 1 = 4 / 3 ∧
    transferEig 3 2 = 20 / 9 ∧
    transferEig 3 3 = 112 / 27 := by
  unfold transferEig; norm_num

theorem transferEig_ge_half_two_pow {a : ℚ} (ha : 0 < a) (d : ℕ) :
    (2 : ℚ) ^ d / 2 ≤ transferEig a d := by
  unfold transferEig
  have hnonneg : (0 : ℚ) ≤ (2 / a) ^ d := pow_nonneg (div_nonneg (by norm_num) ha.le) d
  linarith only [hnonneg]

theorem transferEig_strictMono {a : ℚ} (ha : 2 ≤ a) : StrictMono (transferEig a) := by
  refine strictMono_nat_of_lt_succ fun d => ?_
  unfold transferEig
  have ha_pos : (0 : ℚ) < a := by linarith only [ha]
  have h2a_pos : (0 : ℚ) < 2 / a := div_pos (by norm_num) ha_pos
  have h2a_le1 : 2 / a ≤ 1 := (div_le_one ha_pos).mpr ha
  have hpow_le1 : (2 / a) ^ d ≤ 1 := pow_le_one₀ h2a_pos.le h2a_le1
  have h2d_ge1 : (1 : ℚ) ≤ (2 : ℚ) ^ d := one_le_pow₀ (by norm_num)
  have hdiff : (1 / 2 : ℚ) * ((2 : ℚ) ^ (d + 1) + (2 / a) ^ (d + 1)) -
      (1 / 2 : ℚ) * ((2 : ℚ) ^ d + (2 / a) ^ d) =
      (1 / 2 : ℚ) * ((2 : ℚ) ^ d - (1 - 2 / a) * (2 / a) ^ d) := by
    rw [pow_succ, pow_succ]; ring
  have hbound : (1 - 2 / a) * (2 / a) ^ d ≤ 1 - 2 / a := by
    have h1 : 0 ≤ 1 - 2 / a := by linarith only [h2a_le1]
    nlinarith only [h1, hpow_le1]
  linarith only [hdiff, hbound, h2d_ge1, h2a_pos]

theorem transferEig_ne {a : ℚ} (ha : 2 ≤ a) {i j : ℕ} (hij : i ≠ j) :
    transferEig a i ≠ transferEig a j :=
  (transferEig_strictMono ha).injective.ne hij

/-- Exact upper-triangular action on monomials `X^d`:
`(polyTransfer a b (X^d)).coeff d = transferEig a d`, and `(polyTransfer a b (X^d)).coeff k = 0`
for all `k > d`. -/
theorem polyTransfer_X_pow_coeff (a b : ℚ) (d : ℕ) :
    (polyTransfer a b (X ^ d)).coeff d = transferEig a d ∧
    ∀ k, d < k → (polyTransfer a b (X ^ d)).coeff k = 0 := by
  have hcomp1 : (X ^ d : Polynomial ℚ).comp (C 2 * X) = C ((2 : ℚ) ^ d) * X ^ d := by
    rw [Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow]
  have hcomp2 : (X ^ d : Polynomial ℚ).comp (C (2 / a) * X - C (b / a)) =
      ∑ j ∈ Finset.range (d + 1),
        C ((Nat.choose d j : ℚ) * (2 / a) ^ j * (-(b / a)) ^ (d - j)) * X ^ j := by
    rw [Polynomial.pow_comp, Polynomial.X_comp, sub_eq_add_neg, ← map_neg, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← map_pow, ← map_pow]
    simp only [map_mul, map_natCast]
    ring
  have hrew : polyTransfer a b (X ^ d) =
      (1 / 2 : ℚ) • (C ((2 : ℚ) ^ d) * X ^ d +
        ∑ j ∈ Finset.range (d + 1),
          C ((Nat.choose d j : ℚ) * (2 / a) ^ j * (-(b / a)) ^ (d - j)) * X ^ j) := by
    unfold polyTransfer
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hcomp1, hcomp2]
  constructor
  · rw [hrew]
    simp only [poly_coeff_smul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, ↓reduceIte, mul_one, poly_coeff_sum]
    rw [Finset.sum_eq_single d]
    · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
        ↓reduceIte]
      unfold transferEig; ring
    · intro j _ hjd
      have hne : ¬ (d = j) := hjd.symm
      simp only [hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h
  · intro k hdk
    rw [hrew]
    simp only [poly_coeff_smul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, poly_coeff_sum]
    have hne_d : ¬ (k = d) := by omega
    simp only [hne_d, ↓reduceIte, mul_zero, zero_add]
    have hsum0 : ∑ j ∈ Finset.range (d + 1),
        (Nat.choose d j : ℚ) * (2 / a) ^ j * (-(b / a)) ^ (d - j) * (if k = j then (1 : ℚ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjk : ¬ (k = j) := by have := Finset.mem_range.mp hj; omega
      simp only [hjk, ↓reduceIte, mul_zero]
    rw [hsum0, mul_zero]

/-- Upper-triangular coefficient preservation on any polynomial `P` supported in degrees `≤ D`. -/
theorem polyTransfer_coeff_of_deg_le (a b : ℚ) {D : ℕ} {P : Polynomial ℚ}
    (hP : ∀ k, D < k → P.coeff k = 0) :
    (polyTransfer a b P).coeff D = transferEig a D * P.coeff D ∧
    ∀ k, D < k → (polyTransfer a b P).coeff k = 0 := by
  have hexp : P = ∑ j ∈ Finset.range (D + 1), P.coeff j • (X ^ j : Polynomial ℚ) := by
    ext k
    simp only [poly_coeff_sum, poly_coeff_smul, Polynomial.coeff_X_pow]
    by_cases hk : k ≤ D
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk.symm]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [hP k (by omega)]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      have hlt : j < D + 1 := Finset.mem_range.mp hj
      have hne : ¬ (k = j) := by omega
      simp [hne]
  constructor
  · conv_lhs => rw [hexp, map_sum, poly_coeff_sum]
    simp_rw [map_smul, poly_coeff_smul]
    rw [Finset.sum_eq_single D]
    · rw [(polyTransfer_X_pow_coeff a b D).1]; ring
    · intro j hj hjD
      have hlt : j < D := by have := Finset.mem_range.mp hj; omega
      rw [(polyTransfer_X_pow_coeff a b j).2 D hlt, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D)) h
  · intro k hDk
    rw [hexp, map_sum, poly_coeff_sum]
    apply Finset.sum_eq_zero
    intro j hj
    have hlt : j < k := by have := Finset.mem_range.mp hj; omega
    rw [map_smul, poly_coeff_smul, (polyTransfer_X_pow_coeff a b j).2 k hlt, mul_zero]

theorem polyTransfer_natDegree_le (a b : ℚ) (P : Polynomial ℚ) :
    (polyTransfer a b P).natDegree ≤ P.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  exact (polyTransfer_coeff_of_deg_le a b (D := P.natDegree)
    (fun m hm => Polynomial.coeff_eq_zero_of_natDegree_lt hm)).2 k hk

/-! ### Exact Construction of Unique Monic Eigenpolynomials via Spectral Annihilation -/

/-- Spectral annihilation operator `∏_{j < d} (L_{a,b} - λ_j(a) I)` on `ℚ[X]`. -/
noncomputable def spectralKill (a b : ℚ) : ℕ → Polynomial ℚ →ₗ[ℚ] Polynomial ℚ
  | 0 => LinearMap.id
  | j + 1 =>
    (spectralKill a b j).comp (polyTransfer a b - transferEig a j • LinearMap.id)

theorem spectralKill_comm_polyTransfer (a b : ℚ) (d : ℕ) (P : Polynomial ℚ) :
    spectralKill a b d (polyTransfer a b P) = polyTransfer a b (spectralKill a b d P) := by
  induction d generalizing P with
  | zero => rfl
  | succ j ih =>
    unfold spectralKill
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    have hcomm : polyTransfer a b (polyTransfer a b P) - transferEig a j • polyTransfer a b P =
        polyTransfer a b (polyTransfer a b P - transferEig a j • P) := by
      rw [map_sub, map_smul]
    rw [hcomm, ih]

theorem spectralKill_eval_eigenvector (a b : ℚ) (d : ℕ) {lam : ℚ} {P : Polynomial ℚ}
    (hP : polyTransfer a b P = lam • P) :
    spectralKill a b d P = (∏ j ∈ Finset.range d, (lam - transferEig a j)) • P := by
  induction d with
  | zero => simp [spectralKill]
  | succ j ih =>
    unfold spectralKill
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      hP, ← sub_smul, map_smul, ih, Finset.prod_range_succ, smul_smul, mul_comm]

/-- `spectralKill a b d` annihilates EVERY polynomial supported strictly below degree `d`! -/
theorem spectralKill_eq_zero_of_deg_lt (a b : ℚ) (d : ℕ) {P : Polynomial ℚ}
    (hP : ∀ k, d ≤ k → P.coeff k = 0) :
    spectralKill a b d P = 0 := by
  induction d generalizing P with
  | zero =>
    ext k; exact hP k (Nat.zero_le k)
  | succ j ih =>
    unfold spectralKill
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    apply ih
    intro k hjk
    have htop := polyTransfer_coeff_of_deg_le a b (D := j) (P := P) (fun m hm => hP m (by omega))
    simp only [Polynomial.coeff_sub, poly_coeff_smul]
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · rw [htop.1]; ring
    · rw [htop.2 k hlt, hP k (by omega), mul_zero, sub_self]

/-- Leading `d`-th coefficient of `spectralKill a b d (X^d)` is `∏_{j < d} (λ_d - λ_j)`,
and all coefficients above `d` vanish! -/
theorem spectralKill_X_pow_coeff (a b : ℚ) (d : ℕ) :
    ∀ m, (spectralKill a b m (X ^ d)).coeff d =
        (∏ j ∈ Finset.range m, (transferEig a d - transferEig a j)) ∧
      ∀ k, d < k → (spectralKill a b m (X ^ d)).coeff k = 0 := by
  intro m
  induction m with
  | zero =>
    simp only [spectralKill, LinearMap.id_apply, Finset.prod_range_zero, Polynomial.coeff_X_pow,
      ↓reduceIte, true_and]
    intro k hdk
    have hne : ¬ (k = d) := by omega
    simp [hne]
  | succ m ih =>
    unfold spectralKill
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    set Q := spectralKill a b m (X ^ d)
    have hQ : spectralKill a b m (polyTransfer a b (X ^ d) - transferEig a m • X ^ d) =
        polyTransfer a b Q - transferEig a m • Q := by
      rw [map_sub, map_smul, spectralKill_comm_polyTransfer]
    rw [hQ]
    have htop := polyTransfer_coeff_of_deg_le a b (D := d) (P := Q) ih.2
    constructor
    · simp only [Polynomial.coeff_sub, poly_coeff_smul, htop.1, ih.1,
        Finset.prod_range_succ]
      ring
    · intro k hdk
      simp only [Polynomial.coeff_sub, poly_coeff_smul, htop.2 k hdk, ih.2 k hdk,
        mul_zero, sub_self]

/-- **Unique Monic Degree-`d` Eigenpolynomial `eigenPoly a b d ∈ ℚ[X]`** of `polyTransfer a b`:
`eigenPoly a b d = (∏_{j < d} (λ_d - λ_j))⁻¹ • (∏_{j < d} (L_{a,b} - λ_j I))(X^d)`. -/
noncomputable def eigenPoly (a b : ℚ) (d : ℕ) : Polynomial ℚ :=
  (∏ j ∈ Finset.range d, (transferEig a d - transferEig a j))⁻¹ •
    spectralKill a b d (X ^ d)

theorem eigenPoly_coeff_top {a : ℚ} (ha : 2 ≤ a) (b : ℚ) (d : ℕ) :
    (eigenPoly a b d).coeff d = 1 ∧ ∀ k, d < k → (eigenPoly a b d).coeff k = 0 := by
  have hprod_ne : (∏ j ∈ Finset.range d, (transferEig a d - transferEig a j)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (transferEig_ne ha (by have := Finset.mem_range.mp hj; omega))
  have hspec := spectralKill_X_pow_coeff a b d d
  unfold eigenPoly
  constructor
  · simp only [poly_coeff_smul, hspec.1, inv_mul_cancel₀ hprod_ne]
  · intro k hdk
    simp only [poly_coeff_smul, hspec.2 k hdk, mul_zero]

theorem eigenPoly_natDegree {a : ℚ} (ha : 2 ≤ a) (b : ℚ) (d : ℕ) :
    (eigenPoly a b d).natDegree = d := by
  have h := eigenPoly_coeff_top ha b d
  apply le_antisymm
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr h.2
  · exact Polynomial.le_natDegree_of_ne_zero (by rw [h.1]; norm_num)

theorem eigenPoly_monic {a : ℚ} (ha : 2 ≤ a) (b : ℚ) (d : ℕ) :
    (eigenPoly a b d).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, eigenPoly_natDegree ha b d]
  exact (eigenPoly_coeff_top ha b d).1

/-- **Exact Eigenpolynomial Equation**: `polyTransfer a b (eigenPoly a b d) = transferEig a d • eigenPoly a b d`. -/
theorem polyTransfer_eigenPoly (a b : ℚ) (d : ℕ) :
    polyTransfer a b (eigenPoly a b d) = transferEig a d • eigenPoly a b d := by
  unfold eigenPoly
  rw [map_smul, smul_comm]
  congr 1
  have hR_lt : ∀ k, d ≤ k → (polyTransfer a b (X ^ d) - transferEig a d • X ^ d).coeff k = 0 := by
    intro k hdk
    have hX := polyTransfer_X_pow_coeff a b d
    simp only [Polynomial.coeff_sub, poly_coeff_smul, Polynomial.coeff_X_pow]
    rcases eq_or_lt_of_le hdk with rfl | hlt
    · rw [hX.1]; simp
    · have hne : ¬ (k = d) := by omega
      rw [hX.2 k hlt]; simp [hne]
  have hkill0 := spectralKill_eq_zero_of_deg_lt a b d hR_lt
  rw [map_sub, map_smul, spectralKill_comm_polyTransfer] at hkill0
  exact sub_eq_zero.mp hkill0

/-- **Uniqueness of the Monic Degree-`d` Eigenpolynomial (`eigenPoly_unique`)**:
any monic polynomial `Q ∈ ℚ[X]` of degree `d` with `L_{a,b} Q = λ_d(a) • Q` equals `eigenPoly a b d`! -/
theorem eigenPoly_unique {a : ℚ} (ha : 2 ≤ a) (b : ℚ) {d : ℕ} {Q : Polynomial ℚ}
    (hmon : Q.Monic) (hdeg : Q.natDegree = d)
    (heig : polyTransfer a b Q = transferEig a d • Q) :
    Q = eigenPoly a b d := by
  have hdiff_lt : ∀ k, d ≤ k → (Q - eigenPoly a b d).coeff k = 0 := by
    intro k hdk
    simp only [Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hdk with rfl | hlt
    · have hQ1 : Q.coeff d = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
      rw [hQ1, (eigenPoly_coeff_top ha b d).1, sub_self]
    · have hQ0 : Q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hQ0, (eigenPoly_coeff_top ha b d).2 k hlt, sub_self]
  have hkill0 := spectralKill_eq_zero_of_deg_lt a b d hdiff_lt
  have hdiff_eig : polyTransfer a b (Q - eigenPoly a b d) = transferEig a d • (Q - eigenPoly a b d) := by
    rw [map_sub, heig, polyTransfer_eigenPoly, smul_sub]
  have hkill_prod := spectralKill_eval_eigenvector a b d hdiff_eig
  rw [hkill0] at hkill_prod
  have hprod_ne : (∏ j ∈ Finset.range d, (transferEig a d - transferEig a j)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (transferEig_ne ha (by have := Finset.mem_range.mp hj; omega))
  have h0 : Q - eigenPoly a b d = 0 := (smul_eq_zero.mp hkill_prod.symm).resolve_left hprod_ne
  exact sub_eq_zero.mp h0

/-- Explicit closed forms for `P_0 = 1`, `P_1 = X - b / 2`, `P_2`, and Collatz `P_2`, `P_3`! -/
theorem eigenPoly_zero {a : ℚ} (ha : 2 ≤ a) (b : ℚ) : eigenPoly a b 0 = 1 := by
  symm
  exact eigenPoly_unique ha b Polynomial.monic_one Polynomial.natDegree_one
    (by rw [polyTransfer_one, transferEig_zero, one_smul])

theorem eigenPoly_one {a : ℚ} (ha : 2 ≤ a) (b : ℚ) :
    eigenPoly a b 1 = X - C (b / 2) := by
  symm
  apply eigenPoly_unique ha b (Polynomial.monic_X_sub_C _) (Polynomial.natDegree_X_sub_C _)
  have ha_ne : a ≠ 0 := by linarith only [ha]
  apply Polynomial.funext; intro x
  rw [polyTransfer_eval]
  unfold transferEig
  simp only [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, pow_one]
  field_simp [ha_ne]
  ring

theorem eigenPoly_two_collatz :
    eigenPoly 3 1 2 = X ^ 2 - C (1 / 4 : ℚ) * X + C (7 / 88 : ℚ) := by
  symm
  set Q : Polynomial ℚ := X ^ 2 - C (1 / 4 : ℚ) * X + C (7 / 88 : ℚ)
  have hdeg : Q.natDegree = 2 := by
    dsimp only [Q]
    compute_degree!
  have hmon : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    dsimp only [Q]
    simp [Polynomial.coeff_X_pow]
  apply eigenPoly_unique (by norm_num : (2 : ℚ) ≤ 3) 1 hmon hdeg
  apply Polynomial.funext; intro x
  rw [polyTransfer_eval]
  unfold transferEig
  dsimp only [Q]
  simp only [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  ring

theorem eigenPoly_three_collatz :
    eigenPoly 3 1 3 = X ^ 3 - C (3 / 26 : ℚ) * X ^ 2 + C (12 / 247 : ℚ) * X - C (881 / 83980 : ℚ) := by
  symm
  set Q : Polynomial ℚ :=
    X ^ 3 - C (3 / 26 : ℚ) * X ^ 2 + C (12 / 247 : ℚ) * X - C (881 / 83980 : ℚ)
  have hdeg : Q.natDegree = 3 := by
    dsimp only [Q]
    compute_degree!
  have hmon : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    dsimp only [Q]
    simp [Polynomial.coeff_X_pow]
  apply eigenPoly_unique (by norm_num : (2 : ℚ) ≤ 3) 1 hmon hdeg
  apply Polynomial.funext; intro x
  rw [polyTransfer_eval]
  unfold transferEig
  dsimp only [Q]
  simp only [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  ring

/-! ### Full Eigenbasis Diagonalization & Unique Invariant Functional `Λ_{a,b}` -/

/-- Recursive linear coordinate extractor `eigenProj a b D : ℚ[X] →ₗ[ℚ] (ℕ → ℚ)` producing the
unique eigenbasis coordinates of every polynomial of degree `≤ D`. -/
noncomputable def eigenProj (a b : ℚ) : ℕ → Polynomial ℚ →ₗ[ℚ] (ℕ → ℚ)
  | 0 =>
    { toFun := fun P j => if j = 0 then P.coeff 0 else 0
      map_add' := fun P Q => by
        ext j
        simp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c P => by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  | D + 1 =>
    { toFun := fun P j =>
        if j = D + 1 then P.coeff (D + 1)
        else eigenProj a b D (P - P.coeff (D + 1) • eigenPoly a b (D + 1)) j
      map_add' := fun P Q => by
        ext j
        simp only [Pi.add_apply]
        split_ifs with hj
        · simp
        · have hsub : (P + Q) - (P + Q).coeff (D + 1) • eigenPoly a b (D + 1) =
              (P - P.coeff (D + 1) • eigenPoly a b (D + 1)) +
              (Q - Q.coeff (D + 1) • eigenPoly a b (D + 1)) := by
            rw [Polynomial.coeff_add, add_smul]; abel
          rw [hsub, map_add, Pi.add_apply]
      map_smul' := fun c P => by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs with hj
        · simp
        · have hsub : c • P - (c • P).coeff (D + 1) • eigenPoly a b (D + 1) =
              c • (P - P.coeff (D + 1) • eigenPoly a b (D + 1)) := by
            rw [poly_coeff_smul, mul_smul, smul_sub]
          rw [hsub, map_smul, Pi.smul_apply, smul_eq_mul] }

/-- Exact eigenbasis expansion for every polynomial supported in degrees `≤ D`! -/
theorem eigenProj_decomp {a : ℚ} (ha : 2 ≤ a) (b : ℚ) :
    ∀ (D : ℕ) (P : Polynomial ℚ), (∀ k, D < k → P.coeff k = 0) →
      P = ∑ j ∈ Finset.range (D + 1), eigenProj a b D P j • eigenPoly a b j := by
  intro D
  induction D with
  | zero =>
    intro P hP
    rw [Finset.sum_range_one, eigenPoly_zero ha b]
    ext k
    unfold eigenProj
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, poly_coeff_smul,
      Polynomial.coeff_one]
    cases k with
    | zero => simp
    | succ k => simp [hP (k + 1) (Nat.succ_pos k)]
  | succ D ih =>
    intro P hP
    set c : ℚ := P.coeff (D + 1)
    set P' : Polynomial ℚ := P - c • eigenPoly a b (D + 1)
    have hP'_deg : ∀ k, D < k → P'.coeff k = 0 := by
      intro k hk
      dsimp only [P', c]
      simp only [Polynomial.coeff_sub, poly_coeff_smul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hlt
      · rw [(eigenPoly_coeff_top ha b (D + 1)).1]; ring
      · rw [hP k hlt, (eigenPoly_coeff_top ha b (D + 1)).2 k hlt, mul_zero, sub_self]
    have hrec := ih P' hP'_deg
    rw [Finset.sum_range_succ]
    have hhead : ∑ j ∈ Finset.range (D + 1), eigenProj a b (D + 1) P j • eigenPoly a b j =
        ∑ j ∈ Finset.range (D + 1), eigenProj a b D P' j • eigenPoly a b j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : ¬ (j = D + 1) := by have := Finset.mem_range.mp hj; omega
      change (if j = D + 1 then c else eigenProj a b D P' j) • eigenPoly a b j = _
      simp only [hne, ↓reduceIte]
    have htop : eigenProj a b (D + 1) P (D + 1) • eigenPoly a b (D + 1) =
        c • eigenPoly a b (D + 1) := by
      change (if D + 1 = D + 1 then c else _) • _ = _
      simp only [↓reduceIte]
    rw [hhead, htop, ← hrec]
    dsimp only [P']; abel

/-- Uniqueness of eigenbasis coordinates (`eigenProj` is independent of `D ≥ natDegree P`)! -/
theorem eigenProj_eq_of_deg_le (a b : ℚ) {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂)
    {P : Polynomial ℚ} (hP : ∀ k, D₁ < k → P.coeff k = 0) :
    eigenProj a b D₂ P = eigenProj a b D₁ P := by
  induction D₂ with
  | zero =>
    have h0 : D₁ = 0 := by omega
    subst h0; rfl
  | succ D₂ ih =>
    rcases eq_or_lt_of_le hD with rfl | hlt
    · rfl
    · have hcoeff0 : P.coeff (D₂ + 1) = 0 := hP (D₂ + 1) (by omega)
      have hstep : eigenProj a b (D₂ + 1) P = eigenProj a b D₂ P := by
        ext j
        change (if j = D₂ + 1 then P.coeff (D₂ + 1)
          else eigenProj a b D₂ (P - P.coeff (D₂ + 1) • eigenPoly a b (D₂ + 1)) j) = _
        rw [hcoeff0, zero_smul, sub_zero]
        split_ifs with hj
        · subst hj
          have hvan : ∀ D Q k, D < k → eigenProj a b D Q k = 0 := by
            intro D
            induction D with
            | zero => intro Q k hk; change (if k = 0 then Q.coeff 0 else 0) = 0; simp [show ¬ (k = 0) by omega]
            | succ D ihD =>
              intro Q k hk
              change (if k = D + 1 then Q.coeff (D + 1) else eigenProj a b D _ k) = 0
              simp [show ¬ (k = D + 1) by omega, ihD _ k (by omega)]
          exact (hvan D₂ P (D₂ + 1) (Nat.lt_succ_self D₂)).symm
        · rfl
      rw [hstep, ih (by omega)]

theorem eigenProj_eigenPoly {a : ℚ} (ha : 2 ≤ a) (b : ℚ) {D d : ℕ} (hd : d ≤ D) (j : ℕ) :
    eigenProj a b D (eigenPoly a b d) j = if j = d then 1 else 0 := by
  have hdeg : ∀ k, d < k → (eigenPoly a b d).coeff k = 0 := (eigenPoly_coeff_top ha b d).2
  rw [eigenProj_eq_of_deg_le a b hd hdeg]
  cases d with
  | zero =>
    rw [eigenPoly_zero ha b]
    change (if j = 0 then (1 : Polynomial ℚ).coeff 0 else 0) = _
    simp
  | succ d =>
    change (if j = d + 1 then (eigenPoly a b (d + 1)).coeff (d + 1)
      else eigenProj a b d (eigenPoly a b (d + 1) -
        (eigenPoly a b (d + 1)).coeff (d + 1) • eigenPoly a b (d + 1)) j) = _
    rw [(eigenPoly_coeff_top ha b (d + 1)).1, one_smul, sub_self, map_zero]
    rfl

/-- Canonical eigenbasis coordinate `eigenCoord a b P j` of `P` along `eigenPoly a b j`. -/
noncomputable def eigenCoord (a b : ℚ) (P : Polynomial ℚ) (j : ℕ) : ℚ :=
  eigenProj a b P.natDegree P j

theorem eigenCoord_eq_eigenProj (a b : ℚ) {D : ℕ} {P : Polynomial ℚ}
    (hD : P.natDegree ≤ D) (j : ℕ) :
    eigenCoord a b P j = eigenProj a b D P j := by
  unfold eigenCoord
  exact (congrFun (eigenProj_eq_of_deg_le a b hD
    (fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt hk)) j).symm

/-- **Full Eigenbasis Diagonalization of `polyTransfer a b` on `ℚ[X]`**:
for every `P ∈ ℚ[X]` and `n : ℕ`:
`(polyTransfer a b)^[n] P = ∑ j ∈ range (P.natDegree + 1), ((λ_j(a))^n * eigenCoord a b P j) • P_j`. -/
theorem poly_eigen_decomp {a : ℚ} (ha : 2 ≤ a) (b : ℚ) (P : Polynomial ℚ) :
    P = ∑ j ∈ Finset.range (P.natDegree + 1), eigenCoord a b P j • eigenPoly a b j :=
  eigenProj_decomp ha b P.natDegree P (fun _ hk => Polynomial.coeff_eq_zero_of_natDegree_lt hk)

theorem polyTransfer_iter_eigen_decomp {a : ℚ} (ha : 2 ≤ a) (b : ℚ) (P : Polynomial ℚ) (n : ℕ) :
    ((polyTransfer a b)^[n] P) =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        ((transferEig a j) ^ n * eigenCoord a b P j) • eigenPoly a b j := by
  induction n with
  | zero =>
    simpa only [Function.iterate_zero, id_eq, pow_zero, one_mul] using poly_eigen_decomp ha b P
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, polyTransfer_eigenPoly, smul_smul, pow_succ']
    congr 1; ring

/-- **Unique `L_{a,b}`-Invariant Linear Functional `invFunctional a b : ℚ[X] →ₗ[ℚ] ℚ`**
(well-defined for `a ≥ 2`, extracting the `P_0 = 1` eigenbasis coordinate!). -/
noncomputable def invFunctional {a : ℚ} (_ha : 2 ≤ a) (b : ℚ) : Polynomial ℚ →ₗ[ℚ] ℚ where
  toFun P := eigenCoord a b P 0
  map_add' P Q := by
    set D := max P.natDegree Q.natDegree
    have hPQ : (P + Q).natDegree ≤ D := le_trans (Polynomial.natDegree_add_le P Q) le_rfl
    rw [eigenCoord_eq_eigenProj a b hPQ, eigenCoord_eq_eigenProj a b (le_max_left _ _),
      eigenCoord_eq_eigenProj a b (le_max_right _ _), map_add]
    rfl
  map_smul' c P := by
    have hcP : (c • P).natDegree ≤ P.natDegree := Polynomial.natDegree_smul_le c P
    rw [eigenCoord_eq_eigenProj a b hcP, eigenCoord_eq_eigenProj a b le_rfl, map_smul]
    rfl

theorem invFunctional_one {a : ℚ} (ha : 2 ≤ a) (b : ℚ) :
    invFunctional ha b 1 = 1 := by
  change eigenCoord a b 1 0 = 1
  rw [← eigenPoly_zero ha b, eigenCoord_eq_eigenProj a b (by rw [eigenPoly_natDegree ha b 0] : _ ≤ 0),
    eigenProj_eigenPoly ha b le_rfl 0]
  simp

theorem invFunctional_eigenPoly {a : ℚ} (ha : 2 ≤ a) (b : ℚ) (d : ℕ) :
    invFunctional ha b (eigenPoly a b d) = if d = 0 then 1 else 0 := by
  change eigenCoord a b (eigenPoly a b d) 0 = _
  rw [eigenCoord_eq_eigenProj a b (by rw [eigenPoly_natDegree ha b d]),
    eigenProj_eigenPoly ha b le_rfl 0]
  by_cases hd : d = 0
  · subst hd; simp
  · have hne : ¬ (0 = d) := Ne.symm hd
    simp [hd, hne]

theorem invFunctional_polyTransfer {a : ℚ} (ha : 2 ≤ a) (b : ℚ) (P : Polynomial ℚ) :
    invFunctional ha b (polyTransfer a b P) = invFunctional ha b P := by
  conv_lhs => rw [poly_eigen_decomp ha b P]
  conv_rhs => rw [poly_eigen_decomp ha b P]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, polyTransfer_eigenPoly, smul_smul, map_smul, map_smul, invFunctional_eigenPoly]
  split_ifs with hj
  · subst hj; rw [transferEig_zero, mul_one]
  · simp

/-- **Uniqueness of `invFunctional ha b`**: ANY linear functional `Φ : ℚ[X] →ₗ[ℚ] ℚ` with
`Φ 1 = 1` and `∀ P, Φ (L_{a,b} P) = Φ P` is identically equal to `invFunctional ha b`! -/
theorem invFunctional_unique {a : ℚ} (ha : 2 ≤ a) (b : ℚ)
    {Φ : Polynomial ℚ →ₗ[ℚ] ℚ} (h1 : Φ 1 = 1)
    (hinv : ∀ P, Φ (polyTransfer a b P) = Φ P) :
    Φ = invFunctional ha b := by
  apply LinearMap.ext
  intro P
  conv_lhs => rw [poly_eigen_decomp ha b P]
  conv_rhs => rw [poly_eigen_decomp ha b P]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, invFunctional_eigenPoly]
  split_ifs with hj
  · subst hj; rw [eigenPoly_zero ha b, h1]
  · have hfix := hinv (eigenPoly a b j)
    rw [polyTransfer_eigenPoly, map_smul, smul_eq_mul] at hfix
    have hne : transferEig a j - 1 ≠ 0 := by
      have hgt : transferEig a 0 < transferEig a j := transferEig_strictMono ha (by omega)
      rw [transferEig_zero] at hgt
      linarith only [hgt]
    have hmul0 : (transferEig a j - 1) * Φ (eigenPoly a b j) = 0 := by linarith only [hfix]
    have hΦ0 : Φ (eigenPoly a b j) = 0 := (mul_eq_zero.mp hmul0).resolve_left hne
    rw [hΦ0, smul_zero]

/-- Exact first moment `Λ_{a,b}(X) = b / 2` (independent of `a ≥ 2`!). -/
theorem invFunctional_X {a : ℚ} (ha : 2 ≤ a) (b : ℚ) :
    invFunctional ha b X = b / 2 := by
  have h0 : invFunctional ha b (eigenPoly a b 1) = 0 := by
    rw [invFunctional_eigenPoly]; simp
  rw [eigenPoly_one ha b, map_sub] at h0
  have hC : invFunctional ha b (C (b / 2)) = b / 2 := by
    rw [show C (b / 2) = (b / 2) • (1 : Polynomial ℚ) by simp [Polynomial.smul_eq_C_mul],
      map_smul, invFunctional_one, smul_eq_mul, mul_one]
  rw [hC] at h0
  linarith only [h0]

/-- Exact second moment `Λ_{a,b}(X^2) = b^2 / (2 * (a^2 + 2))`! -/
theorem invFunctional_X_sq {a : ℚ} (ha : 2 ≤ a) (b : ℚ) :
    invFunctional ha b (X ^ 2) = b ^ 2 / (2 * (a ^ 2 + 2)) := by
  have ha_ne : a ≠ 0 := by linarith only [ha]
  have hden_ne : a ^ 2 + 2 ≠ 0 := by nlinarith only [ha]
  have hLX2 : polyTransfer a b (X ^ 2) =
      (2 + 2 / a ^ 2) • (X ^ 2 : Polynomial ℚ) - (2 * b / a ^ 2) • X + (b ^ 2 / (2 * a ^ 2)) • 1 := by
    apply Polynomial.funext; intro x
    rw [polyTransfer_eval]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_smul, smul_eq_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    field_simp [ha_ne]
    ring
  have hfix := invFunctional_polyTransfer ha b (X ^ 2)
  rw [hLX2, map_add, map_sub, map_smul, map_smul, map_smul,
    invFunctional_X ha b, invFunctional_one] at hfix
  simp only [smul_eq_mul] at hfix
  have hsolve : ((a ^ 2 + 2) / a ^ 2) * invFunctional ha b (X ^ 2) = b ^ 2 / (2 * a ^ 2) := by
    field_simp [ha_ne] at hfix ⊢
    linarith only [hfix]
  field_simp [ha_ne, hden_ne] at hsolve ⊢
  linarith only [hsolve]

/-- **Exact Negative-Variance Theorem**:
`Λ_{a,b}((X - b / 2)^2) = -(a * b)^2 / (4 * (a^2 + 2))` (strictly `< 0` whenever `b ≠ 0`, and
exact `-9 / 44` for Collatz `a = 3, b = 1`)! -/
theorem invFunctional_variance_eq {a : ℚ} (ha : 2 ≤ a) (b : ℚ) :
    invFunctional ha b ((X - C (b / 2)) ^ 2) = -(a * b) ^ 2 / (4 * (a ^ 2 + 2)) := by
  have hden_ne : a ^ 2 + 2 ≠ 0 := by nlinarith only [ha]
  have hexp : (X - C (b / 2)) ^ 2 = X ^ 2 - b • X + (b ^ 2 / 4) • (1 : Polynomial ℚ) := by
    apply Polynomial.funext; intro x
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_smul, smul_eq_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
    ring
  rw [hexp, map_add, map_sub, map_smul, map_smul, invFunctional_X_sq ha b, invFunctional_X ha b,
    invFunctional_one]
  simp only [smul_eq_mul]
  field_simp [hden_ne]
  ring

theorem invFunctional_variance_collatz :
    invFunctional (by norm_num : (2 : ℚ) ≤ 3) 1 ((X - C (1 / 2)) ^ 2) = -9 / 44 := by
  rw [invFunctional_variance_eq]; norm_num

theorem invFunctional_variance_neg {a : ℚ} (ha : 2 ≤ a) {b : ℚ} (hb : b ≠ 0) :
    invFunctional ha b ((X - C (b / 2)) ^ 2) < 0 := by
  rw [invFunctional_variance_eq ha b]
  have hnum : 0 < (a * b) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (by linarith only [ha]) hb)
  have hden : 0 < 4 * (a ^ 2 + 2) := by nlinarith only [ha]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden

/-- **Non-Positivity Obstruction (`no_positive_invariant_functional`)**:
for EVERY `a ≥ 2` and `b ≠ 0`, there does NOT exist ANY positive normalized linear functional
`Φ : ℚ[X] →ₗ[ℚ] ℚ` (`Φ 1 = 1`, `∀ P, 0 ≤ Φ (P^2)`) invariant under `L_{a,b}` — refuting any
positive real Borel probability measure invariant under the polynomial transfer operator `L_{a,b}`! -/
theorem no_positive_invariant_functional {a : ℚ} (ha : 2 ≤ a) {b : ℚ} (hb : b ≠ 0) :
    ¬ ∃ Φ : Polynomial ℚ →ₗ[ℚ] ℚ,
        Φ 1 = 1 ∧ (∀ P, Φ (polyTransfer a b P) = Φ P) ∧ (∀ P, 0 ≤ Φ (P ^ 2)) := by
  rintro ⟨Φ, h1, hinv, hpos⟩
  have hEq : Φ = invFunctional ha b := invFunctional_unique ha b h1 hinv
  have hnn := hpos (X - C (b / 2))
  rw [hEq] at hnn
  have hneg := invFunctional_variance_neg ha hb
  linarith only [hnn, hneg]

end PolynomialEigenbasisAndNonPositivity

/-!
===============================================================================
PART 3: EXACT `2`-ADIC SPECTRAL GAP, `a mod 4` DICHOTOMY, REAL VS `2`-ADIC
        SPECTRAL DUALITY, & FINITE-RANK FREDHOLM DETERMINANT
===============================================================================
-/

section TwoAdicSpectralGapAndFredholm

open Polynomial

/-- Exact rational quotient formula for `transferEig (a : ℚ) d` when `a ≠ 0` and `1 ≤ d`:
`λ_d(a) = (2^(d-1) * (a^d + 1)) / a^d`. -/
theorem transferEig_nat_eq_div {a : ℕ} (ha : a ≠ 0) {d : ℕ} (hd : 1 ≤ d) :
    transferEig (a : ℚ) d =
      ((2 ^ (d - 1) * (a ^ d + 1) : ℕ) : ℚ) / ((a ^ d : ℕ) : ℚ) := by
  unfold transferEig
  have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have h2d : (2 : ℚ) ^ d = 2 * (2 : ℚ) ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    ring
  rw [div_pow, h2d]
  push_cast
  field_simp [haq]

theorem transferEig_nat_pos {a : ℕ} (ha : a ≠ 0) (d : ℕ) :
    (0 : ℚ) < transferEig (a : ℚ) d := by
  unfold transferEig
  have ha_pos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
  positivity

/-- Master exact `2`-adic valuation formula for `transferEig (a : ℚ) d` (`a` odd, `d ≥ 1`):
`v_2(λ_d(a)) = d - 1 + v_2(a^d + 1)`. -/
theorem padicValRat_transferEig {a : ℕ} (ha : Odd a) {d : ℕ} (hd : 1 ≤ d) :
    padicValRat 2 (transferEig (a : ℚ) d) =
      ((d - 1 + multiplicity 2 (a ^ d + 1) : ℕ) : ℤ) := by
  have ha0 : a ≠ 0 := by rcases ha with ⟨k, rfl⟩; omega
  have hnum0 : ((2 ^ (d - 1) * (a ^ d + 1) : ℕ) : ℚ) ≠ 0 := by positivity
  have hden0 : ((a ^ d : ℕ) : ℚ) ≠ 0 := by positivity
  rw [transferEig_nat_eq_div ha0 hd, padicValRat.div hnum0 hden0,
    padicValRat.of_nat, padicValRat.of_nat]
  have hodd_ad : Odd (a ^ d) := ha.pow
  have hnot2_ad : ¬ (2 ∣ a ^ d) := by rcases hodd_ad with ⟨m, hm⟩; omega
  have hmult_den : multiplicity 2 (a ^ d) = 0 := multiplicity_eq_zero_of_not_dvd hnot2_ad
  have hmult_num : multiplicity 2 (2 ^ (d - 1) * (a ^ d + 1)) =
      (d - 1) + multiplicity 2 (a ^ d + 1) := by
    rw [Nat.multiplicity_mul (by positivity) (by positivity), Nat.multiplicity_prime_pow]
  rw [hmult_num, hmult_den, Nat.cast_zero, sub_zero]

private theorem odd_pow_even_add_one_mult2 {a : ℕ} (ha : Odd a) {d : ℕ} (hd : 1 ≤ d)
    (heven : Even d) :
    multiplicity 2 (a ^ d + 1) = 1 := by
  rcases ha with ⟨k, rfl⟩
  rcases heven with ⟨m, rfl⟩
  have hsq : (2 * k + 1) ^ 2 % 4 = 1 := by
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega
  have hpow : (2 * k + 1) ^ (m + m) % 4 = 1 := by
    have hrew : (2 * k + 1) ^ (m + m) = ((2 * k + 1) ^ 2) ^ m := by
      rw [show m + m = 2 * m by omega, pow_mul]
    rw [hrew]
    have hgen : ∀ n : ℕ, ((2 * k + 1) ^ 2) ^ n % 4 = 1 := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih => rw [pow_succ, Nat.mul_mod, ih, hsq]
    exact hgen m
  have hdvd2 : 2 ^ 1 ∣ (2 * k + 1) ^ (m + m) + 1 := by omega
  have hndvd4 : ¬ (2 ^ 2 ∣ (2 * k + 1) ^ (m + m) + 1) := by omega
  have hne0 : (2 * k + 1) ^ (m + m) + 1 ≠ 0 := by positivity
  have hge1 : 1 ≤ multiplicity 2 ((2 * k + 1) ^ (m + m) + 1) :=
    (multiplicity_dvd_iff_le hne0).mp hdvd2
  have hlt2 : ¬ (2 ≤ multiplicity 2 ((2 * k + 1) ^ (m + m) + 1)) := by
    intro h2; exact hndvd4 ((multiplicity_dvd_iff_le hne0).mpr h2)
  omega

private theorem odd_pow_odd_add_one_factor {a : ℕ} (ha : Odd a) (m : ℕ) :
    ∃ Q : ℕ, Odd Q ∧ a ^ (2 * m + 1) + 1 = (a + 1) * Q := by
  induction m with
  | zero =>
    refine ⟨1, odd_one, ?_⟩
    simp
  | succ m ih =>
    rcases ih with ⟨Q, hQodd, hQeq⟩
    have ha1 : 1 ≤ a := by rcases ha with ⟨k, rfl⟩; omega
    have hQ1 : 1 ≤ Q := by rcases hQodd with ⟨k, rfl⟩; omega
    have hle : a - 1 ≤ a ^ 2 * Q := by
      have ha2 : a ≤ a ^ 2 := by nlinarith only [ha1]
      have hmul : a ^ 2 ≤ a ^ 2 * Q := Nat.le_mul_of_pos_right _ hQ1
      omega
    refine ⟨a ^ 2 * Q - (a - 1), ?_, ?_⟩
    · have hprod_odd : Odd (a ^ 2 * Q) := (ha.pow).mul hQodd
      rcases ha with ⟨ka, rfl⟩
      rcases hprod_odd with ⟨kp, hkp⟩
      refine ⟨kp - ka, ?_⟩
      omega
    · zify [hle, ha1] at hQeq ⊢
      have hpow : (a : ℤ) ^ (2 * (m + 1) + 1) = (a : ℤ) ^ 2 * (a : ℤ) ^ (2 * m + 1) := by
        rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by omega, pow_add]
      rw [hpow]
      nlinarith only [hQeq]

private theorem odd_pow_odd_add_one_mult2 {a : ℕ} (ha : Odd a) {d : ℕ} (hodd : Odd d) :
    multiplicity 2 (a ^ d + 1) = multiplicity 2 (a + 1) := by
  rcases hodd with ⟨m, rfl⟩
  rcases odd_pow_odd_add_one_factor ha m with ⟨Q, hQodd, hQeq⟩
  have hQ0 : Q ≠ 0 := by rcases hQodd with ⟨k, rfl⟩; omega
  have hnot2Q : ¬ (2 ∣ Q) := by rcases hQodd with ⟨k, rfl⟩; omega
  rw [hQeq, Nat.multiplicity_mul (by positivity) hQ0,
    multiplicity_eq_zero_of_not_dvd hnot2Q, add_zero]

/-- Exact `2`-adic valuation for EVEN `d ≥ 2` and ANY odd `a`: `v_2(λ_d(a)) = d`! -/
theorem padicValRat_transferEig_even {a : ℕ} (ha : Odd a) {d : ℕ} (hd : 1 ≤ d) (heven : Even d) :
    padicValRat 2 (transferEig (a : ℚ) d) = (d : ℤ) := by
  rw [padicValRat_transferEig ha hd, odd_pow_even_add_one_mult2 ha hd heven]
  omega

/-- Exact `2`-adic valuation for ODD `d ≥ 1` and ANY odd `a`:
`v_2(λ_d(a)) = d - 1 + v_2(a + 1)`! -/
theorem padicValRat_transferEig_odd {a : ℕ} (ha : Odd a) {d : ℕ} (hodd : Odd d) :
    padicValRat 2 (transferEig (a : ℚ) d) = ((d - 1 + multiplicity 2 (a + 1) : ℕ) : ℤ) := by
  have hd : 1 ≤ d := by rcases hodd with ⟨m, rfl⟩; omega
  rw [padicValRat_transferEig ha hd, odd_pow_odd_add_one_mult2 ha hodd]

/-- Universal lower bound `v_2(λ_d(a)) ≥ d` for ALL odd `a` and ALL `d ≥ 1`! -/
theorem padicValRat_transferEig_ge {a : ℕ} (ha : Odd a) {d : ℕ} (hd : 1 ≤ d) :
    (d : ℤ) ≤ padicValRat 2 (transferEig (a : ℚ) d) := by
  rcases Nat.even_or_odd d with hev | hodd
  · rw [padicValRat_transferEig_even ha hd hev]
  · rw [padicValRat_transferEig_odd ha hodd]
    have hdvd : 2 ^ 1 ∣ a + 1 := by rcases ha with ⟨k, rfl⟩; omega
    have hge1 : 1 ≤ multiplicity 2 (a + 1) := (multiplicity_dvd_iff_le (by positivity)).mp hdvd
    omega

/-- Exact `2`-adic norm formula `‖(λ_d(a) : ℚ_[2])‖ = 2 ^ (-v_2(λ_d(a)))`. -/
theorem padicNorm_transferEig_eq {a : ℕ} (ha : a ≠ 0) (d : ℕ) :
    ‖(transferEig (a : ℚ) d : ℚ_[2])‖ = (2 : ℝ) ^ (-padicValRat 2 (transferEig (a : ℚ) d)) := by
  have hne : transferEig (a : ℚ) d ≠ 0 := (transferEig_nat_pos ha d).ne'
  rw [Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hne), Padic.valuation_ratCast]
  norm_cast

/-- Universal geometric `2`-adic decay bound `‖λ_d(a)‖_2 ≤ (1 / 2)^d` for ALL odd `a` and `d ≥ 1`! -/
theorem padicNorm_transferEig_le_two_pow {a : ℕ} (ha : Odd a) {d : ℕ} (hd : 1 ≤ d) :
    ‖(transferEig (a : ℚ) d : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ d := by
  have ha0 : a ≠ 0 := by rcases ha with ⟨k, rfl⟩; omega
  rw [padicNorm_transferEig_eq ha0 d]
  have hge : (d : ℤ) ≤ padicValRat 2 (transferEig (a : ℚ) d) := padicValRat_transferEig_ge ha hd
  have hle : -padicValRat 2 (transferEig (a : ℚ) d) ≤ -(d : ℤ) := neg_le_neg hge
  calc (2 : ℝ) ^ (-padicValRat 2 (transferEig (a : ℚ) d))
      ≤ (2 : ℝ) ^ (-(d : ℤ)) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
    _ = (1 / 2 : ℝ) ^ d := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]

/-- Exact sharp `2`-adic non-unit spectral gap `max_{d ≥ 1} ‖λ_d(a)‖_2` for odd `a`:
`1 / 4` when `a ≡ 3 (mod 4)` vs `1 / 2` when `a ≡ 1 (mod 4)`. -/
noncomputable def twoAdicSpectralGap (a : ℕ) : ℝ :=
  if a % 4 = 3 then (1 / 4 : ℝ) else (1 / 2 : ℝ)

theorem twoAdicSpectralGap_pos (a : ℕ) : 0 < twoAdicSpectralGap a := by
  unfold twoAdicSpectralGap; split_ifs <;> norm_num

theorem twoAdicSpectralGap_lt_one (a : ℕ) : twoAdicSpectralGap a < 1 := by
  unfold twoAdicSpectralGap; split_ifs <;> norm_num

/-- **Universal Sharp `2`-Adic Spectral Gap Upper Bound**:
for EVERY odd `a` and EVERY `d ≥ 1`, `‖(transferEig (a : ℚ) d : ℚ_[2])‖ ≤ twoAdicSpectralGap a`! -/
theorem padicNorm_transferEig_le_gap {a : ℕ} (ha : Odd a) {d : ℕ} (hd : 1 ≤ d) :
    ‖(transferEig (a : ℚ) d : ℚ_[2])‖ ≤ twoAdicSpectralGap a := by
  unfold twoAdicSpectralGap
  split_ifs with hmod
  · by_cases hd1 : d = 1
    · subst hd1
      have ha0 : a ≠ 0 := by rcases ha with ⟨k, rfl⟩; omega
      rw [padicNorm_transferEig_eq ha0 1, padicValRat_transferEig_odd ha odd_one]
      have hdvd4 : 2 ^ 2 ∣ a + 1 := by omega
      have hge2 : 2 ≤ multiplicity 2 (a + 1) := (multiplicity_dvd_iff_le (by positivity)).mp hdvd4
      have hle : -((1 - 1 + multiplicity 2 (a + 1) : ℕ) : ℤ) ≤ -(2 : ℤ) := by omega
      calc (2 : ℝ) ^ (-((1 - 1 + multiplicity 2 (a + 1) : ℕ) : ℤ))
          ≤ (2 : ℝ) ^ (-(2 : ℤ)) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
        _ = (1 / 4 : ℝ) := by norm_num
    · have hd2 : 2 ≤ d := by omega
      calc ‖(transferEig (a : ℚ) d : ℚ_[2])‖
          ≤ (1 / 2 : ℝ) ^ d := padicNorm_transferEig_le_two_pow ha hd
        _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd2
        _ = 1 / 4 := by norm_num
  · calc ‖(transferEig (a : ℚ) d : ℚ_[2])‖
        ≤ (1 / 2 : ℝ) ^ d := padicNorm_transferEig_le_two_pow ha hd
      _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
      _ = 1 / 2 := by norm_num

/-- **Sharp `a mod 4` `2`-Adic Spectral Gap Dichotomy**:
- When `a ≡ 3 (mod 4)`: `twoAdicSpectralGap a = 1 / 4`, ALWAYS attained at `d = 2` (`‖λ_2‖_2 = 1/4`);
  also attained at `d = 1` when `a ≡ 3 (mod 8)` (including Collatz `a = 3`), whereas for
  `a ≡ 7 (mod 8)` (e.g. `7x + 1`), `‖λ_1‖_2 ≤ 1 / 8 < 1 / 4 = ‖λ_2‖_2`!
- When `a ≡ 1 (mod 4)` (e.g. `5x + 1`): `twoAdicSpectralGap a = 1 / 2`, attained UNIQUELY at
  `d = 1` (`‖λ_1‖_2 = 1/2`), while all `d ≥ 2` satisfy `‖λ_d‖_2 ≤ 1 / 4`! -/
theorem twoAdicSpectralGap_dichotomy {a : ℕ} (ha : Odd a) :
    (a % 4 = 3 →
      twoAdicSpectralGap a = 1 / 4 ∧
      ‖(transferEig (a : ℚ) 2 : ℚ_[2])‖ = 1 / 4 ∧
      (a % 8 = 3 → ‖(transferEig (a : ℚ) 1 : ℚ_[2])‖ = 1 / 4) ∧
      (a % 8 = 7 → ‖(transferEig (a : ℚ) 1 : ℚ_[2])‖ ≤ 1 / 8)) ∧
    (a % 4 = 1 →
      twoAdicSpectralGap a = 1 / 2 ∧
      ‖(transferEig (a : ℚ) 1 : ℚ_[2])‖ = 1 / 2 ∧
      ∀ d, 2 ≤ d → ‖(transferEig (a : ℚ) d : ℚ_[2])‖ ≤ 1 / 4) := by
  have ha0 : a ≠ 0 := by rcases ha with ⟨k, rfl⟩; omega
  constructor
  · intro hmod
    refine ⟨by unfold twoAdicSpectralGap; simp [hmod], ?_, ?_, ?_⟩
    · rw [padicNorm_transferEig_eq ha0 2, padicValRat_transferEig_even ha (by norm_num) (by decide)]
      norm_num
    · intro hmod8
      rw [padicNorm_transferEig_eq ha0 1, padicValRat_transferEig_odd ha odd_one]
      have hge2 : 2 ≤ multiplicity 2 (a + 1) :=
        (multiplicity_dvd_iff_le (by positivity)).mp (by omega : 2 ^ 2 ∣ a + 1)
      have hlt3 : ¬ (3 ≤ multiplicity 2 (a + 1)) := by
        intro h3
        have : 2 ^ 3 ∣ a + 1 := (multiplicity_dvd_iff_le (by positivity)).mpr h3
        omega
      have hmult : multiplicity 2 (a + 1) = 2 := by omega
      rw [hmult]; norm_num
    · intro hmod8
      rw [padicNorm_transferEig_eq ha0 1, padicValRat_transferEig_odd ha odd_one]
      have hge3 : 3 ≤ multiplicity 2 (a + 1) :=
        (multiplicity_dvd_iff_le (by positivity)).mp (by omega : 2 ^ 3 ∣ a + 1)
      have hle : -((1 - 1 + multiplicity 2 (a + 1) : ℕ) : ℤ) ≤ -(3 : ℤ) := by omega
      calc (2 : ℝ) ^ (-((1 - 1 + multiplicity 2 (a + 1) : ℕ) : ℤ))
          ≤ (2 : ℝ) ^ (-(3 : ℤ)) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
        _ = 1 / 8 := by norm_num
  · intro hmod
    refine ⟨by unfold twoAdicSpectralGap; simp [show a % 4 ≠ 3 by omega], ?_, ?_⟩
    · rw [padicNorm_transferEig_eq ha0 1, padicValRat_transferEig_odd ha odd_one]
      have hge1 : 1 ≤ multiplicity 2 (a + 1) :=
        (multiplicity_dvd_iff_le (by positivity)).mp (by omega : 2 ^ 1 ∣ a + 1)
      have hlt2 : ¬ (2 ≤ multiplicity 2 (a + 1)) := by
        intro h2
        have : 2 ^ 2 ∣ a + 1 := (multiplicity_dvd_iff_le (by positivity)).mpr h2
        omega
      have hmult : multiplicity 2 (a + 1) = 1 := by omega
      rw [hmult]; norm_num
    · intro d hd2
      calc ‖(transferEig (a : ℚ) d : ℚ_[2])‖
          ≤ (1 / 2 : ℝ) ^ d := padicNorm_transferEig_le_two_pow ha (by omega)
        _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd2
        _ = 1 / 4 := by norm_num

/-- Concrete `2`-adic spectral gap values for `3x + 1` (`1/4`, double peak at `d = 1, 2`),
`5x + 1` (`1/2`, unique peak at `d = 1`), and `7x + 1` (`1/4`, peak at `d = 2` since `‖λ_1(7)‖_2 = 1/8`)! -/
theorem twoAdicSpectralGap_collatz_vs_five_and_seven :
    (twoAdicSpectralGap 3 = 1 / 4 ∧
      ‖(transferEig 3 1 : ℚ_[2])‖ = 1 / 4 ∧
      ‖(transferEig 3 2 : ℚ_[2])‖ = 1 / 4 ∧
      ‖(transferEig 3 3 : ℚ_[2])‖ = 1 / 16) ∧
    (twoAdicSpectralGap 5 = 1 / 2 ∧
      ‖(transferEig 5 1 : ℚ_[2])‖ = 1 / 2 ∧
      ‖(transferEig 5 2 : ℚ_[2])‖ = 1 / 4) ∧
    (twoAdicSpectralGap 7 = 1 / 4 ∧
      ‖(transferEig 7 1 : ℚ_[2])‖ = 1 / 8 ∧
      ‖(transferEig 7 2 : ℚ_[2])‖ = 1 / 4) := by
  have h3 := (twoAdicSpectralGap_dichotomy (a := 3) (by decide)).1 (by norm_num)
  have h5 := (twoAdicSpectralGap_dichotomy (a := 5) (by decide)).2 (by norm_num)
  have h7 := (twoAdicSpectralGap_dichotomy (a := 7) (by decide)).1 (by norm_num)
  refine ⟨⟨h3.1, h3.2.2.1 (by norm_num), h3.2.1, ?_⟩,
          ⟨h5.1, h5.2.1, ?_⟩,
          ⟨h7.1, ?_, h7.2.1⟩⟩
  · have h3_3 := padicValRat_transferEig_odd (a := 3) (by decide) (d := 3) (by decide)
    have hmult4 : multiplicity 2 (3 + 1) = 2 := by
      have : (3 + 1 : ℕ) = 2 ^ 2 := by norm_num
      rw [this, Nat.multiplicity_prime_pow]
    rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num,
      padicNorm_transferEig_eq (a := 3) (by norm_num) 3, h3_3, hmult4]
    norm_num
  · rw [show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num,
      padicNorm_transferEig_eq (a := 5) (by norm_num) 2,
      padicValRat_transferEig_even (a := 5) (by decide) (by norm_num) (by decide)]
    norm_num
  · have h7_1 := padicValRat_transferEig_odd (a := 7) (by decide) (d := 1) odd_one
    have hmult8 : multiplicity 2 (7 + 1) = 3 := by
      have : (7 + 1 : ℕ) = 2 ^ 3 := by norm_num
      rw [this, Nat.multiplicity_prime_pow]
    rw [show (7 : ℚ) = ((7 : ℕ) : ℚ) by norm_num,
      padicNorm_transferEig_eq (a := 7) (by norm_num) 1, h7_1, hmult8]
    norm_num

/-! ### Real Exponential Blowup vs Uniform `2`-Adic Contraction Duality -/

/-- Evaluation of a rational polynomial `P ∈ ℚ[X]` at a `2`-adic integer `x ∈ ℤ_[2]`. -/
noncomputable def evalTwoAdic (P : Polynomial ℚ) (x : ℤ_[2]) : ℚ_[2] :=
  P.eval₂ (algebraMap ℚ ℚ_[2]) (x : ℚ_[2])

theorem evalTwoAdic_add (P Q : Polynomial ℚ) (x : ℤ_[2]) :
    evalTwoAdic (P + Q) x = evalTwoAdic P x + evalTwoAdic Q x := by
  unfold evalTwoAdic; exact Polynomial.eval₂_add _ _

theorem evalTwoAdic_smul (c : ℚ) (P : Polynomial ℚ) (x : ℤ_[2]) :
    evalTwoAdic (c • P) x = (c : ℚ_[2]) * evalTwoAdic P x := by
  unfold evalTwoAdic
  rw [Polynomial.smul_eq_C_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  rfl

theorem evalTwoAdic_one (x : ℤ_[2]) : evalTwoAdic 1 x = 1 := by
  unfold evalTwoAdic; exact Polynomial.eval₂_one _ _

theorem evalTwoAdic_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (x : ℤ_[2]) :
    evalTwoAdic (∑ i ∈ s, f i) x = ∑ i ∈ s, evalTwoAdic (f i) x := by
  unfold evalTwoAdic
  exact map_sum (Polynomial.eval₂RingHom (algebraMap ℚ ℚ_[2]) (x : ℚ_[2])) f s

/-- Uniform `2`-adic norm bound of any polynomial `Q ∈ ℚ[X]` over the ENTIRE compact ball `ℤ_[2]`:
`‖evalTwoAdic Q x‖ ≤ ∑ k ∈ range (Q.natDegree + 1), ‖(Q.coeff k : ℚ_[2])‖`. -/
theorem evalTwoAdic_norm_le (Q : Polynomial ℚ) (x : ℤ_[2]) :
    ‖evalTwoAdic Q x‖ ≤
      ∑ k ∈ Finset.range (Q.natDegree + 1), ‖(Q.coeff k : ℚ_[2])‖ := by
  have hexp : Q = ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k • (X ^ k : Polynomial ℚ) := by
    ext m
    simp only [poly_coeff_sum, poly_coeff_smul, Polynomial.coeff_X_pow]
    by_cases hm : m ≤ Q.natDegree
    · rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm; simp [hjm.symm]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      have hlt : j < Q.natDegree + 1 := Finset.mem_range.mp hj
      simp [show ¬ (m = j) by omega]
  conv_lhs => rw [hexp, evalTwoAdic_sum]
  calc ‖∑ k ∈ Finset.range (Q.natDegree + 1), evalTwoAdic (Q.coeff k • X ^ k) x‖
      ≤ ∑ k ∈ Finset.range (Q.natDegree + 1), ‖evalTwoAdic (Q.coeff k • X ^ k) x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (Q.natDegree + 1), ‖(Q.coeff k : ℚ_[2])‖ := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [evalTwoAdic_smul, norm_mul]
        have hXk : evalTwoAdic (X ^ k) x = (x : ℚ_[2]) ^ k := by
          unfold evalTwoAdic; simp [Polynomial.eval₂_pow, Polynomial.eval₂_X]
        rw [hXk, norm_pow]
        have hx1 : ‖(x : ℚ_[2])‖ ≤ 1 := by
          rw [← PadicInt.norm_def]; exact PadicInt.norm_le_one x
        have hxpow : ‖(x : ℚ_[2])‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hx1
        calc ‖(Q.coeff k : ℚ_[2])‖ * ‖(x : ℚ_[2])‖ ^ k
            ≤ ‖(Q.coeff k : ℚ_[2])‖ * 1 := mul_le_mul_of_nonneg_left hxpow (norm_nonneg _)
          _ = ‖(Q.coeff k : ℚ_[2])‖ := mul_one _

/-- Exact leading coefficient evolution under iterates of `polyTransfer a b`:
`((polyTransfer a b)^[n] P).coeff P.natDegree = (transferEig a P.natDegree)^n * P.leadingCoeff`. -/
theorem polyTransfer_iter_top_coeff (a b : ℚ) (P : Polynomial ℚ) (n : ℕ) :
    ((polyTransfer a b)^[n] P).coeff P.natDegree =
      (transferEig a P.natDegree) ^ n * P.leadingCoeff ∧
    ∀ k, P.natDegree < k → ((polyTransfer a b)^[n] P).coeff k = 0 := by
  induction n with
  | zero =>
    refine ⟨by rw [Function.iterate_zero, id_eq, pow_zero, one_mul, Polynomial.leadingCoeff],
      fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt hk⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep := polyTransfer_coeff_of_deg_le a b (D := P.natDegree) ih.2
    refine ⟨?_, hstep.2⟩
    rw [hstep.1, ih.1, pow_succ']
    ring

/-- **Real vs `2`-Adic Spectral Duality (`real_vs_twoAdic_spectral_duality`)**:
For EVERY odd integer `a ≥ 3`, `b : ℚ`, and EVERY nonconstant polynomial `P ∈ ℚ[X]` (`1 ≤ P.natDegree`),
the EXACT SAME iterates `(polyTransfer a b)^[n] P` exhibit simultaneous opposite asymptotics:
1. **Real Archimedean Exponential Blowup**:
   `|((L_{a,b}^n P).coeff (natDegree P))| = |leadingCoeff P| * (λ_{natDegree P}(a))^n → +∞`
   (unboundedly exceeding every `M : ℚ`!).
2. **Uniform `2`-Adic Exponential Contraction on `ℤ_[2]`**:
   `∃ C ≥ 0, ∀ n : ℕ, ∀ x : ℤ_[2], ‖(L_{a,b}^n P)(x) - Λ_{a,b}(P)‖_2 ≤ C * (twoAdicSpectralGap a)^n`
   converging uniformly over ALL `x ∈ ℤ_[2]` at sharp rate `(1/4)^n` (`a ≡ 3 mod 4`) or
   `(1/2)^n` (`a ≡ 1 mod 4`)! -/
theorem real_vs_twoAdic_spectral_duality {a : ℕ} (ha_odd : Odd a) (ha3 : 3 ≤ a) (b : ℚ)
    {P : Polynomial ℚ} (hdeg : 1 ≤ P.natDegree) :
    ((∀ n : ℕ,
        |((polyTransfer (a : ℚ) b)^[n] P).coeff P.natDegree| =
          |P.leadingCoeff| * (transferEig (a : ℚ) P.natDegree) ^ n) ∧
     (∀ M : ℚ, ∃ N : ℕ, ∀ n, N ≤ n →
        M ≤ |((polyTransfer (a : ℚ) b)^[n] P).coeff P.natDegree|)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ x : ℤ_[2],
      ‖evalTwoAdic ((polyTransfer (a : ℚ) b)^[n] P) x -
          (invFunctional (by exact_mod_cast (by omega : 2 ≤ a) : (2 : ℚ) ≤ (a : ℚ)) b P : ℚ_[2])‖ ≤
        C * (twoAdicSpectralGap a) ^ n) := by
  have ha2 : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast (by omega : 2 ≤ a)
  have ha0 : a ≠ 0 := by omega
  have hlam_pos : (0 : ℚ) < transferEig (a : ℚ) P.natDegree := transferEig_nat_pos ha0 _
  have hreal_eq : ∀ n : ℕ,
      |((polyTransfer (a : ℚ) b)^[n] P).coeff P.natDegree| =
        |P.leadingCoeff| * (transferEig (a : ℚ) P.natDegree) ^ n := by
    intro n
    rw [(polyTransfer_iter_top_coeff (a : ℚ) b P n).1, abs_mul,
      abs_of_pos (pow_pos hlam_pos n), mul_comm]
  constructor
  · refine ⟨hreal_eq, ?_⟩
    intro M
    have hP0 : P ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
    have hlc_pos : (0 : ℚ) < |P.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0)
    have hlam_ge : 1 + 1 / (a : ℚ) ≤ transferEig (a : ℚ) P.natDegree := by
      have h1 : transferEig (a : ℚ) 1 = 1 + 1 / (a : ℚ) := by
        unfold transferEig; ring
      rw [← h1]
      exact (transferEig_strictMono ha2).monotone hdeg
    have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
    have hinv_pos : (0 : ℚ) < 1 / (a : ℚ) := div_pos one_pos ha_pos
    obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (M / |P.leadingCoeff|) * (a : ℚ))
    refine ⟨N, fun n hn => ?_⟩
    rw [hreal_eq n]
    have hbern : 1 + (n : ℚ) * (1 / (a : ℚ)) ≤ (1 + 1 / (a : ℚ)) ^ n :=
      one_add_mul_le_pow (by linarith only [hinv_pos]) n
    have hpow_ge : (1 + 1 / (a : ℚ)) ^ n ≤ (transferEig (a : ℚ) P.natDegree) ^ n :=
      pow_le_pow_left₀ (by linarith only [hinv_pos]) hlam_ge n
    have hn_cast : (N : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hn
    have hdiv_le : M / |P.leadingCoeff| ≤ (n : ℚ) * (1 / (a : ℚ)) := by
      have h1 : max 0 (M / |P.leadingCoeff|) * (a : ℚ) < (n : ℚ) := lt_of_lt_of_le hN hn_cast
      have h2 : M / |P.leadingCoeff| * (a : ℚ) ≤ (n : ℚ) := by
        have hm := le_max_right (0 : ℚ) (M / |P.leadingCoeff|)
        nlinarith only [hm, h1, ha_pos]
      rw [mul_one_div]
      exact (le_div_iff₀ ha_pos).mpr h2
    have hcomb : M / |P.leadingCoeff| ≤ (transferEig (a : ℚ) P.natDegree) ^ n := by
      linarith only [hdiv_le, hbern, hpow_ge]
    exact (div_le_iff₀ hlc_pos).mp hcomb |>.trans_eq (mul_comm _ _)
  · set B : ℕ → ℝ := fun j =>
      ∑ k ∈ Finset.range ((eigenPoly (a : ℚ) b j).natDegree + 1),
        ‖((eigenPoly (a : ℚ) b j).coeff k : ℚ_[2])‖
    set C : ℝ := ∑ j ∈ Finset.Ico 1 (P.natDegree + 1),
      ‖(eigenCoord (a : ℚ) b P j : ℚ_[2])‖ * B j
    have hB_nn : ∀ j, 0 ≤ B j := fun j => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hB_nn j)
    refine ⟨C, hC_nn, fun n x => ?_⟩
    have hdecomp := polyTransfer_iter_eigen_decomp ha2 b P n
    have hsplit : Finset.range (P.natDegree + 1) =
        insert 0 (Finset.Ico 1 (P.natDegree + 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0not : (0 : ℕ) ∉ Finset.Ico 1 (P.natDegree + 1) := by simp
    have hsum_eval :
        evalTwoAdic ((polyTransfer (a : ℚ) b)^[n] P) x -
          (invFunctional ha2 b P : ℚ_[2]) =
        ∑ j ∈ Finset.Ico 1 (P.natDegree + 1),
          ((transferEig (a : ℚ) j : ℚ_[2]) ^ n * (eigenCoord (a : ℚ) b P j : ℚ_[2])) *
            evalTwoAdic (eigenPoly (a : ℚ) b j) x := by
      rw [hdecomp, hsplit, Finset.sum_insert h0not, evalTwoAdic_add, evalTwoAdic_sum]
      have hterm0 : evalTwoAdic (((transferEig (a : ℚ) 0) ^ n * eigenCoord (a : ℚ) b P 0) •
          eigenPoly (a : ℚ) b 0) x = (invFunctional ha2 b P : ℚ_[2]) := by
        rw [transferEig_zero, one_pow, one_mul, eigenPoly_zero ha2 b,
          evalTwoAdic_smul, evalTwoAdic_one, mul_one]
        rfl
      rw [hterm0, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [evalTwoAdic_smul]
      push_cast
      rfl
    rw [hsum_eval]
    calc ‖∑ j ∈ Finset.Ico 1 (P.natDegree + 1),
            ((transferEig (a : ℚ) j : ℚ_[2]) ^ n * (eigenCoord (a : ℚ) b P j : ℚ_[2])) *
              evalTwoAdic (eigenPoly (a : ℚ) b j) x‖
        ≤ ∑ j ∈ Finset.Ico 1 (P.natDegree + 1),
            ‖((transferEig (a : ℚ) j : ℚ_[2]) ^ n * (eigenCoord (a : ℚ) b P j : ℚ_[2])) *
              evalTwoAdic (eigenPoly (a : ℚ) b j) x‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Ico 1 (P.natDegree + 1),
            (twoAdicSpectralGap a) ^ n * (‖(eigenCoord (a : ℚ) b P j : ℚ_[2])‖ * B j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          rw [norm_mul, norm_mul, norm_pow]
          have hgap : ‖(transferEig (a : ℚ) j : ℚ_[2])‖ ^ n ≤ (twoAdicSpectralGap a) ^ n :=
            pow_le_pow_left₀ (norm_nonneg _) (padicNorm_transferEig_le_gap ha_odd hj1) n
          have hev : ‖evalTwoAdic (eigenPoly (a : ℚ) b j) x‖ ≤ B j :=
            evalTwoAdic_norm_le (eigenPoly (a : ℚ) b j) x
          have h1 : ‖(transferEig (a : ℚ) j : ℚ_[2])‖ ^ n * ‖(eigenCoord (a : ℚ) b P j : ℚ_[2])‖ ≤
              (twoAdicSpectralGap a) ^ n * ‖(eigenCoord (a : ℚ) b P j : ℚ_[2])‖ :=
            mul_le_mul_of_nonneg_right hgap (norm_nonneg _)
          have h2 : (‖(transferEig (a : ℚ) j : ℚ_[2])‖ ^ n * ‖(eigenCoord (a : ℚ) b P j : ℚ_[2])‖) *
                ‖evalTwoAdic (eigenPoly (a : ℚ) b j) x‖ ≤
              ((twoAdicSpectralGap a) ^ n * ‖(eigenCoord (a : ℚ) b P j : ℚ_[2])‖) * B j :=
            mul_le_mul h1 hev (norm_nonneg _)
              (mul_nonneg (pow_nonneg (twoAdicSpectralGap_pos a).le n) (norm_nonneg _))
          linarith only [h2]
      _ = C * (twoAdicSpectralGap a) ^ n := by
          rw [← Finset.mul_sum, mul_comm]

/-! ### Exact Finite-Rank Fredholm Determinant & Entire `2`-Adic Convergence -/

/-- Monomial-basis matrix of `polyTransfer a b` restricted to polynomials of degree `≤ D`:
`polyTransferMatrix a b D i j = (polyTransfer a b (X^j)).coeff i`. -/
noncomputable def polyTransferMatrix (a b : ℚ) (D : ℕ) :
    Matrix (Fin (D + 1)) (Fin (D + 1)) ℚ :=
  fun i j => (polyTransfer a b (X ^ j.val)).coeff i.val

theorem polyTransferMatrix_isUpperTriangular (a b : ℚ) (D : ℕ) :
    (polyTransferMatrix a b D).IsUpperTriangular := by
  intro i j hij
  exact (polyTransfer_X_pow_coeff a b j.val).2 i.val hij

theorem polyTransferMatrix_diag (a b : ℚ) (D : ℕ) (i : Fin (D + 1)) :
    polyTransferMatrix a b D i i = transferEig a i.val :=
  (polyTransfer_X_pow_coeff a b i.val).1

/-- Exact finite-rank Fredholm determinant polynomial `det(I - X · M_D) ∈ ℚ[X]`. -/
noncomputable def fredholmDetPoly (a b : ℚ) (D : ℕ) : Polynomial ℚ :=
  Matrix.det ((1 : Matrix (Fin (D + 1)) (Fin (D + 1)) (Polynomial ℚ)) -
    (Polynomial.X : Polynomial ℚ) • (polyTransferMatrix a b D).map Polynomial.C)

/-- **Exact Finite-Rank Fredholm Determinant Factorization** (independent of `b`!):
`det(I - X · M_D) = ∏_{d=0}^D (1 - λ_d(a) · X)`. -/
theorem fredholmDetPoly_eq_prod (a b : ℚ) (D : ℕ) :
    fredholmDetPoly a b D =
      ∏ i : Fin (D + 1), (1 - Polynomial.C (transferEig a i.val) * Polynomial.X) := by
  unfold fredholmDetPoly
  set M : Matrix (Fin (D + 1)) (Fin (D + 1)) (Polynomial ℚ) :=
    (1 : Matrix (Fin (D + 1)) (Fin (D + 1)) (Polynomial ℚ)) -
      (Polynomial.X : Polynomial ℚ) • (polyTransferMatrix a b D).map Polynomial.C
  have htri : M.IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    simp only [M, Matrix.sub_apply, Matrix.one_apply_ne hne, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, polyTransferMatrix_isUpperTriangular a b D hij,
      map_zero, mul_zero, sub_self]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [M, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, polyTransferMatrix_diag, mul_comm]

private theorem padic_norm_sub_le_max (x y : ℚ_[2]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  have h := IsUltrametricDist.dist_triangle_max x 0 y
  simpa only [dist_eq_norm, sub_zero, zero_sub, norm_neg] using h

private theorem padic_norm_add_le_max (x y : ℚ_[2]) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_neg_eq_add, norm_neg] using padic_norm_sub_le_max x (-y)

private theorem real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hps_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hps_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hps_le hps_nn (le_trans hfa hga)

private theorem real_prod_range_mono {f : ℕ → ℝ} (hf1 : ∀ k, 1 ≤ f k) {m n : ℕ} (hmn : m ≤ n) :
    ∏ k ∈ Finset.range m, f k ≤ ∏ k ∈ Finset.range n, f k := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [Finset.prod_range_succ]
    have hnn : 0 ≤ ∏ j ∈ Finset.range k, f j :=
      Finset.prod_nonneg fun j _ => le_trans zero_le_one (hf1 j)
    calc ∏ j ∈ Finset.range m, f j
        ≤ ∏ j ∈ Finset.range k, f j := ih
      _ = (∏ j ∈ Finset.range k, f j) * 1 := (mul_one _).symm
      _ ≤ (∏ j ∈ Finset.range k, f j) * f k := mul_le_mul_of_nonneg_left (hf1 k) hnn

/-- Finite-rank truncated product of the entire `2`-adic Fredholm determinant
`∏_{d=0}^D (1 - λ_d(a) z) ∈ ℚ_[2]`. -/
noncomputable def fredholmTruncProd (a : ℕ) (z : ℚ_[2]) (D : ℕ) : ℚ_[2] :=
  ∏ d ∈ Finset.range (D + 1), (1 - (transferEig (a : ℚ) d : ℚ_[2]) * z)

/-- **Entire `2`-Adic Convergence of the Collatz Fredholm Determinant**:
for EVERY odd `a : ℕ` and EVERY `z : ℚ_[2]` (infinite radius of convergence!), the truncated
products `fredholmTruncProd a z D` form a `CauchySeq` in `ℚ_[2]` and converge to a limit! -/
theorem fredholmTruncProd_cauchySeq {a : ℕ} (ha : Odd a) (z : ℚ_[2]) :
    CauchySeq (fredholmTruncProd a z) := by
  -- Step 1: Choose `N₀` so `(1/2)^d * ‖z‖ ≤ 1` for all `d ≥ N₀`.
  have h2pow_tend : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ (1 / 2 : ℝ) ^ N₀ * ‖z‖ ≤ 1 := by
    obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
    refine ⟨max 1 N, le_max_left _ _, ?_⟩
    have hpow : (max 1 N : ℝ) ≤ (2 : ℝ) ^ (max 1 N) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := max 1 N)).le
    have hzn : ‖z‖ ≤ (2 : ℝ) ^ (max 1 N) := by
      have h1 : (N : ℝ) ≤ (max 1 N : ℝ) := by exact_mod_cast le_max_right 1 N
      linarith only [hN, h1, hpow]
    rw [one_div, inv_pow, inv_mul_eq_div]
    exact (div_le_one (by positivity)).mpr hzn
  rcases h2pow_tend with ⟨N₀, hN₀_ge1, hN₀_le⟩
  have hfactor_le1 : ∀ d, N₀ ≤ d → ‖1 - (transferEig (a : ℚ) d : ℚ_[2]) * z‖ ≤ 1 := by
    intro d hd
    have hlam : ‖(transferEig (a : ℚ) d : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ d :=
      padicNorm_transferEig_le_two_pow ha (by omega)
    have hprod_le : ‖(transferEig (a : ℚ) d : ℚ_[2]) * z‖ ≤ 1 := by
      rw [norm_mul]
      calc ‖(transferEig (a : ℚ) d : ℚ_[2])‖ * ‖z‖
          ≤ (1 / 2 : ℝ) ^ d * ‖z‖ := mul_le_mul_of_nonneg_right hlam (norm_nonneg _)
        _ ≤ (1 / 2 : ℝ) ^ N₀ * ‖z‖ :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd) (norm_nonneg _)
        _ ≤ 1 := hN₀_le
    calc ‖1 - (transferEig (a : ℚ) d : ℚ_[2]) * z‖
        ≤ max ‖(1 : ℚ_[2])‖ ‖(transferEig (a : ℚ) d : ℚ_[2]) * z‖ :=
          padic_norm_sub_le_max _ _
      _ = max 1 ‖(transferEig (a : ℚ) d : ℚ_[2]) * z‖ := by rw [norm_one]
      _ ≤ 1 := max_le le_rfl hprod_le
  -- Step 2: Uniform bound `M` on `‖fredholmTruncProd a z D‖` for ALL `D : ℕ`.
  set M : ℝ := ∏ d ∈ Finset.range (N₀ + 1), max 1 ‖1 - (transferEig (a : ℚ) d : ℚ_[2]) * z‖
  have hM_pos : 0 < M := Finset.prod_pos fun _ _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound : ∀ D : ℕ, ‖fredholmTruncProd a z D‖ ≤ M := by
    intro D
    unfold fredholmTruncProd
    rw [norm_prod]
    by_cases hDN : D ≤ N₀
    · calc ∏ d ∈ Finset.range (D + 1), ‖1 - (transferEig (a : ℚ) d : ℚ_[2]) * z‖
          ≤ ∏ d ∈ Finset.range (D + 1), max 1 ‖1 - (transferEig (a : ℚ) d : ℚ_[2]) * z‖ :=
            real_prod_le_prod _ (fun _ _ => norm_nonneg _) (fun _ _ => le_max_right _ _)
        _ ≤ ∏ d ∈ Finset.range (N₀ + 1), max 1 ‖1 - (transferEig (a : ℚ) d : ℚ_[2]) * z‖ :=
            real_prod_range_mono (fun _ => le_max_left _ _) (by omega)
    · have hsplit : Finset.range (D + 1) =
          Finset.range (N₀ + 1) ∪ Finset.Ico (N₀ + 1) (D + 1) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range (N₀ + 1)) (Finset.Ico (N₀ + 1) (D + 1)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
      rw [hsplit, Finset.prod_union hdisj]
      have htail : ∏ d ∈ Finset.Ico (N₀ + 1) (D + 1),
          ‖1 - (transferEig (a : ℚ) d : ℚ_[2]) * z‖ ≤ 1 := by
        simpa only [Finset.prod_const_one] using
          real_prod_le_prod (Finset.Ico (N₀ + 1) (D + 1)) (fun _ _ => norm_nonneg _)
            (fun d hd => hfactor_le1 d (by have := (Finset.mem_Ico.mp hd).1; omega))
      have hhead : ∏ d ∈ Finset.range (N₀ + 1),
          ‖1 - (transferEig (a : ℚ) d : ℚ_[2]) * z‖ ≤ M :=
        real_prod_le_prod _ (fun _ _ => norm_nonneg _) (fun _ _ => le_max_right _ _)
      calc (∏ d ∈ Finset.range (N₀ + 1), ‖1 - (transferEig (a : ℚ) d : ℚ_[2]) * z‖) *
            (∏ d ∈ Finset.Ico (N₀ + 1) (D + 1), ‖1 - (transferEig (a : ℚ) d : ℚ_[2]) * z‖)
          ≤ M * 1 := mul_le_mul hhead htail
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM_pos.le
        _ = M := mul_one M
  -- Step 3: Ultrametric tail bound `‖P(n) - P(m)‖ ≤ M * ‖z‖ * (1 / 2)^(m + 1)` for `m ≤ n`.
  have hstep : ∀ k : ℕ,
      ‖fredholmTruncProd a z (k + 1) - fredholmTruncProd a z k‖ ≤
        M * ‖z‖ * (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    have hdiff : fredholmTruncProd a z (k + 1) - fredholmTruncProd a z k =
        fredholmTruncProd a z k * (-((transferEig (a : ℚ) (k + 1) : ℚ_[2]) * z)) := by
      unfold fredholmTruncProd
      rw [Finset.prod_range_succ]
      ring
    rw [hdiff, norm_mul, norm_neg, norm_mul]
    have hlam : ‖(transferEig (a : ℚ) (k + 1) : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      padicNorm_transferEig_le_two_pow ha (Nat.succ_pos k)
    have h1 : ‖fredholmTruncProd a z k‖ * (‖(transferEig (a : ℚ) (k + 1) : ℚ_[2])‖ * ‖z‖) ≤
        M * ((1 / 2 : ℝ) ^ (k + 1) * ‖z‖) :=
      mul_le_mul (hbound k) (mul_le_mul_of_nonneg_right hlam (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM_pos.le
    linarith only [h1]
  have htail_dist : ∀ m n : ℕ, m ≤ n →
      ‖fredholmTruncProd a z n - fredholmTruncProd a z m‖ ≤
        M * ‖z‖ * (1 / 2 : ℝ) ^ (m + 1) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base =>
      rw [sub_self, norm_zero]
      positivity
    | succ k hmk ih =>
      have htri : fredholmTruncProd a z (k + 1) - fredholmTruncProd a z m =
          (fredholmTruncProd a z (k + 1) - fredholmTruncProd a z k) +
          (fredholmTruncProd a z k - fredholmTruncProd a z m) := by ring
      rw [htri]
      calc ‖(fredholmTruncProd a z (k + 1) - fredholmTruncProd a z k) +
              (fredholmTruncProd a z k - fredholmTruncProd a z m)‖
          ≤ max ‖fredholmTruncProd a z (k + 1) - fredholmTruncProd a z k‖
                ‖fredholmTruncProd a z k - fredholmTruncProd a z m‖ :=
            padic_norm_add_le_max _ _
        _ ≤ M * ‖z‖ * (1 / 2 : ℝ) ^ (m + 1) := by
            refine max_le ?_ ih
            exact (hstep k).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
              (mul_nonneg hM_pos.le (norm_nonneg _)))
  -- Step 4: Conclude `CauchySeq` via `Metric.cauchySeq_iff`.
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (M * ‖z‖ / ε)
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have hsmall : M * ‖z‖ * (1 / 2 : ℝ) ^ (N + 1) < ε := by
    have hpow_gt : (N : ℝ) < (2 : ℝ) ^ (N + 1) := by
      have h1 : N < 2 ^ N := Nat.lt_two_pow_self
      have h2 : 2 ^ N ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N)
      exact_mod_cast lt_of_lt_of_le h1 h2
    have hMz_lt : M * ‖z‖ / ε < (2 : ℝ) ^ (N + 1) := lt_trans hN hpow_gt
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
    rw [div_lt_iff₀ hpos2]
    have hmul : M * ‖z‖ < (2 : ℝ) ^ (N + 1) * ε := (div_lt_iff₀ hε).mp hMz_lt
    linarith only [hmul]
  rcases le_total m n with hmn | hnm
  · calc ‖fredholmTruncProd a z m - fredholmTruncProd a z n‖
        = ‖fredholmTruncProd a z n - fredholmTruncProd a z m‖ := norm_sub_rev _ _
      _ ≤ M * ‖z‖ * (1 / 2 : ℝ) ^ (m + 1) := htail_dist m n hmn
      _ ≤ M * ‖z‖ * (1 / 2 : ℝ) ^ (N + 1) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
            (mul_nonneg hM_pos.le (norm_nonneg _))
      _ < ε := hsmall
  · calc ‖fredholmTruncProd a z m - fredholmTruncProd a z n‖
        ≤ M * ‖z‖ * (1 / 2 : ℝ) ^ (n + 1) := htail_dist n m hnm
      _ ≤ M * ‖z‖ * (1 / 2 : ℝ) ^ (N + 1) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
            (mul_nonneg hM_pos.le (norm_nonneg _))
      _ < ε := hsmall

theorem fredholmTruncProd_converges {a : ℕ} (ha : Odd a) (z : ℚ_[2]) :
    ∃ L : ℚ_[2], Filter.Tendsto (fredholmTruncProd a z) Filter.atTop (nhds L) :=
  cauchySeq_tendsto_of_complete (fredholmTruncProd_cauchySeq ha z)

end TwoAdicSpectralGapAndFredholm

/-!
===============================================================================
PART 4: EXACT ARTIN–MAZUR DYNAMICAL ZETA FUNCTIONS & COLLATZ NO-CYCLE RIGIDITY
===============================================================================
-/

section ArtinMazurZetaAndNoCycleRigidity

/-! ### 4A. Exact `2`-Adic Standard Collatz Map `stdCollatzStep2` & `#Fix_{ℤ_[2]}(C^n) = lucas n` -/

/-- Standard (uncompressed) Collatz map extended to `ℤ_[2]`:
`x / 2` if `2 ∣ x`, else `3 * x + 1`. -/
noncomputable def stdCollatzStep2 (x : ℤ_[2]) : ℤ_[2] :=
  if (2 : ℤ_[2]) ∣ x then divTwo2 x else 3 * x + 1

/-- Set of `stdCollatzStep2`-periodic points in `ℤ_[2]` of period dividing `n`. -/
def stdPeriodicPoints2 (n : ℕ) : Set ℤ_[2] :=
  {x : ℤ_[2] | (stdCollatzStep2^[n]) x = x}

/-- Set of `stdCollatzStep2`-periodic points in `ℤ_[2]` of exact minimal period `n`. -/
def stdPrimitivePeriodicPoints2 (n : ℕ) : Set ℤ_[2] :=
  {x : ℤ_[2] | IsMinimalPeriod stdCollatzStep2 n x}

/-- Lucas numbers `L_0 = 2, L_1 = 1, L_{n+2} = L_{n+1} + L_n` (`2, 1, 3, 4, 7, 11, ...`),
counting the exact periodic points `#Fix_{ℤ_[2]}(C^n)` of the standard Collatz map on `ℤ_[2]`! -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

theorem lucas_values :
    lucas 0 = 2 ∧ lucas 1 = 1 ∧ lucas 2 = 3 ∧ lucas 3 = 4 ∧ lucas 4 = 7 ∧ lucas 5 = 11 := by
  decide

theorem lucas_eq_fib_add (m : ℕ) : lucas (m + 1) = Nat.fib (m + 2) + Nat.fib m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => simp [lucas, Nat.fib]
    | 1 => simp [lucas, Nat.fib]
    | k + 2 =>
      rw [show k + 2 + 1 = (k + 1) + 2 by omega, lucas, ih (k + 1) (by omega), ih k (by omega)]
      have hf1 : Nat.fib (k + 2 + 2) = Nat.fib (k + 1 + 2) + Nat.fib (k + 2) := by
        rw [show k + 2 + 2 = (k + 2) + 2 by omega, Nat.fib_add_two,
          show k + 2 + 1 = k + 1 + 2 by omega]
        omega
      have hf2 : Nat.fib (k + 2) = Nat.fib (k + 1) + Nat.fib k := by
        rw [Nat.fib_add_two]; omega
      omega

/-- Linear Golden-Mean binary words of length `n` (no adjacent `true` entries). -/
def linearGMWords (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun w =>
    ∀ (i : Fin n) (h : i.val + 1 < n), w i = true → w ⟨i.val + 1, h⟩ = false

/-- Cyclic Golden-Mean binary words of length `n` (no cyclically adjacent `true` entries). -/
def cyclicGMWords (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun w =>
    ∀ i : Fin n, w i = true →
      w ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ = false

/-- Exact Fibonacci cardinality of linear Golden-Mean words: `#linearGMWords n = F_{n+2}`. -/
theorem linearGMWords_card (n : ℕ) : (linearGMWords n).card = Nat.fib (n + 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      have h : linearGMWords 0 = Finset.univ := by
        ext w; simp [linearGMWords]
      rw [h]; simp [Nat.fib]
    | 1 =>
      have h : linearGMWords 1 = Finset.univ := by
        ext w; simp only [linearGMWords, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro i hi; omega
      rw [h]; simp [Nat.fib]
    | m + 2 =>
      set S0 := (linearGMWords (m + 2)).filter fun w => w 0 = false
      set S1 := (linearGMWords (m + 2)).filter fun w => w 0 = true
      have hpart : (linearGMWords (m + 2)).card = S0.card + S1.card := by
        have hunion : linearGMWords (m + 2) = S0 ∪ S1 := by
          ext w
          simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
          cases w 0 <;> simp
        have hdisj : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]; intro w h0 h1
          simp only [S0, S1, Finset.mem_filter] at h0 h1
          rw [h0.2] at h1; exact Bool.false_ne_true h1.2
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hS0 : S0.card = (linearGMWords (m + 1)).card := by
        refine Finset.card_bij (fun w _ => fun j : Fin (m + 1) => w j.succ) ?_ ?_ ?_
        · intro w hw
          simp only [S0, linearGMWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          intro i hi htrue
          exact hw.1 i.succ (by simp; omega) htrue
        · intro w₁ hw₁ w₂ hw₂ heq
          simp only [S0, Finset.mem_filter] at hw₁ hw₂
          funext i
          refine Fin.cases ?_ (fun j => congrFun heq j) i
          rw [hw₁.2, hw₂.2]
        · intro u hu
          simp only [linearGMWords, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          let w : Fin (m + 2) → Bool := Fin.cases false u
          refine ⟨w, ?_, ?_⟩
          · simp only [S0, linearGMWords, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, rfl⟩
            intro i hi htrue
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · simp [w] at htrue
            · have hlt : j.val + 1 < m + 1 := by simp at hi; omega
              have hstep := hu j hlt (by simpa [w] using htrue)
              have heqidx : (⟨(j.succ).val + 1, hi⟩ : Fin (m + 2)) = (⟨j.val + 1, hlt⟩ : Fin (m + 1)).succ := by
                ext; simp
              rw [heqidx]; simpa [w] using hstep
          · funext j; simp [w]
      have hS1 : S1.card = (linearGMWords m).card := by
        refine Finset.card_bij (fun w _ => fun j : Fin m => w j.succ.succ) ?_ ?_ ?_
        · intro w hw
          simp only [S1, linearGMWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          intro i hi htrue
          exact hw.1 i.succ.succ (by simp; omega) htrue
        · intro w₁ hw₁ w₂ hw₂ heq
          simp only [S1, linearGMWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
          have hw1_1 : w₁ ⟨1, by omega⟩ = false := hw₁.1 0 (by simp) hw₁.2
          have hw2_1 : w₂ ⟨1, by omega⟩ = false := hw₂.1 0 (by simp) hw₂.2
          funext i
          refine Fin.cases (by rw [hw₁.2, hw₂.2]) (fun j => ?_) i
          refine Fin.cases ?_ (fun k => congrFun heq k) j
          change w₁ ⟨1, by omega⟩ = w₂ ⟨1, by omega⟩
          rw [hw1_1, hw2_1]
        · intro u hu
          simp only [linearGMWords, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          let w : Fin (m + 2) → Bool := Fin.cases true (Fin.cases false u)
          refine ⟨w, ?_, ?_⟩
          · simp only [S1, linearGMWords, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, rfl⟩
            intro i hi htrue
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · have heq1 : (⟨(0 : Fin (m + 2)).val + 1, hi⟩ : Fin (m + 2)) = (0 : Fin (m + 1)).succ := by
                ext; simp
              rw [heq1]; rfl
            · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
              · change false = true at htrue; exact absurd htrue (by decide)
              · have hlt : k.val + 1 < m := by simp at hi; omega
                have hstep := hu k hlt (by simpa [w] using htrue)
                have heqidx : (⟨(k.succ.succ).val + 1, hi⟩ : Fin (m + 2)) =
                    (⟨k.val + 1, hlt⟩ : Fin m).succ.succ := by
                  ext; simp
                rw [heqidx]; simpa [w] using hstep
          · funext j; simp [w]
      rw [hpart, hS0, hS1, ih (m + 1) (by omega), ih m (by omega)]
      have hfib : Nat.fib (m + 2 + 2) = Nat.fib (m + 1 + 2) + Nat.fib (m + 2) := by
        rw [show m + 2 + 2 = (m + 2) + 2 by omega, Nat.fib_add_two,
          show m + 2 + 1 = m + 1 + 2 by omega]
        omega
      omega

/-- Exact Lucas cardinality of cyclic Golden-Mean words: `#cyclicGMWords n = lucas n` (`n ≥ 1`)! -/
theorem cyclicGMWords_card {n : ℕ} (hn : 1 ≤ n) :
    (cyclicGMWords n).card = lucas n := by
  match n with
  | 0 => omega
  | 1 =>
    have h : cyclicGMWords 1 = {fun _ => false} := by
      ext w
      simp only [cyclicGMWords, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hw
        funext i
        have hi0 : i = 0 := Subsingleton.elim i 0
        subst hi0
        cases h0 : w 0 with
        | false => rfl
        | true =>
          have h1 := hw 0 h0
          have heq0 : (⟨((0 : Fin 1).val + 1) % 1, Nat.mod_lt _ (by omega)⟩ : Fin 1) = 0 :=
            Subsingleton.elim _ _
          rw [heq0, h0] at h1; exact absurd h1 (by decide)
      · intro hw i htrue
        rw [hw] at htrue
        cases htrue
    rw [h, Finset.card_singleton]; rfl
  | 2 =>
    decide
  | m + 3 =>
    set S0 := (cyclicGMWords (m + 3)).filter fun w => w 0 = false
    set S1 := (cyclicGMWords (m + 3)).filter fun w => w 0 = true
    have hpart : (cyclicGMWords (m + 3)).card = S0.card + S1.card := by
      have hunion : cyclicGMWords (m + 3) = S0 ∪ S1 := by
        ext w; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]; cases w 0 <;> simp
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro w h0 h1
        simp only [S0, S1, Finset.mem_filter] at h0 h1
        rw [h0.2] at h1; exact Bool.false_ne_true h1.2
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hS0 : S0.card = (linearGMWords (m + 2)).card := by
      refine Finset.card_bij (fun w _ => fun j : Fin (m + 2) => w j.succ) ?_ ?_ ?_
      · intro w hw
        simp only [S0, cyclicGMWords, linearGMWords, Finset.mem_filter, Finset.mem_univ,
          true_and] at hw ⊢
        intro i hi htrue
        have hcyc := hw.1 i.succ htrue
        have hmod : (i.succ.val + 1) % (m + 3) = i.val + 2 :=
          Nat.mod_eq_of_lt (by simp; omega)
        have heq : (⟨(i.succ.val + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) =
            (⟨i.val + 1, hi⟩ : Fin (m + 2)).succ := by
          ext; simpa [Fin.val_succ] using hmod
        rwa [heq] at hcyc
      · intro w₁ hw₁ w₂ hw₂ heq
        simp only [S0, Finset.mem_filter] at hw₁ hw₂
        funext i
        refine Fin.cases (by rw [hw₁.2, hw₂.2]) (fun j => congrFun heq j) i
      · intro u hu
        simp only [linearGMWords, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        let w : Fin (m + 3) → Bool := Fin.cases false u
        refine ⟨w, ?_, ?_⟩
        · simp only [S0, cyclicGMWords, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, rfl⟩
          intro i htrue
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
          · simp [w] at htrue
          · by_cases hlast : j.val + 1 < m + 2
            · have hmod : (j.succ.val + 1) % (m + 3) = j.val + 2 :=
                Nat.mod_eq_of_lt (by simp; omega)
              have heq : (⟨(j.succ.val + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) =
                  (⟨j.val + 1, hlast⟩ : Fin (m + 2)).succ := by
                ext; simpa [Fin.val_succ] using hmod
              rw [heq]
              exact hu j hlast (by simpa [w] using htrue)
            · have hjlast : j.val + 1 = m + 2 := by omega
              have hmod : (j.succ.val + 1) % (m + 3) = 0 := by
                have : j.succ.val + 1 = m + 3 := by simp; omega
                rw [this, Nat.mod_self]
              have heq : (⟨(j.succ.val + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) = 0 := by
                ext; exact hmod
              rw [heq]; rfl
        · funext j; simp [w]
    have hS1 : S1.card = (linearGMWords m).card := by
      refine Finset.card_bij (fun w _ => fun j : Fin m => w ⟨j.val + 2, by omega⟩) ?_ ?_ ?_
      · intro w hw
        simp only [S1, cyclicGMWords, linearGMWords, Finset.mem_filter, Finset.mem_univ,
          true_and] at hw ⊢
        intro i hi htrue
        have hcyc := hw.1 ⟨i.val + 2, by omega⟩ htrue
        have hmod : (i.val + 2 + 1) % (m + 3) = i.val + 3 :=
          Nat.mod_eq_of_lt (by omega)
        have heq : (⟨(i.val + 2 + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) =
            ⟨i.val + 1 + 2, by omega⟩ := by
          ext; simp [hmod]
        rwa [heq] at hcyc
      · intro w₁ hw₁ w₂ hw₂ heq
        simp only [S1, cyclicGMWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
        have h1_1 : w₁ ⟨1, by omega⟩ = false := by
          have := hw₁.1 0 hw₁.2
          have hidx : (⟨((0 : Fin (m + 3)).val + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) =
              ⟨1, by omega⟩ := by
            ext; simp [Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
          rwa [hidx] at this
        have h2_1 : w₂ ⟨1, by omega⟩ = false := by
          have := hw₂.1 0 hw₂.2
          have hidx : (⟨((0 : Fin (m + 3)).val + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) =
              ⟨1, by omega⟩ := by
            ext; simp [Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
          rwa [hidx] at this
        have h1_last : w₁ ⟨m + 2, by omega⟩ = false := by
          cases hl : w₁ ⟨m + 2, by omega⟩ with
          | false => rfl
          | true =>
            have := hw₁.1 ⟨m + 2, by omega⟩ hl
            have hidx : (⟨(m + 2 + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) = 0 := by
              ext; simp
            rw [hidx, hw₁.2] at this; exact absurd this (by decide)
        have h2_last : w₂ ⟨m + 2, by omega⟩ = false := by
          cases hl : w₂ ⟨m + 2, by omega⟩ with
          | false => rfl
          | true =>
            have := hw₂.1 ⟨m + 2, by omega⟩ hl
            have hidx : (⟨(m + 2 + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) = 0 := by
              ext; simp
            rw [hidx, hw₂.2] at this; exact absurd this (by decide)
        funext i
        by_cases hi0 : i.val = 0
        · have hi : i = 0 := Fin.ext hi0; rw [hi, hw₁.2, hw₂.2]
        · by_cases hi1 : i.val = 1
          · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [hi, h1_1, h2_1]
          · by_cases hilast : i.val = m + 2
            · have hi : i = ⟨m + 2, by omega⟩ := Fin.ext hilast; rw [hi, h1_last, h2_last]
            · have hi_lt : i.val < m + 3 := i.isLt
              have hmid : i.val - 2 < m := by omega
              have heqi : i = ⟨(i.val - 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [heqi]
              exact congrFun heq ⟨i.val - 2, hmid⟩
      · intro u hu
        simp only [linearGMWords, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        let w : Fin (m + 3) → Bool := fun i =>
          if hi0 : i.val = 0 then true
          else if hi1 : i.val = 1 then false
          else if hlt : i.val < m + 2 then u ⟨i.val - 2, by omega⟩
          else false
        refine ⟨w, ?_, ?_⟩
        · simp only [S1, cyclicGMWords, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, by simp [w]⟩
          intro i htrue
          by_cases hi0 : i.val = 0
          · have hmod : (i.val + 1) % (m + 3) = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
            simp [w, hmod]
          · by_cases hi1 : i.val = 1
            · dsimp only [w] at htrue
              simp only [hi1, ↓reduceDIte] at htrue
              exact absurd htrue (by decide)
            · by_cases hilt : i.val < m + 2
              · have hu_true : u ⟨i.val - 2, by omega⟩ = true := by
                  dsimp only [w] at htrue
                  simpa only [hi0, hi1, hilt, ↓reduceDIte] using htrue
                have hmod : (i.val + 1) % (m + 3) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                by_cases hnext_lt : i.val + 1 < m + 2
                · have hstep := hu ⟨i.val - 2, by omega⟩ (by dsimp; omega) hu_true
                  have hidx : (⟨i.val - 2 + 1, by omega⟩ : Fin m) = ⟨(i.val + 1) - 2, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hidx] at hstep
                  dsimp only [w]
                  simp only [show (i.val + 1) % (m + 3) ≠ 0 by omega,
                    show (i.val + 1) % (m + 3) ≠ 1 by omega,
                    show (i.val + 1) % (m + 3) < m + 2 by omega, ↓reduceDIte]
                  have hidx2 : (⟨(i.val + 1) % (m + 3) - 2, by omega⟩ : Fin m) =
                      ⟨i.val + 1 - 2, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hidx2]
                  exact hstep
                · have hne0 : (i.val + 1) % (m + 3) ≠ 0 := by omega
                  have hne1 : (i.val + 1) % (m + 3) ≠ 1 := by omega
                  have hnotlt : ¬ ((i.val + 1) % (m + 3) < m + 2) := by omega
                  dsimp only [w]
                  simp only [hne0, hne1, hnotlt, ↓reduceDIte]
              · dsimp only [w] at htrue
                simp only [hi0, hi1, hilt, ↓reduceDIte] at htrue
                exact absurd htrue (by decide)
        · funext j
          have h0 : j.val + 2 ≠ 0 := by omega
          have h1 : j.val + 2 ≠ 1 := by omega
          have hlt : j.val + 2 < m + 2 := by omega
          dsimp only [w]
          simp only [h0, h1, hlt, ↓reduceDIte, Nat.add_sub_cancel]
    rw [hpart, hS0, hS1, linearGMWords_card (m + 2), linearGMWords_card m,
      show m + 3 = (m + 2) + 1 by omega, lucas_eq_fib_add (m + 2)]

/-! ### Exact Bijection `stdPeriodicPoints2 n ≃ cyclicGMWords n` via Affine `2`-Adic Recurrence -/

private theorem padicInt_isUnit_of_not_two_dvd {u : ℤ_[2]} (h : ¬ (2 : ℤ_[2]) ∣ u) : IsUnit u := by
  rw [PadicInt.isUnit_iff]
  have hle : ‖u‖ ≤ 1 := PadicInt.norm_le_one u
  have hnotlt : ¬ ‖u‖ < 1 := mt (PadicInt.norm_lt_one_iff_dvd u).mp h
  linarith only [hle, hnotlt]

private theorem two_not_dvd_three_pow_padic (k : ℕ) : ¬ (2 : ℤ_[2]) ∣ (3 : ℤ_[2]) ^ k := by
  have hcast : (3 : ℤ_[2]) ^ k = ((3 ^ k : ℕ) : ℤ_[2]) := by norm_cast
  rw [hcast, two_dvd_natCast_iff]
  have hodd : Odd (3 ^ k) := Odd.pow (by decide)
  rcases hodd with ⟨m, hm⟩
  omega

private theorem isUnit_two_pow_sub_three_pow {e o : ℕ} (he : 1 ≤ e) :
    IsUnit ((2 : ℤ_[2]) ^ e - (3 : ℤ_[2]) ^ o) := by
  apply padicInt_isUnit_of_not_two_dvd
  intro hdvd
  have h2e : (2 : ℤ_[2]) ∣ (2 : ℤ_[2]) ^ e := dvd_pow_self (2 : ℤ_[2]) (by omega)
  have h3o : (2 : ℤ_[2]) ∣ (3 : ℤ_[2]) ^ o := by
    have : (3 : ℤ_[2]) ^ o = (2 : ℤ_[2]) ^ e - ((2 : ℤ_[2]) ^ e - (3 : ℤ_[2]) ^ o) := by ring
    rw [this]; exact dvd_sub h2e hdvd
  exact two_not_dvd_three_pow_padic o h3o

private def wordE : List Bool → ℕ
  | [] => 0
  | false :: r => 1 + wordE r
  | true :: r => wordE r

private def wordO : List Bool → ℕ
  | [] => 0
  | false :: r => wordO r
  | true :: r => 1 + wordO r

private noncomputable def wordC : List Bool → ℤ_[2]
  | [] => 0
  | false :: r => 2 * wordC r
  | true :: r => (3 : ℤ_[2]) ^ (wordO r) + wordC r

private theorem wordE_append (l₁ l₂ : List Bool) : wordE (l₁ ++ l₂) = wordE l₁ + wordE l₂ := by
  induction l₁ with
  | nil => simp [wordE]
  | cons b r ih => cases b <;> simp [wordE, ih, Nat.add_assoc]

private theorem wordO_append (l₁ l₂ : List Bool) : wordO (l₁ ++ l₂) = wordO l₁ + wordO l₂ := by
  induction l₁ with
  | nil => simp [wordO]
  | cons b r ih => cases b <;> simp [wordO, ih, Nat.add_assoc]

private theorem wordC_append (l₁ l₂ : List Bool) :
    wordC (l₁ ++ l₂) =
      (3 : ℤ_[2]) ^ (wordO l₂) * wordC l₁ + (2 : ℤ_[2]) ^ (wordE l₁) * wordC l₂ := by
  induction l₁ with
  | nil => simp [wordE, wordC]
  | cons b r ih =>
    cases b with
    | false =>
      simp only [List.cons_append, wordE, wordC, ih]
      rw [pow_add, pow_one]
      ring
    | true =>
      simp only [List.cons_append, wordE, wordC, ih, wordO_append]
      rw [pow_add]
      ring

private noncomputable def orbitWord (x : ℤ_[2]) : ℕ → List Bool
  | 0 => []
  | k + 1 => decide (¬ (2 : ℤ_[2]) ∣ x) :: orbitWord (stdCollatzStep2 x) k

private theorem orbitWord_eq_ofFn (x : ℤ_[2]) (n : ℕ) :
    orbitWord x n = List.ofFn (fun i : Fin n => decide (¬ (2 : ℤ_[2]) ∣ (stdCollatzStep2^[i.val]) x)) := by
  induction n generalizing x with
  | zero => simp [orbitWord]
  | succ n ih =>
    rw [orbitWord, List.ofFn_succ, ih (stdCollatzStep2 x)]
    simp only [Fin.val_zero, Function.iterate_zero, id_eq, Fin.val_succ, Function.iterate_succ_apply]
    rfl

private theorem stdCollatzStep2_orbit_affine (x : ℤ_[2]) (k : ℕ) :
    (2 : ℤ_[2]) ^ (wordE (orbitWord x k)) * (stdCollatzStep2^[k]) x =
      (3 : ℤ_[2]) ^ (wordO (orbitWord x k)) * x + wordC (orbitWord x k) := by
  induction k generalizing x with
  | zero => simp [orbitWord, wordE, wordO, wordC]
  | succ k ih =>
    rw [orbitWord, Function.iterate_succ_apply]
    have hrec := ih (stdCollatzStep2 x)
    by_cases h2 : (2 : ℤ_[2]) ∣ x
    · have hdec : decide (¬ (2 : ℤ_[2]) ∣ x) = false := by simp [h2]
      rw [hdec]
      simp only [wordE, wordO, wordC]
      have hstep : 2 * stdCollatzStep2 x = x := by
        unfold stdCollatzStep2; simp only [h2, ↓reduceIte]; exact two_mul_divTwo2 h2
      calc (2 : ℤ_[2]) ^ (1 + wordE (orbitWord (stdCollatzStep2 x) k)) *
              (stdCollatzStep2^[k]) (stdCollatzStep2 x)
          = 2 * ((2 : ℤ_[2]) ^ (wordE (orbitWord (stdCollatzStep2 x) k)) *
              (stdCollatzStep2^[k]) (stdCollatzStep2 x)) := by rw [pow_add, pow_one]; ring
        _ = 2 * ((3 : ℤ_[2]) ^ (wordO (orbitWord (stdCollatzStep2 x) k)) * stdCollatzStep2 x +
              wordC (orbitWord (stdCollatzStep2 x) k)) := by rw [hrec]
        _ = (3 : ℤ_[2]) ^ (wordO (orbitWord (stdCollatzStep2 x) k)) * (2 * stdCollatzStep2 x) +
              2 * wordC (orbitWord (stdCollatzStep2 x) k) := by ring
        _ = (3 : ℤ_[2]) ^ (wordO (orbitWord (stdCollatzStep2 x) k)) * x +
              2 * wordC (orbitWord (stdCollatzStep2 x) k) := by rw [hstep]
    · have hdec : decide (¬ (2 : ℤ_[2]) ∣ x) = true := by simp [h2]
      rw [hdec]
      simp only [wordE, wordO, wordC]
      have hstep : stdCollatzStep2 x = 3 * x + 1 := by
        unfold stdCollatzStep2; simp only [h2, ↓reduceIte]
      rw [hrec, hstep, pow_add, pow_one]
      ring

private def rotWord {n : ℕ} (w : Fin n → Bool) : Fin n → Bool :=
  fun i => w ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

private theorem rotWord_mem_cyclic {n : ℕ} {w : Fin n → Bool} (hw : w ∈ cyclicGMWords n) :
    rotWord w ∈ cyclicGMWords n := by
  simp only [cyclicGMWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  intro i htrue
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hstep := hw ⟨(i.val + 1) % n, Nat.mod_lt _ hpos⟩ htrue
  have hmod : (((i.val + 1) % n + 1) % n) = (((i.val + 1) % n + 1) % n) := rfl
  exact hstep

private theorem rotWord_iter_apply {n : ℕ} (w : Fin n → Bool) (k : ℕ) (i : Fin n) :
    (rotWord^[k]) w i =
      w ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩ := by
  induction k generalizing w i with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (rotWord w) i]
    dsimp only [rotWord]
    congr 1
    ext
    simp only [Nat.mod_add_mod]
    have : (i.val + k) + 1 = i.val + (k + 1) := by omega
    rw [this]

private theorem rotWord_iter_self {n : ℕ} (w : Fin n → Bool) : (rotWord^[n]) w = w := by
  funext i
  rw [rotWord_iter_apply]
  congr 1
  ext
  simp [Nat.mod_eq_of_lt i.isLt]

private theorem ofFn_rotWord_eq {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Bool) :
    ∃ r : List Bool,
      List.ofFn w = w ⟨0, hn⟩ :: r ∧
      List.ofFn (rotWord w) = r ++ [w ⟨0, hn⟩] := by
  cases n with
  | zero => omega
  | succ m =>
    refine ⟨List.ofFn (fun j : Fin m => w j.succ), ?_, ?_⟩
    · exact List.ofFn_succ
    · apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_ofFn, rotWord]
        by_cases hm : i < m
        · rw [List.getElem_append_left (by simp [hm])]
          simp only [List.getElem_ofFn]
          congr 1; ext
          simp [Nat.mod_eq_of_lt (by omega : i + 1 < m + 1)]
        · have him : i = m := by simp at hi1; omega
          subst him
          rw [List.getElem_append_right (by simp)]
          simp

private theorem wordE_pos_of_cyclic {n : ℕ} (hn : 1 ≤ n) {w : Fin n → Bool}
    (hw : w ∈ cyclicGMWords n) : 1 ≤ wordE (List.ofFn w) := by
  have hmem_false : false ∈ List.ofFn w := by
    rw [List.mem_ofFn]
    cases h0 : w ⟨0, hn⟩ with
    | false => exact ⟨⟨0, hn⟩, h0⟩
    | true =>
      simp only [cyclicGMWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨⟨(0 + 1) % n, Nat.mod_lt _ hn⟩, hw ⟨0, hn⟩ h0⟩
  have hgen : ∀ l : List Bool, false ∈ l → 1 ≤ wordE l := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons b r ih =>
      intro h
      cases b with
      | false => simp [wordE]
      | true =>
        simp only [List.mem_cons] at h
        simp [wordE]
        exact ih (h.resolve_left (by decide))
  exact hgen (List.ofFn w) hmem_false

private noncomputable def stdCyclePoint {n : ℕ} (w : Fin n → Bool) : ℤ_[2] :=
  if h : IsUnit ((2 : ℤ_[2]) ^ (wordE (List.ofFn w)) - (3 : ℤ_[2]) ^ (wordO (List.ofFn w))) then
    ((h.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * wordC (List.ofFn w)
  else 0

private theorem stdCyclePoint_spec {n : ℕ} (hn : 1 ≤ n) {w : Fin n → Bool}
    (hw : w ∈ cyclicGMWords n) :
    ((2 : ℤ_[2]) ^ (wordE (List.ofFn w)) - (3 : ℤ_[2]) ^ (wordO (List.ofFn w))) *
      stdCyclePoint w = wordC (List.ofFn w) := by
  have hu : IsUnit ((2 : ℤ_[2]) ^ (wordE (List.ofFn w)) - (3 : ℤ_[2]) ^ (wordO (List.ofFn w))) :=
    isUnit_two_pow_sub_three_pow (wordE_pos_of_cyclic hn hw)
  unfold stdCyclePoint
  simp only [hu, ↓reduceDIte]
  rw [← mul_assoc]
  have hmul : ((2 : ℤ_[2]) ^ (wordE (List.ofFn w)) - (3 : ℤ_[2]) ^ (wordO (List.ofFn w))) *
      ((hu.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) = 1 := by
    simpa only [hu.unit_spec] using Units.mul_inv hu.unit
  rw [hmul, one_mul]

private theorem stdCollatzStep2_stdCyclePoint {n : ℕ} (hn : 1 ≤ n) {w : Fin n → Bool}
    (hw : w ∈ cyclicGMWords n) :
    ((2 : ℤ_[2]) ∣ stdCyclePoint w ↔ w ⟨0, hn⟩ = false) ∧
    stdCollatzStep2 (stdCyclePoint w) = stdCyclePoint (rotWord w) := by
  rcases ofFn_rotWord_eq hn w with ⟨r, hlw, hlrot⟩
  have hrot_mem : rotWord w ∈ cyclicGMWords n := rotWord_mem_cyclic hw
  have hE_eq : wordE (List.ofFn (rotWord w)) = wordE (List.ofFn w) := by
    rw [hlw, hlrot, wordE_append]
    cases w ⟨0, hn⟩ <;> simp [wordE, Nat.add_comm]
  have hO_eq : wordO (List.ofFn (rotWord w)) = wordO (List.ofFn w) := by
    rw [hlw, hlrot, wordO_append]
    cases w ⟨0, hn⟩ <;> simp [wordO, Nat.add_comm]
  set u : ℤ_[2] := (2 : ℤ_[2]) ^ (wordE (List.ofFn w)) - (3 : ℤ_[2]) ^ (wordO (List.ofFn w))
  have hu : IsUnit u := isUnit_two_pow_sub_three_pow (wordE_pos_of_cyclic hn hw)
  have hspec_w : u * stdCyclePoint w = wordC (List.ofFn w) := stdCyclePoint_spec hn hw
  have hspec_rot : u * stdCyclePoint (rotWord w) = wordC (List.ofFn (rotWord w)) := by
    have := stdCyclePoint_spec hn hrot_mem
    rwa [hE_eq, hO_eq] at this
  cases h0 : w ⟨0, hn⟩ with
  | false =>
    have hC_rel : wordC (List.ofFn w) = 2 * wordC (List.ofFn (rotWord w)) := by
      rw [hlw, hlrot, h0, wordC, wordC_append]
      simp [wordO, wordC]
    have hx_eq : stdCyclePoint w = 2 * stdCyclePoint (rotWord w) := by
      apply hu.mul_left_cancel
      rw [hspec_w, hC_rel, ← hspec_rot]
      ring
    have hdvd : (2 : ℤ_[2]) ∣ stdCyclePoint w := ⟨stdCyclePoint (rotWord w), hx_eq⟩
    refine ⟨⟨fun _ => rfl, fun _ => hdvd⟩, ?_⟩
    unfold stdCollatzStep2
    simp only [hdvd, ↓reduceIte]
    exact divTwo2_eq_of_two_mul hx_eq.symm
  | true =>
    have h2le : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1
      simp only [cyclicGMWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have := hw ⟨0, hn⟩ h0
      simp only [zero_add, Nat.mod_self] at this
      rw [h0] at this; exact absurd this (by decide)
    have hr_head : ∃ r', r = false :: r' := by
      have hr_len : r.length = n - 1 := by
        have := congrArg List.length hlw
        simp only [List.length_ofFn, List.length_cons] at this
        omega
      cases hr : r with
      | nil => rw [hr] at hr_len; simp at hr_len; omega
      | cons b r' =>
        rw [hr] at hlw
        have hb : b = w ⟨1, by omega⟩ := by
          have h1 := congrArg (fun l => l[1]?) hlw
          simp only [List.getElem?_ofFn, show 1 < n by omega, ↓reduceDIte] at h1
          simpa using h1.symm
        simp only [cyclicGMWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hw1 := hw ⟨0, hn⟩ h0
        have hmod : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
        have hidx : (⟨(0 + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext hmod
        rw [hidx] at hw1
        exact ⟨r', by rw [hb, hw1]⟩
    have hC_odd : ¬ (2 : ℤ_[2]) ∣ wordC (List.ofFn w) := by
      rcases hr_head with ⟨r', hr'⟩
      rw [hlw, h0, hr']
      simp only [wordO, wordC]
      intro hdvd
      have h2r : (2 : ℤ_[2]) ∣ 2 * wordC r' := dvd_mul_right _ _
      have h3 : (2 : ℤ_[2]) ∣ (3 : ℤ_[2]) ^ (wordO r') := by
        have : (3 : ℤ_[2]) ^ (wordO r') = ((3 : ℤ_[2]) ^ (wordO r') + 2 * wordC r') - 2 * wordC r' := by ring
        rw [this]; exact dvd_sub hdvd h2r
      exact two_not_dvd_three_pow_padic (wordO r') h3
    have hx_odd : ¬ (2 : ℤ_[2]) ∣ stdCyclePoint w := by
      intro hdvd
      apply hC_odd
      rw [← hspec_w]
      exact dvd_mul_of_dvd_right hdvd u
    have hC_rel : 3 * wordC (List.ofFn w) + u = wordC (List.ofFn (rotWord w)) := by
      have hEw : wordE (List.ofFn w) = wordE r := by rw [hlw, h0]; rfl
      have hOw : wordO (List.ofFn w) = 1 + wordO r := by rw [hlw, h0]; rfl
      dsimp only [u]
      rw [hEw, hOw, hlw, hlrot, h0, wordC, wordC_append]
      simp only [wordO, wordC, pow_one, pow_add]
      ring
    have hx_eq : 3 * stdCyclePoint w + 1 = stdCyclePoint (rotWord w) := by
      apply hu.mul_left_cancel
      calc u * (3 * stdCyclePoint w + 1)
          = 3 * (u * stdCyclePoint w) + u := by ring
        _ = 3 * wordC (List.ofFn w) + u := by rw [hspec_w]
        _ = wordC (List.ofFn (rotWord w)) := hC_rel
        _ = u * stdCyclePoint (rotWord w) := hspec_rot.symm
    refine ⟨⟨fun hd => absurd hd hx_odd, fun h => absurd h (by decide)⟩, ?_⟩
    unfold stdCollatzStep2
    simp only [hx_odd, ↓reduceIte]
    exact hx_eq

private theorem stdCollatzStep2_iter_stdCyclePoint {n : ℕ} (hn : 1 ≤ n) {w : Fin n → Bool}
    (hw : w ∈ cyclicGMWords n) (k : ℕ) :
    (stdCollatzStep2^[k]) (stdCyclePoint w) = stdCyclePoint ((rotWord^[k]) w) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      (stdCollatzStep2_stdCyclePoint hn hw).2]
    exact ih (rotWord_mem_cyclic hw)

/-- **Exact `2`-Adic Standard Collatz Periodic-Point Count (`#Fix_{ℤ_[2]}(C^n) = lucas n`)**:
for every `n ≥ 1`, the standard Collatz map `stdCollatzStep2` on `ℤ_[2]` has finitely many
periodic points of period dividing `n`, and their exact cardinality is the `n`-th Lucas number
`lucas n` (`1, 3, 4, 7, 11, ...`) — in exact bijection with the cyclic Golden-Mean words! -/
theorem stdCollatzStep2_periodic_ncard {n : ℕ} (hn : 1 ≤ n) :
    (stdPeriodicPoints2 n).Finite ∧ (stdPeriodicPoints2 n).ncard = lucas n := by
  have himg : stdCyclePoint '' (cyclicGMWords n : Set (Fin n → Bool)) = stdPeriodicPoints2 n := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, stdPeriodicPoints2, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [stdCollatzStep2_iter_stdCyclePoint hn hw n, rotWord_iter_self]
    · intro hfix
      let w : Fin n → Bool := fun i => decide (¬ (2 : ℤ_[2]) ∣ (stdCollatzStep2^[i.val]) x)
      have hw : w ∈ cyclicGMWords n := by
        simp only [cyclicGMWords, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i htrue
        have hodd : ¬ (2 : ℤ_[2]) ∣ (stdCollatzStep2^[i.val]) x := of_decide_eq_true htrue
        have hstep_even : (2 : ℤ_[2]) ∣ stdCollatzStep2 ((stdCollatzStep2^[i.val]) x) := by
          set y := (stdCollatzStep2^[i.val]) x
          change (2 : ℤ_[2]) ∣ (if (2 : ℤ_[2]) ∣ y then divTwo2 y else 3 * y + 1)
          simp only [hodd, ↓reduceIte]
          exact two_dvd_three_mul_add_one_of_not_dvd hodd
        have hnext_eq : (stdCollatzStep2^[(i.val + 1) % n]) x =
            stdCollatzStep2 ((stdCollatzStep2^[i.val]) x) := by
          by_cases hlt : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt, Function.iterate_succ_apply']
          · have heqn : i.val + 1 = n := by omega
            rw [heqn, Nat.mod_self, Function.iterate_zero, id_eq]
            calc x = (stdCollatzStep2^[n]) x := hfix.symm
              _ = (stdCollatzStep2^[i.val + 1]) x := by rw [heqn]
              _ = stdCollatzStep2 ((stdCollatzStep2^[i.val]) x) := Function.iterate_succ_apply' _ _ _
        dsimp only [w]
        rw [hnext_eq]
        exact decide_eq_false (not_not.mpr hstep_even)
      refine ⟨w, hw, ?_⟩
      have haff := stdCollatzStep2_orbit_affine x n
      rw [hfix, orbitWord_eq_ofFn] at haff
      have hl : List.ofFn w =
          List.ofFn (fun i : Fin n => decide (¬ (2 : ℤ_[2]) ∣ (stdCollatzStep2^[i.val]) x)) := rfl
      rw [← hl] at haff
      have hspec := stdCyclePoint_spec hn hw
      have hu : IsUnit ((2 : ℤ_[2]) ^ (wordE (List.ofFn w)) - (3 : ℤ_[2]) ^ (wordO (List.ofFn w))) :=
        isUnit_two_pow_sub_three_pow (wordE_pos_of_cyclic hn hw)
      apply hu.mul_left_cancel
      rw [hspec]
      linear_combination -haff
  have hinj : Set.InjOn stdCyclePoint (cyclicGMWords n : Set (Fin n → Bool)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hw₁' : w₁ ∈ cyclicGMWords n := hw₁
    have hw₂' : w₂ ∈ cyclicGMWords n := hw₂
    funext i
    have hiter : (stdCollatzStep2^[i.val]) (stdCyclePoint w₁) =
        (stdCollatzStep2^[i.val]) (stdCyclePoint w₂) := by rw [heq]
    rw [stdCollatzStep2_iter_stdCyclePoint hn hw₁' i.val,
      stdCollatzStep2_iter_stdCyclePoint hn hw₂' i.val] at hiter
    have hrot1 : (rotWord^[i.val]) w₁ ∈ cyclicGMWords n := by
      have hgen : ∀ k, (rotWord^[k]) w₁ ∈ cyclicGMWords n := by
        intro k; induction k with
        | zero => exact hw₁'
        | succ k ih => rw [Function.iterate_succ_apply']; exact rotWord_mem_cyclic ih
      exact hgen i.val
    have hrot2 : (rotWord^[i.val]) w₂ ∈ cyclicGMWords n := by
      have hgen : ∀ k, (rotWord^[k]) w₂ ∈ cyclicGMWords n := by
        intro k; induction k with
        | zero => exact hw₂'
        | succ k ih => rw [Function.iterate_succ_apply']; exact rotWord_mem_cyclic ih
      exact hgen i.val
    have hiff1 := (stdCollatzStep2_stdCyclePoint hn hrot1).1
    have hiff2 := (stdCollatzStep2_stdCyclePoint hn hrot2).1
    rw [hiter] at hiff1
    have heqv : (rotWord^[i.val]) w₁ ⟨0, hn⟩ = false ↔ (rotWord^[i.val]) w₂ ⟨0, hn⟩ = false :=
      hiff1.symm.trans hiff2
    rw [rotWord_iter_apply, rotWord_iter_apply] at heqv
    have hidx : (⟨(0 + i.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
      ext; simp [Nat.mod_eq_of_lt i.isLt]
    rw [hidx] at heqv
    cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp [h1, h2] at heqv ⊢
  rw [← himg]
  refine ⟨(cyclicGMWords n).finite_toSet.image stdCyclePoint, ?_⟩
  rw [← Finset.coe_image, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, cyclicGMWords_card hn]

private theorem minimalPeriod_dvd_of_fixed_std {n d : ℕ} {x : ℤ_[2]}
    (hmin : IsMinimalPeriod stdCollatzStep2 d x) (hfix : (stdCollatzStep2^[n]) x = x) : d ∣ n := by
  rcases hmin with ⟨hd_pos, hd_fix, hd_least⟩
  have hmul_fix : ∀ q : ℕ, (stdCollatzStep2^[q * d]) x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hd_fix, ih]
  have hrem_fix : (stdCollatzStep2^[n % d]) x = x := by
    have hdiv : n % d + (n / d) * d = n := by
      have := Nat.div_add_mod n d; rw [mul_comm] at this; omega
    calc (stdCollatzStep2^[n % d]) x
        = (stdCollatzStep2^[n % d]) ((stdCollatzStep2^[(n / d) * d]) x) := by rw [hmul_fix]
      _ = (stdCollatzStep2^[n % d + (n / d) * d]) x := (Function.iterate_add_apply _ _ _ _).symm
      _ = (stdCollatzStep2^[n]) x := by rw [hdiv]
      _ = x := hfix
  by_contra hndvd
  have hmod_pos : 0 < n % d := Nat.pos_of_ne_zero fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
  exact hd_least (n % d) hmod_pos (Nat.mod_lt n hd_pos) hrem_fix

/-- **Exact Golden-Mean Möbius Primitive-Orbit Formula for Standard Collatz on `ℤ_[2]`**:
for every `n ≥ 1`, `#PrimFix_{ℤ_[2]}(C^n) = ∑ d ∣ n, μ(n / d) * lucas d`! -/
theorem stdCollatzStep2_minimalPeriod_ncard_moebius {n : ℕ} (hn : 1 ≤ n) :
    ((stdPrimitivePeriodicPoints2 n).ncard : ℤ) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) * (lucas d : ℤ) := by
  have hsum_nat : ∀ m : ℕ, 0 < m →
      ∑ d ∈ m.divisors, (stdPrimitivePeriodicPoints2 d).ncard = lucas m := by
    intro m hm
    have hpart : stdPeriodicPoints2 m = ⋃ d ∈ m.divisors, stdPrimitivePeriodicPoints2 d := by
      ext x
      simp only [stdPeriodicPoints2, Set.mem_iUnion, stdPrimitivePeriodicPoints2, Set.mem_ofPred_eq]
      constructor
      · intro hfix
        have hex : ∃ d : ℕ, 0 < d ∧ (stdCollatzStep2^[d]) x = x := ⟨m, hm, hfix⟩
        let d := Nat.find hex
        have ⟨hd_pos, hd_fix⟩ := Nat.find_spec hex
        have hmin : IsMinimalPeriod stdCollatzStep2 d x :=
          ⟨hd_pos, hd_fix, fun j hj0 hjd hjfix => Nat.find_min hex hjd ⟨hj0, hjfix⟩⟩
        exact ⟨d, Nat.mem_divisors.mpr ⟨minimalPeriod_dvd_of_fixed_std hmin hfix, hm.ne'⟩, hmin⟩
      · rintro ⟨d, hd_mem, hmin⟩
        rcases (Nat.mem_divisors.mp hd_mem).1 with ⟨q, rfl⟩
        have hmul : ∀ k : ℕ, (stdCollatzStep2^[k * d]) x = x := by
          intro k
          induction k with
          | zero => simp
          | succ k ih => rw [Nat.succ_mul, Function.iterate_add_apply, hmin.2.1, ih]
        rw [mul_comm]; exact hmul q
    have hdisj : Set.PairwiseDisjoint (m.divisors : Set ℕ) stdPrimitivePeriodicPoints2 := by
      intro d₁ _ d₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x h1 h2
      exact hne (Nat.dvd_antisymm
        (minimalPeriod_dvd_of_fixed_std h1 h2.2.1)
        (minimalPeriod_dvd_of_fixed_std h2 h1.2.1))
    have hfin : ∀ d ∈ m.divisors, (stdPrimitivePeriodicPoints2 d).Finite := by
      intro d hd
      have hdp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm
      exact (stdCollatzStep2_periodic_ncard hdp).1.subset fun x hx => hx.2.1
    have hncard_union : ∀ s : Finset ℕ,
        (∀ d ∈ s, (stdPrimitivePeriodicPoints2 d).Finite) →
        Set.PairwiseDisjoint (s : Set ℕ) stdPrimitivePeriodicPoints2 →
        (⋃ d ∈ s, stdPrimitivePeriodicPoints2 d).ncard =
          ∑ d ∈ s, (stdPrimitivePeriodicPoints2 d).ncard := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | insert a s ha ih =>
        intro hf hd
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        have hfa := hf a (Finset.mem_insert_self a s)
        have hfs : ∀ d ∈ s, (stdPrimitivePeriodicPoints2 d).Finite :=
          fun d hds => hf d (Finset.mem_insert_of_mem hds)
        have hds : Set.PairwiseDisjoint (s : Set ℕ) stdPrimitivePeriodicPoints2 :=
          hd.subset fun d h => Finset.mem_insert_of_mem h
        have hdisj_a : Disjoint (stdPrimitivePeriodicPoints2 a)
            (⋃ d ∈ s, stdPrimitivePeriodicPoints2 d) := by
          rw [Set.disjoint_iUnion_right]
          intro d; rw [Set.disjoint_iUnion_right]; intro hdm
          exact hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hdm)
            (fun h => ha (h ▸ hdm))
        have hfin_u : (⋃ d ∈ s, stdPrimitivePeriodicPoints2 d).Finite :=
          s.finite_toSet.biUnion fun d hdm => hfs d hdm
        rw [Set.ncard_union_eq hdisj_a hfa hfin_u, ih hfs hds]
    rw [← hncard_union m.divisors hfin hdisj, ← hpart]
    exact (stdCollatzStep2_periodic_ncard hm).2
  have hsum : ∀ m > 0, ∑ d ∈ m.divisors, ((stdPrimitivePeriodicPoints2 d).ncard : ℤ) = (lucas m : ℤ) := by
    intro m hm; exact_mod_cast hsum_nat m hm
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun d => ((stdPrimitivePeriodicPoints2 d).ncard : ℤ))
    (g := fun d => (lucas d : ℤ))).mp hsum n hn
  simp only [Int.cast_id] at hinv
  rw [← hinv, Nat.sum_divisorsAntidiagonal (f := fun a b => ArithmeticFunction.moebius a * (lucas b : ℤ))]
  refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, by omega⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := (Nat.mem_divisors.mp hd₁).1
    have h2 := (Nat.mem_divisors.mp hd₂).1
    have := congrArg (fun t => n / t) heq
    rwa [Nat.div_div_self h1 (by omega), Nat.div_div_self h2 (by omega)] at this
  · intro b hb
    have hbd := (Nat.mem_divisors.mp hb).1
    exact ⟨n / b, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hbd, by omega⟩,
      Nat.div_div_self hbd (by omega)⟩
  · intro d hd
    have hdd := (Nat.mem_divisors.mp hd).1
    rw [Nat.div_div_self hdd (by omega)]

/-! ### 4B. Exact Artin–Mazur Dynamical Zeta Functions in `PowerSeries ℚ` -/

/-- Formal periodic-point generating series `F_c(z) = ∑_{n ≥ 1} c(n) z^n ∈ ℚ⟦z⟧`. -/
def fixCountSeries (c : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else c n

private theorem ps_coeff_X_mul (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * f) =
      if n = 0 then 0 else PowerSeries.coeff (n - 1) f := by
  rw [PowerSeries.coeff_mul]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_X]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Finset.sum_eq_single (1, m)]
    · simp [PowerSeries.coeff_X]
    · intro p hp hne
      have hsum : p.1 + p.2 = m + 1 := Finset.mem_antidiagonal.mp hp
      have hp1 : p.1 ≠ 1 := by
        intro h1; apply hne; ext
        · exact h1
        · omega
      simp [PowerSeries.coeff_X, hp1]
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr (by omega : 1 + m = m + 1)) h

private theorem ps_coeff_X_pow_mul (k : ℕ) (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ k * f) =
      if n < k then 0 else PowerSeries.coeff (n - k) f := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ps_coeff_X_mul]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ih]
      split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · have hsub : m + 1 - (k + 1) = m - k := by omega
        rw [hsub]

/-- **Algebraic Master Artin–Mazur Logarithmic-Derivative Lemma in `ℚ⟦z⟧`**:
If `Q * ζ = 1` (so `ζ = Q⁻¹`) and `Q * F = -X * derivative Q`, then `ζ` satisfies the exact
Artin–Mazur differential equation `X * derivative ζ = ζ * F`! -/
theorem artinMazur_logDeriv_of_inv {Q ζ F : PowerSeries ℚ}
    (hinv : Q * ζ = 1)
    (hQF : Q * F = -(PowerSeries.X * PowerSeries.derivative Q)) :
    PowerSeries.X * PowerSeries.derivative ζ = ζ * F := by
  have hderiv : PowerSeries.derivative (Q * ζ) = 0 := by
    rw [hinv, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hderiv
  have hQ_eq : Q * (PowerSeries.X * PowerSeries.derivative ζ) = Q * (ζ * F) := by
    calc Q * (PowerSeries.X * PowerSeries.derivative ζ)
        = PowerSeries.X * (Q * PowerSeries.derivative ζ) := by ring
      _ = PowerSeries.X * (-(ζ * PowerSeries.derivative Q)) := by
          have : Q * PowerSeries.derivative ζ = -(ζ * PowerSeries.derivative Q) := by
            linear_combination hderiv
          rw [this]
      _ = ζ * (-(PowerSeries.X * PowerSeries.derivative Q)) := by ring
      _ = ζ * (Q * F) := by rw [← hQF]
      _ = Q * (ζ * F) := by ring
  calc PowerSeries.X * PowerSeries.derivative ζ
      = (ζ * Q) * (PowerSeries.X * PowerSeries.derivative ζ) := by
        rw [mul_comm ζ Q, hinv, one_mul]
    _ = ζ * (Q * (PowerSeries.X * PowerSeries.derivative ζ)) := by ring
    _ = ζ * (Q * (ζ * F)) := by rw [hQ_eq]
    _ = (ζ * Q) * (ζ * F) := by ring
    _ = ζ * F := by rw [mul_comm ζ Q, hinv, one_mul]

/-- Explicit geometric dynamical zeta series `ζ_r(z) = (1 - r z)⁻¹ = ∑ r^n z^n ∈ ℚ⟦z⟧`. -/
def zetaGeom (r : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => r ^ n

theorem zetaGeom_inv (r : ℚ) :
    (1 - PowerSeries.C r * PowerSeries.X) * zetaGeom r = 1 := by
  apply PowerSeries.ext; intro n
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, ps_coeff_X_mul,
    PowerSeries.coeff_one]
  cases n with
  | zero => simp [zetaGeom]
  | succ m => simp [zetaGeom, pow_succ']

theorem artinMazur_zeta_geom (r : ℚ) :
    PowerSeries.X * PowerSeries.derivative (zetaGeom r) =
      zetaGeom r * fixCountSeries (fun n => r ^ n) := by
  apply artinMazur_logDeriv_of_inv (zetaGeom_inv r)
  have hder : PowerSeries.derivative (1 - PowerSeries.C r * PowerSeries.X : PowerSeries ℚ) =
      -PowerSeries.C r := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, PowerSeries.derivative_X,
      PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero, zero_sub]
  rw [hder]
  apply PowerSeries.ext; intro n
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, ps_coeff_X_mul]
  have hrhs : -(PowerSeries.X * -PowerSeries.C r) = PowerSeries.C r * PowerSeries.X := by ring
  rw [hrhs, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  rcases n with _ | _ | m
  · simp [fixCountSeries]
  · simp [fixCountSeries]
  · simp [fixCountSeries, pow_succ']

/-- **Exact Artin–Mazur Zeta Theorem for Compressed Collatz `compStep2` on `ℤ_[2]`**:
`ζ_T(z) = (1 - 2 z)⁻¹` satisfies `z · ζ_T'(z) = ζ_T(z) · ∑_{n ≥ 1} #Fix_{ℤ_[2]}(T^n) z^n`! -/
theorem artinMazur_zeta_comp2 :
    (1 - PowerSeries.C 2 * PowerSeries.X) * zetaGeom 2 = 1 ∧
    PowerSeries.X * PowerSeries.derivative (zetaGeom 2) =
      zetaGeom 2 * fixCountSeries (fun n => ((periodicPoints2 n).ncard : ℚ)) := by
  refine ⟨zetaGeom_inv 2, ?_⟩
  have hser : fixCountSeries (fun n => ((periodicPoints2 n).ncard : ℚ)) =
      fixCountSeries (fun n => (2 : ℚ) ^ n) := by
    apply PowerSeries.ext; intro n
    simp only [fixCountSeries, PowerSeries.coeff_mk]
    split_ifs with h0
    · rfl
    · rw [(compStep2_periodic_ncard (Nat.pos_of_ne_zero h0)).2]; norm_cast
  rw [hser]
  exact artinMazur_zeta_geom 2

/-- **Exact Artin–Mazur Zeta Theorem for `p`-Adic Matthews–Watts Maps on `ℤ_[p]`**:
`ζ_M(z) = (1 - p z)⁻¹` satisfies `z · ζ_M'(z) = ζ_M(z) · ∑_{n ≥ 1} #Fix_{ℤ_[p]}(M^n) z^n`! -/
theorem artinMazur_zeta_mw {p : ℕ} [Fact (Nat.Prime p)] (M : MatthewsWattsMap)
    (hdp : M.d = p) (hcop : M.IsCoprime) :
    (1 - PowerSeries.C (p : ℚ) * PowerSeries.X) * zetaGeom (p : ℚ) = 1 ∧
    PowerSeries.X * PowerSeries.derivative (zetaGeom (p : ℚ)) =
      zetaGeom (p : ℚ) * fixCountSeries (fun n => ((mwPeriodicPoints M hdp n).ncard : ℚ)) := by
  refine ⟨zetaGeom_inv (p : ℚ), ?_⟩
  have hser : fixCountSeries (fun n => ((mwPeriodicPoints M hdp n).ncard : ℚ)) =
      fixCountSeries (fun n => (p : ℚ) ^ n) := by
    apply PowerSeries.ext; intro n
    simp only [fixCountSeries, PowerSeries.coeff_mk]
    split_ifs with h0
    · rfl
    · rw [(mwPadic_periodic_ncard M hdp hcop (Nat.pos_of_ne_zero h0)).2]; norm_cast
  rw [hser]
  exact artinMazur_zeta_geom (p : ℚ)

/-- Explicit Golden-Mean / Fibonacci dynamical zeta series
`ζ_C(z) = (1 - z - z^2)⁻¹ = ∑_{n ≥ 0} F_{n+1} z^n ∈ ℚ⟦z⟧`! -/
def zetaStd2 : PowerSeries ℚ :=
  PowerSeries.mk fun n => (Nat.fib (n + 1) : ℚ)

/-- **Exact Artin–Mazur Zeta Theorem for Standard Collatz `stdCollatzStep2` on `ℤ_[2]`**:
`ζ_C(z) = (1 - z - z^2)⁻¹ = ∑ F_{n+1} z^n` satisfies the exact Artin–Mazur logarithmic-derivative
identity `z · ζ_C'(z) = ζ_C(z) · ∑_{n ≥ 1} #Fix_{ℤ_[2]}(C^n) z^n` (with `#Fix = lucas n`)! -/
theorem artinMazur_zeta_std2 :
    (1 - PowerSeries.X - PowerSeries.X ^ 2) * zetaStd2 = 1 ∧
    PowerSeries.X * PowerSeries.derivative zetaStd2 =
      zetaStd2 * fixCountSeries (fun n => ((stdPeriodicPoints2 n).ncard : ℚ)) := by
  have hinv : (1 - PowerSeries.X - PowerSeries.X ^ 2) * zetaStd2 = 1 := by
    apply PowerSeries.ext; intro n
    rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, ps_coeff_X_mul, ps_coeff_X_pow_mul 2,
      PowerSeries.coeff_one]
    rcases n with _ | _ | m
    · simp [zetaStd2, Nat.fib]
    · simp [zetaStd2, Nat.fib]
    · simp only [zetaStd2, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte,
        show ¬ (m + 2 < 2) by omega]
      have hfib : Nat.fib (m + 3) = Nat.fib (m + 2) + Nat.fib (m + 1) := by
        rw [Nat.fib_add_two]; ring
      have hq : (Nat.fib (m + 3) : ℚ) = (Nat.fib (m + 2) : ℚ) + (Nat.fib (m + 1) : ℚ) := by
        exact_mod_cast hfib
      have h1 : m + 1 + 1 + 1 = m + 3 := by omega
      have h2 : m + 1 + 1 - 1 + 1 = m + 2 := by omega
      have h3 : m + 1 + 1 - 2 + 1 = m + 1 := by omega
      rw [h1, h2, h3]
      linarith only [hq]
  refine ⟨hinv, ?_⟩
  have hser : fixCountSeries (fun n => ((stdPeriodicPoints2 n).ncard : ℚ)) =
      fixCountSeries (fun n => (lucas n : ℚ)) := by
    apply PowerSeries.ext; intro n
    simp only [fixCountSeries, PowerSeries.coeff_mk]
    split_ifs with h0
    · rfl
    · rw [(stdCollatzStep2_periodic_ncard (Nat.pos_of_ne_zero h0)).2]
  rw [hser]
  apply artinMazur_logDeriv_of_inv hinv
  have hder : PowerSeries.derivative (1 - PowerSeries.X - PowerSeries.X ^ 2 : PowerSeries ℚ) =
      -(1 + PowerSeries.C 2 * PowerSeries.X) := by
    rw [map_sub, map_sub, Derivation.map_one_eq_zero, PowerSeries.derivative_X,
      PowerSeries.derivative_pow, PowerSeries.derivative_X]
    simp only [Nat.cast_ofNat, mul_one]
    have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := rfl
    rw [h2]; ring
  rw [hder]
  apply PowerSeries.ext; intro n
  rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, ps_coeff_X_mul, ps_coeff_X_pow_mul 2]
  have hrhs : -(PowerSeries.X * -(1 + PowerSeries.C 2 * PowerSeries.X) : PowerSeries ℚ) =
      PowerSeries.X + PowerSeries.C 2 * PowerSeries.X ^ 2 := by ring
  rw [hrhs, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  have hX2 : PowerSeries.coeff n (PowerSeries.X ^ 2 : PowerSeries ℚ) = if n = 2 then 1 else 0 := by
    have := ps_coeff_X_pow_mul 2 (1 : PowerSeries ℚ) n
    rw [mul_one, PowerSeries.coeff_one] at this
    rw [this]
    by_cases h2 : n = 2
    · subst h2; simp
    · by_cases hlt : n < 2
      · simp [h2, hlt]
      · have hne : n - 2 ≠ 0 := by omega
        simp [h2, hlt, hne]
  rw [hX2]
  rcases n with _ | _ | _ | m
  · simp [fixCountSeries]
  · simp [fixCountSeries, lucas]
  · simp [fixCountSeries, lucas]; norm_num
  · simp only [fixCountSeries, PowerSeries.coeff_mk, show m + 3 ≠ 0 by omega,
      show m + 3 - 1 ≠ 0 by omega, show m + 3 - 2 ≠ 0 by omega, show ¬ (m + 3 < 2) by omega,
      show m + 3 ≠ 1 by omega, show m + 3 ≠ 2 by omega, ↓reduceIte, mul_zero, add_zero]
    have hrec : lucas (m + 3) = lucas (m + 2) + lucas (m + 1) := by
      rw [show m + 3 = (m + 1) + 2 by omega, lucas]
    have hq : (lucas (m + 3) : ℚ) = (lucas (m + 2) : ℚ) + (lucas (m + 1) : ℚ) := by
      exact_mod_cast hrec
    have hm1 : m + 3 - 1 = m + 2 := by omega
    have hm2 : m + 3 - 2 = m + 1 := by omega
    rw [hm1, hm2]
    linarith only [hq]

/-! ### 4C. Exact Collatz No-Nontrivial-Cycle ↔ Dynamical Zeta Rigidity on `ℕ^+` -/

/-- Set of positive integers fixed by `compIter k`. -/
def posCompFixed (k : ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ compIter k n = n}

/-- Set of positive integers fixed by `collatzIter k`. -/
def posCollatzFixed (k : ℕ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ collatzIter k n = n}

/-- Trivial-cycle Artin–Mazur zeta series `(1 - z^2)⁻¹` for `compStep` on `ℕ^+`. -/
def zetaPosCompTriv : PowerSeries ℚ :=
  PowerSeries.mk fun n => if Even n then 1 else 0

/-- Trivial-cycle Artin–Mazur zeta series `(1 - z^3)⁻¹` for `collatzStep` on `ℕ^+`. -/
def zetaPosCollatzTriv : PowerSeries ℚ :=
  PowerSeries.mk fun n => if 3 ∣ n then 1 else 0

private theorem compIter_one_two (k : ℕ) :
    compIter k 1 = (if Even k then 1 else 2) ∧ compIter k 2 = (if Even k then 2 else 1) := by
  induction k with
  | zero => simp [compIter]
  | succ k ih =>
    have h1 : compStep 1 = 2 := by decide
    have h2 : compStep 2 = 1 := by decide
    have hsucc : ∀ n, compIter (k + 1) n = compStep (compIter k n) := fun n => by
      simp [compIter, Function.iterate_succ_apply']
    rw [hsucc 1, hsucc 2, ih.1, ih.2]
    by_cases hk : Even k
    · have hnot : ¬ Even (k + 1) := by rcases hk with ⟨m, rfl⟩; intro ⟨r, hr⟩; omega
      simp [hk, hnot, h1, h2]
    · have hev : Even (k + 1) := by
        rcases Nat.even_or_odd k with h | ⟨m, rfl⟩
        · exact absurd h hk
        · exact ⟨m + 1, by omega⟩
      simp [hk, hev, h1, h2]

private theorem collatzIter_one_two_four (k : ℕ) :
    collatzIter k 1 = (match k % 3 with | 0 => 1 | 1 => 4 | _ => 2) ∧
    collatzIter k 4 = (match k % 3 with | 0 => 4 | 1 => 2 | _ => 1) ∧
    collatzIter k 2 = (match k % 3 with | 0 => 2 | 1 => 1 | _ => 4) := by
  induction k with
  | zero => simp [collatzIter]
  | succ k ih =>
    have h1 : collatzStep 1 = 4 := by decide
    have h4 : collatzStep 4 = 2 := by decide
    have h2 : collatzStep 2 = 1 := by decide
    have hsucc : ∀ n, collatzIter (k + 1) n = collatzStep (collatzIter k n) := fun n => by
      simp [collatzIter, Function.iterate_succ_apply']
    rw [hsucc 1, hsucc 4, hsucc 2, ih.1, ih.2.1, ih.2.2]
    have hmod_cases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod_cases with hm | hm | hm
    · have hm' : (k + 1) % 3 = 1 := by omega
      simp [hm, hm', h1, h4, h2]
    · have hm' : (k + 1) % 3 = 2 := by omega
      simp [hm, hm', h1, h4, h2]
    · have hm' : (k + 1) % 3 = 0 := by omega
      simp [hm, hm', h1, h4, h2]

theorem zetaPosCompTriv_spec :
    (1 - PowerSeries.X ^ 2) * zetaPosCompTriv = 1 ∧
    PowerSeries.X * PowerSeries.derivative zetaPosCompTriv =
      zetaPosCompTriv * fixCountSeries (fun k => if Even k then (2 : ℚ) else 0) := by
  have hinv : (1 - PowerSeries.X ^ 2) * zetaPosCompTriv = 1 := by
    apply PowerSeries.ext; intro n
    rw [sub_mul, one_mul, map_sub, ps_coeff_X_pow_mul 2, PowerSeries.coeff_one]
    rcases n with _ | _ | m
    · simp [zetaPosCompTriv]
    · simp [zetaPosCompTriv]
    · simp only [zetaPosCompTriv, PowerSeries.coeff_mk, show ¬ (m + 2 < 2) by omega,
        show m + 2 ≠ 0 by omega, ↓reduceIte]
      have hev : Even (m + 2) ↔ Even m := by
        constructor
        · rintro ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
        · rintro ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
      by_cases hm : Even m <;> simp [hm, hev.mpr, hev]
  refine ⟨hinv, ?_⟩
  apply artinMazur_logDeriv_of_inv hinv
  have hder : PowerSeries.derivative (1 - PowerSeries.X ^ 2 : PowerSeries ℚ) =
      -(PowerSeries.C 2 * PowerSeries.X) := by
    rw [map_sub, Derivation.map_one_eq_zero, PowerSeries.derivative_pow, PowerSeries.derivative_X]
    simp only [Nat.cast_ofNat, mul_one]
    have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := rfl
    rw [h2]; ring
  rw [hder]
  apply PowerSeries.ext; intro n
  rw [sub_mul, one_mul, map_sub, ps_coeff_X_pow_mul 2]
  have hrhs : -(PowerSeries.X * -(PowerSeries.C 2 * PowerSeries.X) : PowerSeries ℚ) =
      PowerSeries.C 2 * PowerSeries.X ^ 2 := by ring
  rw [hrhs, PowerSeries.coeff_C_mul]
  have hX2 : PowerSeries.coeff n (PowerSeries.X ^ 2 : PowerSeries ℚ) = if n = 2 then 1 else 0 := by
    have := ps_coeff_X_pow_mul 2 (1 : PowerSeries ℚ) n
    rw [mul_one, PowerSeries.coeff_one] at this; rw [this]
    by_cases h2 : n = 2
    · subst h2; simp
    · by_cases hlt : n < 2
      · simp [h2, hlt]
      · simp [h2, hlt, show n - 2 ≠ 0 by omega]
  rw [hX2]
  rcases n with _ | _ | _ | m
  · simp [fixCountSeries]
  · simp [fixCountSeries]
  · simp [fixCountSeries]
  · simp only [fixCountSeries, PowerSeries.coeff_mk, show m + 3 ≠ 0 by omega,
      show ¬ (m + 3 < 2) by omega, show m + 3 - 2 ≠ 0 by omega, show m + 3 ≠ 2 by omega,
      ↓reduceIte, mul_zero]
    have hev : Even (m + 3) ↔ Even (m + 1) := by
      constructor
      · rintro ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
      · rintro ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
    have hm1 : m + 3 - 2 = m + 1 := by omega
    rw [hm1]
    by_cases hm : Even (m + 1) <;> simp [hm, hev]

theorem zetaPosCollatzTriv_spec :
    (1 - PowerSeries.X ^ 3) * zetaPosCollatzTriv = 1 ∧
    PowerSeries.X * PowerSeries.derivative zetaPosCollatzTriv =
      zetaPosCollatzTriv * fixCountSeries (fun k => if 3 ∣ k then (3 : ℚ) else 0) := by
  have hinv : (1 - PowerSeries.X ^ 3) * zetaPosCollatzTriv = 1 := by
    apply PowerSeries.ext; intro n
    rw [sub_mul, one_mul, map_sub, ps_coeff_X_pow_mul 3, PowerSeries.coeff_one]
    rcases n with _ | _ | _ | m
    · simp [zetaPosCollatzTriv]
    · simp [zetaPosCollatzTriv]
    · simp [zetaPosCollatzTriv]
    · simp only [zetaPosCollatzTriv, PowerSeries.coeff_mk, show ¬ (m + 3 < 3) by omega,
        show m + 3 ≠ 0 by omega, ↓reduceIte]
      have h3 : 3 ∣ (m + 3) ↔ 3 ∣ m := by omega
      by_cases hm : 3 ∣ m <;> simp [hm, h3]
  refine ⟨hinv, ?_⟩
  apply artinMazur_logDeriv_of_inv hinv
  have hder : PowerSeries.derivative (1 - PowerSeries.X ^ 3 : PowerSeries ℚ) =
      -(PowerSeries.C 3 * PowerSeries.X ^ 2) := by
    rw [map_sub, Derivation.map_one_eq_zero, PowerSeries.derivative_pow, PowerSeries.derivative_X]
    simp only [Nat.cast_ofNat, mul_one]
    have h3 : (3 : PowerSeries ℚ) = PowerSeries.C 3 := rfl
    rw [h3]; ring
  rw [hder]
  apply PowerSeries.ext; intro n
  rw [sub_mul, one_mul, map_sub, ps_coeff_X_pow_mul 3]
  have hrhs : -(PowerSeries.X * -(PowerSeries.C 3 * PowerSeries.X ^ 2) : PowerSeries ℚ) =
      PowerSeries.C 3 * PowerSeries.X ^ 3 := by ring
  rw [hrhs, PowerSeries.coeff_C_mul]
  have hX3 : PowerSeries.coeff n (PowerSeries.X ^ 3 : PowerSeries ℚ) = if n = 3 then 1 else 0 := by
    have := ps_coeff_X_pow_mul 3 (1 : PowerSeries ℚ) n
    rw [mul_one, PowerSeries.coeff_one] at this; rw [this]
    by_cases h3 : n = 3
    · subst h3; simp
    · by_cases hlt : n < 3
      · simp [h3, hlt]
      · simp [h3, hlt, show n - 3 ≠ 0 by omega]
  rw [hX3]
  rcases n with _ | _ | _ | _ | m
  · simp [fixCountSeries]
  · simp [fixCountSeries]
  · simp [fixCountSeries]
  · simp [fixCountSeries]
  · simp only [fixCountSeries, PowerSeries.coeff_mk, show m + 4 ≠ 0 by omega,
      show ¬ (m + 4 < 3) by omega, show m + 4 - 3 ≠ 0 by omega, show m + 4 ≠ 3 by omega,
      ↓reduceIte, mul_zero]
    have h3 : 3 ∣ (m + 4) ↔ 3 ∣ (m + 1) := by omega
    have hm1 : m + 4 - 3 = m + 1 := by omega
    rw [hm1]
    by_cases hm : 3 ∣ (m + 1) <;> simp [hm, h3]

/-- **No-Nontrivial-Cycle ↔ Dynamical Zeta Rigidity for Compressed Collatz `compIter` on `ℕ^+`**:
Absence of nontrivial positive cycles is EQUIVALENT to exact fixed-point set rigidity
`posCompFixed k = if Even k then {1, 2} else ∅` AND EQUIVALENT to exact cardinality rigidity
`(posCompFixed k).ncard = if Even k then 2 else 0` (yielding exact Artin–Mazur zeta `(1 - z^2)⁻¹`)! -/
theorem no_nontrivial_pos_compCycle_iff_zeta :
    ((∀ n : ℕ, 0 < n → ∀ k : ℕ, 0 < k → compIter k n = n → n = 1 ∨ n = 2) ↔
     (∀ k : ℕ, 0 < k → posCompFixed k = if Even k then ({1, 2} : Set ℕ) else ∅)) ∧
    ((∀ n : ℕ, 0 < n → ∀ k : ℕ, 0 < k → compIter k n = n → n = 1 ∨ n = 2) ↔
     (∀ k : ℕ, 0 < k → (posCompFixed k).Finite ∧ (posCompFixed k).ncard = if Even k then 2 else 0)) ∧
    ((∀ n : ℕ, 0 < n → ∀ k : ℕ, 0 < k → compIter k n = n → n = 1 ∨ n = 2) →
      PowerSeries.X * PowerSeries.derivative zetaPosCompTriv =
        zetaPosCompTriv * fixCountSeries (fun k => ((posCompFixed k).ncard : ℚ))) := by
  have h12 : ∀ k : ℕ, Even k → ({1, 2} : Set ℕ) ⊆ posCompFixed k := by
    intro k hk n hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl
    · exact ⟨by norm_num, by rw [(compIter_one_two k).1]; simp [hk]⟩
    · exact ⟨by norm_num, by rw [(compIter_one_two k).2]; simp [hk]⟩
  have h12_card : ({1, 2} : Set ℕ).ncard = 2 := by
    rw [Set.ncard_pair (by norm_num : (1 : ℕ) ≠ 2)]
  have heqv1 : (∀ n : ℕ, 0 < n → ∀ k : ℕ, 0 < k → compIter k n = n → n = 1 ∨ n = 2) ↔
      (∀ k : ℕ, 0 < k → posCompFixed k = if Even k then ({1, 2} : Set ℕ) else ∅) := by
    constructor
    · intro hno k hk
      split_ifs with hev
      · ext n
        simp only [posCompFixed, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hnpos, hfix⟩; exact hno n hnpos k hk hfix
        · intro h; exact h12 k hev h
      · ext n
        simp only [posCompFixed, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hnpos, hfix⟩
        rcases hno n hnpos k hk hfix with rfl | rfl
        · rw [(compIter_one_two k).1] at hfix; simp [hev] at hfix
        · rw [(compIter_one_two k).2] at hfix; simp [hev] at hfix
    · intro hset n hnpos k hk hfix
      have hmem : n ∈ posCompFixed k := ⟨hnpos, hfix⟩
      rw [hset k hk] at hmem
      split_ifs at hmem with hev
      · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
      · exact False.elim hmem
  have heqv2 : (∀ n : ℕ, 0 < n → ∀ k : ℕ, 0 < k → compIter k n = n → n = 1 ∨ n = 2) ↔
      (∀ k : ℕ, 0 < k → (posCompFixed k).Finite ∧ (posCompFixed k).ncard = if Even k then 2 else 0) := by
    constructor
    · intro hno k hk
      rw [heqv1.mp hno k hk]
      split_ifs with hev
      · exact ⟨Set.toFinite _, h12_card⟩
      · exact ⟨Set.finite_empty, Set.ncard_empty _⟩
    · intro hcard n hnpos k hk hfix
      have hmem : n ∈ posCompFixed k := ⟨hnpos, hfix⟩
      rcases hcard k hk with ⟨hfin, hnc⟩
      by_cases hev : Even k
      · simp only [hev, ↓reduceIte] at hnc
        have heqset : ({1, 2} : Set ℕ) = posCompFixed k :=
          Set.eq_of_subset_of_ncard_le (h12 k hev) (by rw [hnc, h12_card]) hfin
        rw [← heqset] at hmem
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
      · simp only [hev, ↓reduceIte] at hnc
        have hemp : posCompFixed k = ∅ := (Set.ncard_eq_zero hfin).mp hnc
        rw [hemp] at hmem
        exact False.elim hmem
  refine ⟨heqv1, heqv2, ?_⟩
  intro hno
  have hser : fixCountSeries (fun k => ((posCompFixed k).ncard : ℚ)) =
      fixCountSeries (fun k => if Even k then (2 : ℚ) else 0) := by
    apply PowerSeries.ext; intro k
    simp only [fixCountSeries, PowerSeries.coeff_mk]
    by_cases h0 : k = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rw [(heqv2.mp hno k (Nat.pos_of_ne_zero h0)).2]
      split_ifs <;> norm_num
  rw [hser]
  exact zetaPosCompTriv_spec.2

/-- **No-Nontrivial-Cycle ↔ Dynamical Zeta Rigidity for Standard Collatz `collatzIter` on `ℕ^+`**:
Absence of nontrivial positive cycles is EQUIVALENT to exact fixed-point set rigidity
`posCollatzFixed k = if 3 ∣ k then {1, 2, 4} else ∅` AND EQUIVALENT to exact cardinality rigidity
`(posCollatzFixed k).ncard = if 3 ∣ k then 3 else 0` (yielding exact Artin–Mazur zeta `(1 - z^3)⁻¹`)! -/
theorem no_nontrivial_pos_collatzCycle_iff_zeta :
    ((∀ n : ℕ, 0 < n → ∀ k : ℕ, 0 < k → collatzIter k n = n → n = 1 ∨ n = 2 ∨ n = 4) ↔
     (∀ k : ℕ, 0 < k → posCollatzFixed k = if 3 ∣ k then ({1, 2, 4} : Set ℕ) else ∅)) ∧
    ((∀ n : ℕ, 0 < n → ∀ k : ℕ, 0 < k → collatzIter k n = n → n = 1 ∨ n = 2 ∨ n = 4) ↔
     (∀ k : ℕ, 0 < k → (posCollatzFixed k).Finite ∧ (posCollatzFixed k).ncard = if 3 ∣ k then 3 else 0)) ∧
    ((∀ n : ℕ, 0 < n → ∀ k : ℕ, 0 < k → collatzIter k n = n → n = 1 ∨ n = 2 ∨ n = 4) →
      PowerSeries.X * PowerSeries.derivative zetaPosCollatzTriv =
        zetaPosCollatzTriv * fixCountSeries (fun k => ((posCollatzFixed k).ncard : ℚ))) := by
  have h124 : ∀ k : ℕ, 3 ∣ k → ({1, 2, 4} : Set ℕ) ⊆ posCollatzFixed k := by
    intro k hk n hn
    have hmod : k % 3 = 0 := Nat.mod_eq_zero_of_dvd hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl
    · exact ⟨by norm_num, by rw [(collatzIter_one_two_four k).1, hmod] ; rfl⟩
    · exact ⟨by norm_num, by rw [(collatzIter_one_two_four k).2.2, hmod] ; rfl⟩
    · exact ⟨by norm_num, by rw [(collatzIter_one_two_four k).2.1, hmod] ; rfl⟩
  have h124_card : ({1, 2, 4} : Set ℕ).ncard = 3 := by
    have h24 : ({2, 4} : Set ℕ).ncard = 2 := Set.ncard_pair (by norm_num : (2 : ℕ) ≠ 4)
    rw [Set.ncard_insert_of_notMem (by simp : (1 : ℕ) ∉ ({2, 4} : Set ℕ)) (Set.toFinite _), h24]
  have heqv1 : (∀ n : ℕ, 0 < n → ∀ k : ℕ, 0 < k → collatzIter k n = n → n = 1 ∨ n = 2 ∨ n = 4) ↔
      (∀ k : ℕ, 0 < k → posCollatzFixed k = if 3 ∣ k then ({1, 2, 4} : Set ℕ) else ∅) := by
    constructor
    · intro hno k hk
      split_ifs with h3
      · ext n
        simp only [posCollatzFixed, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hnpos, hfix⟩; exact hno n hnpos k hk hfix
        · intro h; exact h124 k h3 h
      · ext n
        simp only [posCollatzFixed, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hnpos, hfix⟩
        have hmod_ne : k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hno n hnpos k hk hfix with rfl | rfl | rfl
        · rw [(collatzIter_one_two_four k).1] at hfix
          rcases hmod_ne with hm | hm <;> simp [hm] at hfix
        · rw [(collatzIter_one_two_four k).2.2] at hfix
          rcases hmod_ne with hm | hm <;> simp [hm] at hfix
        · rw [(collatzIter_one_two_four k).2.1] at hfix
          rcases hmod_ne with hm | hm <;> simp [hm] at hfix
    · intro hset n hnpos k hk hfix
      have hmem : n ∈ posCollatzFixed k := ⟨hnpos, hfix⟩
      rw [hset k hk] at hmem
      split_ifs at hmem with h3
      · simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
      · exact False.elim hmem
  have heqv2 : (∀ n : ℕ, 0 < n → ∀ k : ℕ, 0 < k → collatzIter k n = n → n = 1 ∨ n = 2 ∨ n = 4) ↔
      (∀ k : ℕ, 0 < k → (posCollatzFixed k).Finite ∧ (posCollatzFixed k).ncard = if 3 ∣ k then 3 else 0) := by
    constructor
    · intro hno k hk
      rw [heqv1.mp hno k hk]
      split_ifs with h3
      · exact ⟨Set.toFinite _, h124_card⟩
      · exact ⟨Set.finite_empty, Set.ncard_empty _⟩
    · intro hcard n hnpos k hk hfix
      have hmem : n ∈ posCollatzFixed k := ⟨hnpos, hfix⟩
      rcases hcard k hk with ⟨hfin, hnc⟩
      by_cases h3 : 3 ∣ k
      · simp only [h3, ↓reduceIte] at hnc
        have heqset : ({1, 2, 4} : Set ℕ) = posCollatzFixed k :=
          Set.eq_of_subset_of_ncard_le (h124 k h3) (by rw [hnc, h124_card]) hfin
        rw [← heqset] at hmem
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
      · simp only [h3, ↓reduceIte] at hnc
        have hemp : posCollatzFixed k = ∅ := (Set.ncard_eq_zero hfin).mp hnc
        rw [hemp] at hmem
        exact False.elim hmem
  refine ⟨heqv1, heqv2, ?_⟩
  intro hno
  have hser : fixCountSeries (fun k => ((posCollatzFixed k).ncard : ℚ)) =
      fixCountSeries (fun k => if 3 ∣ k then (3 : ℚ) else 0) := by
    apply PowerSeries.ext; intro k
    simp only [fixCountSeries, PowerSeries.coeff_mk]
    by_cases h0 : k = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rw [(heqv2.mp hno k (Nat.pos_of_ne_zero h0)).2]
      split_ifs <;> norm_num
  rw [hser]
  exact zetaPosCollatzTriv_spec.2

end ArtinMazurZetaAndNoCycleRigidity

/-!
===============================================================================
PART 5: WEIGHTED RUELLE OPERATOR `L_{q, s}`, THERMODYNAMIC PRESSURE `P_q(s)`,
        EXACT MARTINGALE ZERO `s_* = 1`, & MASTER CAPSTONE THEOREM
===============================================================================
-/

section WeightedRuellePressureAndMaster

open Polynomial

private theorem poly_real_coeff_smul (c : ℝ) (P : Polynomial ℝ) (k : ℕ) :
    (c • P).coeff k = c * P.coeff k := by
  rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]

private theorem poly_real_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  exact map_sum (Polynomial.lcoeff ℝ k) f s

/-- Weighted real polynomial transfer operator `L_{w₀, w₁; q, b} : ℝ[X] →ₗ[ℝ] ℝ[X]`:
`(L P)(X) = w₀ * P(2 X) + w₁ * P((2 / q) X - b / q)`. -/
noncomputable def weightedPolyTransfer (w₀ w₁ q b : ℝ) : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ where
  toFun P :=
    w₀ • P.comp (C 2 * X) + w₁ • P.comp (C (2 / q) * X - C (b / q))
  map_add' P Q := by
    simp only [Polynomial.add_comp, smul_add]
    abel
  map_smul' c P := by
    simp only [Polynomial.smul_comp, RingHom.id_apply, smul_add]
    rw [smul_comm c w₀, smul_comm c w₁]

/-- Exact degree-`d` diagonal eigenvalue `w₀ · 2^d + w₁ · (2 / q)^d` of `weightedPolyTransfer`. -/
noncomputable def weightedTransferEig (w₀ w₁ q : ℝ) (d : ℕ) : ℝ :=
  w₀ * (2 : ℝ) ^ d + w₁ * (2 / q) ^ d

theorem weightedPolyTransfer_eval (w₀ w₁ q b : ℝ) (P : Polynomial ℝ) (x : ℝ) :
    (weightedPolyTransfer w₀ w₁ q b P).eval x =
      w₀ * P.eval (2 * x) + w₁ * P.eval ((2 * x - b) / q) := by
  unfold weightedPolyTransfer
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_add, Polynomial.eval_smul,
    smul_eq_mul, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  have h : 2 / q * x - b / q = (2 * x - b) / q := by ring
  rw [h]

theorem weightedPolyTransfer_one (w₀ w₁ q b : ℝ) :
    weightedPolyTransfer w₀ w₁ q b 1 = (w₀ + w₁) • (1 : Polynomial ℝ) := by
  apply Polynomial.funext; intro x
  rw [weightedPolyTransfer_eval]
  simp only [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_one]
  ring

/-- Exact upper-triangular monomial action of `weightedPolyTransfer w₀ w₁ q b`:
`(L (X^d)).coeff d = w₀ * 2^d + w₁ * (2 / q)^d`, and `(L (X^d)).coeff k = 0` for all `k > d`. -/
theorem weightedPolyTransfer_X_pow_coeff (w₀ w₁ q b : ℝ) (d : ℕ) :
    (weightedPolyTransfer w₀ w₁ q b (X ^ d)).coeff d = weightedTransferEig w₀ w₁ q d ∧
    ∀ k, d < k → (weightedPolyTransfer w₀ w₁ q b (X ^ d)).coeff k = 0 := by
  have hcomp1 : (X ^ d : Polynomial ℝ).comp (C 2 * X) = C ((2 : ℝ) ^ d) * X ^ d := by
    rw [Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow]
  have hcomp2 : (X ^ d : Polynomial ℝ).comp (C (2 / q) * X - C (b / q)) =
      ∑ j ∈ Finset.range (d + 1),
        C ((Nat.choose d j : ℝ) * (2 / q) ^ j * (-(b / q)) ^ (d - j)) * X ^ j := by
    rw [Polynomial.pow_comp, Polynomial.X_comp, sub_eq_add_neg, ← map_neg, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← map_pow, ← map_pow]
    simp only [map_mul, map_natCast]
    ring
  have hrew : weightedPolyTransfer w₀ w₁ q b (X ^ d) =
      w₀ • (C ((2 : ℝ) ^ d) * X ^ d) +
      w₁ • (∑ j ∈ Finset.range (d + 1),
        C ((Nat.choose d j : ℝ) * (2 / q) ^ j * (-(b / q)) ^ (d - j)) * X ^ j) := by
    unfold weightedPolyTransfer
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hcomp1, hcomp2]
  constructor
  · rw [hrew]
    simp only [Polynomial.coeff_add, poly_real_coeff_smul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, ↓reduceIte, mul_one, poly_real_coeff_sum]
    rw [Finset.sum_eq_single d]
    · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
        ↓reduceIte]
      unfold weightedTransferEig; ring
    · intro j _ hjd
      have hne : ¬ (d = j) := hjd.symm
      simp only [hne, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h
  · intro k hdk
    rw [hrew]
    simp only [Polynomial.coeff_add, poly_real_coeff_smul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, poly_real_coeff_sum]
    have hne_d : ¬ (k = d) := by omega
    simp only [hne_d, ↓reduceIte, mul_zero, zero_add]
    have hsum0 : ∑ j ∈ Finset.range (d + 1),
        (Nat.choose d j : ℝ) * (2 / q) ^ j * (-(b / q)) ^ (d - j) * (if k = j then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjk : ¬ (k = j) := by have := Finset.mem_range.mp hj; omega
      simp only [hjk, ↓reduceIte, mul_zero]
    rw [hsum0, mul_zero]

/-- Ruelle `s`-weighted polynomial transfer operator `L_{q, s}` with exact branch cocycle weights
`w₀ = (1/2) * 2^(-s)` (even branch `x ↦ x/2`) and `w₁ = (1/2) * (q/2)^s` (odd branch `x ↦ (qx+b)/2`). -/
noncomputable def ruellePolyTransfer (q s b : ℝ) : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ :=
  weightedPolyTransfer ((1 / 2 : ℝ) * (2 : ℝ) ^ (-s)) ((1 / 2 : ℝ) * (q / 2) ^ s) q b

/-- **Exact Thermodynamic Pressure** `P_q(s) = log(((2^(-s) + (q / 2)^s) / 2))` of the Ruelle
transfer operator `L_{q, s}`! -/
noncomputable def ruellePressure (q s : ℝ) : ℝ :=
  Real.log (((2 : ℝ) ^ (-s) + (q / 2) ^ s) / 2)

theorem ruellePartition_pos {q : ℝ} (hq : 0 < q) (s : ℝ) :
    0 < ((2 : ℝ) ^ (-s) + (q / 2) ^ s) / 2 := by
  have h1 : (0 : ℝ) < (2 : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by norm_num) (-s)
  have h2 : (0 : ℝ) < (q / 2) ^ s := Real.rpow_pos_of_pos (by linarith only [hq]) s
  linarith only [h1, h2]

theorem ruellePressure_eq_log_leading_eig (q s : ℝ) :
    ruellePressure q s =
      Real.log (weightedTransferEig ((1 / 2 : ℝ) * (2 : ℝ) ^ (-s)) ((1 / 2 : ℝ) * (q / 2) ^ s) q 0) := by
  unfold ruellePressure weightedTransferEig
  congr 1
  simp only [pow_zero, mul_one]
  ring

theorem ruellePolyTransfer_one_eq_exp_pressure {q : ℝ} (hq : 0 < q) (s b : ℝ) :
    ruellePolyTransfer q s b 1 = Real.exp (ruellePressure q s) • (1 : Polynomial ℝ) := by
  unfold ruellePolyTransfer ruellePressure
  rw [weightedPolyTransfer_one, Real.exp_log (ruellePartition_pos hq s)]
  congr 1; ring

theorem ruellePressure_zero (q : ℝ) : ruellePressure q 0 = 0 := by
  unfold ruellePressure
  simp

private theorem hasDerivAt_const_rpow_pos {c : ℝ} (hc : 0 < c) (s : ℝ) :
    HasDerivAt (fun t : ℝ => c ^ t) (c ^ s * Real.log c) s := by
  have heq : (fun t : ℝ => c ^ t) = fun t : ℝ => Real.exp (t * Real.log c) := by
    funext t; rw [Real.rpow_def_of_pos hc, mul_comm]
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log c) (1 * Real.log c) s :=
    (hasDerivAt_id s).mul_const (Real.log c)
  have h2 := (Real.hasDerivAt_exp (s * Real.log c)).comp s h1
  exact h2.congr_deriv (by rw [Real.rpow_def_of_pos hc, mul_comm (Real.log c) s]; ring)

/-- **Exact Derivative of the Thermodynamic Pressure `P_q(s)`** at every `s : ℝ` (`q > 0`):
`P_q'(s) = ((q/2)^s * log(q/2) - 2^(-s) * log 2) / (2^(-s) + (q/2)^s)`. -/
theorem hasDerivAt_ruellePressure {q : ℝ} (hq : 0 < q) (s : ℝ) :
    HasDerivAt (ruellePressure q)
      (((q / 2) ^ s * Real.log (q / 2) - (2 : ℝ) ^ (-s) * Real.log 2) /
        ((2 : ℝ) ^ (-s) + (q / 2) ^ s)) s := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hq2pos : (0 : ℝ) < q / 2 := by linarith only [hq]
  have hd1 : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ (-t)) (-((2 : ℝ) ^ (-s) * Real.log 2)) s := by
    have hpow := hasDerivAt_const_rpow_pos h2pos (-s)
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) s := hasDerivAt_neg s
    have hcomp := hpow.comp s hneg
    exact hcomp.congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℝ => (q / 2) ^ t) ((q / 2) ^ s * Real.log (q / 2)) s :=
    hasDerivAt_const_rpow_pos hq2pos s
  have hdsum : HasDerivAt (fun t : ℝ => ((2 : ℝ) ^ (-t) + (q / 2) ^ t) / 2)
      ((-((2 : ℝ) ^ (-s) * Real.log 2) + (q / 2) ^ s * Real.log (q / 2)) / 2) s :=
    (hd1.add hd2).div_const 2
  have hpos := ruellePartition_pos hq s
  have hlog := hdsum.log hpos.ne'
  have hden_ne : (2 : ℝ) ^ (-s) + (q / 2) ^ s ≠ 0 := by
    have := ruellePartition_pos hq s; linarith only [this]
  unfold ruellePressure
  convert hlog using 1
  field_simp [hden_ne]
  ring

/-- **Exact Slope at `s = 0` (`P_q'(0) = (1 / 2) * log (q / 4)`)**: the mean logarithmic step drift! -/
theorem hasDerivAt_ruellePressure_zero {q : ℝ} (hq : 0 < q) :
    HasDerivAt (ruellePressure q) ((1 / 2 : ℝ) * Real.log (q / 4)) 0 := by
  have h := hasDerivAt_ruellePressure hq 0
  convert h using 1
  simp only [neg_zero, Real.rpow_zero, one_mul]
  have hlog : Real.log (q / 2) - Real.log 2 = Real.log (q / 4) := by
    rw [← Real.log_div (by linarith only [hq] : q / 2 ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; ring
  rw [hlog]; ring

/-- **Exact `q = 3, 4, > 4` Drift Trichotomy at `s = 0`**:
- `0 < q < 4` (including Collatz `q = 3`): `P_q'(0) = (1/2) log(q/4) < 0` (contracting drift)
- `q = 4`: `P_4'(0) = 0` (critical zero-drift boundary)
- `4 < q` (including `5x + 1` at `q = 5`): `P_q'(0) = (1/2) log(q/4) > 0` (expanding drift)! -/
theorem ruellePressure_drift_trichotomy :
    (∀ q : ℝ, 0 < q → q < 4 → (1 / 2 : ℝ) * Real.log (q / 4) < 0) ∧
    ((1 / 2 : ℝ) * Real.log ((4 : ℝ) / 4) = 0) ∧
    (∀ q : ℝ, 4 < q → 0 < (1 / 2 : ℝ) * Real.log (q / 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq hq4
    have hlog : Real.log (q / 4) < 0 :=
      Real.log_neg (by linarith only [hq]) (by linarith only [hq4])
    linarith only [hlog]
  · norm_num
  · intro q hq4
    have hlog : 0 < Real.log (q / 4) := Real.log_pos (by linarith only [hq4])
    linarith only [hlog]

private theorem strict_weighted_am_gm {u v a b : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    u ^ a * v ^ b < a * u + b * v := by
  set M : ℝ := a * u + b * v
  have hM : 0 < M := by nlinarith only [hu, hv, ha, hb]
  have huM_ne : u / M ≠ 1 := by
    intro h
    have h1 : u = a * u + b * v := (div_eq_one_iff_eq hM.ne').mp h
    have h2 : b * (u - v) = 0 := by linear_combination h1 + u * hab
    exact huv (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hb.ne'))
  have hvM_ne : v / M ≠ 1 := by
    intro h
    have h1 : v = a * u + b * v := (div_eq_one_iff_eq hM.ne').mp h
    have h2 : a * (v - u) = 0 := by linear_combination h1 + v * hab
    exact huv (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ha.ne')).symm
  have hlu : Real.log (u / M) < u / M - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hu hM) huM_ne
  have hlv : Real.log (v / M) < v / M - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hv hM) hvM_ne
  have hsum : a * Real.log (u / M) + b * Real.log (v / M) < 0 := by
    have h1 : a * Real.log (u / M) < a * (u / M - 1) := mul_lt_mul_of_pos_left hlu ha
    have h2 : b * Real.log (v / M) < b * (v / M - 1) := mul_lt_mul_of_pos_left hlv hb
    have hrhs : a * (u / M - 1) + b * (v / M - 1) = 0 := by
      have hM' : a * u + b * v = M := rfl
      field_simp [hM.ne']
      linear_combination hM' - M * hab
    linarith only [h1, h2, hrhs]
  have hexp : Real.exp (a * Real.log (u / M) + b * Real.log (v / M)) < 1 := by
    simpa [Real.exp_zero] using Real.exp_strictMono hsum
  rw [Real.exp_add, mul_comm a, mul_comm b, ← Real.rpow_def_of_pos (div_pos hu hM),
    ← Real.rpow_def_of_pos (div_pos hv hM), Real.div_rpow hu.le hM.le,
    Real.div_rpow hv.le hM.le] at hexp
  have hMpow : M ^ a * M ^ b = M := by
    rw [← Real.rpow_add hM, hab, Real.rpow_one]
  have hdiv : u ^ a * v ^ b / M < 1 := by
    have heq : u ^ a / M ^ a * (v ^ b / M ^ b) = u ^ a * v ^ b / M := by
      rw [div_mul_div_comm, hMpow]
    rwa [heq] at hexp
  exact (div_lt_one hM).mp hdiv

/-- **Strict Convexity of the Thermodynamic Pressure `P_q(s)`** for EVERY `q > 1` on all of `ℝ`! -/
theorem strictConvexOn_ruellePressure {q : ℝ} (hq : 1 < q) :
    StrictConvexOn ℝ Set.univ (ruellePressure q) := by
  have hq0 : 0 < q := by linarith only [hq]
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hq2pos : (0 : ℝ) < q / 2 := by linarith only [hq0]
  refine ⟨convex_univ, fun s₁ _ s₂ _ hne a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  set A₁ : ℝ := (2 : ℝ) ^ (-s₁)
  set B₁ : ℝ := (q / 2) ^ s₁
  set A₂ : ℝ := (2 : ℝ) ^ (-s₂)
  set B₂ : ℝ := (q / 2) ^ s₂
  have hA₁ : 0 < A₁ := Real.rpow_pos_of_pos h2pos _
  have hB₁ : 0 < B₁ := Real.rpow_pos_of_pos hq2pos _
  have hA₂ : 0 < A₂ := Real.rpow_pos_of_pos h2pos _
  have hB₂ : 0 < B₂ := Real.rpow_pos_of_pos hq2pos _
  set S₁ : ℝ := A₁ + B₁
  set S₂ : ℝ := A₂ + B₂
  have hS₁ : 0 < S₁ := by linarith only [hA₁, hB₁]
  have hS₂ : 0 < S₂ := by linarith only [hA₂, hB₂]
  set u₁ : ℝ := A₁ / S₁
  set u₂ : ℝ := A₂ / S₂
  set v₁ : ℝ := B₁ / S₁
  set v₂ : ℝ := B₂ / S₂
  have hu₁ : 0 < u₁ := div_pos hA₁ hS₁
  have hu₂ : 0 < u₂ := div_pos hA₂ hS₂
  have hv₁ : 0 < v₁ := div_pos hB₁ hS₁
  have hv₂ : 0 < v₂ := div_pos hB₂ hS₂
  have huv1 : u₁ + v₁ = 1 := by dsimp only [u₁, v₁, S₁]; field_simp [hS₁.ne']
  have huv2 : u₂ + v₂ = 1 := by dsimp only [u₂, v₂, S₂]; field_simp [hS₂.ne']
  have hu_ne : u₁ ≠ u₂ := by
    intro heq
    have hv_eq : v₁ = v₂ := by linarith only [heq, huv1, huv2]
    have hratio : B₁ / A₁ = B₂ / A₂ := by
      have h1 : B₁ / A₁ = v₁ / u₁ := by dsimp only [u₁, v₁]; field_simp [hS₁.ne', hA₁.ne']
      have h2 : B₂ / A₂ = v₂ / u₂ := by dsimp only [u₂, v₂]; field_simp [hS₂.ne', hA₂.ne']
      rw [h1, h2, heq, hv_eq]
    have hBA : ∀ s : ℝ, (q / 2) ^ s / (2 : ℝ) ^ (-s) = q ^ s := by
      intro s
      rw [Real.rpow_neg h2pos.le, div_inv_eq_mul, ← Real.mul_rpow hq2pos.le h2pos.le]
      congr 1; ring
    have hqeq : q ^ s₁ = q ^ s₂ := by
      rw [← hBA s₁, ← hBA s₂]; exact hratio
    have hlogeq := congrArg Real.log hqeq
    rw [Real.log_rpow hq0, Real.log_rpow hq0] at hlogeq
    have hlogq : Real.log q ≠ 0 := (Real.log_pos hq).ne'
    exact hne (mul_right_cancel₀ hlogq hlogeq)
  have hv_ne : v₁ ≠ v₂ := by intro heq; exact hu_ne (by linarith only [heq, huv1, huv2])
  have hgm1 : u₁ ^ a * u₂ ^ b < a * u₁ + b * u₂ := strict_weighted_am_gm hu₁ hu₂ hu_ne ha hb hab
  have hgm2 : v₁ ^ a * v₂ ^ b < a * v₁ + b * v₂ := strict_weighted_am_gm hv₁ hv₂ hv_ne ha hb hab
  have hsum_lt : u₁ ^ a * u₂ ^ b + v₁ ^ a * v₂ ^ b < 1 := by
    have h1 : a * u₁ + b * u₂ + (a * v₁ + b * v₂) = 1 := by
      calc a * u₁ + b * u₂ + (a * v₁ + b * v₂)
          = a * (u₁ + v₁) + b * (u₂ + v₂) := by ring
        _ = a * 1 + b * 1 := by rw [huv1, huv2]
        _ = 1 := by linarith only [hab]
    linarith only [hgm1, hgm2, h1]
  have hcombA : (2 : ℝ) ^ (-(a * s₁ + b * s₂)) = A₁ ^ a * A₂ ^ b := by
    dsimp only [A₁, A₂]
    rw [neg_add, Real.rpow_add h2pos, ← Real.rpow_mul h2pos.le, ← Real.rpow_mul h2pos.le]
    congr 1 <;> congr 1 <;> ring
  have hcombB : (q / 2) ^ (a * s₁ + b * s₂) = B₁ ^ a * B₂ ^ b := by
    dsimp only [B₁, B₂]
    rw [Real.rpow_add hq2pos, ← Real.rpow_mul hq2pos.le, ← Real.rpow_mul hq2pos.le]
    congr 1 <;> congr 1 <;> ring
  have hS_pos : 0 < (S₁ / 2) ^ a * (S₂ / 2) ^ b :=
    mul_pos (Real.rpow_pos_of_pos (by linarith only [hS₁]) a)
      (Real.rpow_pos_of_pos (by linarith only [hS₂]) b)
  have hZ_lt : ((2 : ℝ) ^ (-(a * s₁ + b * s₂)) + (q / 2) ^ (a * s₁ + b * s₂)) / 2 <
      (S₁ / 2) ^ a * (S₂ / 2) ^ b := by
    have hmul := mul_lt_mul_of_pos_right hsum_lt hS_pos
    rw [one_mul] at hmul
    have h2pow : (2 : ℝ) ^ a * (2 : ℝ) ^ b = 2 := by
      rw [← Real.rpow_add h2pos, hab, Real.rpow_one]
    have hlhs : (u₁ ^ a * u₂ ^ b + v₁ ^ a * v₂ ^ b) * ((S₁ / 2) ^ a * (S₂ / 2) ^ b) =
        (A₁ ^ a * A₂ ^ b + B₁ ^ a * B₂ ^ b) / 2 := by
      have hSa : S₁ ^ a ≠ 0 := (Real.rpow_pos_of_pos hS₁ a).ne'
      have hSb : S₂ ^ b ≠ 0 := (Real.rpow_pos_of_pos hS₂ b).ne'
      have h2a : (2 : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos h2pos a).ne'
      have h2b : (2 : ℝ) ^ b ≠ 0 := (Real.rpow_pos_of_pos h2pos b).ne'
      calc (u₁ ^ a * u₂ ^ b + v₁ ^ a * v₂ ^ b) * ((S₁ / 2) ^ a * (S₂ / 2) ^ b)
          = (A₁ ^ a / S₁ ^ a * (A₂ ^ b / S₂ ^ b) + B₁ ^ a / S₁ ^ a * (B₂ ^ b / S₂ ^ b)) *
            (S₁ ^ a / (2 : ℝ) ^ a * (S₂ ^ b / (2 : ℝ) ^ b)) := by
              dsimp only [u₁, u₂, v₁, v₂]
              rw [Real.div_rpow hA₁.le hS₁.le, Real.div_rpow hA₂.le hS₂.le,
                Real.div_rpow hB₁.le hS₁.le, Real.div_rpow hB₂.le hS₂.le,
                Real.div_rpow hS₁.le h2pos.le, Real.div_rpow hS₂.le h2pos.le]
        _ = (A₁ ^ a * A₂ ^ b + B₁ ^ a * B₂ ^ b) / ((2 : ℝ) ^ a * (2 : ℝ) ^ b) := by
              field_simp [hSa, hSb, h2a, h2b]
        _ = (A₁ ^ a * A₂ ^ b + B₁ ^ a * B₂ ^ b) / 2 := by rw [h2pow]
    rw [hcombA, hcombB, ← hlhs]
    exact hmul
  unfold ruellePressure
  have hlog_lt := Real.log_lt_log (ruellePartition_pos hq0 _) hZ_lt
  rw [Real.log_mul (Real.rpow_pos_of_pos (by linarith only [hS₁]) a).ne'
      (Real.rpow_pos_of_pos (by linarith only [hS₂]) b).ne',
    Real.log_rpow (by linarith only [hS₁]), Real.log_rpow (by linarith only [hS₂])] at hlog_lt
  exact hlog_lt

/-- **Exact Cramér–Lundberg Martingale Zero for Collatz (`q = 3`)**: `ruellePressure 3 1 = 0`! -/
theorem ruellePressure_three_one : ruellePressure 3 1 = 0 := by
  unfold ruellePressure
  have hval : ((2 : ℝ) ^ (-(1 : ℝ)) + ((3 : ℝ) / 2) ^ (1 : ℝ)) / 2 = 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one, Real.rpow_one]
    norm_num
  rw [hval, Real.log_one]

/-- **Complete Sign & Zero Classification of Collatz Thermodynamic Pressure `P_3(s)`**:
- `P_3(s) = 0 ↔ s = 0 ∨ s = 1` (exact trivial zero `0` and Cramér–Lundberg martingale zero `s_* = 1`!)
- `P_3(s) < 0` on the entire open interval `(0, 1)`
- `P_3(s) > 0` for all `s < 0` and all `s > 1`! -/
theorem ruellePressure_three_sign_classification :
    (∀ s : ℝ, 0 < s → s < 1 → ruellePressure 3 s < 0) ∧
    (∀ s : ℝ, 1 < s → 0 < ruellePressure 3 s) ∧
    (∀ s : ℝ, s < 0 → 0 < ruellePressure 3 s) ∧
    (∀ s : ℝ, ruellePressure 3 s = 0 ↔ s = 0 ∨ s = 1) := by
  have hconv := strictConvexOn_ruellePressure (q := 3) (by norm_num)
  have h0 : ruellePressure 3 0 = 0 := ruellePressure_zero 3
  have h1 : ruellePressure 3 1 = 0 := ruellePressure_three_one
  have hlt : ∀ s : ℝ, 0 < s → s < 1 → ruellePressure 3 s < 0 := by
    intro s hs0 hs1
    have h := hconv.2 (Set.mem_univ 0) (Set.mem_univ 1) (by norm_num : (0 : ℝ) ≠ 1)
      (by linarith only [hs1] : 0 < 1 - s) hs0 (by ring : (1 - s) + s = 1)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, h0, h1] at h
    exact h
  have hgt1 : ∀ s : ℝ, 1 < s → 0 < ruellePressure 3 s := by
    intro s hs1
    have hs0 : 0 < s := by linarith only [hs1]
    have ha : 0 < (s - 1) / s := div_pos (by linarith only [hs1]) hs0
    have hb : 0 < 1 / s := div_pos one_pos hs0
    have hab : (s - 1) / s + 1 / s = 1 := by field_simp [hs0.ne']; ring
    have h := hconv.2 (Set.mem_univ 0) (Set.mem_univ s) hs0.ne ha hb hab
    have hpt : (s - 1) / s * (0 : ℝ) + 1 / s * s = 1 := by field_simp [hs0.ne']; ring
    simp only [smul_eq_mul] at h
    rw [hpt, h1, h0, mul_zero, zero_add] at h
    exact pos_of_mul_pos_right h hb.le
  have hlt0 : ∀ s : ℝ, s < 0 → 0 < ruellePressure 3 s := by
    intro s hs0
    have hd : 0 < 1 - s := by linarith only [hs0]
    have ha : 0 < 1 / (1 - s) := div_pos one_pos hd
    have hb : 0 < (-s) / (1 - s) := div_pos (by linarith only [hs0]) hd
    have hab : 1 / (1 - s) + (-s) / (1 - s) = 1 := by field_simp [hd.ne']; ring
    have h := hconv.2 (Set.mem_univ s) (Set.mem_univ 1) (by linarith only [hs0] : s ≠ 1) ha hb hab
    have hpt : 1 / (1 - s) * s + (-s) / (1 - s) * 1 = 0 := by field_simp [hd.ne']; ring
    simp only [smul_eq_mul, hpt, h0, h1, mul_zero, add_zero] at h
    exact pos_of_mul_pos_right h ha.le
  refine ⟨hlt, hgt1, hlt0, fun s => ?_⟩
  constructor
  · intro hz
    by_contra hne
    have h0' : s ≠ 0 := fun h => hne (Or.inl h)
    have h1' : s ≠ 1 := fun h => hne (Or.inr h)
    rcases lt_or_gt_of_ne h0' with hs_neg | hs_pos
    · exact absurd hz (hlt0 s hs_neg).ne'
    · rcases lt_or_gt_of_ne h1' with hs_mid | hs_big
      · exact absurd hz (hlt s hs_pos hs_mid).ne
      · exact absurd hz (hgt1 s hs_big).ne'
  · rintro (rfl | rfl)
    · exact h0
    · exact h1

/-! ### Master Capstone Theorem Bundling All Five Parts -/

/-- **Master Capstone Theorem (`collatz_transfer_operator_and_ruelle_zeta_master`)**:
Unifies all five exact pillars of the Collatz transfer-operator, `2`-adic spectral duality,
Artin–Mazur dynamical zeta, and weighted Ruelle thermodynamic-pressure theory! -/
theorem collatz_transfer_operator_and_ruelle_zeta_master :
    -- Part 1: Exact `k`-step finite-level nilpotency & sharpness on `ZMod (2^k) → ℚ` for `3x + 1`
    (∀ k : ℕ,
      (∀ f : ZMod (2 ^ k) → ℚ, (∑ x : ZMod (2 ^ k), f x) = 0 →
        ((finTransfer2 3 1 k)^[k]) f = 0) ∧
      (1 ≤ k → ∃ f : ZMod (2 ^ k) → ℚ, (∑ x : ZMod (2 ^ k), f x) = 0 ∧
        ((finTransfer2 3 1 k)^[k - 1]) f ≠ 0)) ∧
    -- Part 2: Exact Collatz eigenvalues, negative variance `-9/44`, & Non-Positivity Obstruction
    ((transferEig 3 0 = 1 ∧ transferEig 3 1 = 4 / 3 ∧
      transferEig 3 2 = 20 / 9 ∧ transferEig 3 3 = 112 / 27) ∧
     invFunctional (by norm_num : (2 : ℚ) ≤ 3) 1 ((X - C (1 / 2)) ^ 2) = -9 / 44 ∧
     ¬ ∃ Φ : Polynomial ℚ →ₗ[ℚ] ℚ,
        Φ 1 = 1 ∧ (∀ P, Φ (polyTransfer 3 1 P) = Φ P) ∧ (∀ P, 0 ≤ Φ (P ^ 2))) ∧
    -- Part 3: Sharp `2`-adic spectral gap (`1/4` vs `1/2`), Real vs `2`-adic duality, & entire Fredholm det
    ((twoAdicSpectralGap 3 = 1 / 4 ∧ twoAdicSpectralGap 5 = 1 / 2 ∧ twoAdicSpectralGap 7 = 1 / 4) ∧
     (∀ D : ℕ, fredholmDetPoly 3 1 D =
        ∏ i : Fin (D + 1), (1 - Polynomial.C (transferEig 3 i.val) * Polynomial.X)) ∧
     (∀ z : ℚ_[2], ∃ L : ℚ_[2], Filter.Tendsto (fredholmTruncProd 3 z) Filter.atTop (nhds L))) ∧
    -- Part 4: Exact Artin–Mazur dynamical zeta functions (`T` on `ℤ_[2]`, `C` on `ℤ_[2]` with Lucas)
    --         & No-Nontrivial-Cycle ↔ Dynamical Zeta Rigidity on `ℕ^+`
    ((PowerSeries.X * PowerSeries.derivative (zetaGeom 2) =
        zetaGeom 2 * fixCountSeries (fun n => ((periodicPoints2 n).ncard : ℚ))) ∧
     (PowerSeries.X * PowerSeries.derivative zetaStd2 =
        zetaStd2 * fixCountSeries (fun n => ((stdPeriodicPoints2 n).ncard : ℚ))) ∧
     (∀ n : ℕ, 1 ≤ n → (stdPeriodicPoints2 n).ncard = lucas n) ∧
     ((∀ n : ℕ, 0 < n → ∀ k : ℕ, 0 < k → collatzIter k n = n → n = 1 ∨ n = 2 ∨ n = 4) ↔
      (∀ k : ℕ, 0 < k → (posCollatzFixed k).Finite ∧
        (posCollatzFixed k).ncard = if 3 ∣ k then 3 else 0))) ∧
    -- Part 5: Weighted Ruelle pressure `P_3(s)` strict convexity, negative drift `(1/2) log(3/4) < 0`,
    --         and exact zero classification `{0, 1}`
    (StrictConvexOn ℝ Set.univ (ruellePressure 3) ∧
     HasDerivAt (ruellePressure 3) ((1 / 2 : ℝ) * Real.log (3 / 4)) 0 ∧
     (1 / 2 : ℝ) * Real.log (3 / 4) < 0 ∧
     (∀ s : ℝ, ruellePressure 3 s = 0 ↔ s = 0 ∨ s = 1)) := by
  have h3odd_nat : Odd (3 : ℕ) := by decide
  have h3odd_int : Odd (3 : ℤ) := by decide
  have h1odd_int : Odd (1 : ℤ) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨fun f hf => finTransfer2_nilpotent_mean_zero h3odd_int h1odd_int k hf,
      fun hk => finTransfer2_nilpotent_sharp k hk⟩
  · exact ⟨transferEig_collatz_values, invFunctional_variance_collatz,
      no_positive_invariant_functional (by norm_num) (by norm_num)⟩
  · have hgaps := twoAdicSpectralGap_collatz_vs_five_and_seven
    exact ⟨⟨hgaps.1.1, hgaps.2.1.1, hgaps.2.2.1⟩,
      fun D => fredholmDetPoly_eq_prod 3 1 D,
      fun z => fredholmTruncProd_converges h3odd_nat z⟩
  · exact ⟨artinMazur_zeta_comp2.2, artinMazur_zeta_std2.2,
      fun n hn => (stdCollatzStep2_periodic_ncard hn).2,
      no_nontrivial_pos_collatzCycle_iff_zeta.2.1⟩
  · exact ⟨strictConvexOn_ruellePressure (by norm_num),
      hasDerivAt_ruellePressure_zero (by norm_num),
      ruellePressure_drift_trichotomy.1 3 (by norm_num) (by norm_num),
      ruellePressure_three_sign_classification.2.2.2⟩

end WeightedRuellePressureAndMaster

end
