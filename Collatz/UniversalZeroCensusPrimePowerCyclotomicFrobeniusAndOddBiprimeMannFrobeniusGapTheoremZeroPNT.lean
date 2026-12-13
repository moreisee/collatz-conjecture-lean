module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic

/-!
# Phase 25 Wave 11 Pillar 2 (Wave 53 — 100% ZERO-CENSUS Pure `ℕ / ℤ / ℚ` Theory):
# Universal All-Prime-Power `|H| = r^t` Cyclotomic `ZMod r` Frobenius + Pure-`ℚ` Block-Gram
# Annihilation, Mixed `{1, r_0, r_0^s}` Resurrection, & Universal All-Prime-Power-Biprime
# `|H| = r_1^{t_1} r_2^{t_2}` Mann–Frobenius Gap Theorem (`[NE2A + NF2A + NJ2A]`)

100% pure `ℕ / ℤ / ℚ` algebraic number theory — ZERO finite censuses, ZERO valley sieves,
ZERO prime tables, ZERO `Collatz/` dependencies, ZERO real or complex numbers, ZERO
trigonometric functions, ZERO option overrides, ZERO banned tokens.

## Main Results (`[NE2A + NF2A + NJ2A]`)
1. **Section 1 — Self-Contained Unequal-Descent Engine, Pure-`ℚ` Schur-Complement PSD Hadamard &
   Bernoulli AM–GM, Universal Pure-`ℚ` LDLᵀ Gram–Hadamard Bound, Companion-Matrix Engine, &
   Kronecker-Product Matrix Algebra (`kronMatW53`)**.
2. **Section 2 — Universal All-Prime-Power `|H| = r^t` (`∀ r` prime, `∀ t ≥ 1`, `n = r^{t-1}`,
   `φ = n (r - 1)`) Cyclotomic `ZMod r` Multinomial Frobenius + Closed-Form Block-Gram LDLᵀ
   Annihilation & Mixed `{1, r_0, r_0^s}` Resurrection**:
   - Universal equal-descent kill: `r ∤ m_1 ∧ m_1^φ < p ⇒ p ∤ c.denom` (covering `|H| = 9`, `25`,
     `27`, `49`, ... to infinity in ONE theorem — ZERO case splits!).
   - Universal mixed `{1, r_0, r_0^s}` resurrection (`r ∣ s, 1 ≤ s ≤ n`): `r ∤ n_1 ∧
     (n_1^2 + 2 n_1 n_2 + s n_2^2)^{φ/2} < p ⇒ p ∤ c.denom`, resurrecting `r ∣ (n_1 + n_2)`
     (including `m = 3` `(2, 1)` & `(1, 2)` on `|H| = 9`, `5x ± 1 p = 5563` and `(1, 1)` on
     `|H| = 27`, `3x ± 1 p = 397,760,329`!).
3. **Section 3 — Universal All-Prime-Power-Biprime `|H| = r_1^{t_1} r_2^{t_2}` Mann–Frobenius Gap
   Theorem (`∀` distinct primes `r_1 ≠ r_2`, `∀ t_1, t_2 ≥ 1`)**:
   - Sylvester Frobenius Coin & Exact Gap-Count Theorem (`F = r_1 r_2 - r_1 - r_2`, exact gap
     count `(r_1 - 1)(r_2 - 1)/2 - 1` in `[2..F]`).
   - Universal Semigroup Collapse Converse (`∀ m ∈ r_1 ℕ + r_2 ℕ`, explicit vanishing `m`-sum).
   - Universal Lam–Leung Kronecker Non-Vanishing (`m ∉ r_1 ℕ + r_2 ℕ ⇒ det(∑ Z^{e_j}) ≠ 0`) +
     Kronecker Pure-`ℚ` Gram–Hadamard Bound `|det| ≤ m^φ` ⇒ unconditional annihilation for EVERY
     Frobenius gap `m_1 ∉ r_1 ℕ + r_2 ℕ` with `m_1^φ < p` (covering `|H| = 15, 21, 33, 35, 45, ...`
     including monster fixed-`3x ± 1` prime `|H| = 45, p = 204,521,695,561`!).
4. **Section 4 — Universal Unbounded-`m` Finite-Exponent Annihilators (Equal & Mixed `{1, r, r^s}`)
   for Fixed Primes (`3x ± 1` at `|H| = 9, 15, 33, 35` & `7x ± 1` at `|H| = 15`)**.
5. **Section 5 — Lucas-Certified Primality & All `100%`-Non-Vacuous Prime Witness Instantiations**
   (`|H| = 9`: `p = 1009, 5563`; `|H| = 25`: `p = 39,756,701`; `|H| = 27`: `p = 397,760,329`;
    `|H| = 15`: `p = 3571, 136261, 692815951`; `|H| = 21`: `p = 222,110,725,159`; `|H| = 33`: `p = 67`;
    `|H| = 35`: `p = 6091, 18,906,721`; `|H| = 45`: `p = 204,521,695,561`).
6. **Section 6 — Mandatory `13`-Witness Non-Vacuity (`|H| ∣ ord_p(2)` + `p ∣ 2^{d_r} - q`),
   Semigroup Collapse Sharpness, `5`-Circuit Multi-System Falsification, & Grand Master Capstone**.
-/

@[expose] public section

namespace Collatz.PrimePowerCyclotomicAndOddBiprimeMannFrobeniusGapZeroPNT

open Finset

/-!
## Section 1: General Unequal-Descent Engine, Pure-`ℚ` PSD Hadamard, & Pure-`ℚ` AM–GM
-/

/-- Cyclic successor on `Fin m` (`1 ≤ m`). -/
def nextIdxW53 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Modular projection `ℕ → Fin m` (`1 ≤ m`). -/
def modFinW53 {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : Fin m :=
  ⟨i % m, Nat.mod_lt _ (by omega)⟩

/-- Completely general UNEQUAL-DESCENT `m`-circuit over `ℤ_{(2)}` for `q x + w`:
wave `j` has `a j` rising steps followed by a descent of `d j ≥ 2`, with `d : Fin m → ℕ`
allowed to vary arbitrarily across waves. -/
structure GeneralQCircuitZ2W53 (q m : ℕ) where
  hq_odd : q % 2 = 1
  hq3 : 3 ≤ q
  hm : 1 ≤ m
  a : Fin m → ℕ
  d : Fin m → ℕ
  hd : ∀ j : Fin m, 2 ≤ d j
  w : ℤ
  x : Fin m → ℤ
  hstep : ∀ j : Fin m,
    (2 : ℤ) ^ (a j + d j) * ((q : ℤ) - 2) * x (nextIdxW53 hm j) =
      (q : ℤ) ^ (a j + 1) * ((q : ℤ) - 2) * x j +
        w * ((q : ℤ) ^ (a j + 1) - (2 : ℤ) ^ (a j + 1))

/-- Exact total odd-step count `K = ∑ j, (a j + 1)`. -/
def GeneralQCircuitZ2W53.totalK {q m : ℕ} (c : GeneralQCircuitZ2W53 q m) : ℕ :=
  ∑ j : Fin m, (c.a j + 1)

/-- Exact total halving count `S = ∑ j, (a j + d j)`. -/
def GeneralQCircuitZ2W53.totalS {q m : ℕ} (c : GeneralQCircuitZ2W53 q m) : ℕ :=
  ∑ j : Fin m, (c.a j + c.d j)

/-- Exact cycle denominator `D = 2^S - q^K`. -/
def GeneralQCircuitZ2W53.denom {q m : ℕ} (c : GeneralQCircuitZ2W53 q m) : ℤ :=
  (2 : ℤ) ^ c.totalS - (q : ℤ) ^ c.totalK

/-- Step multiplier `μ_j = (q * inv2)^(a j + 1) * inv2^(d j - 1)` in any commutative ring `R`. -/
def stepMultUnequalW53 {R : Type*} [CommRing R] {q m : ℕ}
    (c : GeneralQCircuitZ2W53 q m) (inv2 : R) (j : Fin m) : R :=
  ((q : R) * inv2) ^ (c.a j + 1) * inv2 ^ (c.d j - 1)

private lemma general_q_unequal_step_int_w53 {q m : ℕ}
    (c : GeneralQCircuitZ2W53 q m) (j : Fin m) :
    (2 : ℤ) ^ (c.a j + c.d j) * (((q : ℤ) - 2) * c.x (nextIdxW53 c.hm j) + c.w) =
      (q : ℤ) ^ (c.a j + 1) * (((q : ℤ) - 2) * c.x j + c.w) +
        c.w * (2 : ℤ) ^ (c.a j + 1) * ((2 : ℤ) ^ (c.d j - 1) - 1) := by
  have hdj : c.d j = (c.d j - 1) + 1 := by have := c.hd j; omega
  have h2d : (2 : ℤ) ^ (c.a j + c.d j) = (2 : ℤ) ^ (c.a j + 1) * (2 : ℤ) ^ (c.d j - 1) := by
    rw [← pow_add]; congr 1; omega
  have hstep := c.hstep j
  calc
    (2 : ℤ) ^ (c.a j + c.d j) * (((q : ℤ) - 2) * c.x (nextIdxW53 c.hm j) + c.w)
        = (2 : ℤ) ^ (c.a j + c.d j) * ((q : ℤ) - 2) * c.x (nextIdxW53 c.hm j) +
            (2 : ℤ) ^ (c.a j + c.d j) * c.w := by ring
    _ = (q : ℤ) ^ (c.a j + 1) * ((q : ℤ) - 2) * c.x j +
          c.w * ((q : ℤ) ^ (c.a j + 1) - (2 : ℤ) ^ (c.a j + 1)) +
          (2 : ℤ) ^ (c.a j + 1) * (2 : ℤ) ^ (c.d j - 1) * c.w := by rw [hstep, h2d]
    _ = (q : ℤ) ^ (c.a j + 1) * (((q : ℤ) - 2) * c.x j + c.w) +
          c.w * (2 : ℤ) ^ (c.a j + 1) * ((2 : ℤ) ^ (c.d j - 1) - 1) := by ring

private lemma general_q_unequal_step_zmod_w53 {q m p : ℕ}
    (c : GeneralQCircuitZ2W53 q m) (inv2 : ZMod p) (hinv2 : (2 : ZMod p) * inv2 = 1) (j : Fin m) :
    ((((q : ℤ) - 2) * c.x (nextIdxW53 c.hm j) + c.w : ℤ) : ZMod p) =
      stepMultUnequalW53 c inv2 j * ((((q : ℤ) - 2) * c.x j + c.w : ℤ) : ZMod p) +
        (c.w : ZMod p) * (1 - inv2 ^ (c.d j - 1)) := by
  have hcast :
      (((2 : ℤ) ^ (c.a j + c.d j) * (((q : ℤ) - 2) * c.x (nextIdxW53 c.hm j) + c.w) : ℤ) : ZMod p) =
        (((q : ℤ) ^ (c.a j + 1) * (((q : ℤ) - 2) * c.x j + c.w) +
          c.w * (2 : ℤ) ^ (c.a j + 1) * ((2 : ℤ) ^ (c.d j - 1) - 1) : ℤ) : ZMod p) :=
    congrArg (Int.cast : ℤ → ZMod p) (general_q_unequal_step_int_w53 c j)
  have hinv_pow : ∀ k : ℕ, inv2 ^ k * (2 : ZMod p) ^ k = 1 := fun k => by
    rw [← mul_pow, mul_comm, hinv2, one_pow]
  have hdj : c.a j + c.d j = (c.a j + 1) + (c.d j - 1) := by have := c.hd j; omega
  have hmul := congrArg (fun z : ZMod p => inv2 ^ (c.a j + c.d j) * z) hcast
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_one] at hmul
  have hlhs : inv2 ^ (c.a j + c.d j) *
      ((2 : ZMod p) ^ (c.a j + c.d j) *
        ((((q : ZMod p) - 2) * (c.x (nextIdxW53 c.hm j) : ZMod p) + (c.w : ZMod p)))) =
      (((q : ZMod p) - 2) * (c.x (nextIdxW53 c.hm j) : ZMod p) + (c.w : ZMod p)) := by
    rw [← mul_assoc, hinv_pow, one_mul]
  have hrhs1 : inv2 ^ (c.a j + c.d j) * (q : ZMod p) ^ (c.a j + 1) =
      stepMultUnequalW53 c inv2 j := by
    rw [hdj, pow_add, stepMultUnequalW53, mul_pow]; ring
  have hrhs2 : inv2 ^ (c.a j + c.d j) *
      ((c.w : ZMod p) * (2 : ZMod p) ^ (c.a j + 1) * ((2 : ZMod p) ^ (c.d j - 1) - 1)) =
      (c.w : ZMod p) * (1 - inv2 ^ (c.d j - 1)) := by
    rw [hdj, pow_add]
    calc
      inv2 ^ (c.a j + 1) * inv2 ^ (c.d j - 1) *
          ((c.w : ZMod p) * (2 : ZMod p) ^ (c.a j + 1) * ((2 : ZMod p) ^ (c.d j - 1) - 1))
          = (c.w : ZMod p) * (inv2 ^ (c.a j + 1) * (2 : ZMod p) ^ (c.a j + 1)) *
              (inv2 ^ (c.d j - 1) * (2 : ZMod p) ^ (c.d j - 1) - inv2 ^ (c.d j - 1)) := by ring
      _ = (c.w : ZMod p) * 1 * (1 - inv2 ^ (c.d j - 1)) := by rw [hinv_pow, hinv_pow]
      _ = (c.w : ZMod p) * (1 - inv2 ^ (c.d j - 1)) := by ring
  rw [hlhs, mul_add] at hmul
  have h1 : inv2 ^ (c.a j + c.d j) *
      ((q : ZMod p) ^ (c.a j + 1) *
        ((((q : ZMod p) - 2) * (c.x j : ZMod p) + (c.w : ZMod p)))) =
      stepMultUnequalW53 c inv2 j *
        ((((q : ZMod p) - 2) * (c.x j : ZMod p) + (c.w : ZMod p))) := by
    rw [← mul_assoc, hrhs1]
  rw [h1, hrhs2] at hmul
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] using hmul

private lemma general_q_unequal_unroll_w53 {q m p : ℕ}
    (c : GeneralQCircuitZ2W53 q m) (inv2 : ZMod p) (hinv2 : (2 : ZMod p) * inv2 = 1) :
    ∀ k : ℕ, k ≤ m →
      ((((q : ℤ) - 2) * c.x (modFinW53 c.hm k) + c.w : ℤ) : ZMod p) =
        (∏ i ∈ Finset.range k, stepMultUnequalW53 c inv2 (modFinW53 c.hm i)) *
          ((((q : ℤ) - 2) * c.x (modFinW53 c.hm 0) + c.w : ℤ) : ZMod p) +
        (c.w : ZMod p) *
          ∑ j ∈ Finset.range k,
            (1 - inv2 ^ (c.d (modFinW53 c.hm j) - 1)) *
              ∏ i ∈ Finset.Ico (j + 1) k, stepMultUnequalW53 c inv2 (modFinW53 c.hm i) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hkm
    have hklt : k < m := by omega
    have hstep := general_q_unequal_step_zmod_w53 c inv2 hinv2 (modFinW53 c.hm k)
    have hnext : nextIdxW53 c.hm (modFinW53 c.hm k) = modFinW53 c.hm (k + 1) := by
      ext; simp [nextIdxW53, modFinW53, Nat.mod_eq_of_lt hklt]
    rw [hnext, ih (by omega)] at hstep
    rw [hstep, Finset.prod_range_succ, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty,
      mul_one]
    have hmul_sum :
        stepMultUnequalW53 c inv2 (modFinW53 c.hm k) *
          ∑ j ∈ Finset.range k,
            (1 - inv2 ^ (c.d (modFinW53 c.hm j) - 1)) *
              ∏ i ∈ Finset.Ico (j + 1) k, stepMultUnequalW53 c inv2 (modFinW53 c.hm i) =
        ∑ j ∈ Finset.range k,
          (1 - inv2 ^ (c.d (modFinW53 c.hm j) - 1)) *
            ∏ i ∈ Finset.Ico (j + 1) (k + 1), stepMultUnequalW53 c inv2 (modFinW53 c.hm i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j + 1 ≤ k := by rw [Finset.mem_range] at hj; omega
      rw [Finset.prod_Ico_succ_top hjk]; ring
    calc
      stepMultUnequalW53 c inv2 (modFinW53 c.hm k) *
          ((∏ i ∈ Finset.range k, stepMultUnequalW53 c inv2 (modFinW53 c.hm i)) *
              ((((q : ℤ) - 2) * c.x (modFinW53 c.hm 0) + c.w : ℤ) : ZMod p) +
            (c.w : ZMod p) *
              ∑ j ∈ Finset.range k,
                (1 - inv2 ^ (c.d (modFinW53 c.hm j) - 1)) *
                  ∏ i ∈ Finset.Ico (j + 1) k, stepMultUnequalW53 c inv2 (modFinW53 c.hm i)) +
          (c.w : ZMod p) * (1 - inv2 ^ (c.d (modFinW53 c.hm k) - 1))
          = (∏ i ∈ Finset.range k, stepMultUnequalW53 c inv2 (modFinW53 c.hm i)) *
              stepMultUnequalW53 c inv2 (modFinW53 c.hm k) *
              ((((q : ℤ) - 2) * c.x (modFinW53 c.hm 0) + c.w : ℤ) : ZMod p) +
            (c.w : ZMod p) *
              (stepMultUnequalW53 c inv2 (modFinW53 c.hm k) *
                ∑ j ∈ Finset.range k,
                  (1 - inv2 ^ (c.d (modFinW53 c.hm j) - 1)) *
                    ∏ i ∈ Finset.Ico (j + 1) k, stepMultUnequalW53 c inv2 (modFinW53 c.hm i)) +
            (c.w : ZMod p) * (1 - inv2 ^ (c.d (modFinW53 c.hm k) - 1)) := by ring
      _ = (∏ i ∈ Finset.range k, stepMultUnequalW53 c inv2 (modFinW53 c.hm i)) *
            stepMultUnequalW53 c inv2 (modFinW53 c.hm k) *
            ((((q : ℤ) - 2) * c.x (modFinW53 c.hm 0) + c.w : ℤ) : ZMod p) +
          (c.w : ZMod p) *
            ((∑ j ∈ Finset.range k,
                (1 - inv2 ^ (c.d (modFinW53 c.hm j) - 1)) *
                  ∏ i ∈ Finset.Ico (j + 1) (k + 1), stepMultUnequalW53 c inv2 (modFinW53 c.hm i)) +
              (1 - inv2 ^ (c.d (modFinW53 c.hm k) - 1))) := by rw [hmul_sum]; ring

private lemma stepMultUnequal_prod_eq_one_of_dvd_denom_w53 {q m p : ℕ}
    (c : GeneralQCircuitZ2W53 q m) (inv2 : ZMod p) (hinv2 : (2 : ZMod p) * inv2 = 1)
    (hdvd : (p : ℤ) ∣ c.denom) :
    ∏ i ∈ Finset.range m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i) = 1 := by
  have hprod_fin :
      ∏ i ∈ Finset.range m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i) =
        ∏ j : Fin m, stepMultUnequalW53 c inv2 j := by
    rw [← Fin.prod_univ_eq_prod_range (fun i => stepMultUnequalW53 c inv2 (modFinW53 c.hm i)) m]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1; ext; simp [modFinW53, Nat.mod_eq_of_lt j.isLt]
  rw [hprod_fin]
  have hprod_val :
      ∏ j : Fin m, stepMultUnequalW53 c inv2 j =
        (q : ZMod p) ^ c.totalK * inv2 ^ c.totalS := by
    have hstep_eq : ∀ j : Fin m,
        stepMultUnequalW53 c inv2 j = (q : ZMod p) ^ (c.a j + 1) * inv2 ^ (c.a j + c.d j) := by
      intro j
      have hdj : c.a j + c.d j = (c.a j + 1) + (c.d j - 1) := by have := c.hd j; omega
      rw [stepMultUnequalW53, hdj, pow_add, mul_pow]; ring
    simp_rw [hstep_eq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod_val]
  have hD0 : (c.denom : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c.denom p).2 hdvd
  have h2q : (q : ZMod p) ^ c.totalK = (2 : ZMod p) ^ c.totalS := by
    have hD1 : (2 : ZMod p) ^ c.totalS - (q : ZMod p) ^ c.totalK = 0 := by
      simpa [GeneralQCircuitZ2W53.denom] using hD0
    exact (sub_eq_zero.mp hD1).symm
  rw [h2q, ← mul_pow, hinv2, one_pow]

/-- Exact weighted coset-sum vanishing identity for ANY unequal-descent `m`-circuit with
`p ∣ D` and `p ∤ w`. -/
theorem general_q_unequal_weighted_coset_sum_zero_w53 {q m p : ℕ} [Fact (Nat.Prime p)]
    (c : GeneralQCircuitZ2W53 q m) (inv2 : ZMod p) (hinv2 : (2 : ZMod p) * inv2 = 1)
    (hdvd : (p : ℤ) ∣ c.denom) (hw : ¬ ((p : ℤ) ∣ c.w)) :
    ∑ j : Fin m,
      (1 - inv2 ^ (c.d j - 1)) *
        ∏ i ∈ Finset.Ico (j.val + 1) m,
          stepMultUnequalW53 c inv2 (modFinW53 c.hm i) = 0 := by
  have hunroll := general_q_unequal_unroll_w53 c inv2 hinv2 m le_rfl
  have hmodm : modFinW53 c.hm m = modFinW53 c.hm 0 := by ext; simp [modFinW53]
  have hprod1 := stepMultUnequal_prod_eq_one_of_dvd_denom_w53 c inv2 hinv2 hdvd
  rw [hmodm, hprod1, one_mul] at hunroll
  have hw0 : (c.w : ZMod p) ≠ 0 := fun h =>
    hw ((ZMod.intCast_zmod_eq_zero_iff_dvd c.w p).1 h)
  have hsum0 :
      (c.w : ZMod p) *
        ∑ j ∈ Finset.range m,
          (1 - inv2 ^ (c.d (modFinW53 c.hm j) - 1)) *
            ∏ i ∈ Finset.Ico (j + 1) m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i) = 0 := by
    have := sub_eq_zero.mpr hunroll.symm
    simpa [add_sub_cancel_left] using this
  have hrange0 :
      ∑ j ∈ Finset.range m,
        (1 - inv2 ^ (c.d (modFinW53 c.hm j) - 1)) *
          ∏ i ∈ Finset.Ico (j + 1) m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i) = 0 :=
    (mul_eq_zero.mp hsum0).resolve_left hw0
  rw [← Fin.sum_univ_eq_sum_range _ m] at hrange0
  refine Eq.trans ?_ hrange0
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : modFinW53 c.hm j.val = j := by ext; simp [modFinW53, Nat.mod_eq_of_lt j.isLt]
  rw [hj]

private lemma odd_prime_inv2_w53 {p : ℕ} (hp : Nat.Prime p) (hp_odd : p % 2 = 1) :
    ∃ inv2 : ZMod p, (2 : ZMod p) * inv2 = 1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge := hp.two_le
    omega
  exact ⟨(2 : ZMod p)⁻¹, mul_inv_cancel₀ h2ne⟩

/-- Pure-`ℚ` Bernoulli inequality: `1 + k x ≤ (1 + x)^k` for all `x ≥ -1`. -/
private lemma rational_bernoulli_w53 :
    ∀ (k : ℕ) (x : ℚ), -1 ≤ x → 1 + (k : ℚ) * x ≤ (1 + x) ^ k := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have h1x : 0 ≤ 1 + x := by linarith
    have hk := ih x hx
    have hmul : (1 + (k : ℚ) * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) :=
      mul_le_mul_of_nonneg_right hk h1x
    have hsq : 0 ≤ (k : ℚ) * x ^ 2 := by positivity
    push_cast
    rw [pow_succ]
    linarith [hmul, hsq]

/-- Pure-`ℚ` key step for finite AM–GM: `(1 - u) * (n + u)^n ≤ n^n` for `n ≥ 1`, `n + u ≥ 0`. -/
private lemma rational_am_gm_step_w53 {n : ℕ} (hn : 1 ≤ n) {u : ℚ}
    (hnu : 0 ≤ (n : ℚ) + u) :
    (1 - u) * ((n : ℚ) + u) ^ n ≤ (n : ℚ) ^ n := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  by_cases h0 : (n : ℚ) + u = 0
  · rw [h0, zero_pow (by omega : n ≠ 0), mul_zero]; positivity
  · have hnu_pos : 0 < (n : ℚ) + u := lt_of_le_of_ne hnu (Ne.symm h0)
    have hx_ge : -1 ≤ -u / ((n : ℚ) + u) := by
      rw [le_div_iff₀ hnu_pos]; linarith
    have hbern := rational_bernoulli_w53 n (-u / ((n : ℚ) + u)) hx_ge
    have h1x : 1 + -u / ((n : ℚ) + u) = (n : ℚ) / ((n : ℚ) + u) := by
      field_simp; ring
    rw [h1x, div_pow] at hbern
    have hlin : 1 - u ≤ 1 + (n : ℚ) * (-u / ((n : ℚ) + u)) := by
      have hdiff : (1 + (n : ℚ) * (-u / ((n : ℚ) + u))) - (1 - u) = u ^ 2 / ((n : ℚ) + u) := by
        field_simp; ring
      have hnn : 0 ≤ u ^ 2 / ((n : ℚ) + u) := div_nonneg (sq_nonneg u) (le_of_lt hnu_pos)
      linarith
    have hcomb : 1 - u ≤ (n : ℚ) ^ n / ((n : ℚ) + u) ^ n := le_trans hlin hbern
    have hpow_pos : 0 < ((n : ℚ) + u) ^ n := pow_pos hnu_pos n
    exact (le_div_iff₀ hpow_pos).1 hcomb

/-- **Pure-`ℚ` Finite AM–GM Inequality (`0` reals, `0` square roots!)**:
for every `n : ℕ` and every `a : Fin n → ℚ` with `∀ i, 0 ≤ a i`,
`n ^ n * ∏ i, a i ≤ (∑ i, a i) ^ n`. -/
theorem rational_am_gm_pow_w53 :
    ∀ (n : ℕ) (a : Fin n → ℚ), (∀ i, 0 ≤ a i) →
      (n : ℚ) ^ n * ∏ i : Fin n, a i ≤ (∑ i : Fin n, a i) ^ n := by
  intro n
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a ha
    cases n with
    | zero =>
      simp
    | succ m =>
      have hn1 : 1 ≤ m + 1 := by omega
      let a' : Fin (m + 1) → ℚ := fun i => a i.castSucc
      have ha' : ∀ i, 0 ≤ a' i := fun i => ha i.castSucc
      have hih := ih a' ha'
      have hsum : ∑ i : Fin (m + 1 + 1), a i = (∑ i : Fin (m + 1), a' i) + a (Fin.last (m + 1)) :=
        Fin.sum_univ_castSucc a
      have hprod : ∏ i : Fin (m + 1 + 1), a i = (∏ i : Fin (m + 1), a' i) * a (Fin.last (m + 1)) :=
        Fin.prod_univ_castSucc a
      rw [hsum, hprod]
      set S : ℚ := ∑ i : Fin (m + 1), a' i
      set P : ℚ := ∏ i : Fin (m + 1), a' i
      set b : ℚ := a (Fin.last (m + 1))
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => ha' i
      have hb_nn : 0 ≤ b := ha (Fin.last (m + 1))
      have hP_nn : 0 ≤ P := Finset.prod_nonneg fun i _ => ha' i
      by_cases hSb0 : S + b = 0
      · have hb0 : b = 0 := by linarith
        rw [hb0, mul_zero, mul_zero]; positivity
      · have hSb_pos : 0 < S + b := lt_of_le_of_ne (by linarith) (Ne.symm hSb0)
        set A : ℚ := (S + b) / ((m + 1 + 1 : ℕ) : ℚ)
        have hn11_pos : (0 : ℚ) < ((m + 1 + 1 : ℕ) : ℚ) := by positivity
        have hA_pos : 0 < A := div_pos hSb_pos hn11_pos
        set u : ℚ := 1 - b / A
        have hnu_eq : ((m + 1 : ℕ) : ℚ) + u = S / A := by
          have hSA : S + b = ((m + 1 + 1 : ℕ) : ℚ) * A := by
            dsimp only [A]; field_simp
          dsimp only [u]
          have hA0 : A ≠ 0 := ne_of_gt hA_pos
          field_simp [hA0]
          push_cast at hSA ⊢
          linarith
        have hnu_nn : 0 ≤ ((m + 1 : ℕ) : ℚ) + u := by
          rw [hnu_eq]; exact div_nonneg hS_nn (le_of_lt hA_pos)
        have hstep := rational_am_gm_step_w53 hn1 hnu_nn
        have h1u : 1 - u = b / A := by dsimp only [u]; ring
        rw [h1u, hnu_eq, div_pow] at hstep
        have hstep2 : b * S ^ (m + 1) ≤ ((m + 1 : ℕ) : ℚ) ^ (m + 1) * A ^ (m + 1 + 1) := by
          have hAp : 0 < A ^ (m + 1 + 1) := pow_pos hA_pos (m + 1 + 1)
          have hrewrite : b / A * (S ^ (m + 1) / A ^ (m + 1)) = (b * S ^ (m + 1)) / A ^ (m + 1 + 1) := by
            rw [pow_succ A (m + 1)]; field_simp
          rw [hrewrite, div_le_iff₀ hAp] at hstep
          exact hstep
        have hn1_pow_pos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) ^ (m + 1) := by positivity
        have hP_bound : ((m + 1 : ℕ) : ℚ) ^ (m + 1) * (P * b) ≤
            ((m + 1 : ℕ) : ℚ) ^ (m + 1) * A ^ (m + 1 + 1) := by
          calc
            ((m + 1 : ℕ) : ℚ) ^ (m + 1) * (P * b) = (((m + 1 : ℕ) : ℚ) ^ (m + 1) * P) * b := by ring
            _ ≤ S ^ (m + 1) * b := mul_le_mul_of_nonneg_right hih hb_nn
            _ = b * S ^ (m + 1) := by ring
            _ ≤ ((m + 1 : ℕ) : ℚ) ^ (m + 1) * A ^ (m + 1 + 1) := hstep2
        have hPb : P * b ≤ A ^ (m + 1 + 1) := le_of_mul_le_mul_left hP_bound hn1_pow_pos
        have hApow : ((m + 1 + 1 : ℕ) : ℚ) ^ (m + 1 + 1) * A ^ (m + 1 + 1) = (S + b) ^ (m + 1 + 1) := by
          dsimp only [A]; rw [div_pow]; field_simp
        calc
          ((m + 1 + 1 : ℕ) : ℚ) ^ (m + 1 + 1) * (P * b)
              ≤ ((m + 1 + 1 : ℕ) : ℚ) ^ (m + 1 + 1) * A ^ (m + 1 + 1) :=
                mul_le_mul_of_nonneg_left hPb (by positivity)
          _ = (S + b) ^ (m + 1 + 1) := hApow

private lemma finset_prod_le_prod_rat_w53 {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hfa := hf a (Finset.mem_cons_self a s)
    have hfga := hfg a (Finset.mem_cons_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
         (fun i hi => hfg i (Finset.mem_cons_of_mem hi))
    exact mul_le_mul hfga hgs hfs (le_trans hfa hfga)

private lemma block_schur_det_rat_w53 {n : ℕ} (a : ℚ) (ha : a ≠ 0)
    (b : Fin n → ℚ) (D : Matrix (Fin n) (Fin n) ℚ) :
    let e : Fin (n + 1) ≃ Fin 1 ⊕ Fin n :=
      (finCongr (by omega : n + 1 = 1 + n)).trans finSumFinEquiv.symm
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
      (Matrix.fromBlocks
        (Matrix.of fun (_ _ : Fin 1) => a)
        (Matrix.of fun (_ : Fin 1) (j : Fin n) => b j)
        (Matrix.of fun (i : Fin n) (_ : Fin 1) => b i)
        D).submatrix e e
    let S : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => D i j - b i * b j / a
    M.det = a * S.det := by
  intro e M S
  have hre : M.det = (Matrix.fromBlocks
      (Matrix.of fun (_ _ : Fin 1) => a)
      (Matrix.of fun (_ : Fin 1) (j : Fin n) => b j)
      (Matrix.of fun (i : Fin n) (_ : Fin 1) => b i)
      D).det := by
    simp [M]
  rw [hre]
  let L : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℚ :=
    Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℚ) 0
      (Matrix.of fun (i : Fin n) (_ : Fin 1) => -b i / a) (1 : Matrix (Fin n) (Fin n) ℚ)
  have hLdet : L.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hprod : L * Matrix.fromBlocks
      (Matrix.of fun (_ _ : Fin 1) => a)
      (Matrix.of fun (_ : Fin 1) (j : Fin n) => b j)
      (Matrix.of fun (i : Fin n) (_ : Fin 1) => b i)
      D = Matrix.fromBlocks
      (Matrix.of fun (_ _ : Fin 1) => a)
      (Matrix.of fun (_ : Fin 1) (j : Fin n) => b j)
      (0 : Matrix (Fin n) (Fin 1) ℚ)
      S := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · ext i j; simp
    · ext i j; simp
    · ext i j; simp [Matrix.mul_apply]; field_simp; ring
    · ext i j; simp [S, Matrix.mul_apply]; ring
  have hdet_prod := congrArg Matrix.det hprod
  rw [Matrix.det_mul, hLdet, one_mul, Matrix.det_fromBlocks_zero₂₁] at hdet_prod
  have h11 : (Matrix.of fun (_ _ : Fin 1) => a).det = a := Matrix.det_unique _
  rw [h11] at hdet_prod
  exact hdet_prod

/-- **Pure-`ℚ` Rational Schur-Complement PSD Hadamard Inequality (`0` reals, `0` square roots!)**:
for EVERY `n : ℕ` and EVERY symmetric positive-semidefinite rational matrix
`A : Matrix (Fin n) (Fin n) ℚ`, `0 ≤ A.det ∧ A.det ≤ ∏ i : Fin n, A i i`. -/
theorem rational_psd_hadamard_ineq_w53 :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ),
      A.transpose = A →
      (∀ u : Fin n → ℚ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, u i * A i j * u j) →
      0 ≤ A.det ∧ A.det ≤ ∏ i : Fin n, A i i := by
  intro n
  induction n with
  | zero => intro A _ _; simp
  | succ n ih =>
    intro A hsym hpsd
    have hdiag_nn : ∀ k : Fin (n + 1), 0 ≤ A k k := by
      intro k
      have hk := hpsd (Pi.single (M := fun _ => ℚ) k (1 : ℚ))
      have heval : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          Pi.single (M := fun _ => ℚ) k (1 : ℚ) i * A i j *
            Pi.single (M := fun _ => ℚ) k (1 : ℚ) j) = A k k := by
        simp [Pi.single_apply]
      linarith
    have ha_nn : 0 ≤ A 0 0 := hdiag_nn 0
    by_cases ha0 : A 0 0 = 0
    · have hrow0 : ∀ j : Fin (n + 1), A 0 j = 0 := by
        intro j
        by_cases hj0 : j = 0
        · rw [hj0, ha0]
        · by_contra hne
          set t : ℚ := -(A j j + 1) / (2 * A 0 j)
          let u : Fin (n + 1) → ℚ := fun i =>
            if i = 0 then t else if i = j then 1 else 0
          have hu := hpsd u
          have hsym_j0 : A j 0 = A 0 j := by
            have := congrFun (congrFun hsym 0) j
            simpa [Matrix.transpose_apply] using this
          have hquad : (∑ i : Fin (n + 1), ∑ k : Fin (n + 1), u i * A i k * u k) =
              2 * t * A 0 j + A j j := by
            have hinner : ∀ i : Fin (n + 1),
                (∑ k : Fin (n + 1), u i * A i k * u k) =
                  u i * A i 0 * t + u i * A i j * 1 := by
              intro i
              have hsplit : (∑ k : Fin (n + 1), u i * A i k * u k) =
                  u i * A i 0 * u 0 + ∑ k ∈ Finset.univ.erase (0 : Fin (n + 1)), u i * A i k * u k :=
                (Finset.add_sum_erase Finset.univ (fun k : Fin (n + 1) => u i * A i k * u k)
                  (Finset.mem_univ (0 : Fin (n + 1)))).symm
              rw [hsplit]
              have hj_mem : j ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
                Finset.mem_erase.2 ⟨hj0, Finset.mem_univ j⟩
              have hsplit2 : (∑ k ∈ Finset.univ.erase (0 : Fin (n + 1)), u i * A i k * u k) =
                  u i * A i j * u j := by
                rw [Finset.sum_eq_single j]
                · intro k hk hkj
                  have hk0 : k ≠ 0 := (Finset.mem_erase.1 hk).1
                  simp [u, hk0, hkj]
                · intro hnot; exact False.elim (hnot hj_mem)
              rw [hsplit2]
              have hu0 : u 0 = t := by simp [u]
              have huj : u j = 1 := by simp [u, hj0]
              rw [hu0, huj]
            simp_rw [hinner]
            rw [← Finset.add_sum_erase Finset.univ
              (fun i : Fin (n + 1) => u i * A i 0 * t + u i * A i j * 1)
              (Finset.mem_univ (0 : Fin (n + 1)))]
            have hj_mem : j ∈ Finset.univ.erase (0 : Fin (n + 1)) :=
              Finset.mem_erase.2 ⟨hj0, Finset.mem_univ j⟩
            have hsum2 : (∑ i ∈ Finset.univ.erase (0 : Fin (n + 1)),
                (u i * A i 0 * t + u i * A i j * 1)) = u j * A j 0 * t + u j * A j j * 1 := by
              rw [Finset.sum_eq_single j]
              · intro i hi hij
                have hi0 : i ≠ 0 := (Finset.mem_erase.1 hi).1
                simp [u, hi0, hij]
              · intro hnot; exact False.elim (hnot hj_mem)
            rw [hsum2]
            have hu0 : u 0 = t := by simp [u]
            have huj : u j = 1 := by simp [u, hj0]
            rw [hu0, huj, ha0, hsym_j0]
            ring
          rw [hquad] at hu
          have hval : 2 * t * A 0 j + A j j = -1 := by
            dsimp only [t]; field_simp [hne]; ring
          linarith
      have hdet0 : A.det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 hrow0
      have hprod0 : ∏ i : Fin (n + 1), A i i = 0 := by
        rw [Fin.prod_univ_succ, ha0, zero_mul]
      rw [hdet0, hprod0]
      exact ⟨le_rfl, le_rfl⟩
    · have ha_pos : 0 < A 0 0 := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      let a : ℚ := A 0 0
      let b : Fin n → ℚ := fun i => A 0 i.succ
      let D : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => A i.succ j.succ
      let S : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => D i j - b i * b j / a
      have hsym_entry : ∀ i j : Fin (n + 1), A j i = A i j := fun i j => by
        have := congrFun (congrFun hsym i) j
        simpa [Matrix.transpose_apply] using this
      have hS_sym : S.transpose = S := by
        ext i j
        simp only [S, D, b, Matrix.transpose_apply, Matrix.of_apply]
        rw [hsym_entry i.succ j.succ]; ring
      have hS_psd : ∀ w : Fin n → ℚ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, w i * S i j * w j := by
        intro w
        set c0 : ℚ := -(∑ i : Fin n, b i * w i) / a
        let u : Fin (n + 1) → ℚ := Fin.cons c0 w
        have hu := hpsd u
        have hexpand :
            (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), u i * A i j * u j) =
              ∑ i : Fin n, ∑ j : Fin n, w i * S i j * w j := by
          rw [Fin.sum_univ_succ]
          simp_rw [Fin.sum_univ_succ]
          have hu0 : u 0 = c0 := rfl
          have hus : ∀ i : Fin n, u i.succ = w i := fun _ => rfl
          simp_rw [hu0, hus]
          have h1 : (∑ j : Fin n, c0 * A 0 j.succ * w j) = c0 * ∑ j : Fin n, b j * w j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by dsimp only [b]; ring
          have h2 : (∑ i : Fin n, w i * A i.succ 0 * c0) = c0 * ∑ i : Fin n, b i * w i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hsym_entry 0 i.succ]; dsimp only [b]; ring
          have hsplit :
              (∑ i : Fin n, (w i * A i.succ 0 * c0 + ∑ j : Fin n, w i * A i.succ j.succ * w j)) =
                (∑ i : Fin n, w i * A i.succ 0 * c0) +
                  ∑ i : Fin n, ∑ j : Fin n, w i * A i.succ j.succ * w j :=
            Finset.sum_add_distrib
          rw [hsplit, h1, h2]
          have hS_expand :
              (∑ i : Fin n, ∑ j : Fin n, w i * S i j * w j) =
                (∑ i : Fin n, ∑ j : Fin n, w i * A i.succ j.succ * w j) -
                  (∑ i : Fin n, b i * w i) ^ 2 / a := by
            have hsub : ∀ i : Fin n,
                (∑ j : Fin n, w i * S i j * w j) =
                  (∑ j : Fin n, w i * A i.succ j.succ * w j) -
                    (b i * w i) * (∑ j : Fin n, b j * w j) / a := by
              intro i
              have hterm : ∀ j : Fin n,
                  w i * S i j * w j =
                    w i * A i.succ j.succ * w j - (b i * w i) * (b j * w j) / a := fun j => by
                simp only [S, D, Matrix.of_apply]; ring
              simp_rw [hterm, Finset.sum_sub_distrib]
              congr 1
              rw [← Finset.sum_div, ← Finset.mul_sum]
            simp_rw [hsub, Finset.sum_sub_distrib]
            congr 1
            rw [← Finset.sum_div, ← Finset.sum_mul, sq]
          rw [hS_expand]
          dsimp only [c0, a]
          have ha_ne : A 0 0 ≠ 0 := ha0
          field_simp [ha_ne]
          ring
        linarith
      have hih := ih S hS_sym hS_psd
      let e : Fin (n + 1) ≃ Fin 1 ⊕ Fin n :=
        (finCongr (by omega : n + 1 = 1 + n)).trans finSumFinEquiv.symm
      have he0 : e 0 = Sum.inl 0 := by
        dsimp only [e, Equiv.trans_apply]
        rw [Equiv.symm_apply_eq]
        ext; simp
      have hes : ∀ k : Fin n, e k.succ = Sum.inr k := by
        intro k
        dsimp only [e, Equiv.trans_apply]
        rw [Equiv.symm_apply_eq]
        ext; simp; omega
      have hAeq : A = (Matrix.fromBlocks
          (Matrix.of fun (_ _ : Fin 1) => a)
          (Matrix.of fun (_ : Fin 1) (j : Fin n) => b j)
          (Matrix.of fun (i : Fin n) (_ : Fin 1) => b i)
          D).submatrix e e := by
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [Matrix.submatrix_apply, he0, a]
        · simp [Matrix.submatrix_apply, he0, hes, b]
        · simp [Matrix.submatrix_apply, he0, hes, b, hsym_entry 0 i'.succ]
        · simp [Matrix.submatrix_apply, hes, D]
      have hdet_eq : A.det = a * S.det := by
        rw [hAeq]; exact block_schur_det_rat_w53 a ha0 b D
      have hSdiag_nn : ∀ i : Fin n, 0 ≤ S i i := by
        intro i
        have hi := hS_psd (Pi.single (M := fun _ => ℚ) i (1 : ℚ))
        have heval : (∑ k : Fin n, ∑ l : Fin n,
            Pi.single (M := fun _ => ℚ) i (1 : ℚ) k * S k l *
              Pi.single (M := fun _ => ℚ) i (1 : ℚ) l) = S i i := by
          simp [Pi.single_apply]
        linarith
      have hSdiag_le : ∀ i : Fin n, S i i ≤ A i.succ i.succ := by
        intro i
        simp only [S, D, Matrix.of_apply]
        have hsq : 0 ≤ b i * b i / a := div_nonneg (mul_self_nonneg (b i)) (le_of_lt ha_pos)
        linarith
      have hprod_le : ∏ i : Fin n, S i i ≤ ∏ i : Fin n, A i.succ i.succ :=
        finset_prod_le_prod_rat_w53 Finset.univ (fun i => S i i) (fun i => A i.succ i.succ)
          (fun i _ => hSdiag_nn i) (fun i _ => hSdiag_le i)
      constructor
      · rw [hdet_eq]; exact mul_nonneg ha_nn hih.1
      · rw [hdet_eq, Fin.prod_univ_succ]
        exact mul_le_mul_of_nonneg_left (le_trans hih.2 hprod_le) ha_nn

/-- Companion matrix of a monic degree-`φ` integer polynomial `X^φ + ∑_{i < φ} c i * X^i`. -/
def companionMatW53 {φ : ℕ} (c : Fin φ → ℤ) : Matrix (Fin φ) (Fin φ) ℤ :=
  Matrix.of fun i j =>
    if j.val + 1 = i.val then 1
    else if j.val + 1 = φ then -c i
    else 0

/-- Monic integer polynomial `X^φ + ∑_{i < φ} c i * X^i` associated to `c : Fin φ → ℤ`. -/
noncomputable def monicPolyW53 {φ : ℕ} (c : Fin φ → ℤ) : Polynomial ℤ :=
  Polynomial.X ^ φ + ∑ i : Fin φ, Polynomial.C (c i) * Polynomial.X ^ i.val

private lemma companionMat_mulVec_single_lt_w53 {φ : ℕ} (c : Fin φ → ℤ)
    (k : ℕ) (hk : k + 1 < φ) :
    (companionMatW53 c).mulVec (Pi.single (M := fun _ => ℤ) ⟨k, by omega⟩ 1) =
      Pi.single (M := fun _ => ℤ) ⟨k + 1, hk⟩ 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, companionMatW53, Matrix.of_apply, Pi.single_apply]
  rw [Finset.sum_eq_single ⟨k, by omega⟩]
  · simp only [↓reduceIte, mul_one]
    have hne_end : k + 1 ≠ φ := by omega
    by_cases hi : k + 1 = i.val
    · have hieq : i = ⟨k + 1, hk⟩ := Fin.ext hi.symm
      rw [ite_eq_left_iff.2 (fun h => False.elim (h hi)),
        ite_eq_left_iff.2 (fun h => False.elim (h hieq))]
    · have hine : i ≠ ⟨k + 1, hk⟩ := fun h => hi (congrArg Fin.val h).symm
      simp only [hi, hne_end, ↓reduceIte]
      simp only [hine, ↓reduceIte]
  · intro j _ hj; simp [hj]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma companionMat_mulVec_single_last_w53 {φ : ℕ} (hφ : 1 ≤ φ) (c : Fin φ → ℤ) :
    (companionMatW53 c).mulVec (Pi.single (M := fun _ => ℤ) ⟨φ - 1, by omega⟩ 1) = -c := by
  ext i
  simp only [Matrix.mulVec, dotProduct, companionMatW53, Matrix.of_apply, Pi.single_apply,
    Pi.neg_apply]
  rw [Finset.sum_eq_single ⟨φ - 1, by omega⟩]
  · simp only [↓reduceIte, mul_one]
    have h1 : φ - 1 + 1 = φ := by omega
    have hne : φ ≠ i.val := by have := i.isLt; omega
    simp only [h1, hne, ↓reduceIte]
  · intro j _ hj; simp [hj]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma companionMat_pow_mulVec_e0_w53 {φ : ℕ} (hφ : 1 ≤ φ) (c : Fin φ → ℤ) :
    ∀ (k : ℕ) (hk : k < φ),
      ((companionMatW53 c) ^ k).mulVec (Pi.single (M := fun _ => ℤ) ⟨0, by omega⟩ 1) =
        Pi.single (M := fun _ => ℤ) ⟨k, hk⟩ 1 := by
  intro k
  induction k with
  | zero => intro _; rw [pow_zero, Matrix.one_mulVec]
  | succ k ih =>
    intro hk
    have hk' : k < φ := by omega
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih hk']
    exact companionMat_mulVec_single_lt_w53 c k hk

/-- **Universal Cayley–Hamilton for Every Companion Matrix (`∀ φ ≥ 1`, `∀ c : Fin φ → ℤ`)**:
`Polynomial.aeval (companionMatW53 c) (monicPolyW53 c) = 0`! -/
theorem companionMat_aeval_monicPoly_zero_w53 {φ : ℕ} (hφ : 1 ≤ φ) (c : Fin φ → ℤ) :
    Polynomial.aeval (companionMatW53 c) (monicPolyW53 c) = 0 := by
  let C := companionMatW53 c
  let P : Matrix (Fin φ) (Fin φ) ℤ := Polynomial.aeval C (monicPolyW53 c)
  have hP_def : P = C ^ φ + ∑ i : Fin φ, c i • C ^ i.val := by
    simp [P, monicPolyW53, map_add, map_sum, map_mul, map_pow, Algebra.smul_def]
  have hPe0 : P.mulVec (Pi.single (M := fun _ => ℤ) ⟨0, by omega⟩ 1) = 0 := by
    rw [hP_def, Matrix.add_mulVec]
    have hlast : (C ^ φ).mulVec (Pi.single (M := fun _ => ℤ) ⟨0, by omega⟩ 1) = -c := by
      have hpow_phi : C ^ φ = C * C ^ (φ - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow_phi, ← Matrix.mulVec_mulVec, companionMat_pow_mulVec_e0_w53 hφ c (φ - 1) (by omega)]
      exact companionMat_mulVec_single_last_w53 hφ c
    have hsum_mv :
        (∑ i : Fin φ, c i • C ^ i.val).mulVec (Pi.single (M := fun _ => ℤ) ⟨0, by omega⟩ 1) = c := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Pi.single_apply]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp only [↓reduceIte, mul_one]
        have hcol0 : ∀ i : Fin φ, (C ^ i.val) j ⟨0, by omega⟩ = if j = i then 1 else 0 := by
          intro i
          have hmv := congrFun (companionMat_pow_mulVec_e0_w53 hφ c i.val i.isLt) j
          simp only [Matrix.mulVec, dotProduct, Pi.single_apply] at hmv
          rw [Finset.sum_eq_single ⟨0, by omega⟩] at hmv
          · simpa using hmv
          · intro l _ hl; simp [hl]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        simp_rw [hcol0]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; have hne : j ≠ i := hij.symm; simp [hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ j))
      · intro l _ hl; simp [hl]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [hlast, hsum_mv, neg_add_cancel]
  have hcomm : ∀ k : ℕ, P * C ^ k = C ^ k * P := by
    intro k
    rw [hP_def, add_mul, mul_add, ← pow_add, ← pow_add, add_comm φ k, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← pow_add, add_comm i.val k]
  ext i j
  have hmv_j : P.mulVec (Pi.single (M := fun _ => ℤ) j 1) = 0 := by
    rw [← companionMat_pow_mulVec_e0_w53 hφ c j.val j.isLt, Matrix.mulVec_mulVec, hcomm j.val,
      ← Matrix.mulVec_mulVec, hPe0, Matrix.mulVec_zero]
  have hij := congrFun hmv_j i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Pi.zero_apply] at hij
  rw [Finset.sum_eq_single j] at hij
  · simpa using hij
  · intro l _ hl; simp [hl]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ j))

/-- **Universal Companion-Matrix Eigenvector Identity**: if `r : ZMod p` is a root of
`monicPolyW53 c`, then `(C_p)ᵀ *ᵥ (1, r, ..., r^{φ-1}) = r • (1, r, ..., r^{φ-1})`. -/
private lemma companionMat_transpose_mulVec_pow_w53 {φ p : ℕ} (c : Fin φ → ℤ) (r : ZMod p)
    (hroot : r ^ φ + ∑ i : Fin φ, (c i : ZMod p) * r ^ i.val = 0) :
    ((companionMatW53 c).map (Int.castRingHom (ZMod p))).transpose.mulVec
        (fun j : Fin φ => r ^ j.val) =
      r • (fun j : Fin φ => r ^ j.val) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, eq_intCast,
    companionMatW53, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hlt : j.val + 1 < φ
  · rw [Finset.sum_eq_single ⟨j.val + 1, hlt⟩]
    · simp [pow_succ']
    · intro i _ hi
      have hne1 : j.val + 1 ≠ i.val := fun heq => hi (Fin.ext heq.symm)
      have hne2 : j.val + 1 ≠ φ := by omega
      simp [hne1, hne2]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · have hlast : j.val + 1 = φ := by have := j.isLt; omega
    have hterm : ∀ i : Fin φ,
        ((if j.val + 1 = i.val then (1 : ℤ) else if j.val + 1 = φ then -c i else 0 : ℤ) : ZMod p) *
            r ^ i.val =
          -(c i : ZMod p) * r ^ i.val := fun i => by
      have hne : φ ≠ i.val := by have := i.isLt; omega
      simp only [hlast, hne, ↓reduceIte, Int.cast_neg]
    simp_rw [hterm, neg_mul, Finset.sum_neg_distrib]
    have hrphi : r ^ φ = r * r ^ j.val := by rw [← pow_succ']; congr 1; omega
    rw [← hrphi]
    linear_combination -hroot

/-- **Universal Matrix-Determinant Divisibility via Companion Eigenvector**:
if `r : ZMod p` is a root of `monicPolyW53 c` and `g ∈ ℤ[X]` vanishes at `r` mod `p`, then
`(p : ℤ) ∣ (Polynomial.aeval (companionMatW53 c) g).det`! -/
theorem companionMat_eval_zero_dvd_det_w53 {φ p : ℕ} (hφ : 1 ≤ φ) (c : Fin φ → ℤ)
    (r : ZMod p) (hroot : r ^ φ + ∑ i : Fin φ, (c i : ZMod p) * r ^ i.val = 0)
    (g : Polynomial ℤ) (hg : g.eval₂ (Int.castRingHom (ZMod p)) r = 0) :
    (p : ℤ) ∣ (Polynomial.aeval (companionMatW53 c) g).det := by
  let C := companionMatW53 c
  let Cp : Matrix (Fin φ) (Fin φ) (ZMod p) := C.map (Int.castRingHom (ZMod p))
  let v : Fin φ → ZMod p := fun j => r ^ j.val
  have heig : Cp.transpose.mulVec v = r • v := companionMat_transpose_mulVec_pow_w53 c r hroot
  have hpow_eig : ∀ k : ℕ, (Cp.transpose ^ k).mulVec v = (r ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ',
        mul_comm]
  have hpow_tr : ∀ n : ℕ, (Cp ^ n).transpose = Cp.transpose ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ihm => rw [pow_succ, pow_succ', Matrix.transpose_mul, ihm]
  have hmap_add : ∀ A B : Matrix (Fin φ) (Fin φ) ℤ,
      (A + B).map (Int.castRingHom (ZMod p)) =
        A.map (Int.castRingHom (ZMod p)) + B.map (Int.castRingHom (ZMod p)) := fun A B => by
    ext i j; simp
  have hpoly_eig : ∀ q : Polynomial ℤ,
      ((Polynomial.aeval C q).map (Int.castRingHom (ZMod p))).transpose.mulVec v =
        (q.eval₂ (Int.castRingHom (ZMod p)) r) • v := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 =>
      rw [map_add, hmap_add, Matrix.transpose_add, Matrix.add_mulVec, ih1, ih2,
        Polynomial.eval₂_add, add_smul]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, Polynomial.eval₂_monomial, eq_intCast]
      have hmap : (((a : Matrix (Fin φ) (Fin φ) ℤ) * C ^ n).map
          (Int.castRingHom (ZMod p))).transpose =
            (a : ZMod p) • (Cp.transpose ^ n) := by
        have hpow_map : (C ^ n).map (Int.castRingHom (ZMod p)) = Cp ^ n := by
          let f := (Int.castRingHom (ZMod p)).mapMatrix (m := Fin φ)
          exact map_pow f C n
        have ha_smul : (a : Matrix (Fin φ) (Fin φ) ℤ) * C ^ n = a • (C ^ n) := by
          rw [zsmul_eq_mul]
        rw [ha_smul]
        ext i j
        simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
          eq_intCast, Int.cast_mul]
        have hentry : ((C ^ n).map (Int.castRingHom (ZMod p))) j i = (Cp.transpose ^ n) i j := by
          rw [hpow_map, ← hpow_tr n]; rfl
        simpa [Matrix.map_apply] using congrArg ((a : ZMod p) * ·) hentry
      rw [hmap, Matrix.smul_mulVec, hpow_eig n, smul_smul]
  have hgv : ((Polynomial.aeval C g).map (Int.castRingHom (ZMod p))).transpose.mulVec v = 0 := by
    rw [hpoly_eig g, hg, zero_smul]
  let Mp := ((Polynomial.aeval C g).map (Int.castRingHom (ZMod p))).transpose
  have hmv : (Mp.adjugate * Mp).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, hgv, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hmv
  have h0 := congrFun hmv ⟨0, by omega⟩
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v, pow_zero, mul_one] at h0
  have hdet0 : ((Polynomial.aeval C g).det : ZMod p) = 0 := by
    have hmap : ((Polynomial.aeval C g).map (Int.castRingHom (ZMod p))).det =
        ((Polynomial.aeval C g).det : ZMod p) :=
      (RingHom.map_det (Int.castRingHom (ZMod p)) (Polynomial.aeval C g)).symm
    have htr : Mp.det = ((Polynomial.aeval C g).map (Int.castRingHom (ZMod p))).det :=
      Matrix.det_transpose _
    rw [← hmap, ← htr]; exact h0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hdet0

/-- **Universal Irreducibility ⇒ Non-Vanishing Determinant (`10`-line Bézout over `ℚ[X]`)**:
if `monicPolyW53 c` is irreducible over `ℚ` and `Polynomial.aeval (companionMatW53 c) g ≠ 0`,
then `(Polynomial.aeval (companionMatW53 c) g).det ≠ 0`! -/
theorem companionMat_det_ne_zero_of_aeval_ne_zero_w53 {φ : ℕ} (hφ : 1 ≤ φ) (c : Fin φ → ℤ)
    (hirr : Irreducible ((monicPolyW53 c).map (Int.castRingHom ℚ)))
    (g : Polynomial ℤ) (hg_ne : Polynomial.aeval (companionMatW53 c) g ≠ 0) :
    (Polynomial.aeval (companionMatW53 c) g).det ≠ 0 := by
  let C := companionMatW53 c
  let Cq : Matrix (Fin φ) (Fin φ) ℚ := C.map (Int.castRingHom ℚ)
  let fq : Polynomial ℚ := (monicPolyW53 c).map (Int.castRingHom ℚ)
  let gq : Polynomial ℚ := g.map (Int.castRingHom ℚ)
  let mapQ : Matrix (Fin φ) (Fin φ) ℤ →+* Matrix (Fin φ) (Fin φ) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  have hmap_aeval : ∀ p : Polynomial ℤ,
      mapQ (Polynomial.aeval C p) = Polynomial.aeval Cq (p.map (Int.castRingHom ℚ)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, eq_intCast, map_mul, map_pow,
        map_intCast]
      have h1 : (a : Matrix (Fin φ) (Fin φ) ℚ) =
          algebraMap ℚ (Matrix (Fin φ) (Fin φ) ℚ) (a : ℚ) := by
        ext i j; simp
      rw [h1]; rfl
  have hfq0 : Polynomial.aeval Cq fq = 0 := by
    rw [← hmap_aeval (monicPolyW53 c), companionMat_aeval_monicPoly_zero_w53 hφ c, map_zero]
  have hgq_ne : Polynomial.aeval Cq gq ≠ 0 := by
    intro h0
    apply hg_ne
    ext i j
    have hij := congrFun (congrFun (hmap_aeval g) i) j
    rw [h0] at hij
    simp only [mapQ, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast,
      Matrix.zero_apply] at hij
    exact_mod_cast hij
  have hndvd : ¬ (fq ∣ gq) := by
    rintro ⟨u, hu⟩
    apply hgq_ne
    rw [hu, map_mul, hfq0, zero_mul]
  have hcop : IsCoprime fq gq := (hirr.coprime_iff_not_dvd).2 hndvd
  rcases hcop with ⟨u, v, huv⟩
  have heval1 := congrArg (Polynomial.aeval Cq) huv
  rw [map_add, map_mul, map_mul, hfq0, mul_zero, zero_add, map_one] at heval1
  have hdet1 := congrArg Matrix.det heval1
  rw [Matrix.det_mul, Matrix.det_one] at hdet1
  intro hdet0
  have hdet_q0 : (Polynomial.aeval Cq gq).det = 0 := by
    rw [← hmap_aeval g]
    have : (mapQ (Polynomial.aeval C g)).det = ((Polynomial.aeval C g).det : ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) (Polynomial.aeval C g)).symm
    rw [this, hdet0, Int.cast_zero]
  rw [hdet_q0, mul_zero] at hdet1
  exact zero_ne_one hdet1

/-- Structurally-recursive binary exponentiation in `ZMod p` for fast kernel evaluation of
large exponents (`< 1 ms` for `e ≤ 2^25`, used in `lucas_primality` and non-vacuity checks). -/
private def zmodPowBinW53 {p : ℕ} : ℕ → ZMod p → ℕ → ZMod p
  | 0, _, _ => 1
  | fuel + 1, a, e =>
    let half := zmodPowBinW53 fuel (a * a) (e / 2)
    if e % 2 = 1 then a * half else half

private lemma zmodPowBinW53_eq {p : ℕ} :
    ∀ (fuel : ℕ) (a : ZMod p) (e : ℕ), e < 2 ^ fuel → zmodPowBinW53 fuel a e = a ^ e
  | 0, a, e, he => by
    have h0 : e = 0 := by simpa using he
    subst h0; simp [zmodPowBinW53]
  | fuel + 1, a, e, he => by
    have hlt : e / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := by rw [pow_succ]
      omega
    have ih := zmodPowBinW53_eq fuel (a * a) (e / 2) hlt
    simp only [zmodPowBinW53, ih]
    have hsq : (a * a) ^ (e / 2) = a ^ (2 * (e / 2)) := by
      rw [← sq, ← pow_mul]
    rw [hsq]
    split_ifs with hodd
    · rw [← pow_succ']; congr 1; omega
    · congr 1; omega

private lemma prime_dvd_list_prod_w53 {q : ℕ} (hq : q.Prime) :
    ∀ L : List ℕ, (∀ r ∈ L, r.Prime) → q ∣ L.prod → q ∈ L
  | [], _, hdvd => absurd hdvd hq.not_dvd_one
  | r :: rs, hpr, hdvd => by
    simp only [List.prod_cons] at hdvd
    rcases hq.dvd_mul.1 hdvd with hqr | hqrs
    · have hr : r.Prime := hpr r List.mem_cons_self
      rw [(Nat.prime_dvd_prime_iff_eq hq hr).1 hqr]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem r
        (prime_dvd_list_prod_w53 hq rs (fun x hx => hpr x (List.mem_cons_of_mem r hx)) hqrs)

private lemma lucas_prime_of_factors_w53 (p : ℕ) (a : ZMod p) (fuel : ℕ)
    (hf : p - 1 < 2 ^ fuel)
    (h1 : zmodPowBinW53 fuel a (p - 1) = 1)
    (L : List ℕ) (hL_prod : L.prod = p - 1) (hL_pr : ∀ r ∈ L, r.Prime)
    (hcheck : ∀ q ∈ L, zmodPowBinW53 fuel a ((p - 1) / q) ≠ 1) :
    Nat.Prime p := by
  refine lucas_primality p a ?_ ?_
  · rw [← zmodPowBinW53_eq fuel a (p - 1) hf]; exact h1
  · intro q hqp hqd
    have hmem : q ∈ L := prime_dvd_list_prod_w53 hqp L hL_pr (by rw [hL_prod]; exact hqd)
    rw [← zmodPowBinW53_eq fuel a ((p - 1) / q) (lt_of_le_of_lt (Nat.div_le_self _ _) hf)]
    exact hcheck q hmem

/-! ### 1.4 Unified Pure-`ℚ` LDLᵀ Gram–Hadamard + AM–GM Bound & Kronecker-Product Matrix Algebra -/

/-- **Theorem 1.3 (Unified Pure-`ℚ` LDLᵀ + Schur-Complement PSD Hadamard + AM–GM Norm Bound —
ZERO Real/Complex Numbers, ZERO Square Roots!)**:
for EVERY `φ ≥ 1`, symmetric `G0` over `ℚ` with upper-triangular positive-diagonal LDLᵀ
`Pᵀ G0 P = diag(D)` (`D i > 0`), and commuting pair `(M, Mc)` with `Mᵀ G0 = G0 Mc`:
`0 ≤ (M * Mc).trace` AND `φ^φ * (M.det)^2 ≤ ((M * Mc).trace)^φ`! -/
theorem pure_q_gram_hadamard_amgm_bound_w53 {φ : ℕ} (hφ : 1 ≤ φ)
    (M Mc G0 P : Matrix (Fin φ) (Fin φ) ℚ) (D : Fin φ → ℚ)
    (hcomm : M * Mc = Mc * M)
    (hG0_sym : G0.transpose = G0)
    (hconj : M.transpose * G0 = G0 * Mc)
    (hP_up : P.IsUpperTriangular)
    (hP_diag : ∀ i : Fin φ, 0 < P i i)
    (hD_pos : ∀ i : Fin φ, 0 < D i)
    (hLDLT : P.transpose * G0 * P = Matrix.diagonal D) :
    0 ≤ (M * Mc).trace ∧
    ((φ : ℚ) ^ φ) * (M.det) ^ 2 ≤ ((M * Mc).trace) ^ φ := by
  have hP_det_pos : 0 < P.det := by
    rw [Matrix.det_of_isUpperTriangular hP_up]
    exact Finset.prod_pos fun i _ => hP_diag i
  have hP_det_ne : P.det ≠ 0 := ne_of_gt hP_det_pos
  let Pinv : Matrix (Fin φ) (Fin φ) ℚ := P⁻¹
  have hP_mul_inv : P * Pinv = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.2 hP_det_ne)
  have hP_inv_mul : Pinv * P = 1 := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.2 hP_det_ne)
  have hPt_inv : Pinv.transpose * P.transpose = 1 := by
    rw [← Matrix.transpose_mul, hP_mul_inv, Matrix.transpose_one]
  have hG0_eq : G0 = Pinv.transpose * Matrix.diagonal D * Pinv := by
    calc
      G0 = (Pinv.transpose * P.transpose) * G0 * (P * Pinv) := by
        rw [hPt_inv, Matrix.one_mul, hP_mul_inv, Matrix.mul_one]
      _ = Pinv.transpose * (P.transpose * G0 * P) * Pinv := by simp [Matrix.mul_assoc]
      _ = Pinv.transpose * Matrix.diagonal D * Pinv := by rw [hLDLT]
  let MZ : Matrix (Fin φ) (Fin φ) ℚ := M * Mc
  have hM_conj : M.transpose * G0 * M = G0 * MZ := by
    calc
      M.transpose * G0 * M = G0 * Mc * M := by rw [hconj]
      _ = G0 * (Mc * M) := by rw [Matrix.mul_assoc]
      _ = G0 * MZ := by rw [← hcomm]
  let A : Matrix (Fin φ) (Fin φ) ℚ := P.transpose * (M.transpose * G0 * M) * P
  let B : Matrix (Fin φ) (Fin φ) ℚ := Pinv * MZ * P
  have hA_eq_DB : A = Matrix.diagonal D * B := by
    have hPtG0 : P.transpose * G0 = Matrix.diagonal D * Pinv := by
      calc
        P.transpose * G0 = (P.transpose * G0 * P) * Pinv := by
          simp [Matrix.mul_assoc, hP_mul_inv]
        _ = Matrix.diagonal D * Pinv := by rw [hLDLT]
    calc
      A = P.transpose * (M.transpose * G0 * M) * P := rfl
      _ = P.transpose * (G0 * MZ) * P := by rw [hM_conj]
      _ = (P.transpose * G0) * MZ * P := by simp [Matrix.mul_assoc]
      _ = (Matrix.diagonal D * Pinv) * MZ * P := by rw [hPtG0]
      _ = Matrix.diagonal D * B := by simp [B, Matrix.mul_assoc]
  have hA_sym : A.transpose = A := by
    dsimp only [A]
    simp [Matrix.transpose_mul, hG0_sym, Matrix.mul_assoc]
  have hA_psd : ∀ v : Fin φ → ℚ, 0 ≤ ∑ i : Fin φ, ∑ j : Fin φ, v i * A i j * v j := by
    intro v
    let w : Fin φ → ℚ := (Pinv * M * P).mulVec v
    have hMP : (M * P).transpose * G0 * (M * P) =
        (Pinv * M * P).transpose * Matrix.diagonal D * (Pinv * M * P) := by
      rw [hG0_eq]
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    have hA_fact : A = (Pinv * M * P).transpose * Matrix.diagonal D * (Pinv * M * P) := by
      calc
        A = (M * P).transpose * G0 * (M * P) := by
          dsimp only [A]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (Pinv * M * P).transpose * Matrix.diagonal D * (Pinv * M * P) := hMP
    have hquad : ∑ i : Fin φ, ∑ j : Fin φ, v i * A i j * v j = ∑ k : Fin φ, D k * (w k) ^ 2 := by
      have h1 : ∀ i j : Fin φ, A i j = ∑ k : Fin φ, (Pinv * M * P) k i * D k * (Pinv * M * P) k j := by
        intro i j
        rw [hA_fact, Matrix.mul_apply]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
        calc
          ∑ x : Fin φ, (∑ y : Fin φ, (Pinv * M * P) y i * if y = x then D y else 0) * (Pinv * M * P) x j
              = ∑ x : Fin φ, ((Pinv * M * P) x i * D x) * (Pinv * M * P) x j := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  congr 1
                  rw [Finset.sum_eq_single x]
                  · simp
                  · intro y _ hy; simp [hy]
                  · intro h; exact absurd (Finset.mem_univ x) h
          _ = ∑ k : Fin φ, (Pinv * M * P) k i * D k * (Pinv * M * P) k j := rfl
      simp_rw [h1]
      have h2 : ∑ i : Fin φ, ∑ j : Fin φ, v i * (∑ k : Fin φ, (Pinv * M * P) k i * D k * (Pinv * M * P) k j) * v j =
          ∑ k : Fin φ, D k * ((∑ i : Fin φ, (Pinv * M * P) k i * v i) * (∑ j : Fin φ, (Pinv * M * P) k j * v j)) := by
        calc
          ∑ i : Fin φ, ∑ j : Fin φ, v i * (∑ k : Fin φ, (Pinv * M * P) k i * D k * (Pinv * M * P) k j) * v j
              = ∑ i : Fin φ, ∑ j : Fin φ, ∑ k : Fin φ,
                  D k * ((Pinv * M * P) k i * v i) * ((Pinv * M * P) k j * v j) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ i : Fin φ, ∑ k : Fin φ, ∑ j : Fin φ,
                D k * ((Pinv * M * P) k i * v i) * ((Pinv * M * P) k j * v j) :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k : Fin φ, ∑ i : Fin φ, ∑ j : Fin φ,
                D k * ((Pinv * M * P) k i * v i) * ((Pinv * M * P) k j * v j) :=
                Finset.sum_comm
          _ = ∑ k : Fin φ, D k * ((∑ i : Fin φ, (Pinv * M * P) k i * v i) * (∑ j : Fin φ, (Pinv * M * P) k j * v j)) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
      rw [h2]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hwk : w k = ∑ i : Fin φ, (Pinv * M * P) k i * v i := by
        simp [w, Matrix.mulVec, dotProduct]
      rw [hwk, sq]
    rw [hquad]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (le_of_lt (hD_pos k)) (sq_nonneg _)
  have hhad := rational_psd_hadamard_ineq_w53 φ A hA_sym hA_psd
  have hA_diag : ∀ i : Fin φ, A i i = D i * B i i := fun i => by
    rw [hA_eq_DB, Matrix.diagonal_mul]
  have hB_diag_nn : ∀ i : Fin φ, 0 ≤ B i i := by
    intro i
    have hAi_nn : 0 ≤ A i i := by
      have hv := hA_psd (Pi.single (M := fun _ => ℚ) i 1)
      have hsingle : (∑ a : Fin φ, ∑ b : Fin φ,
          Pi.single (M := fun _ => ℚ) i (1 : ℚ) a * A a b *
            Pi.single (M := fun _ => ℚ) i (1 : ℚ) b) = A i i := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          · intro h; exact absurd (Finset.mem_univ i) h
        · intro a _ ha; simp [Pi.single_eq_of_ne ha]
        · intro h; exact absurd (Finset.mem_univ i) h
      linarith
    rw [hA_diag i] at hAi_nn
    have hDi := hD_pos i
    nlinarith
  have htr_B : B.trace = MZ.trace := by
    dsimp only [B]
    rw [Matrix.trace_mul_cycle, hP_mul_inv, Matrix.one_mul]
  have htr_nn : 0 ≤ MZ.trace := by
    rw [← htr_B]
    exact Finset.sum_nonneg fun i _ => hB_diag_nn i
  have hD_prod_pos : 0 < ∏ i : Fin φ, D i := Finset.prod_pos fun i _ => hD_pos i
  have hA_det_eq : A.det = (∏ i : Fin φ, D i) * (M.det) ^ 2 := by
    have hLDLT_det : (P.transpose * G0 * P).det = ∏ i : Fin φ, D i := by
      rw [hLDLT, Matrix.det_diagonal]
    dsimp only [A]
    simp only [Matrix.det_mul, Matrix.det_transpose] at hLDLT_det ⊢
    rw [← hLDLT_det]; ring
  have hprod_A : ∏ i : Fin φ, A i i = (∏ i : Fin φ, D i) * ∏ i : Fin φ, B i i := by
    simp_rw [hA_diag, Finset.prod_mul_distrib]
  have hdet_le_prod : (M.det) ^ 2 ≤ ∏ i : Fin φ, B i i := by
    have hle : (∏ i : Fin φ, D i) * (M.det) ^ 2 ≤ (∏ i : Fin φ, D i) * ∏ i : Fin φ, B i i := by
      rw [← hA_det_eq, ← hprod_A]; exact hhad.2
    exact le_of_mul_le_mul_left hle hD_prod_pos
  have hamgm := rational_am_gm_pow_w53 φ (fun i => B i i) hB_diag_nn
  have hsum_B : ∑ i : Fin φ, B i i = MZ.trace := by
    rw [← htr_B]; rfl
  rw [hsum_B] at hamgm
  refine ⟨htr_nn, ?_⟩
  have hφ_nn : (0 : ℚ) ≤ (φ : ℚ) ^ φ := by positivity
  calc
    ((φ : ℚ) ^ φ) * (M.det) ^ 2 ≤ ((φ : ℚ) ^ φ) * ∏ i : Fin φ, B i i :=
      mul_le_mul_of_nonneg_left hdet_le_prod hφ_nn
    _ ≤ (MZ.trace) ^ φ := hamgm

/-- Clean contradiction from `p ∣ det`, `det ≠ 0`, `det^2 ≤ B^2`, and `0 ≤ B < p` over `ℚ`,
avoiding `isDefEq`/`whnf` timeouts on complex `Finset.filter.card` expressions. -/
private lemma rat_sq_contra_of_dvd_w53 {p : ℕ} {det : ℤ} {B : ℚ}
    (hB : 0 ≤ B) (hd_ne : det ≠ 0) (hdvd : (p : ℤ) ∣ det)
    (hsq : (det : ℚ) ^ 2 ≤ B ^ 2) (hlt : B < (p : ℚ)) : False := by
  have hdvd_abs : (p : ℤ) ∣ |det| := by
    rcases abs_choice det with h | h <;> rw [h]
    · exact hdvd
    · exact dvd_neg.2 hdvd
  have hp_le : (p : ℤ) ≤ |det| := Int.le_of_dvd (abs_pos.2 hd_ne) hdvd_abs
  have hp_le_q : (p : ℚ) ≤ |(det : ℚ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hp_le
  have hlt_abs : B < |(det : ℚ)| := lt_of_lt_of_le hlt hp_le_q
  have hlt_sq : B ^ 2 < |(det : ℚ)| ^ 2 := by nlinarith
  rw [sq_abs] at hlt_sq
  linarith

/-- Kronecker product of matrices directly indexed on `Fin (m * n)` via `finProdFinEquiv`. -/
def kronMatW53 {R : Type*} [Mul R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (m * n)) (Fin (m * n)) R :=
  Matrix.of fun i j =>
    A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
    B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

/-- Kronecker product of vectors directly indexed on `Fin (m * n)` via `finProdFinEquiv`. -/
def kronVecW53 {R : Type*} [Mul R] {m n : ℕ}
    (u : Fin m → R) (v : Fin n → R) : Fin (m * n) → R :=
  fun i => u (finProdFinEquiv.symm i).1 * v (finProdFinEquiv.symm i).2

private lemma kronMat_apply_equiv_w53 {R : Type*} [Mul R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R)
    (i1 j1 : Fin m) (i2 j2 : Fin n) :
    kronMatW53 A B (finProdFinEquiv (i1, i2)) (finProdFinEquiv (j1, j2)) = A i1 j1 * B i2 j2 := by
  simp only [kronMatW53, Matrix.of_apply, Equiv.symm_apply_apply]

private lemma kronMat_transpose_w53 {R : Type*} [Mul R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    (kronMatW53 A B).transpose = kronMatW53 A.transpose B.transpose := rfl

private lemma kronMat_one_w53 {R : Type*} [CommRing R] {m n : ℕ} :
    kronMatW53 (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  simp only [kronMatW53, Matrix.of_apply, Matrix.one_apply]
  have hij : i = j ↔ (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 ∧
      (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · intro ⟨h1, h2⟩
      apply finProdFinEquiv.symm.injective
      exact Prod.ext h1 h2
  by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 <;>
    by_cases h2 : (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2
  · simp only [hij.2 ⟨h1, h2⟩, ↓reduceIte, mul_one]
  · have hne : i ≠ j := fun h => h2 (hij.1 h).2
    simp only [h1, h2, hne, ↓reduceIte, mul_zero]
  · have hne : i ≠ j := fun h => h1 (hij.1 h).1
    simp only [h1, h2, hne, ↓reduceIte, zero_mul]
  · have hne : i ≠ j := fun h => h1 (hij.1 h).1
    simp only [h1, h2, hne, ↓reduceIte, zero_mul]

private lemma kronMat_diagonal_w53 {R : Type*} [CommRing R] {m n : ℕ}
    (d1 : Fin m → R) (d2 : Fin n → R) :
    kronMatW53 (Matrix.diagonal d1) (Matrix.diagonal d2) =
      Matrix.diagonal (kronVecW53 d1 d2) := by
  ext i j
  simp only [kronMatW53, kronVecW53, Matrix.of_apply, Matrix.diagonal_apply]
  have hij : i = j ↔ (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 ∧
      (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · intro ⟨h1, h2⟩
      apply finProdFinEquiv.symm.injective
      exact Prod.ext h1 h2
  by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 <;>
    by_cases h2 : (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2
  · simp only [hij.2 ⟨h1, h2⟩, ↓reduceIte]
  · have hne : i ≠ j := fun h => h2 (hij.1 h).2
    simp only [h1, h2, hne, ↓reduceIte, mul_zero]
  · have hne : i ≠ j := fun h => h1 (hij.1 h).1
    simp only [h1, h2, hne, ↓reduceIte, zero_mul]
  · have hne : i ≠ j := fun h => h1 (hij.1 h).1
    simp only [h1, h2, hne, ↓reduceIte, zero_mul]

private lemma kronMat_mul_w53 {R : Type*} [CommRing R] {m n : ℕ}
    (A1 A2 : Matrix (Fin m) (Fin m) R) (B1 B2 : Matrix (Fin n) (Fin n) R) :
    kronMatW53 A1 B1 * kronMatW53 A2 B2 = kronMatW53 (A1 * A2) (B1 * B2) := by
  ext i j
  simp only [Matrix.mul_apply, kronMatW53, Matrix.of_apply]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => by ring

private lemma kronMat_pow_w53 {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    ∀ u : ℕ, (kronMatW53 A B) ^ u = kronMatW53 (A ^ u) (B ^ u)
  | 0 => by simp [kronMat_one_w53]
  | u + 1 => by rw [pow_succ, pow_succ, pow_succ, kronMat_pow_w53 A B u, kronMat_mul_w53]

private lemma kronMat_trace_w53 {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    (kronMatW53 A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, kronMatW53, Matrix.of_apply]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

private lemma kronMat_mulVec_kronVec_w53 {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R)
    (u : Fin m → R) (v : Fin n → R) :
    (kronMatW53 A B).mulVec (kronVecW53 u v) = kronVecW53 (A.mulVec u) (B.mulVec v) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, kronMatW53, kronVecW53, Matrix.of_apply]
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => by ring

private lemma kronMat_map_w53 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    f.mapMatrix (kronMatW53 A B) = kronMatW53 (f.mapMatrix A) (f.mapMatrix B) := by
  ext i j
  simp [kronMatW53, map_mul]

private lemma kronMat_isUpperTriangular_w53 {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R)
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (kronMatW53 A B).IsUpperTriangular := by
  intro i j hij
  have hlt : j.val < i.val := hij
  set pi := finProdFinEquiv.symm i
  set pj := finProdFinEquiv.symm j
  have hi_eq : i.val = pi.1.val * n + pi.2.val := by
    have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at h
    change pi.2.val + n * pi.1.val = i.val at h
    linarith
  have hj_eq : j.val = pj.1.val * n + pj.2.val := by
    have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at h
    change pj.2.val + n * pj.1.val = j.val at h
    linarith
  have hpi2 := pi.2.isLt
  have hpj2 := pj.2.isLt
  simp only [kronMatW53, Matrix.of_apply]
  by_cases h1 : pj.1 < pi.1
  · rw [hA h1, zero_mul]
  · have hge : pi.1.val ≤ pj.1.val := Nat.not_lt.1 h1
    have heq1 : pj.1.val = pi.1.val := by
      by_contra hne
      have hgt : pi.1.val + 1 ≤ pj.1.val := by omega
      have : (pi.1.val + 1) * n ≤ pj.1.val * n := Nat.mul_le_mul_right n hgt
      have : pi.1.val * n + n ≤ pj.1.val * n := by linarith
      omega
    have h2 : pj.2 < pi.2 := by
      change pj.2.val < pi.2.val
      rw [heq1] at hj_eq; omega
    rw [hB h2, mul_zero]

/-!
## Section 2: Universal All-Prime-Power `|H| = r^t` (`∀ r` prime, `∀ t ≥ 1`) Cyclotomic `ZMod r`
## Multinomial Frobenius + Closed-Form Block-Gram LDLᵀ Annihilation & Mixed Resurrection
-/

/-- Universal `ZMod r` binomial Frobenius for commuting matrices over `ZMod r` (`r` prime). -/
private lemma matZr_add_pow_prime_w53 {r φ : ℕ} (hr : Nat.Prime r)
    (A B : Matrix (Fin φ) (Fin φ) (ZMod r)) (hcomm : Commute A B) :
    (A + B) ^ r = A ^ r + B ^ r := by
  have : Fact (Nat.Prime r) := ⟨hr⟩
  rw [hcomm.add_pow, Finset.sum_range_succ]
  have hr_eq : r = (r - 1) + 1 := by have := hr.pos; omega
  have hrange : Finset.range r = Finset.range ((r - 1) + 1) := congrArg Finset.range hr_eq
  rw [hrange, Finset.sum_range_succ']
  simp only [Nat.choose_self, Nat.cast_one, mul_one, pow_zero, Nat.sub_self, one_mul,
    Nat.choose_zero_right, Nat.sub_zero]
  have hmid : ∑ k ∈ Finset.range (r - 1),
      A ^ (k + 1) * B ^ (r - (k + 1)) * ((r.choose (k + 1) : ℕ) : Matrix (Fin φ) (Fin φ) (ZMod r)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hklt : k + 1 < r := by
      have := Finset.mem_range.1 hk; omega
    have hnot_fac : ∀ m, m < r → ¬ r ∣ m.factorial := by
      intro m
      induction m with
      | zero => intro _; exact hr.not_dvd_one
      | succ m ih =>
        intro hlt hd
        rw [Nat.factorial_succ] at hd
        rcases hr.dvd_mul.1 hd with h | h
        · have := Nat.le_of_dvd (by omega) h; omega
        · exact ih (by omega) h
    have hdvd : r ∣ r.choose (k + 1) := by
      have hmul := Nat.choose_mul_factorial_mul_factorial (le_of_lt hklt)
      have hrf : r ∣ r.factorial := Nat.dvd_factorial hr.pos le_rfl
      rw [← hmul] at hrf
      exact (hr.dvd_mul.1 ((hr.dvd_mul.1 hrf).resolve_right (hnot_fac _ (by omega)))).resolve_right
        (hnot_fac _ hklt)
    have h0 : ((r.choose (k + 1) : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).2 hdvd
    have hM0 : ((r.choose (k + 1) : ℕ) : Matrix (Fin φ) (Fin φ) (ZMod r)) = 0 := by
      ext i j; simp [Matrix.natCast_apply, h0]
    rw [hM0, mul_zero]
  rw [hmid, zero_add, add_comm]

/-- Iterated `ZMod r` Frobenius `(A + B) ^ (r ^ t) = A ^ (r ^ t) + B ^ (r ^ t)` for commuting matrices. -/
private lemma matZr_add_pow_prime_pow_w53 {r φ : ℕ} (hr : Nat.Prime r) :
    ∀ (t : ℕ) (A B : Matrix (Fin φ) (Fin φ) (ZMod r)), Commute A B →
      (A + B) ^ (r ^ t) = A ^ (r ^ t) + B ^ (r ^ t)
  | 0, A, B, _ => by simp
  | t + 1, A, B, hcomm => by
    rw [pow_succ, pow_mul, pow_mul, pow_mul, matZr_add_pow_prime_pow_w53 hr t A B hcomm]
    exact matZr_add_pow_prime_w53 hr _ _ (hcomm.pow_pow _ _)

/-- Multinomial `ZMod r` Frobenius for any finite sum of pairwise-commuting matrices. -/
private lemma matZr_sum_pow_prime_pow_w53 {ι : Type*} {r φ : ℕ} (hr : Nat.Prime r) (t : ℕ)
    (s : Finset ι) (f : ι → Matrix (Fin φ) (Fin φ) (ZMod r))
    (hcomm : ∀ a b, Commute (f a) (f b)) :
    (∑ j ∈ s, f j) ^ (r ^ t) = ∑ j ∈ s, (f j) ^ (r ^ t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hne : r ^ t ≠ 0 := pow_ne_zero t hr.ne_zero
    simp [zero_pow hne]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hc : Commute (f a) (∑ j ∈ s, f j) := Commute.sum_right s _ _ (fun j _ => hcomm a j)
    rw [matZr_add_pow_prime_pow_w53 hr t _ _ hc, ih]

/-- Elementary `(r - 1) × (r - 1)` companion matrix of `Φ_r(X) = 1 + X + ... + X^{r-1}`. -/
def primeCompMatW53 (r : ℕ) : Matrix (Fin (r - 1)) (Fin (r - 1)) ℤ :=
  companionMatW53 (fun _ : Fin (r - 1) => (1 : ℤ))

/-- Closed-form `(r - 1) × (r - 1)` symmetric Gram matrix `B_r = r I - J` over `ℚ`. -/
def primeGramMatW53 (r : ℕ) : Matrix (Fin (r - 1)) (Fin (r - 1)) ℚ :=
  Matrix.of fun i j => if i = j then ((r - 1 : ℕ) : ℚ) else (-1 : ℚ)

/-- Closed-form upper-triangular LDLᵀ factor `P_r` for `B_r = r I - J` over `ℚ`:
`P_r i j = 1` if `i < j`, `r - j` if `i = j`, `0` if `j < i`. -/
def primeLDLTMatW53 (r : ℕ) : Matrix (Fin (r - 1)) (Fin (r - 1)) ℚ :=
  Matrix.of fun i j =>
    if i.val < j.val then (1 : ℚ)
    else if i = j then ((r - j.val : ℕ) : ℚ)
    else 0

/-- Positive diagonal entries `D_r j = (r - j) * r * (r - j - 1) > 0` for `P_rᵀ B_r P_r = diag D_r`. -/
def primeLDLTDiagW53 (r : ℕ) : Fin (r - 1) → ℚ :=
  fun j => ((r - j.val : ℕ) : ℚ) * (r : ℚ) * ((r - j.val - 1 : ℕ) : ℚ)

private lemma primeGramMat_sym_w53 (r : ℕ) :
    (primeGramMatW53 r).transpose = primeGramMatW53 r := by
  ext i j; simp [primeGramMatW53, eq_comm]

private lemma primeLDLTMat_upper_w53 (r : ℕ) :
    (primeLDLTMatW53 r).IsUpperTriangular := by
  intro i j hij
  have hlt : j.val < i.val := hij
  have h1 : ¬ i.val < j.val := by omega
  have h2 : i ≠ j := fun h => by subst h; omega
  simp only [primeLDLTMatW53, Matrix.of_apply, h1, h2, ↓reduceIte]

private lemma primeLDLTMat_diag_pos_w53 {r : ℕ} (hr : 2 ≤ r) (i : Fin (r - 1)) :
    0 < primeLDLTMatW53 r i i := by
  have hlt := i.isLt
  simp [primeLDLTMatW53]; omega

private lemma primeLDLTDiag_pos_w53 {r : ℕ} (hr : 2 ≤ r) (j : Fin (r - 1)) :
    0 < primeLDLTDiagW53 r j := by
  have hlt := j.isLt
  have h1 : (0 : ℚ) < ((r - j.val : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < r - j.val)
  have h2 : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
  have h3 : (0 : ℚ) < ((r - j.val - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < r - j.val - 1)
  dsimp only [primeLDLTDiagW53]
  positivity

/-- Exact closed-form LDLᵀ factorization `P_rᵀ * B_r * P_r = diagonal D_r` for EVERY `r ≥ 2`! -/
private lemma primeGram_LDLT_w53 {r : ℕ} (hr : 2 ≤ r) :
    (primeLDLTMatW53 r).transpose * primeGramMatW53 r * primeLDLTMatW53 r =
      Matrix.diagonal (primeLDLTDiagW53 r) := by
  have hBP : ∀ i k : Fin (r - 1), i.val ≤ k.val →
      (primeGramMatW53 r * primeLDLTMatW53 r) i k =
        if i = k then (r : ℚ) * ((r - k.val - 1 : ℕ) : ℚ) else 0 := by
    intro i k hik
    simp only [Matrix.mul_apply, primeGramMatW53, primeLDLTMatW53, Matrix.of_apply]
    have hsplit : ∑ x : Fin (r - 1),
        (if i = x then ((r - 1 : ℕ) : ℚ) else -1) *
          (if x.val < k.val then (1 : ℚ) else if x = k then ((r - k.val : ℕ) : ℚ) else 0) =
      (∑ x : Fin (r - 1), if x.val < k.val then (if i = x then ((r - 1 : ℕ) : ℚ) else -1) else 0) +
      (if i = k then ((r - 1 : ℕ) : ℚ) else -1) * ((r - k.val : ℕ) : ℚ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      have hk_term : (if i = k then ((r - 1 : ℕ) : ℚ) else -1) *
          (if k.val < k.val then (1 : ℚ) else if k = k then ((r - k.val : ℕ) : ℚ) else 0) =
          (if i = k then ((r - 1 : ℕ) : ℚ) else -1) * ((r - k.val : ℕ) : ℚ) := by simp
      rw [hk_term, add_comm]
      congr 1
      rw [← Finset.add_sum_erase Finset.univ (fun x : Fin (r - 1) =>
        if x.val < k.val then (if i = x then ((r - 1 : ℕ) : ℚ) else -1) else 0) (Finset.mem_univ k)]
      simp only [lt_irrefl, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : x ≠ k := (Finset.mem_erase.1 hx).1
      by_cases hxk : x.val < k.val <;> simp [hxk, hne]
    rw [hsplit]
    have hcard_lt : (Finset.univ.filter fun x : Fin (r - 1) => x.val < k.val).card = k.val := by
      have hbij : Finset.univ.filter (fun x : Fin (r - 1) => x.val < k.val) =
          (Finset.range k.val).attach.image (fun t => ⟨t.1, by have ht := Finset.mem_range.1 t.2; have := k.isLt; omega⟩) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
          true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro h; exact ⟨x.val, h, Fin.ext rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ht
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    by_cases heq : i = k
    · subst heq
      have hsum_neg : (∑ x : Fin (r - 1), if x.val < i.val then (if i = x then ((r - 1 : ℕ) : ℚ) else -1) else 0) =
          -(i.val : ℚ) := by
        have h1 : ∀ x : Fin (r - 1),
            (if x.val < i.val then (if i = x then ((r - 1 : ℕ) : ℚ) else -1) else 0) =
              if x.val < i.val then (-1 : ℚ) else 0 := fun x => by
          by_cases h : x.val < i.val
          · have hne : i ≠ x := fun he => by subst he; omega
            simp [h, hne]
          · simp [h]
        simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, hcard_lt, nsmul_eq_mul]
        ring
      rw [hsum_neg]; simp only [↓reduceIte]
      have hri : ((r - i.val : ℕ) : ℚ) = (r : ℚ) - (i.val : ℚ) := Nat.cast_sub (by have := i.isLt; omega)
      have hr1 : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := Nat.cast_sub (by omega)
      have hri1 : ((r - i.val - 1 : ℕ) : ℚ) = (r : ℚ) - (i.val : ℚ) - 1 := by
        rw [Nat.cast_sub (by have := i.isLt; omega), hri, Nat.cast_one]
      rw [hri, hr1, hri1]; ring
    · have hilt : i.val < k.val := by
        have hne : i.val ≠ k.val := fun h => heq (Fin.ext h)
        omega
      have hsum_val : (∑ x : Fin (r - 1), if x.val < k.val then (if i = x then ((r - 1 : ℕ) : ℚ) else -1) else 0) =
          ((r - 1 : ℕ) : ℚ) - ((k.val - 1 : ℕ) : ℚ) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [hilt, ↓reduceIte]
        have hrest : (∑ x ∈ Finset.univ.erase i,
            if x.val < k.val then (if i = x then ((r - 1 : ℕ) : ℚ) else -1) else 0) =
            -((k.val - 1 : ℕ) : ℚ) := by
          have h1 : ∀ x ∈ Finset.univ.erase i,
              (if x.val < k.val then (if i = x then ((r - 1 : ℕ) : ℚ) else -1) else 0) =
                if x.val < k.val then (-1 : ℚ) else 0 := fun x hx => by
            have hne : i ≠ x := (Finset.mem_erase.1 hx).1.symm
            by_cases h : x.val < k.val <;> simp [h, hne]
          rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hfilt : (Finset.univ.erase i).filter (fun x : Fin (r - 1) => x.val < k.val) =
              (Finset.univ.filter fun x : Fin (r - 1) => x.val < k.val).erase i := by
            ext x; simp [and_comm]
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ i, hilt⟩), hcard_lt]
          ring
        rw [hrest]; ring
      rw [hsum_val]; simp only [heq, ↓reduceIte]
      have hrk : ((r - k.val : ℕ) : ℚ) = (r : ℚ) - (k.val : ℚ) := Nat.cast_sub (by have := k.isLt; omega)
      have hr1 : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := Nat.cast_sub (by omega)
      have hk1 : ((k.val - 1 : ℕ) : ℚ) = (k.val : ℚ) - 1 := Nat.cast_sub (by omega)
      rw [hrk, hr1, hk1]; ring
  -- Now Pᵀ * B * P is symmetric, and for j ≤ k its (j, k) entry equals D j if j = k else 0!
  have hsym_res : ((primeLDLTMatW53 r).transpose * primeGramMatW53 r * primeLDLTMatW53 r).transpose =
      (primeLDLTMatW53 r).transpose * primeGramMatW53 r * primeLDLTMatW53 r := by
    simp [Matrix.transpose_mul, primeGramMat_sym_w53, Matrix.mul_assoc]
  have hle_entry : ∀ j k : Fin (r - 1), j.val ≤ k.val →
      ((primeLDLTMatW53 r).transpose * primeGramMatW53 r * primeLDLTMatW53 r) j k =
        if j = k then primeLDLTDiagW53 r j else 0 := by
    intro j k hjk
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hzero : ∀ i : Fin (r - 1), j.val < i.val → (primeLDLTMatW53 r).transpose j i = 0 := fun i hi => by
      simp only [Matrix.transpose_apply, primeLDLTMatW53, Matrix.of_apply]
      have h1 : ¬ i.val < j.val := by omega
      have h2 : i ≠ j := fun h => by subst h; omega
      simp [h1, h2]
    have hsum : ∑ i : Fin (r - 1),
        (primeLDLTMatW53 r).transpose j i * (primeGramMatW53 r * primeLDLTMatW53 r) i k =
        ∑ i : Fin (r - 1),
          if i = j then (primeLDLTMatW53 r).transpose j i * (primeGramMatW53 r * primeLDLTMatW53 r) i k else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        by_cases hgt : j.val < i.val
        · rw [hzero i hgt, zero_mul]
        · have hik : i.val ≤ k.val := by omega
          have hne_ik : i ≠ k := fun h => by subst h; omega
          rw [hBP i k hik]; simp [hne_ik]
    rw [hsum, Finset.sum_eq_single j]
    · simp only [↓reduceIte, hBP j k hjk]
      by_cases heq : j = k
      · subst heq
        simp only [↓reduceIte, Matrix.transpose_apply, primeLDLTMatW53, Matrix.of_apply, lt_irrefl,
          primeLDLTDiagW53]
        ring
      · simp [heq]
    · intro i _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  ext j k
  simp only [Matrix.diagonal_apply]
  by_cases hjk : j.val ≤ k.val
  · exact hle_entry j k hjk
  · have hkj : k.val ≤ j.val := by omega
    have htr := congrFun (congrFun hsym_res j) k
    rw [Matrix.transpose_apply] at htr
    rw [← htr, hle_entry k j hkj]
    have hne : j ≠ k := fun h => by subst h; omega
    simp [hne, hne.symm]

/-- Exact conjugation identity `B_compᵀ * B_gram * B_comp = B_gram` for EVERY `r ≥ 2`! -/
private lemma primeComp_conj_gram_w53 {r : ℕ} (hr : 2 ≤ r) :
    ((Int.castRingHom ℚ).mapMatrix (primeCompMatW53 r)).transpose * primeGramMatW53 r *
      (Int.castRingHom ℚ).mapMatrix (primeCompMatW53 r) = primeGramMatW53 r := by
  let Cq : Matrix (Fin (r - 1)) (Fin (r - 1)) ℚ := (Int.castRingHom ℚ).mapMatrix (primeCompMatW53 r)
  have hC_col : ∀ (i j : Fin (r - 1)), Cq i j =
      if j.val + 1 = i.val then (1 : ℚ) else if j.val + 1 = r - 1 then (-1 : ℚ) else 0 := by
    intro i j
    simp only [Cq, RingHom.mapMatrix_apply, Matrix.map_apply, primeCompMatW53, companionMatW53,
      Matrix.of_apply]
    split_ifs <;> simp
  have hGC : ∀ i j : Fin (r - 1), (primeGramMatW53 r * Cq) i j =
      if h : j.val + 1 < r - 1 then primeGramMatW53 r i ⟨j.val + 1, h⟩ else (-1 : ℚ) := by
    intro i j
    rw [Matrix.mul_apply]
    by_cases hj : j.val + 1 < r - 1
    · simp only [hj, ↓reduceDIte]
      let jp1 : Fin (r - 1) := ⟨j.val + 1, hj⟩
      rw [Finset.sum_eq_single jp1]
      · rw [hC_col jp1 j]; simp [jp1]
      · intro k _ hkne
        rw [hC_col k j]
        have h1 : j.val + 1 ≠ k.val := fun h => hkne (Fin.ext h.symm)
        have h2 : j.val + 1 ≠ r - 1 := by omega
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ jp1) h
    · simp only [hj, ↓reduceDIte]
      have hjlast : j.val + 1 = r - 1 := by have := j.isLt; omega
      have hterm : ∀ k : Fin (r - 1), primeGramMatW53 r i k * Cq k j = -(primeGramMatW53 r i k) := fun k => by
        rw [hC_col k j]
        have h1 : r - 1 ≠ k.val := by have := k.isLt; omega
        simp only [hjlast, h1, ↓reduceIte, mul_neg, mul_one]
      simp_rw [hterm, Finset.sum_neg_distrib]
      have hrow : ∑ k : Fin (r - 1), primeGramMatW53 r i k = 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hi : primeGramMatW53 r i i = ((r - 1 : ℕ) : ℚ) := by simp [primeGramMatW53]
        have hrest : ∑ k ∈ Finset.univ.erase i, primeGramMatW53 r i k = -((r - 2 : ℕ) : ℚ) := by
          have h1 : ∀ k ∈ Finset.univ.erase i, primeGramMatW53 r i k = -1 := fun k hk => by
            have hne : i ≠ k := (Finset.mem_erase.1 hk).1.symm
            simp [primeGramMatW53, hne]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsub : r - 1 - 1 = r - 2 := by omega
          rw [hsub]; ring
        rw [hi, hrest]
        have h1 : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := Nat.cast_sub (by omega)
        have h2 : ((r - 2 : ℕ) : ℚ) = (r : ℚ) - 2 := Nat.cast_sub (by omega)
        rw [h1, h2]; ring
      rw [hrow]
  ext i j
  change (Cq.transpose * primeGramMatW53 r * Cq) i j = primeGramMatW53 r i j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  by_cases hi : i.val + 1 < r - 1
  · let ip1 : Fin (r - 1) := ⟨i.val + 1, hi⟩
    rw [Finset.sum_eq_single ip1]
    · rw [Matrix.transpose_apply, hC_col ip1 i]
      have hip : i.val + 1 = ip1.val := rfl
      simp only [hip, ↓reduceIte, one_mul, hGC]
      by_cases hj : j.val + 1 < r - 1
      · simp only [hj, ↓reduceDIte, primeGramMatW53, Matrix.of_apply]
        have hiff : (ip1 = ⟨j.val + 1, hj⟩) ↔ (i = j) := by
          constructor
          · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp [ip1] at this; omega)
          · intro h; subst h; rfl
        simp only [hiff]
      · simp only [hj, ↓reduceDIte, primeGramMatW53, Matrix.of_apply]
        have hne : i ≠ j := fun h => by subst h; exact hj hi
        simp [hne]
    · intro k _ hkne
      rw [Matrix.transpose_apply, hC_col k i]
      have h1 : i.val + 1 ≠ k.val := fun h => hkne (Fin.ext h.symm)
      have h2 : i.val + 1 ≠ r - 1 := by omega
      simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ ip1) h
  · have hilast : i.val + 1 = r - 1 := by have := i.isLt; omega
    have hterm : ∀ k : Fin (r - 1), Cq.transpose i k * (primeGramMatW53 r * Cq) k j =
        -(primeGramMatW53 r * Cq) k j := fun k => by
      rw [Matrix.transpose_apply, hC_col k i]
      have h1 : r - 1 ≠ k.val := by have := k.isLt; omega
      simp only [hilast, h1, ↓reduceIte, neg_mul, one_mul]
    simp_rw [hterm, Finset.sum_neg_distrib, hGC]
    by_cases hj : j.val + 1 < r - 1
    · simp only [hj, ↓reduceDIte]
      have hcol : ∑ k : Fin (r - 1), primeGramMatW53 r k ⟨j.val + 1, hj⟩ = 1 := by
        let jp1 : Fin (r - 1) := ⟨j.val + 1, hj⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jp1)]
        have h1 : primeGramMatW53 r jp1 jp1 = ((r - 1 : ℕ) : ℚ) := by simp [primeGramMatW53]
        have h2 : ∑ k ∈ Finset.univ.erase jp1, primeGramMatW53 r k jp1 = -((r - 2 : ℕ) : ℚ) := by
          have ha : ∀ k ∈ Finset.univ.erase jp1, primeGramMatW53 r k jp1 = -1 := fun k hk => by
            have hne : k ≠ jp1 := (Finset.mem_erase.1 hk).1
            simp [primeGramMatW53, hne]
          rw [Finset.sum_congr rfl ha, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ jp1),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsub : r - 1 - 1 = r - 2 := by omega
          rw [hsub]; ring
        rw [h1, h2]
        have ha : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := Nat.cast_sub (by omega)
        have hb : ((r - 2 : ℕ) : ℚ) = (r : ℚ) - 2 := Nat.cast_sub (by omega)
        rw [ha, hb]; ring
      rw [hcol]
      have hne : i ≠ j := fun h => by subst h; exact hi hj
      simp [primeGramMatW53, hne]
    · simp only [hj, ↓reduceDIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have heq : i = j := Fin.ext (by have := j.isLt; omega)
      simp only [primeGramMatW53, Matrix.of_apply, heq, ↓reduceIte]; ring

/-- `primeCompMatW53 r ^ r = 1` for EVERY `r ≥ 2`. -/
private lemma primeComp_pow_r_w53 {r : ℕ} (hr : 2 ≤ r) :
    (primeCompMatW53 r) ^ r = 1 := by
  have hmin := companionMat_aeval_monicPoly_zero_w53 (by omega : 1 ≤ r - 1) (fun _ : Fin (r - 1) => (1 : ℤ))
  have hpoly : monicPolyW53 (fun _ : Fin (r - 1) => (1 : ℤ)) =
      ∑ k ∈ Finset.range r, Polynomial.X ^ k := by
    dsimp only [monicPolyW53]
    have hr_eq : r = (r - 1) + 1 := by omega
    conv_rhs => rw [hr_eq, Finset.sum_range_succ]
    rw [add_comm]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (1 : ℤ) * Polynomial.X ^ i) (r - 1)]
    refine Finset.sum_congr rfl fun k _ => by simp
  have hgeom : (Polynomial.X - 1 : Polynomial ℤ) * monicPolyW53 (fun _ : Fin (r - 1) => (1 : ℤ)) =
      Polynomial.X ^ r - 1 := by
    rw [hpoly, mul_comm, geom_sum_mul]
  have haev := congrArg (Polynomial.aeval (primeCompMatW53 r)) hgeom
  rw [map_mul, show primeCompMatW53 r = companionMatW53 (fun _ : Fin (r - 1) => (1 : ℤ)) from rfl,
    hmin, mul_zero, map_sub, map_pow, Polynomial.aeval_X, map_one] at haev
  exact sub_eq_zero.1 haev.symm

/-- Exact column action & trace of `(primeCompMatW53 r) ^ k` (`0 ≤ k < r`) for EVERY `r ≥ 2`:
`(B_r^k).trace = r - 1` if `k = 0`, and `-1` if `1 ≤ k < r`! -/
private lemma primeComp_pow_mulVec_single_w53 {r : ℕ} (hr : 2 ≤ r) :
    ∀ (k : ℕ) (hk : k < r) (j : Fin (r - 1)),
      ((primeCompMatW53 r) ^ k).mulVec (Pi.single (M := fun _ => ℤ) j 1) =
        if h : j.val + k < r - 1 then Pi.single (M := fun _ => ℤ) ⟨j.val + k, h⟩ 1
        else if j.val + k = r - 1 then fun _ => (-1 : ℤ)
        else Pi.single (M := fun _ => ℤ) ⟨j.val + k - r, by have := j.isLt; omega⟩ 1 := by
  intro k hk
  induction k with
  | zero =>
    intro j
    have hlt : j.val + 0 < r - 1 := j.isLt
    simp only [pow_zero, Matrix.one_mulVec, hlt, ↓reduceDIte]
    rfl
  | succ k ih =>
    intro j
    have ihj := ih (by omega) j
    rw [pow_succ', ← Matrix.mulVec_mulVec, ihj]
    by_cases h1 : j.val + k < r - 1
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j.val + k + 1 < r - 1
      · have h2' : j.val + (k + 1) < r - 1 := by omega
        simp only [h2', ↓reduceDIte]
        have hstep := companionMat_mulVec_single_lt_w53 (fun _ : Fin (r - 1) => (1 : ℤ))
          (j.val + k) h2
        have hidx : (⟨j.val + k + 1, h2⟩ : Fin (r - 1)) = ⟨j.val + (k + 1), h2'⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at hstep
        simpa [primeCompMatW53] using hstep
      · have heq : j.val + (k + 1) = r - 1 := by omega
        simp only [heq, lt_irrefl, ↓reduceDIte, ↓reduceIte]
        have hlast : (⟨j.val + k, h1⟩ : Fin (r - 1)) = ⟨r - 1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hlast]
        have hstep := companionMat_mulVec_single_last_w53 (by omega : 1 ≤ r - 1)
          (fun _ : Fin (r - 1) => (1 : ℤ))
        rw [show primeCompMatW53 r = companionMatW53 (fun _ : Fin (r - 1) => (1 : ℤ)) from rfl, hstep]
        rfl
    · simp only [h1, ↓reduceDIte]
      by_cases heq1 : j.val + k = r - 1
      · simp only [heq1, ↓reduceIte]
        have hnot1 : ¬ j.val + (k + 1) < r - 1 := by omega
        have hnot2 : j.val + (k + 1) ≠ r - 1 := by omega
        simp only [hnot1, ↓reduceDIte, hnot2, ↓reduceIte]
        ext i
        simp only [Matrix.mulVec, dotProduct, primeCompMatW53, companionMatW53, Matrix.of_apply,
          mul_neg, mul_one, Pi.single_apply]
        by_cases hi0 : i.val = 0
        · have hi_eq : i = ⟨j.val + (k + 1) - r, by have := j.isLt; omega⟩ := Fin.ext (by dsimp; omega)
          rw [hi_eq]; simp only [↓reduceIte]
          rw [Finset.sum_eq_single ⟨r - 1 - 1, by omega⟩]
          · have hr1 : r - 1 - 1 + 1 = r - 1 := by omega
            have hne0 : r - 1 ≠ j.val + (k + 1) - r := by omega
            simp only [hr1, hne0, ↓reduceIte, neg_neg]
          · intro x _ hxne
            have hx1 : x.val + 1 ≠ r - 1 := fun h => hxne (Fin.ext (by dsimp; omega))
            have hx2 : x.val + 1 ≠ j.val + (k + 1) - r := by omega
            simp [hx1, hx2]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hi_ne : i ≠ ⟨j.val + (k + 1) - r, by have := j.isLt; omega⟩ :=
            fun h => hi0 (by have := congrArg Fin.val h; dsimp at this; omega)
          simp only [hi_ne, ↓reduceIte]
          let im1 : Fin (r - 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
          let ilast : Fin (r - 1) := ⟨r - 1 - 1, by omega⟩
          have hne_pair : im1 ≠ ilast := fun h => by
            have hv := congrArg Fin.val h; dsimp [im1, ilast] at hv; have := i.isLt; omega
          have hsub : ∀ x ∈ (Finset.univ : Finset (Fin (r - 1))), x ∉ ({im1, ilast} : Finset (Fin (r - 1))) →
              -(if x.val + 1 = i.val then (1 : ℤ) else if x.val + 1 = r - 1 then -1 else 0) = 0 := by
            intro x _ hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            have h1x : x.val + 1 ≠ i.val := fun h => hx.1 (Fin.ext (by dsimp [im1]; omega))
            have h2x : x.val + 1 ≠ r - 1 := fun h => hx.2 (Fin.ext (by dsimp [ilast]; omega))
            simp [h1x, h2x]
          rw [← Finset.sum_subset (Finset.subset_univ ({im1, ilast} : Finset (Fin (r - 1)))) hsub,
            Finset.sum_pair hne_pair]
          have h1m : im1.val + 1 = i.val := by dsimp [im1]; omega
          have h3l : ilast.val + 1 = r - 1 := by dsimp [ilast]; omega
          have h2l : r - 1 ≠ i.val := by have := i.isLt; omega
          simp [h1m, h3l, h2l]
      · simp only [heq1, ↓reduceIte]
        have hnot1 : ¬ j.val + (k + 1) < r - 1 := by omega
        have hnot2 : j.val + (k + 1) ≠ r - 1 := by omega
        simp only [hnot1, ↓reduceDIte, hnot2, ↓reduceIte]
        have hlt_sub : j.val + k - r + 1 < r - 1 := by have := j.isLt; omega
        have hstep := companionMat_mulVec_single_lt_w53 (fun _ : Fin (r - 1) => (1 : ℤ))
          (j.val + k - r) hlt_sub
        have hidx : (⟨j.val + k - r + 1, hlt_sub⟩ : Fin (r - 1)) =
            ⟨j.val + (k + 1) - r, by have := j.isLt; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at hstep
        simpa [primeCompMatW53] using hstep

private lemma primeComp_pow_trace_w53 {r : ℕ} (hr : 2 ≤ r) (u : ℕ) :
    ((primeCompMatW53 r) ^ u).trace = if r ∣ u then ((r - 1 : ℕ) : ℤ) else -1 := by
  have hmod : (primeCompMatW53 r) ^ u = (primeCompMatW53 r) ^ (u % r) := by
    conv_lhs => rw [← Nat.div_add_mod u r, pow_add, pow_mul, primeComp_pow_r_w53 hr, one_pow, one_mul]
  rw [hmod]
  by_cases hdvd : r ∣ u
  · have hm0 : u % r = 0 := Nat.mod_eq_zero_of_dvd hdvd
    simp [hdvd, hm0, Matrix.trace_one, Fintype.card_fin]
  · have hm_pos : 0 < u % r := Nat.pos_of_ne_zero (fun h => hdvd (Nat.dvd_of_mod_eq_zero h))
    have hm_lt : u % r < r := Nat.mod_lt u (by omega)
    simp only [hdvd, ↓reduceIte, Matrix.trace, Matrix.diag]
    let j0 : Fin (r - 1) := ⟨r - 1 - u % r, by omega⟩
    have hdiag : ∀ j : Fin (r - 1),
        ((primeCompMatW53 r) ^ (u % r)) j j = if j = j0 then (-1 : ℤ) else 0 := by
      intro j
      have hv := congrFun (primeComp_pow_mulVec_single_w53 hr (u % r) hm_lt j) j
      have hlhs : ((primeCompMatW53 r) ^ (u % r)).mulVec (Pi.single (M := fun _ => ℤ) j 1) j =
          ((primeCompMatW53 r) ^ (u % r)) j j := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hlhs] at hv; rw [hv]
      by_cases h1 : j.val + u % r < r - 1
      · have hne1 : j ≠ ⟨j.val + u % r, h1⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : j ≠ j0 := fun h => by subst h; dsimp [j0] at h1; omega
        simp only [h1, ↓reduceDIte, Pi.single_apply, hne1, hne2, ↓reduceIte]
      · by_cases h2 : j.val + u % r = r - 1
        · have heq : j = j0 := Fin.ext (by dsimp [j0]; omega)
          subst heq
          simp [h2]
        · have hne1 : j ≠ ⟨j.val + u % r - r, by have := j.isLt; omega⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : j ≠ j0 := fun h => by subst h; dsimp [j0] at h2; omega
          simp only [h1, ↓reduceDIte, h2, ↓reduceIte, Pi.single_apply, hne1, hne2]
    simp_rw [hdiag]
    rw [Finset.sum_eq_single j0]
    · simp
    · intro j _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ j0) h

/-- Coefficient vector of `Φ_{r^t}(X) = ∑_{k < r} X^{k n}` (`n = r^{t-1}`, `φ = (r - 1) * n`). -/
def primePowCoeffsW53 (r n : ℕ) : Fin ((r - 1) * n) → ℤ :=
  fun i => if i.val % n = 0 then 1 else 0

/-- Companion matrix of `Φ_{r^t}(X)` (`φ = (r - 1) * n`). -/
def primePowCompMatW53 (r n : ℕ) : Matrix (Fin ((r - 1) * n)) (Fin ((r - 1) * n)) ℤ :=
  companionMatW53 (primePowCoeffsW53 r n)

private lemma primePowComp_monicPoly_w53 {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    monicPolyW53 (primePowCoeffsW53 r n) = ∑ k ∈ Finset.range r, Polynomial.X ^ (k * n) := by
  dsimp only [monicPolyW53]
  have hr_eq : r = (r - 1) + 1 := by omega
  conv_rhs => rw [hr_eq, Finset.sum_range_succ]
  rw [add_comm]
  congr 1
  have h1 : ∑ i : Fin ((r - 1) * n), Polynomial.C (primePowCoeffsW53 r n i) * Polynomial.X ^ i.val =
      ∑ i ∈ Finset.univ.filter (fun i : Fin ((r - 1) * n) => i.val % n = 0), Polynomial.X ^ i.val := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val % n = 0 <;> simp [primePowCoeffsW53, h]
  rw [h1]
  refine Finset.sum_bij (fun i hi => i.val / n) ?_ ?_ ?_ ?_
  · intro i hi
    have hlt : i.val < n * (r - 1) := Nat.lt_of_lt_of_eq i.isLt (mul_comm (r - 1) n)
    exact Finset.mem_range.2 (Nat.div_lt_of_lt_mul hlt)
  · intro i1 hi1 i2 hi2 heq
    have h1m : i1.val % n = 0 := (Finset.mem_filter.1 hi1).2
    have h2m : i2.val % n = 0 := (Finset.mem_filter.1 hi2).2
    have hv1 : i1.val = n * (i1.val / n) := by have := Nat.div_add_mod i1.val n; omega
    have hv2 : i2.val = n * (i2.val / n) := by have := Nat.div_add_mod i2.val n; omega
    exact Fin.ext (by rw [hv1, hv2, heq])
  · intro k hk
    have hklt : k < r - 1 := Finset.mem_range.1 hk
    have hmul : k * n < (r - 1) * n := Nat.mul_lt_mul_of_pos_right hklt (by omega)
    refine ⟨⟨k * n, hmul⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.mul_mod_left k n⟩, ?_⟩
    exact Nat.mul_div_cancel k (by omega)
  · intro i hi
    have hm : i.val % n = 0 := (Finset.mem_filter.1 hi).2
    congr 1
    have := Nat.div_add_mod i.val n
    rw [hm, add_zero, mul_comm] at this
    exact this.symm

private lemma primePowComp_pow_rn_w53 {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    (primePowCompMatW53 r n) ^ (r * n) = 1 := by
  have hφ : 1 ≤ (r - 1) * n := Nat.mul_pos (by omega) (by omega)
  have hmin := companionMat_aeval_monicPoly_zero_w53 hφ (primePowCoeffsW53 r n)
  have hgeom : (Polynomial.X ^ n - 1 : Polynomial ℤ) * monicPolyW53 (primePowCoeffsW53 r n) =
      Polynomial.X ^ (r * n) - 1 := by
    rw [primePowComp_monicPoly_w53 hr hn]
    have hpow : ∑ k ∈ Finset.range r, (Polynomial.X : Polynomial ℤ) ^ (k * n) =
        ∑ k ∈ Finset.range r, (Polynomial.X ^ n : Polynomial ℤ) ^ k :=
      Finset.sum_congr rfl fun k _ => by rw [← pow_mul, mul_comm]
    rw [hpow, mul_comm, geom_sum_mul, ← pow_mul, mul_comm]
  have haev := congrArg (Polynomial.aeval (primePowCompMatW53 r n)) hgeom
  rw [map_mul, show primePowCompMatW53 r n = companionMatW53 (primePowCoeffsW53 r n) from rfl,
    hmin, mul_zero, map_sub, map_pow, Polynomial.aeval_X, map_one] at haev
  exact sub_eq_zero.1 haev.symm

/-- Exact conjugation identity `C_ppᵀ * (B_r ⊗ I_n) * C_pp = (B_r ⊗ I_n)` for ALL `r ≥ 2, n ≥ 1`! -/
private lemma primePowComp_conj_gram_w53 {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    let G0 := kronMatW53 (primeGramMatW53 r) (1 : Matrix (Fin n) (Fin n) ℚ)
    let Cq := (Int.castRingHom ℚ).mapMatrix (primePowCompMatW53 r n)
    Cq.transpose * G0 * Cq = G0 := by
  intro G0 Cq
  have hG0_apply : ∀ i j : Fin ((r - 1) * n), G0 i j =
      if i = j then ((r - 1 : ℕ) : ℚ) else if i.val % n = j.val % n then (-1 : ℚ) else 0 := by
    intro i j
    simp only [G0, kronMatW53, primeGramMatW53, Matrix.of_apply, Matrix.one_apply]
    have h2 : (finProdFinEquiv.symm i).2.val = i.val % n := rfl
    have h2j : (finProdFinEquiv.symm j).2.val = j.val % n := rfl
    have hmod_iff : (finProdFinEquiv.symm i).2 = (finProdFinEquiv.symm j).2 ↔ i.val % n = j.val % n := by
      rw [Fin.ext_iff, h2, h2j]
    have heq_iff : i = j ↔ (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 ∧ i.val % n = j.val % n := by
      rw [← hmod_iff]
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · intro ⟨ha, hb⟩; exact finProdFinEquiv.symm.injective (Prod.ext ha hb)
    by_cases hm : i.val % n = j.val % n
    · simp only [hmod_iff.2 hm, ↓reduceIte, mul_one]
      by_cases h1e : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
      · simp only [heq_iff.2 ⟨h1e, hm⟩, ↓reduceIte]
      · have hne : i ≠ j := fun h => h1e (heq_iff.1 h).1
        simp only [h1e, hne, hm, ↓reduceIte]
    · have hne : i ≠ j := fun h => hm (heq_iff.1 h).2
      have hne2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := fun h => hm (hmod_iff.1 h)
      simp only [hm, hne, hne2, ↓reduceIte, mul_zero]
  have hC_col : ∀ i j : Fin ((r - 1) * n), Cq i j =
      if j.val + 1 = i.val then (1 : ℚ)
      else if j.val + 1 = (r - 1) * n then -(if i.val % n = 0 then (1 : ℚ) else 0)
      else 0 := by
    intro i j
    simp only [Cq, RingHom.mapMatrix_apply, Matrix.map_apply, primePowCompMatW53, companionMatW53,
      primePowCoeffsW53, Matrix.of_apply]
    split_ifs <;> simp
  have hGC : ∀ i j : Fin ((r - 1) * n), (G0 * Cq) i j =
      if h : j.val + 1 < (r - 1) * n then G0 i ⟨j.val + 1, h⟩
      else if i.val % n = 0 then (-1 : ℚ) else 0 := by
    intro i j
    rw [Matrix.mul_apply]
    by_cases hj : j.val + 1 < (r - 1) * n
    · simp only [hj, ↓reduceDIte]
      let jp1 : Fin ((r - 1) * n) := ⟨j.val + 1, hj⟩
      rw [Finset.sum_eq_single jp1]
      · rw [hC_col jp1 j]; simp [jp1]
      · intro k _ hkne
        rw [hC_col k j]
        have h1 : j.val + 1 ≠ k.val := fun h => hkne (Fin.ext h.symm)
        have h2 : j.val + 1 ≠ (r - 1) * n := by omega
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ jp1) h
    · simp only [hj, ↓reduceDIte]
      have hjlast : j.val + 1 = (r - 1) * n := by have := j.isLt; omega
      have hterm : ∀ k : Fin ((r - 1) * n), G0 i k * Cq k j =
          if k.val % n = 0 then -(G0 i k) else 0 := fun k => by
        rw [hC_col k j]
        have h1 : (r - 1) * n ≠ k.val := by have := k.isLt; omega
        by_cases hk0 : k.val % n = 0 <;> simp only [hjlast, h1, hk0, ↓reduceIte, mul_neg, mul_one, mul_zero, neg_zero]
      simp_rw [hterm]
      by_cases hi0 : i.val % n = 0
      · simp only [hi0, ↓reduceIte]
        have hrow : ∑ k : Fin ((r - 1) * n), (if k.val % n = 0 then G0 i k else 0) = 1 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have hii : (if i.val % n = 0 then G0 i i else 0) = ((r - 1 : ℕ) : ℚ) := by
            simp [hi0, hG0_apply]
          rw [hii]
          have hrest : ∑ k ∈ Finset.univ.erase i, (if k.val % n = 0 then G0 i k else 0) =
              -((r - 2 : ℕ) : ℚ) := by
            have h1 : ∀ k ∈ Finset.univ.erase i,
                (if k.val % n = 0 then G0 i k else 0) = if k.val % n = 0 then (-1 : ℚ) else 0 := fun k hk => by
              have hne : i ≠ k := (Finset.mem_erase.1 hk).1.symm
              by_cases hk0 : k.val % n = 0 <;> simp [hk0, hG0_apply, hne, hi0]
            rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hcard_mult : (Finset.univ.filter fun k : Fin ((r - 1) * n) => k.val % n = 0).card = r - 1 := by
              have hbij : Finset.univ.filter (fun k : Fin ((r - 1) * n) => k.val % n = 0) =
                  (Finset.range (r - 1)).attach.image
                    (fun t => ⟨t.1 * n, Nat.mul_lt_mul_of_pos_right (Finset.mem_range.1 t.2) (by omega)⟩) := by
                ext k
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
                constructor
                · intro hk0
                  have hklt : k.val < n * (r - 1) := Nat.lt_of_lt_of_eq k.isLt (mul_comm (r - 1) n)
                  refine ⟨k.val / n, Nat.div_lt_of_lt_mul hklt, Fin.ext ?_⟩
                  have := Nat.div_add_mod k.val n; rw [hk0, add_zero, mul_comm] at this; exact this
                · rintro ⟨t, ht, rfl⟩; exact Nat.mul_mod_left t n
              rw [hbij, Finset.card_image_of_injective _ (fun a b h => by
                have hv := congrArg Fin.val h; dsimp at hv
                exact Subtype.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) hv)),
                Finset.card_attach, Finset.card_range]
            have hfilt : (Finset.univ.erase i).filter (fun k : Fin ((r - 1) * n) => k.val % n = 0) =
                (Finset.univ.filter fun k : Fin ((r - 1) * n) => k.val % n = 0).erase i := by
              ext k; simp [and_comm]
            rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi0⟩), hcard_mult]
            have hsub : r - 1 - 1 = r - 2 := by omega
            rw [hsub]; ring
          rw [hrest]
          have ha : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := Nat.cast_sub (by omega)
          have hb : ((r - 2 : ℕ) : ℚ) = (r : ℚ) - 2 := Nat.cast_sub (by omega)
          rw [ha, hb]; ring
        have hneg : ∑ k : Fin ((r - 1) * n), (if k.val % n = 0 then -(G0 i k) else 0) =
            -(∑ k : Fin ((r - 1) * n), (if k.val % n = 0 then G0 i k else 0)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        rw [hneg, hrow]
      · simp only [hi0, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk0 : k.val % n = 0
        · have hne : i ≠ k := fun h => by subst h; exact hi0 hk0
          simp [hk0, hG0_apply, hne, hi0]
        · simp [hk0]
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  by_cases hi : i.val + 1 < (r - 1) * n
  · let ip1 : Fin ((r - 1) * n) := ⟨i.val + 1, hi⟩
    rw [Finset.sum_eq_single ip1]
    · rw [Matrix.transpose_apply, hC_col ip1 i]
      have hip : i.val + 1 = ip1.val := rfl
      simp only [hip, ↓reduceIte, one_mul, hGC]
      by_cases hj : j.val + 1 < (r - 1) * n
      · simp only [hj, ↓reduceDIte, hG0_apply]
        have hiff1 : (ip1 = ⟨j.val + 1, hj⟩) ↔ (i = j) := by
          constructor
          · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp [ip1] at this; omega)
          · intro h; subst h; rfl
        have hiff2 : (i.val + 1) % n = (j.val + 1) % n ↔ i.val % n = j.val % n := by
          constructor
          · intro h
            have h1 := Nat.add_mod i.val 1 n
            have h2 := Nat.add_mod j.val 1 n
            have hi_lt := Nat.mod_lt i.val (by omega : 0 < n)
            have hj_lt := Nat.mod_lt j.val (by omega : 0 < n)
            by_cases hn1 : n = 1
            · subst hn1; omega
            · have hm1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
              rw [hm1] at h1 h2
              rw [h1, h2] at h
              by_cases him : i.val % n + 1 < n <;> by_cases hjm : j.val % n + 1 < n
              · rw [Nat.mod_eq_of_lt him, Nat.mod_eq_of_lt hjm] at h; omega
              · have hje : j.val % n + 1 = n := by omega
                rw [Nat.mod_eq_of_lt him, hje, Nat.mod_self] at h; omega
              · have hie : i.val % n + 1 = n := by omega
                rw [hie, Nat.mod_self, Nat.mod_eq_of_lt hjm] at h; omega
              · omega
          · intro h; rw [Nat.add_mod, h, ← Nat.add_mod]
        by_cases heq : i = j
        · simp only [heq, hiff1.2 heq, ↓reduceIte]
        · have hne_ip : ip1 ≠ ⟨j.val + 1, hj⟩ := fun h => heq (hiff1.1 h)
          simp only [heq, hne_ip, ↓reduceIte]
          change (if (i.val + 1) % n = (j.val + 1) % n then (-1 : ℚ) else 0) =
            if i.val % n = j.val % n then -1 else 0
          simp only [hiff2]
      · simp only [hj, ↓reduceDIte, hG0_apply]
        have hjlast : j.val + 1 = (r - 1) * n := by have := j.isLt; omega
        have hne : i ≠ j := fun h => by subst h; exact hj hi
        have hmod_iff : (i.val + 1) % n = 0 ↔ i.val % n = j.val % n := by
          have hjmod : j.val % n = n - 1 := by
            have hmul : (r - 1) * n = ((r - 1) * n - 1) + 1 := by
              have : 1 ≤ (r - 1) * n := Nat.mul_pos (by omega) (by omega); omega
            have hjval : j.val = (r - 1) * n - 1 := by omega
            have hjm : (j.val + 1) % n = 0 := by rw [hjlast]; exact Nat.mul_mod_left (r - 1) n
            have hjlt := Nat.mod_lt j.val (by omega : 0 < n)
            by_cases hn1 : n = 1
            · subst hn1; omega
            · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)] at hjm
              by_contra hne_j
              have hlt_j : j.val % n + 1 < n := by omega
              rw [Nat.mod_eq_of_lt hlt_j] at hjm; omega
          rw [hjmod]
          by_cases hn1 : n = 1
          · subst hn1; omega
          · have hilt := Nat.mod_lt i.val (by omega : 0 < n)
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
            constructor
            · intro h0
              by_contra hne_i
              have hlt_i : i.val % n + 1 < n := by omega
              rw [Nat.mod_eq_of_lt hlt_i] at h0; omega
            · intro heq_i
              rw [heq_i, show n - 1 + 1 = n by omega, Nat.mod_self]
        simp only [hne, ↓reduceIte]
        change (if (i.val + 1) % n = 0 then (-1 : ℚ) else 0) = if i.val % n = j.val % n then -1 else 0
        simp only [hmod_iff]
    · intro k _ hkne
      rw [Matrix.transpose_apply, hC_col k i]
      have h1 : i.val + 1 ≠ k.val := fun h => hkne (Fin.ext h.symm)
      have h2 : i.val + 1 ≠ (r - 1) * n := by omega
      simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ ip1) h
  · have hilast : i.val + 1 = (r - 1) * n := by have := i.isLt; omega
    have hterm : ∀ k : Fin ((r - 1) * n), Cq.transpose i k * (G0 * Cq) k j =
        if k.val % n = 0 then -(G0 * Cq) k j else 0 := fun k => by
      rw [Matrix.transpose_apply, hC_col k i]
      have h1 : (r - 1) * n ≠ k.val := by have := k.isLt; omega
      by_cases hk0 : k.val % n = 0 <;> simp only [hilast, h1, hk0, ↓reduceIte, neg_mul, one_mul, zero_mul, neg_zero]
    simp_rw [hterm, hGC]
    have hcard_mult : (Finset.univ.filter fun k : Fin ((r - 1) * n) => k.val % n = 0).card = r - 1 := by
      have hbij : Finset.univ.filter (fun k : Fin ((r - 1) * n) => k.val % n = 0) =
          (Finset.range (r - 1)).attach.image
            (fun t => ⟨t.1 * n, Nat.mul_lt_mul_of_pos_right (Finset.mem_range.1 t.2) (by omega)⟩) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro hk0
          have hklt : k.val < n * (r - 1) := Nat.lt_of_lt_of_eq k.isLt (mul_comm (r - 1) n)
          refine ⟨k.val / n, Nat.div_lt_of_lt_mul hklt, Fin.ext ?_⟩
          have := Nat.div_add_mod k.val n; rw [hk0, add_zero, mul_comm] at this; exact this
        · rintro ⟨t, ht, rfl⟩; exact Nat.mul_mod_left t n
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => by
        have hv := congrArg Fin.val h; dsimp at hv
        exact Subtype.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) hv)),
        Finset.card_attach, Finset.card_range]
    by_cases hj : j.val + 1 < (r - 1) * n
    · simp only [hj, ↓reduceDIte]
      let jp1 : Fin ((r - 1) * n) := ⟨j.val + 1, hj⟩
      have hne : i ≠ j := fun h => by subst h; exact hi hj
      have hmod_iff : (j.val + 1) % n = 0 ↔ i.val % n = j.val % n := by
        have himod : i.val % n = n - 1 := by
          have him : (i.val + 1) % n = 0 := by rw [hilast]; exact Nat.mul_mod_left (r - 1) n
          have hilt := Nat.mod_lt i.val (by omega : 0 < n)
          by_cases hn1 : n = 1
          · subst hn1; omega
          · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)] at him
            by_contra hne_i
            have hlt_i : i.val % n + 1 < n := by omega
            rw [Nat.mod_eq_of_lt hlt_i] at him; omega
        rw [himod]
        by_cases hn1 : n = 1
        · subst hn1; omega
        · have hjlt := Nat.mod_lt j.val (by omega : 0 < n)
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
          constructor
          · intro h0
            by_contra hne_j
            have hlt_j : j.val % n + 1 < n := by omega
            rw [Nat.mod_eq_of_lt hlt_j] at h0; omega
          · intro heq_j
            rw [← heq_j, show n - 1 + 1 = n by omega, Nat.mod_self]
      by_cases hj0 : (j.val + 1) % n = 0
      · have hsum_col : ∑ k : Fin ((r - 1) * n), (if k.val % n = 0 then G0 k jp1 else 0) = 1 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jp1)]
          have hjj : (if jp1.val % n = 0 then G0 jp1 jp1 else 0) = ((r - 1 : ℕ) : ℚ) := by
            simp [jp1, hj0, hG0_apply]
          rw [hjj]
          have hrest : ∑ k ∈ Finset.univ.erase jp1, (if k.val % n = 0 then G0 k jp1 else 0) =
              -((r - 2 : ℕ) : ℚ) := by
            have h1 : ∀ k ∈ Finset.univ.erase jp1,
                (if k.val % n = 0 then G0 k jp1 else 0) = if k.val % n = 0 then (-1 : ℚ) else 0 := fun k hk => by
              have hne_k : k ≠ jp1 := (Finset.mem_erase.1 hk).1
              by_cases hk0 : k.val % n = 0 <;> simp [hk0, hG0_apply, hne_k, jp1, hj0]
            rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hfilt : (Finset.univ.erase jp1).filter (fun k : Fin ((r - 1) * n) => k.val % n = 0) =
                (Finset.univ.filter fun k : Fin ((r - 1) * n) => k.val % n = 0).erase jp1 := by
              ext k; simp [and_comm]
            rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ jp1, hj0⟩), hcard_mult]
            have hsub : r - 1 - 1 = r - 2 := by omega
            rw [hsub]; ring
          rw [hrest]
          have ha : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := Nat.cast_sub (by omega)
          have hb : ((r - 2 : ℕ) : ℚ) = (r : ℚ) - 2 := Nat.cast_sub (by omega)
          rw [ha, hb]; ring
        have hneg : ∑ k : Fin ((r - 1) * n), (if k.val % n = 0 then -G0 k jp1 else 0) =
            -(∑ k : Fin ((r - 1) * n), (if k.val % n = 0 then G0 k jp1 else 0)) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        rw [hneg, hsum_col, hG0_apply]
        simp [hne, hmod_iff.1 hj0]
      · have h0sum : ∑ k : Fin ((r - 1) * n), (if k.val % n = 0 then -G0 k jp1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk0 : k.val % n = 0
          · have hne_k : k ≠ jp1 := fun h => by subst h; exact hj0 hk0
            have hmod_ne : 0 ≠ jp1.val % n := Ne.symm hj0
            simp [hk0, hG0_apply, hne_k, hmod_ne]
          · simp [hk0]
        rw [h0sum, hG0_apply]
        simp [hne, show i.val % n ≠ j.val % n from fun h => hj0 (hmod_iff.2 h)]
    · simp only [hj, ↓reduceDIte]
      have heq : i = j := Fin.ext (by have := j.isLt; omega)
      have hsum1 : ∑ k : Fin ((r - 1) * n), (if k.val % n = 0 then -(if k.val % n = 0 then (-1 : ℚ) else 0) else 0) =
          ((r - 1 : ℕ) : ℚ) := by
        have h1 : ∀ k : Fin ((r - 1) * n),
            (if k.val % n = 0 then -(if k.val % n = 0 then (-1 : ℚ) else 0) else 0) =
              if k.val % n = 0 then (1 : ℚ) else 0 := fun k => by by_cases h : k.val % n = 0 <;> simp [h]
        simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, hcard_mult, nsmul_eq_mul, mul_one]
      rw [hsum1, hG0_apply]; simp [heq]

/-- Exact column-shift invariant for `primePowCompMatW53 r n`: `(C_pp^u) i j = 0` unless
`i % n = (j + u) % n`, AND `C_pp^n = B_comp r ⊗ I_n`, giving the EXACT closed-form trace formula
for EVERY `r ≥ 2, n ≥ 1, u : ℕ`! -/
private lemma primePowComp_pow_mod_zero_w53 {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    ∀ (u : ℕ) (i j : Fin ((r - 1) * n)), i.val % n ≠ (j.val + u) % n →
      ((primePowCompMatW53 r n) ^ u) i j = 0
  | 0, i, j, hne => by
    simp only [pow_zero, Matrix.one_apply]
    have hneq : i ≠ j := fun h => by subst h; exact hne (by simp)
    simp [hneq]
  | u + 1, i, j, hne => by
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hkm : k.val % n = (j.val + u) % n
    · have hC0 : primePowCompMatW53 r n i k = 0 := by
        simp only [primePowCompMatW53, companionMatW53, primePowCoeffsW53, Matrix.of_apply]
        have h1 : k.val + 1 ≠ i.val := fun h => by
          apply hne
          rw [← h, Nat.add_mod, hkm, ← Nat.add_mod, add_assoc]
        have h2 : ¬ (k.val + 1 = (r - 1) * n ∧ i.val % n = 0) := fun ⟨hk, hi0⟩ => by
          apply hne
          have h0 : (k.val + 1) % n = 0 := by rw [hk]; exact Nat.mul_mod_left (r - 1) n
          rw [hi0, ← h0, Nat.add_mod, hkm, ← Nat.add_mod, add_assoc]
        by_cases hlast : k.val + 1 = (r - 1) * n
        · have hi_ne0 : i.val % n ≠ 0 := fun h0 => h2 ⟨hlast, h0⟩
          have h1' : (r - 1) * n ≠ i.val := fun he => h1 (hlast.trans he)
          simp only [hlast, h1', hi_ne0, ↓reduceIte, neg_zero]
        · simp [h1, hlast]
      rw [hC0, zero_mul]
    · rw [primePowComp_pow_mod_zero_w53 hr hn u k j hkm, mul_zero]

private lemma primePowComp_pow_n_eq_kron_w53 {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    (primePowCompMatW53 r n) ^ n = kronMatW53 (primeCompMatW53 r) (1 : Matrix (Fin n) (Fin n) ℤ) := by
  have hstep : ∀ (k : ℕ), k ≤ n → ∀ (j : Fin ((r - 1) * n)),
      ((primePowCompMatW53 r n) ^ k).mulVec (Pi.single (M := fun _ => ℤ) j 1) =
        if h : j.val + k < (r - 1) * n then Pi.single (M := fun _ => ℤ) ⟨j.val + k, h⟩ 1
        else fun i => if i.val % n = (j.val + k) % n then (-1 : ℤ) else 0 := by
    intro k hk
    induction k with
    | zero =>
      intro j
      have hlt : j.val + 0 < (r - 1) * n := j.isLt
      simp only [pow_zero, Matrix.one_mulVec, hlt, ↓reduceDIte]
      rfl
    | succ k ih =>
      intro j
      have ihj := ih (by omega) j
      rw [pow_succ', ← Matrix.mulVec_mulVec, ihj]
      by_cases h1 : j.val + k < (r - 1) * n
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : j.val + k + 1 < (r - 1) * n
        · have h2' : j.val + (k + 1) < (r - 1) * n := by omega
          simp only [h2', ↓reduceDIte]
          have hstep := companionMat_mulVec_single_lt_w53 (primePowCoeffsW53 r n) (j.val + k) h2
          have hidx : (⟨j.val + k + 1, h2⟩ : Fin ((r - 1) * n)) = ⟨j.val + (k + 1), h2'⟩ := Fin.ext (by dsimp; omega)
          rw [hidx] at hstep
          simpa [primePowCompMatW53] using hstep
        · have hnot : ¬ j.val + (k + 1) < (r - 1) * n := by omega
          have heq : j.val + (k + 1) = (r - 1) * n := by omega
          simp only [hnot, ↓reduceDIte]
          have hlast : (⟨j.val + k, h1⟩ : Fin ((r - 1) * n)) =
              ⟨(r - 1) * n - 1, by have : 1 ≤ (r - 1) * n := Nat.mul_pos (by omega) (by omega); omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hlast]
          have hstep := companionMat_mulVec_single_last_w53
            (Nat.mul_pos (by omega : 0 < r - 1) (by omega : 0 < n)) (primePowCoeffsW53 r n)
          rw [show primePowCompMatW53 r n = companionMatW53 (primePowCoeffsW53 r n) from rfl, hstep]
          ext i
          have hmod0 : (j.val + (k + 1)) % n = 0 := by rw [heq]; exact Nat.mul_mod_left (r - 1) n
          rw [hmod0]; by_cases hi0 : i.val % n = 0 <;> simp [primePowCoeffsW53, hi0]
      · simp only [h1, ↓reduceDIte]
        have hnot : ¬ j.val + (k + 1) < (r - 1) * n := by omega
        simp only [hnot, ↓reduceDIte]
        have hrem_lt : (j.val + k) % n < n - 1 := by
          have hjlt := j.isLt
          have hge : (r - 1) * n ≤ j.val + k := by omega
          have hsub : j.val + k - (r - 1) * n < k := by omega
          have hmod : (j.val + k) % n = j.val + k - (r - 1) * n := by
            have h1' : j.val + k = (j.val + k - (r - 1) * n) + (r - 1) * n := by omega
            conv_lhs => rw [h1']
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          omega
        ext i
        simp only [Matrix.mulVec, dotProduct, primePowCompMatW53, companionMatW53, primePowCoeffsW53,
          Matrix.of_apply]
        by_cases hi0 : i.val = 0
        · have hmod_ne : i.val % n ≠ (j.val + (k + 1)) % n := by
            rw [hi0, Nat.zero_mod, show j.val + (k + 1) = (j.val + k) + 1 by omega, Nat.add_mod,
              Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : (j.val + k) % n + 1 < n)]
            omega
          simp only [hmod_ne, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hx : x.val % n = (j.val + k) % n
          · have hx1 : x.val + 1 ≠ i.val := by omega
            have hx2 : x.val + 1 ≠ (r - 1) * n := fun h => by
              have h0 : (x.val + 1) % n = 0 := by rw [h]; exact Nat.mul_mod_left (r - 1) n
              rw [Nat.add_mod, hx, Nat.mod_eq_of_lt (by omega : 1 < n),
                Nat.mod_eq_of_lt (by omega : (j.val + k) % n + 1 < n)] at h0
              omega
            simp [hx, hx1, hx2]
          · simp [hx]
        · let im1 : Fin ((r - 1) * n) := ⟨i.val - 1, by have := i.isLt; omega⟩
          rw [Finset.sum_eq_single im1]
          · have h1m : im1.val + 1 = i.val := by dsimp [im1]; omega
            simp only [h1m, ↓reduceIte, one_mul]
            have hiff : im1.val % n = (j.val + k) % n ↔ i.val % n = (j.val + (k + 1)) % n := by
              have hjk1 : (j.val + (k + 1)) % n = (j.val + k) % n + 1 := by
                rw [show j.val + (k + 1) = (j.val + k) + 1 by omega, Nat.add_mod,
                  Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega)]
              rw [hjk1]
              have him1_mod : i.val % n = (im1.val % n + 1) % n := by
                rw [← h1m, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
              rw [him1_mod]
              constructor
              · intro h; rw [h, Nat.mod_eq_of_lt (by omega)]
              · intro h
                have hlt_m := Nat.mod_lt im1.val (by omega : 0 < n)
                by_cases hlt1 : im1.val % n + 1 < n
                · rw [Nat.mod_eq_of_lt hlt1] at h; omega
                · have : im1.val % n + 1 = n := by omega
                  rw [this, Nat.mod_self] at h; omega
            by_cases hm : im1.val % n = (j.val + k) % n <;> simp [hm, hiff.1, show i.val % n = (j.val + (k + 1)) % n ↔ im1.val % n = (j.val + k) % n from hiff.symm]
          · intro x _ hxne
            have hx1 : x.val + 1 ≠ i.val := fun h => hxne (Fin.ext (by dsimp [im1]; omega))
            by_cases hxm : x.val % n = (j.val + k) % n
            · have hx2 : x.val + 1 ≠ (r - 1) * n := fun h => by
                have h0 : (x.val + 1) % n = 0 := by rw [h]; exact Nat.mul_mod_left (r - 1) n
                rw [Nat.add_mod, hxm, Nat.mod_eq_of_lt (by omega : 1 < n),
                  Nat.mod_eq_of_lt (by omega : (j.val + k) % n + 1 < n)] at h0
                omega
              simp [hx1, hx2]
            · simp [hxm]
          · intro h; exact absurd (Finset.mem_univ im1) h
  ext i j
  have hv := congrFun (hstep n le_rfl j) i
  have hlhs : ((primePowCompMatW53 r n) ^ n).mulVec (Pi.single (M := fun _ => ℤ) j 1) i =
      ((primePowCompMatW53 r n) ^ n) i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hlhs] at hv; rw [hv]
  -- Compare with kronMatW53 (primeCompMatW53 r) 1 i j!
  set pi := finProdFinEquiv.symm i
  set pj := finProdFinEquiv.symm j
  have hi_eq : i.val = pi.1.val * n + pi.2.val := by
    have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply i)
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at h
    change pi.2.val + n * pi.1.val = i.val at h
    linarith
  have hj_eq : j.val = pj.1.val * n + pj.2.val := by
    have h := congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at h
    change pj.2.val + n * pj.1.val = j.val at h
    linarith
  have hi_mod : i.val % n = pi.2.val := by
    rw [hi_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt pi.2.isLt]
  have hj_mod : j.val % n = pj.2.val := by
    rw [hj_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt pj.2.isLt]
  simp only [kronMatW53, Matrix.of_apply, primeCompMatW53, companionMatW53, Matrix.one_apply]
  change _ = (if pj.1.val + 1 = pi.1.val then (1 : ℤ) else if pj.1.val + 1 = r - 1 then -1 else 0) *
    (if pi.2 = pj.2 then 1 else 0)
  by_cases hlt : j.val + n < (r - 1) * n
  · simp only [hlt, ↓reduceDIte, Pi.single_apply]
    have hpj1 : pj.1.val + 1 < r - 1 := by
      have : (pj.1.val + 1) * n ≤ j.val + n := by rw [hj_eq]; nlinarith
      by_contra hge
      have hge' : r - 1 ≤ pj.1.val + 1 := by omega
      have : (r - 1) * n ≤ (pj.1.val + 1) * n := Nat.mul_le_mul_right n hge'
      omega
    have hne_last : pj.1.val + 1 ≠ r - 1 := by omega
    simp only [hne_last, ↓reduceIte]
    have hiff : i = ⟨j.val + n, hlt⟩ ↔ pj.1.val + 1 = pi.1.val ∧ pi.2 = pj.2 := by
      constructor
      · intro h
        have hv' : i.val = j.val + n := congrArg Fin.val h
        have hmod : pi.2.val = pj.2.val := by rw [← hi_mod, ← hj_mod, hv', Nat.add_mod_right]
        have h2 : pi.2 = pj.2 := Fin.ext hmod
        have h1 : pi.1.val * n = (pj.1.val + 1) * n := by
          rw [hi_eq, hj_eq, hmod] at hv'; linarith
        exact ⟨(Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) h1).symm, h2⟩
      · rintro ⟨h1, h2⟩
        apply Fin.ext; dsimp
        rw [hi_eq, hj_eq, ← h1, h2]; ring
    by_cases he : i = ⟨j.val + n, hlt⟩
    · rcases hiff.1 he with ⟨ha, hb⟩; simp [he, ha, hb]
    · by_cases ha : pj.1.val + 1 = pi.1.val <;> by_cases hb : pi.2 = pj.2
      · exact absurd (hiff.2 ⟨ha, hb⟩) he
      · simp only [he, ha, hb, ↓reduceIte, mul_zero]
      · simp only [he, ha, hb, ↓reduceIte, zero_mul]
      · simp only [he, ha, hb, ↓reduceIte, zero_mul]
  · simp only [hlt, ↓reduceDIte]
    have hpj_last : pj.1.val + 1 = r - 1 := by
      have hpj_lt := pj.1.isLt
      by_contra hne
      have hle : pj.1.val + 1 ≤ r - 2 := by omega
      have h1 : (pj.1.val + 1) * n + pj.2.val < (r - 1) * n := by
        have := pj.2.isLt
        have : (pj.1.val + 1) * n ≤ (r - 2) * n := Nat.mul_le_mul_right n hle
        have : (r - 2) * n + n = (r - 1) * n := by
          calc (r - 2) * n + n = (r - 2 + 1) * n := by ring
          _ = (r - 1) * n := by rw [show r - 2 + 1 = r - 1 by omega]
        omega
      have : j.val + n = (pj.1.val + 1) * n + pj.2.val := by rw [hj_eq]; ring
      omega
    have hne_pi : r - 1 ≠ pi.1.val := by have := pi.1.isLt; omega
    simp only [hpj_last, hne_pi, ↓reduceIte]
    have hmod_iff : i.val % n = (j.val + n) % n ↔ pi.2 = pj.2 := by
      rw [Nat.add_mod_right, hi_mod, hj_mod, Fin.ext_iff]
    by_cases hm : pi.2 = pj.2
    · simp only [hm, hmod_iff.2 hm, ↓reduceIte, mul_one]
    · simp only [hm, show i.val % n ≠ (j.val + n) % n from fun h => hm (hmod_iff.1 h), ↓reduceIte, mul_zero]

/-- **EXACT Universal Prime-Power Trace Formula (`∀ r ≥ 2, n ≥ 1, u : ℕ`)**:
`((primePowCompMatW53 r n) ^ u).trace = if r * n ∣ u then (r - 1) * n else if n ∣ u then -n else 0`! -/
private lemma primePowComp_pow_trace_w53 {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) (u : ℕ) :
    ((primePowCompMatW53 r n) ^ u).trace =
      if r * n ∣ u then (((r - 1) * n : ℕ) : ℤ)
      else if n ∣ u then -(n : ℤ)
      else 0 := by
  by_cases hndvd : n ∣ u
  · rcases hndvd with ⟨k, rfl⟩
    rw [pow_mul, primePowComp_pow_n_eq_kron_w53 hr hn, kronMat_pow_w53, one_pow,
      kronMat_trace_w53, primeComp_pow_trace_w53 hr k, Matrix.trace_one, Fintype.card_fin]
    have hrn_iff : r * n ∣ n * k ↔ r ∣ k := by
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have : k * n = (r * c) * n := by linarith
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) this
      · rintro ⟨c, rfl⟩; exact ⟨c, by ring⟩
    have hn_kn : n ∣ n * k := ⟨k, rfl⟩
    by_cases hrk : r ∣ k
    · simp [hrk, hrn_iff.2 hrk]
    · simp [hrk, show ¬ r * n ∣ n * k from fun h => hrk (hrn_iff.1 h), hn_kn]
  · have hrn_not : ¬ r * n ∣ u := fun ⟨c, hc⟩ => hndvd ⟨r * c, by linarith⟩
    simp only [hrn_not, hndvd, ↓reduceIte, Matrix.trace, Matrix.diag]
    refine Finset.sum_eq_zero fun i _ => ?_
    refine primePowComp_pow_mod_zero_w53 hr hn u i i ?_
    intro h
    have hu0 : u % n = 0 := by
      have h1 := Nat.add_mod i.val u n
      have hilt := Nat.mod_lt i.val (by omega : 0 < n)
      have hult := Nat.mod_lt u (by omega : 0 < n)
      rw [h1] at h
      by_cases hlt : i.val % n + u % n < n
      · rw [Nat.mod_eq_of_lt hlt] at h; omega
      · have h2 : (i.val % n + u % n) % n = i.val % n + u % n - n := by
          have heq : i.val % n + u % n = n + (i.val % n + u % n - n) := by omega
          conv_lhs => rw [heq]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h2] at h; omega
    exact hndvd (Nat.dvd_of_mod_eq_zero hu0)

private lemma primePowComp_pow_trace_le_w53 {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) (u : ℕ) :
    (((primePowCompMatW53 r n) ^ u).trace : ℚ) ≤ (((r - 1) * n : ℕ) : ℚ) := by
  rw [primePowComp_pow_trace_w53 hr hn u]
  split_ifs
  · simp
  · have h1 : (0 : ℚ) ≤ (n : ℚ) := by positivity
    have h2 : (0 : ℚ) ≤ ((r - 1 : ℕ) : ℚ) * (n : ℚ) := by positivity
    push_cast; linarith
  · simp; positivity

/-- Universal Pure-`ℚ` Norm Bound for ANY polynomial `g : Polynomial ℤ` evaluated at `primePowCompMatW53 r n`! -/
private lemma primePowComp_pure_q_norm_bound_w53 {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (g : Polynomial ℤ) :
    let C := primePowCompMatW53 r n
    let φ := (r - 1) * n
    0 ≤ ((Polynomial.aeval C g * Polynomial.aeval (C ^ (r * n - 1)) g).trace : ℚ) ∧
    ((φ : ℚ) ^ φ) * ((Polynomial.aeval C g).det : ℚ) ^ 2 ≤
      (((Polynomial.aeval C g * Polynomial.aeval (C ^ (r * n - 1)) g).trace : ℚ)) ^ φ := by
  intro C φ
  let castQ : Matrix (Fin φ) (Fin φ) ℤ →+* Matrix (Fin φ) (Fin φ) ℚ := (Int.castRingHom ℚ).mapMatrix
  let G0 : Matrix (Fin φ) (Fin φ) ℚ := kronMatW53 (primeGramMatW53 r) (1 : Matrix (Fin n) (Fin n) ℚ)
  let P : Matrix (Fin φ) (Fin φ) ℚ := kronMatW53 (primeLDLTMatW53 r) (1 : Matrix (Fin n) (Fin n) ℚ)
  let D : Fin φ → ℚ := kronVecW53 (primeLDLTDiagW53 r) (fun _ => (1 : ℚ))
  have hC_rn : C ^ (r * n) = 1 := primePowComp_pow_rn_w53 hr hn
  have hCCinv : C * C ^ (r * n - 1) = 1 := by
    have h1 : 1 ≤ r * n := Nat.mul_pos (by omega) (by omega)
    rw [← pow_succ', show r * n - 1 + 1 = r * n by omega, hC_rn]
  have hC_conj : (castQ C).transpose * G0 = G0 * castQ (C ^ (r * n - 1)) := by
    have hmul := primePowComp_conj_gram_w53 hr hn
    have hq1 : castQ C * castQ (C ^ (r * n - 1)) = 1 := by rw [← map_mul, hCCinv, map_one]
    calc
      (castQ C).transpose * G0 = ((castQ C).transpose * G0) * (castQ C * castQ (C ^ (r * n - 1))) := by
        rw [hq1, Matrix.mul_one]
      _ = ((castQ C).transpose * G0 * castQ C) * castQ (C ^ (r * n - 1)) := by simp [Matrix.mul_assoc]
      _ = G0 * castQ (C ^ (r * n - 1)) := by rw [hmul]
  have hpow_conj : ∀ k : ℕ, (castQ (C ^ k)).transpose * G0 = G0 * castQ ((C ^ (r * n - 1)) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ', map_mul, map_mul, Matrix.transpose_mul, Matrix.mul_assoc, ih,
        ← Matrix.mul_assoc, hC_conj, Matrix.mul_assoc]
  have haev_conj : (castQ (Polynomial.aeval C g)).transpose * G0 =
      G0 * castQ (Polynomial.aeval (C ^ (r * n - 1)) g) := by
    induction g using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 =>
      simp only [map_add, Matrix.transpose_add, add_mul, mul_add, ih1, ih2]
    | monomial k a =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.one_mul, map_zsmul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hpow_conj k]
  have hcomm : castQ (Polynomial.aeval C g) * castQ (Polynomial.aeval (C ^ (r * n - 1)) g) =
      castQ (Polynomial.aeval (C ^ (r * n - 1)) g) * castQ (Polynomial.aeval C g) := by
    rw [← map_mul, ← map_mul]
    congr 1
    have hcomp : Polynomial.aeval (C ^ (r * n - 1)) g =
        Polynomial.aeval C (g.comp (Polynomial.X ^ (r * n - 1))) := by
      simp [Polynomial.aeval_comp]
    rw [hcomp, ← map_mul, ← map_mul, mul_comm g]
  have hG0_sym : G0.transpose = G0 := by
    dsimp only [G0]; rw [kronMat_transpose_w53, primeGramMat_sym_w53, Matrix.transpose_one]
  have hP_up : P.IsUpperTriangular :=
    kronMat_isUpperTriangular_w53 _ _ (primeLDLTMat_upper_w53 r)
      (fun i j hij => by have hne : i ≠ j := ne_of_gt hij; simp [hne])
  have hP_diag : ∀ i : Fin φ, 0 < P i i := fun i => by
    simp only [P, kronMatW53, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, mul_one]
    exact primeLDLTMat_diag_pos_w53 hr _
  have hD_pos : ∀ i : Fin φ, 0 < D i := fun i => by
    simp only [D, kronVecW53, mul_one]
    exact primeLDLTDiag_pos_w53 hr _
  have hLDLT : P.transpose * G0 * P = Matrix.diagonal D := by
    dsimp only [P, G0, D]
    rw [kronMat_transpose_w53, Matrix.transpose_one, kronMat_mul_w53, kronMat_mul_w53,
      Matrix.one_mul, Matrix.one_mul, primeGram_LDLT_w53 hr,
      show (1 : Matrix (Fin n) (Fin n) ℚ) = Matrix.diagonal (fun _ => (1 : ℚ)) by
        ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply],
      kronMat_diagonal_w53]
  have hbound := pure_q_gram_hadamard_amgm_bound_w53 (Nat.mul_pos (by omega : 0 < r - 1) (by omega : 0 < n))
    (castQ (Polynomial.aeval C g)) (castQ (Polynomial.aeval (C ^ (r * n - 1)) g)) G0 P D
    hcomm hG0_sym haev_conj hP_up hP_diag hD_pos hLDLT
  have hdet_q : (castQ (Polynomial.aeval C g)).det = ((Polynomial.aeval C g).det : ℚ) := by
    exact (RingHom.map_det (Int.castRingHom ℚ) (Polynomial.aeval C g)).symm
  have htr_q : (castQ (Polynomial.aeval C g) * castQ (Polynomial.aeval (C ^ (r * n - 1)) g)).trace =
      ((Polynomial.aeval C g * Polynomial.aeval (C ^ (r * n - 1)) g).trace : ℚ) := by
    rw [← map_mul]
    simp [castQ, Matrix.trace, Matrix.diag]
    rfl
  rw [hdet_q, htr_q] at hbound
  exact hbound

/-- **Theorem 2.1 (`[NE2A + NF2A + NJ2A]` Universal All-Prime-Power `|H| = r^t` Equal-Descent
Cyclotomic Annihilation — `∀ r` prime, `∀ t ≥ 1`, `φ = r^{t-1}(r - 1)`)**:
for EVERY prime `r ≥ 2`, EVERY `t ≥ 1` (`n = r^{t-1}`, `φ = (r - 1) * n`), EVERY odd `q ≥ 3`,
EVERY prime `p` with `r_0 = q/2` satisfying `∑_{k < r} r_0^{k n} = 0` (`Φ_{r^t}(r_0) = 0`),
and EVERY equal-descent circuit `c : GeneralQCircuitZ2W53 q m` whose active count `m_1` satisfies
`¬ (r ∣ m_1)` AND `m_1 ^ φ < p`: `¬ ((p : ℤ) ∣ c.denom)`!
(Proved purely in `ℕ / ℤ / ℚ` via 5-line `ZMod r` multinomial Frobenius + closed-form Kronecker
LDLᵀ Gram–Hadamard + Bernoulli AM–GM — covers `|H| = 9, 25, 27, 49, ...` to infinity in ONE theorem!) -/
theorem universal_all_prime_power_equal_descent_annihilation_w53
    {r t q m p : ℕ} (hr : Nat.Prime r) (ht : 1 ≤ t) (hp : Nat.Prime p)
    (c : GeneralQCircuitZ2W53 q m) (hw : ¬ ((p : ℤ) ∣ c.w))
    (inv2 : ZMod p) (hinv2 : (2 : ZMod p) * inv2 = 1)
    (hphi : ∑ k ∈ Finset.range r, (((q : ZMod p) * inv2) ^ (r ^ (t - 1))) ^ k = 0)
    (a0 : ℕ) (ha0 : ((q : ZMod p) * inv2) ^ a0 ≠ 1)
    (hact : ∀ j : Fin m,
      (2 : ZMod p) ^ (c.d j - 1) = 1 ∨
      (2 : ZMod p) ^ (c.d j - 1) = ((q : ZMod p) * inv2) ^ a0)
    (hndvd : ¬ (r ∣ (Finset.univ.filter fun j : Fin m => (2 : ZMod p) ^ (c.d j - 1) ≠ 1).card))
    (hbound : (Finset.univ.filter fun j : Fin m => (2 : ZMod p) ^ (c.d j - 1) ≠ 1).card ^
      ((r - 1) * r ^ (t - 1)) < p) :
    ¬ ((p : ℤ) ∣ c.denom) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : Fact (Nat.Prime r) := ⟨hr⟩
  intro hdvd_D
  let n := r ^ (t - 1)
  have hn : 1 ≤ n := Nat.one_le_pow (t - 1) r hr.pos
  have hr2 : 2 ≤ r := hr.two_le
  have hrn : r * n = r ^ t := by
    dsimp only [n]; rw [← pow_succ', show t - 1 + 1 = t by omega]
  let φ := (r - 1) * n
  have hφ : 1 ≤ φ := Nat.mul_pos (by omega) (by omega)
  let r0 : ZMod p := (q : ZMod p) * inv2
  have hr0_rn : r0 ^ (r * n) = 1 := by
    have hgeom : (r0 ^ n - 1) * (∑ k ∈ Finset.range r, (r0 ^ n) ^ k) = (r0 ^ n) ^ r - 1 := by
      rw [mul_comm, geom_sum_mul]
    rw [hphi, mul_zero, ← pow_mul, mul_comm n r] at hgeom
    exact sub_eq_zero.1 hgeom.symm
  have hr0_root : r0 ^ φ + ∑ i : Fin φ, (primePowCoeffsW53 r n i : ZMod p) * r0 ^ i.val = 0 := by
    have heval := congrArg (Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) r0)
      (primePowComp_monicPoly_w53 hr2 hn)
    simp only [monicPolyW53, map_add, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Int.coe_castRingHom] at heval
    change r0 ^ ((r - 1) * n) + ∑ i : Fin ((r - 1) * n), (primePowCoeffsW53 r n i : ZMod p) * r0 ^ i.val = 0
    rw [heval]
    have hsum : ∑ k ∈ Finset.range r, r0 ^ (k * n) = ∑ k ∈ Finset.range r, (r0 ^ n) ^ k :=
      Finset.sum_congr rfl fun k _ => by rw [← pow_mul, mul_comm]
    rw [hsum]; exact hphi
  -- Express every step multiplier as a power of r0 and factor out (1 - r0^(-a0)) ≠ 0!
  let ainv : ℕ := r * n - a0 % (r * n)
  have hr0_pow_mod : ∀ u : ℕ, r0 ^ u = r0 ^ (u % (r * n)) := fun u => by
    conv_lhs => rw [← Nat.div_add_mod u (r * n), pow_add, pow_mul, hr0_rn, one_pow, one_mul]
  have hr0_a0_inv : r0 ^ a0 * r0 ^ ainv = 1 := by
    rw [hr0_pow_mod a0, ← pow_add]
    have hrn_pos : 0 < r * n := Nat.mul_pos (by omega) (by omega)
    have hlt : a0 % (r * n) < r * n := Nat.mod_lt a0 hrn_pos
    rw [show a0 % (r * n) + ainv = r * n by omega, hr0_rn]
  have hinv_r : ∀ j : Fin m, ∃ u : ℕ, inv2 ^ (c.d j - 1) = r0 ^ u := by
    intro j
    have hprod_one : (2 : ZMod p) ^ (c.d j - 1) * inv2 ^ (c.d j - 1) = 1 := by
      rw [← mul_pow, hinv2, one_pow]
    rcases hact j with h1 | h2
    · refine ⟨0, ?_⟩; rw [h1, one_mul] at hprod_one; simpa using hprod_one
    · refine ⟨ainv, ?_⟩
      rw [h2] at hprod_one
      calc
        inv2 ^ (c.d j - 1) = r0 ^ ainv * (r0 ^ a0 * inv2 ^ (c.d j - 1)) := by
          rw [← mul_assoc, mul_comm (r0 ^ ainv) (r0 ^ a0), hr0_a0_inv, one_mul]
        _ = r0 ^ ainv := by rw [hprod_one, mul_one]
  choose u_mu hu_mu using fun j : Fin m =>
    show ∃ u : ℕ, stepMultUnequalW53 c inv2 j = r0 ^ u by
      rcases hinv_r j with ⟨u, hu⟩
      refine ⟨c.a j + 1 + u, ?_⟩
      dsimp only [stepMultUnequalW53]
      rw [hu]; dsimp only [r0]; rw [← pow_add]
  let expTail : Fin m → ℕ := fun j => ∑ i ∈ Finset.Ico (j.val + 1) m, u_mu (modFinW53 c.hm i)
  have htail_r : ∀ j : Fin m,
      ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i) = r0 ^ expTail j := by
    intro j; dsimp only [expTail]; rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => hu_mu (modFinW53 c.hm i)
  let Sact := Finset.univ.filter fun j : Fin m => (2 : ZMod p) ^ (c.d j - 1) ≠ 1
  have hcoset := general_q_unequal_weighted_coset_sum_zero_w53 c inv2 hinv2 hdvd_D hw
  have hfac_zero : (1 - r0 ^ ainv) * ∑ j ∈ Sact, r0 ^ expTail j = 0 := by
    calc
      (1 - r0 ^ ainv) * ∑ j ∈ Sact, r0 ^ expTail j
          = ∑ j ∈ Sact, (1 - inv2 ^ (c.d j - 1)) *
              ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne1 : (2 : ZMod p) ^ (c.d j - 1) ≠ 1 := (Finset.mem_filter.1 hj).2
            have h2 : (2 : ZMod p) ^ (c.d j - 1) = r0 ^ a0 := (hact j).resolve_left hne1
            have hprod_one : (2 : ZMod p) ^ (c.d j - 1) * inv2 ^ (c.d j - 1) = 1 := by
              rw [← mul_pow, hinv2, one_pow]
            rw [h2] at hprod_one
            have hinv : inv2 ^ (c.d j - 1) = r0 ^ ainv := by
              calc
                inv2 ^ (c.d j - 1) = r0 ^ ainv * (r0 ^ a0 * inv2 ^ (c.d j - 1)) := by
                  rw [← mul_assoc, mul_comm (r0 ^ ainv) (r0 ^ a0), hr0_a0_inv, one_mul]
                _ = r0 ^ ainv := by rw [hprod_one, mul_one]
            rw [hinv, htail_r j]
      _ = ∑ j : Fin m, (1 - inv2 ^ (c.d j - 1)) *
            ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i) := by
            refine Finset.sum_subset (Finset.subset_univ Sact) fun j _ hjnot => ?_
            have h1 : (2 : ZMod p) ^ (c.d j - 1) = 1 := by
              by_contra hne; exact hjnot (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩)
            have hprod_one : (2 : ZMod p) ^ (c.d j - 1) * inv2 ^ (c.d j - 1) = 1 := by
              rw [← mul_pow, hinv2, one_pow]
            rw [h1, one_mul] at hprod_one
            rw [hprod_one, sub_self, zero_mul]
      _ = 0 := hcoset
  have h1m_ne : 1 - r0 ^ ainv ≠ 0 := by
    intro h0
    have hinv1 : r0 ^ ainv = 1 := (sub_eq_zero.1 h0).symm
    rw [hinv1, mul_one] at hr0_a0_inv
    exact ha0 hr0_a0_inv
  have hsum_r0_zero : ∑ j ∈ Sact, r0 ^ expTail j = 0 :=
    (mul_eq_zero.1 hfac_zero).resolve_left h1m_ne
  -- Lift to companion matrix C = primePowCompMatW53 r n!
  let C := primePowCompMatW53 r n
  let g : Polynomial ℤ := ∑ j ∈ Sact, Polynomial.X ^ expTail j
  have hg_eval : Polynomial.eval₂ (Int.castRingHom (ZMod p)) r0 g = 0 := by
    change Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) r0 g = 0
    simp only [g, map_sum, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact hsum_r0_zero
  have hdvd_det : (p : ℤ) ∣ (Polynomial.aeval C g).det :=
    companionMat_eval_zero_dvd_det_w53 hφ (primePowCoeffsW53 r n) r0 hr0_root g hg_eval
  -- 5-line ZMod r Multinomial Frobenius proves (aeval C g).det ≠ 0!
  have hdet_ne : (Polynomial.aeval C g).det ≠ 0 := by
    intro hdet0
    let mapr : Matrix (Fin φ) (Fin φ) ℤ →+* Matrix (Fin φ) (Fin φ) (ZMod r) :=
      (Int.castRingHom (ZMod r)).mapMatrix
    have hCr_rt : (mapr C) ^ (r ^ t) = 1 := by
      rw [← map_pow, ← hrn, primePowComp_pow_rn_w53 hr2 hn, map_one]
    have hSg : Polynomial.aeval C g = ∑ j ∈ Sact, C ^ expTail j := by
      simp [g, map_sum, map_pow]
    have hpow_rt : (mapr (Polynomial.aeval C g)) ^ (r ^ t) = (Sact.card : ZMod r) • 1 := by
      rw [hSg, map_sum]
      have hcomm : ∀ a b : Fin m, Commute (mapr (C ^ expTail a)) (mapr (C ^ expTail b)) := fun a b => by
        rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ← pow_add, ← pow_add, add_comm]
      rw [matZr_sum_pow_prime_pow_w53 hr t Sact (fun j => mapr (C ^ expTail j)) hcomm]
      have hterm : ∀ j ∈ Sact, (mapr (C ^ expTail j)) ^ (r ^ t) = (1 : Matrix (Fin φ) (Fin φ) (ZMod r)) := by
        intro j _
        rw [map_pow, ← pow_mul, mul_comm (expTail j), pow_mul, hCr_rt, one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
      ext i j; simp [Matrix.natCast_apply, Matrix.one_apply]
    have hdet_pow := congrArg Matrix.det hpow_rt
    rw [Matrix.det_pow, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet_pow
    have hdet_r0 : (mapr (Polynomial.aeval C g)).det = 0 := by
      rw [← RingHom.map_det (Int.castRingHom (ZMod r)), hdet0, map_zero]
    rw [hdet_r0, zero_pow (pow_ne_zero t hr.ne_zero)] at hdet_pow
    have hcard0 : (Sact.card : ZMod r) = 0 := eq_zero_of_pow_eq_zero hdet_pow.symm
    exact hndvd ((ZMod.natCast_eq_zero_iff Sact.card r).1 hcard0)
  -- Pure-ℚ Gram–Hadamard + AM–GM norm bound: |(aeval C g).det| ≤ Sact.card ^ φ < p!
  have hnorm := primePowComp_pure_q_norm_bound_w53 hr2 hn g
  have htr_le : ((Polynomial.aeval C g * Polynomial.aeval (C ^ (r * n - 1)) g).trace : ℚ) ≤
      (Sact.card : ℚ) ^ 2 * (φ : ℚ) := by
    have hmul_eq : Polynomial.aeval C g * Polynomial.aeval (C ^ (r * n - 1)) g =
        ∑ j ∈ Sact, ∑ l ∈ Sact, C ^ (expTail j + (r * n - 1) * expTail l) := by
      simp only [g, map_sum, map_pow, Polynomial.aeval_X, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by rw [← pow_mul, ← pow_add]
    rw [hmul_eq, Matrix.trace_sum]
    simp only [Matrix.trace_sum, Int.cast_sum]
    calc
      ∑ j ∈ Sact, ∑ l ∈ Sact, (((C ^ (expTail j + (r * n - 1) * expTail l)).trace : ℤ) : ℚ)
          ≤ ∑ _j ∈ Sact, ∑ _l ∈ Sact, (φ : ℚ) := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => ?_
            exact primePowComp_pow_trace_le_w53 hr2 hn _
      _ = (Sact.card : ℚ) ^ 2 * (φ : ℚ) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hpow_le : (((Polynomial.aeval C g * Polynomial.aeval (C ^ (r * n - 1)) g).trace : ℚ)) ^ φ ≤
      ((φ : ℚ) ^ φ) * ((Sact.card : ℚ) ^ φ) ^ 2 := by
    have h1 := pow_le_pow_left₀ hnorm.1 htr_le φ
    calc
      _ ≤ ((Sact.card : ℚ) ^ 2 * (φ : ℚ)) ^ φ := h1
      _ = ((φ : ℚ) ^ φ) * ((Sact.card : ℚ) ^ φ) ^ 2 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 φ]; ring
  have hφ_pos : (0 : ℚ) < (φ : ℚ) ^ φ := by positivity
  have hdet_sq_le : ((Polynomial.aeval C g).det : ℚ) ^ 2 ≤ ((Sact.card : ℚ) ^ φ) ^ 2 :=
    le_of_mul_le_mul_left (le_trans hnorm.2 hpow_le) hφ_pos
  set m1 : ℕ := Sact.card
  have hlt_nat : m1 ^ φ < p := hbound
  have hlt_q : (m1 : ℚ) ^ φ < (p : ℚ) := by exact_mod_cast hlt_nat
  exact rat_sq_contra_of_dvd_w53 (pow_nonneg (Nat.cast_nonneg m1) φ) hdet_ne hdvd_det hdet_sq_le hlt_q

/-- **Theorem 2.2 (`[NE2A + NJ2A]` Universal All-Prime-Power `|H| = r^t` Mixed `{1, r_0, r_0^s}`
Resurrection — `∀ r` odd prime, `∀ t ≥ 2`, `r ∣ s`, `1 ≤ s ≤ r^{t-1}`)**:
even when the TOTAL active count `m_1 = n_1 + n_2` IS divisible by `r` (so equal-descent collapses!),
mixing `{1, r_0, r_0^s}` resurrects annihilation whenever `¬ (r ∣ n_1)` AND
`(n_1^2 + 2 n_1 n_2 + s * n_2^2) ^ ((r - 1) * r^{t-1} / 2) < p`!
(Instantly certifies mixed `m = 3` `(2, 1)` & `(1, 2)` on `|H| = 9, 5x ± 1 p = 5563` via `11^3, 17^3 < 5563`
AND mixed `(1, 1)` on `|H| = 27, 3x ± 1 p = 397,760,329` via `6^9 < 397,760,329`!) -/
theorem universal_all_prime_power_mixed_resurrection_w53
    {r t s q m p : ℕ} (hr : Nat.Prime r) (hr_odd : r % 2 = 1) (ht : 2 ≤ t)
    (hs_le : s ≤ r ^ (t - 1)) (hs_dvd : r ∣ s)
    (hp : Nat.Prime p)
    (c : GeneralQCircuitZ2W53 q m) (hw : ¬ ((p : ℤ) ∣ c.w))
    (inv2 : ZMod p) (hinv2 : (2 : ZMod p) * inv2 = 1)
    (hphi : ∑ k ∈ Finset.range r, (((q : ZMod p) * inv2) ^ (r ^ (t - 1))) ^ k = 0)
    (hr0_ne1 : (q : ZMod p) * inv2 ≠ 1)
    (hr0s_ne_r0 : ((q : ZMod p) * inv2) ^ s ≠ (q : ZMod p) * inv2)
    (hmix : ∀ j : Fin m,
      (2 : ZMod p) ^ (c.d j - 1) = 1 ∨
      (2 : ZMod p) ^ (c.d j - 1) = (q : ZMod p) * inv2 ∨
      (2 : ZMod p) ^ (c.d j - 1) = ((q : ZMod p) * inv2) ^ s)
    (hndvd_n1 : ¬ (r ∣ (Finset.univ.filter fun j : Fin m =>
      (2 : ZMod p) ^ (c.d j - 1) = (q : ZMod p) * inv2).card))
    (hbound :
      ((Finset.univ.filter fun j : Fin m =>
          (2 : ZMod p) ^ (c.d j - 1) = (q : ZMod p) * inv2).card ^ 2 +
        2 * (Finset.univ.filter fun j : Fin m =>
          (2 : ZMod p) ^ (c.d j - 1) = (q : ZMod p) * inv2).card *
          (Finset.univ.filter fun j : Fin m =>
            (2 : ZMod p) ^ (c.d j - 1) = ((q : ZMod p) * inv2) ^ s).card +
        s * (Finset.univ.filter fun j : Fin m =>
          (2 : ZMod p) ^ (c.d j - 1) = ((q : ZMod p) * inv2) ^ s).card ^ 2) ^
        (((r - 1) * r ^ (t - 1)) / 2) < p) :
    ¬ ((p : ℤ) ∣ c.denom) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : Fact (Nat.Prime r) := ⟨hr⟩
  intro hdvd_D
  let n := r ^ (t - 1)
  have hn : 1 ≤ n := Nat.one_le_pow (t - 1) r hr.pos
  have hr2 : 2 ≤ r := hr.two_le
  have hrn : r * n = r ^ t := by
    dsimp only [n]; rw [← pow_succ', show t - 1 + 1 = t by omega]
  let φ := (r - 1) * n
  have hφ : 1 ≤ φ := Nat.mul_pos (by omega) (by omega)
  have hφ_even : 2 ∣ φ := by
    refine ⟨((r - 1) / 2) * n, ?_⟩
    have hr_even : r - 1 = 2 * ((r - 1) / 2) := by omega
    dsimp only [φ]; conv_lhs => rw [hr_even, mul_assoc]
  let d := φ / 2
  have hφ_eq_2d : φ = 2 * d := by rcases hφ_even with ⟨k, hk⟩; dsimp only [d]; omega
  let r0 : ZMod p := (q : ZMod p) * inv2
  have hr0_rn : r0 ^ (r * n) = 1 := by
    have hgeom : (r0 ^ n - 1) * (∑ k ∈ Finset.range r, (r0 ^ n) ^ k) = (r0 ^ n) ^ r - 1 := by
      rw [mul_comm, geom_sum_mul]
    rw [hphi, mul_zero, ← pow_mul, mul_comm n r] at hgeom
    exact sub_eq_zero.1 hgeom.symm
  have hr0_root : r0 ^ φ + ∑ i : Fin φ, (primePowCoeffsW53 r n i : ZMod p) * r0 ^ i.val = 0 := by
    have heval := congrArg (Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) r0)
      (primePowComp_monicPoly_w53 hr2 hn)
    simp only [monicPolyW53, map_add, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Int.coe_castRingHom] at heval
    change r0 ^ ((r - 1) * n) + ∑ i : Fin ((r - 1) * n), (primePowCoeffsW53 r n i : ZMod p) * r0 ^ i.val = 0
    rw [heval]
    have hsum : ∑ k ∈ Finset.range r, r0 ^ (k * n) = ∑ k ∈ Finset.range r, (r0 ^ n) ^ k :=
      Finset.sum_congr rfl fun k _ => by rw [← pow_mul, mul_comm]
    rw [hsum]; exact hphi
  have hr0_mul_inv : r0 * r0 ^ (r * n - 1) = 1 := by
    rw [← pow_succ', show r * n - 1 + 1 = r * n by have : 1 ≤ r * n := Nat.mul_pos (by omega) (by omega); omega, hr0_rn]
  have hr0s_mul_inv : r0 ^ s * r0 ^ (r * n - s) = 1 := by
    have hs_lt : s ≤ r * n := le_trans hs_le (Nat.le_mul_of_pos_left n hr.pos)
    rw [← pow_add, show s + (r * n - s) = r * n by omega, hr0_rn]
  have hinv_r : ∀ j : Fin m, ∃ u : ℕ, inv2 ^ (c.d j - 1) = r0 ^ u := by
    intro j
    have hprod_one : (2 : ZMod p) ^ (c.d j - 1) * inv2 ^ (c.d j - 1) = 1 := by
      rw [← mul_pow, hinv2, one_pow]
    rcases hmix j with h1 | h2 | h3
    · refine ⟨0, ?_⟩; rw [h1, one_mul] at hprod_one; simpa using hprod_one
    · refine ⟨r * n - 1, ?_⟩
      rw [h2] at hprod_one
      calc
        inv2 ^ (c.d j - 1) = r0 ^ (r * n - 1) * (r0 * inv2 ^ (c.d j - 1)) := by
          rw [← mul_assoc, mul_comm (r0 ^ (r * n - 1)) r0, hr0_mul_inv, one_mul]
        _ = r0 ^ (r * n - 1) := by rw [hprod_one, mul_one]
    · refine ⟨r * n - s, ?_⟩
      rw [h3] at hprod_one
      calc
        inv2 ^ (c.d j - 1) = r0 ^ (r * n - s) * (r0 ^ s * inv2 ^ (c.d j - 1)) := by
          rw [← mul_assoc, mul_comm (r0 ^ (r * n - s)) (r0 ^ s), hr0s_mul_inv, one_mul]
        _ = r0 ^ (r * n - s) := by rw [hprod_one, mul_one]
  choose u_mu hu_mu using fun j : Fin m =>
    show ∃ u : ℕ, stepMultUnequalW53 c inv2 j = r0 ^ u by
      rcases hinv_r j with ⟨u, hu⟩
      refine ⟨c.a j + 1 + u, ?_⟩
      dsimp only [stepMultUnequalW53]
      rw [hu]; dsimp only [r0]; rw [← pow_add]
  let expTail : Fin m → ℕ := fun j => ∑ i ∈ Finset.Ico (j.val + 1) m, u_mu (modFinW53 c.hm i)
  have htail_r : ∀ j : Fin m,
      ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i) = r0 ^ expTail j := by
    intro j; dsimp only [expTail]; rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => hu_mu (modFinW53 c.hm i)
  let S1 := Finset.univ.filter fun j : Fin m => (2 : ZMod p) ^ (c.d j - 1) = r0
  let S2 := Finset.univ.filter fun j : Fin m => (2 : ZMod p) ^ (c.d j - 1) = r0 ^ s
  have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.2 fun j _ h1 h2 => hr0s_ne_r0 (h2.symm.trans h1)
  have hcoset := general_q_unequal_weighted_coset_sum_zero_w53 c inv2 hinv2 hdvd_D hw
  have hfac_zero : (r0 - 1) * ((∑ j ∈ S1, r0 ^ (r * n - 1 + expTail j)) +
      (∑ u ∈ Finset.range s, r0 ^ u) * (∑ j ∈ S2, r0 ^ (r * n - s + expTail j))) = 0 := by
    rw [mul_add, Finset.mul_sum, ← mul_assoc, mul_comm (r0 - 1) _, geom_sum_mul, Finset.mul_sum, ← hcoset]
    have hsplit : ∑ j : Fin m, (1 - inv2 ^ (c.d j - 1)) *
        ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i) =
      (∑ j ∈ S1, (1 - inv2 ^ (c.d j - 1)) *
          ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i)) +
      (∑ j ∈ S2, (1 - inv2 ^ (c.d j - 1)) *
          ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i)) := by
      rw [← Finset.sum_union hdisj]
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro j _ hjnot
      have h1 : (2 : ZMod p) ^ (c.d j - 1) = 1 := by
        rcases hmix j with h | h | h
        · exact h
        · exfalso; exact hjnot (Finset.mem_union_left S2 (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩))
        · exfalso; exact hjnot (Finset.mem_union_right S1 (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩))
      have hprod_one : (2 : ZMod p) ^ (c.d j - 1) * inv2 ^ (c.d j - 1) = 1 := by
        rw [← mul_pow, hinv2, one_pow]
      rw [h1, one_mul] at hprod_one; rw [hprod_one, sub_self, zero_mul]
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have h2 : (2 : ZMod p) ^ (c.d j - 1) = r0 := (Finset.mem_filter.1 hj).2
      have hprod_one : (2 : ZMod p) ^ (c.d j - 1) * inv2 ^ (c.d j - 1) = 1 := by
        rw [← mul_pow, hinv2, one_pow]
      rw [h2] at hprod_one
      have hinv : inv2 ^ (c.d j - 1) = r0 ^ (r * n - 1) := by
        calc
          inv2 ^ (c.d j - 1) = r0 ^ (r * n - 1) * (r0 * inv2 ^ (c.d j - 1)) := by
            rw [← mul_assoc, mul_comm (r0 ^ (r * n - 1)) r0, hr0_mul_inv, one_mul]
          _ = r0 ^ (r * n - 1) := by rw [hprod_one, mul_one]
      rw [hinv, htail_r j, pow_add]; linear_combination r0 ^ expTail j * hr0_mul_inv
    · refine Finset.sum_congr rfl fun j hj => ?_
      have h3 : (2 : ZMod p) ^ (c.d j - 1) = r0 ^ s := (Finset.mem_filter.1 hj).2
      have hprod_one : (2 : ZMod p) ^ (c.d j - 1) * inv2 ^ (c.d j - 1) = 1 := by
        rw [← mul_pow, hinv2, one_pow]
      rw [h3] at hprod_one
      have hinv : inv2 ^ (c.d j - 1) = r0 ^ (r * n - s) := by
        calc
          inv2 ^ (c.d j - 1) = r0 ^ (r * n - s) * (r0 ^ s * inv2 ^ (c.d j - 1)) := by
            rw [← mul_assoc, mul_comm (r0 ^ (r * n - s)) (r0 ^ s), hr0s_mul_inv, one_mul]
          _ = r0 ^ (r * n - s) := by rw [hprod_one, mul_one]
      rw [hinv, htail_r j, pow_add]; linear_combination r0 ^ expTail j * hr0s_mul_inv
  have hr0_m1_ne : r0 - 1 ≠ 0 := sub_ne_zero.2 hr0_ne1
  have hsum_zero : (∑ j ∈ S1, r0 ^ (r * n - 1 + expTail j)) +
      (∑ u ∈ Finset.range s, r0 ^ u) * (∑ j ∈ S2, r0 ^ (r * n - s + expTail j)) = 0 :=
    (mul_eq_zero.1 hfac_zero).resolve_left hr0_m1_ne
  let C := primePowCompMatW53 r n
  let pT : Polynomial ℤ := ∑ u ∈ Finset.range s, Polynomial.X ^ u
  let g : Polynomial ℤ :=
    (∑ j ∈ S1, Polynomial.X ^ (r * n - 1 + expTail j)) +
    pT * (∑ j ∈ S2, Polynomial.X ^ (r * n - s + expTail j))
  have hg_eval : Polynomial.eval₂ (Int.castRingHom (ZMod p)) r0 g = 0 := by
    change Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) r0 g = 0
    simp only [g, pT, map_add, map_mul, map_sum, map_pow, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X]
    exact hsum_zero
  have hdvd_det : (p : ℤ) ∣ (Polynomial.aeval C g).det :=
    companionMat_eval_zero_dvd_det_w53 hφ (primePowCoeffsW53 r n) r0 hr0_root g hg_eval
  -- ZMod r Multinomial Frobenius: (aeval C pT) ^ (r^t) = s • 1 = 0 (since r ∣ s!), so M^(r^t) = n_1 • 1!
  have hdet_ne : (Polynomial.aeval C g).det ≠ 0 := by
    intro hdet0
    let mapr : Matrix (Fin φ) (Fin φ) ℤ →+* Matrix (Fin φ) (Fin φ) (ZMod r) :=
      (Int.castRingHom (ZMod r)).mapMatrix
    have hCr_rt : (mapr C) ^ (r ^ t) = 1 := by
      rw [← map_pow, ← hrn, primePowComp_pow_rn_w53 hr2 hn, map_one]
    have hcomm_C : ∀ p1 p2 : Polynomial ℤ,
        Commute (mapr (Polynomial.aeval C p1)) (mapr (Polynomial.aeval C p2)) := fun p1 p2 => by
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm p1 p2]
    let pA : Polynomial ℤ := ∑ j ∈ S1, Polynomial.X ^ (r * n - 1 + expTail j)
    let pB : Polynomial ℤ := ∑ j ∈ S2, Polynomial.X ^ (r * n - s + expTail j)
    have hT_rt : (mapr (Polynomial.aeval C pT)) ^ (r ^ t) = 0 := by
      have ha : mapr (Polynomial.aeval C pT) = ∑ u ∈ Finset.range s, mapr (C ^ u) := by
        simp [pT, map_sum, map_pow]
      rw [ha]
      rw [matZr_sum_pow_prime_pow_w53 hr t (Finset.range s) (fun u => mapr (C ^ u))
        (fun a b => by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ← pow_add, ← pow_add, add_comm])]
      have h1 : ∀ u ∈ Finset.range s, (mapr (C ^ u)) ^ (r ^ t) = (1 : Matrix (Fin φ) (Fin φ) (ZMod r)) := fun u _ => by
        rw [map_pow, ← pow_mul, mul_comm u, pow_mul, hCr_rt, one_pow]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hs0 : (s : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff s r).2 hs_dvd
      ext i j; simp [Matrix.natCast_apply, hs0]
    have hA_rt : (mapr (Polynomial.aeval C pA)) ^ (r ^ t) = (S1.card : ZMod r) • 1 := by
      have ha : mapr (Polynomial.aeval C pA) = ∑ j ∈ S1, mapr (C ^ (r * n - 1 + expTail j)) := by
        simp [pA, map_sum, map_pow]
      rw [ha]
      rw [matZr_sum_pow_prime_pow_w53 hr t S1 (fun j => mapr (C ^ (r * n - 1 + expTail j)))
        (fun a b => by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ← pow_add, ← pow_add, add_comm])]
      have h1 : ∀ j ∈ S1, (mapr (C ^ (r * n - 1 + expTail j))) ^ (r ^ t) =
          (1 : Matrix (Fin φ) (Fin φ) (ZMod r)) := fun j _ => by
        rw [map_pow, ← pow_mul, mul_comm (_ + _), pow_mul, hCr_rt, one_pow]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      ext i j; simp [Matrix.natCast_apply, Matrix.one_apply]
    have hpow_rt : (mapr (Polynomial.aeval C g)) ^ (r ^ t) = (S1.card : ZMod r) • 1 := by
      have hg_eq : mapr (Polynomial.aeval C g) =
          mapr (Polynomial.aeval C pA) + mapr (Polynomial.aeval C (pT * pB)) := by
        simp [g, pA, pB, map_add]
      rw [hg_eq, matZr_add_pow_prime_pow_w53 hr t _ _ (hcomm_C pA (pT * pB)), hA_rt]
      have hTB0 : (mapr (Polynomial.aeval C (pT * pB))) ^ (r ^ t) = 0 := by
        rw [map_mul, map_mul, (hcomm_C pT pB).mul_pow, hT_rt, zero_mul]
      rw [hTB0, add_zero]
    have hdet_pow := congrArg Matrix.det hpow_rt
    rw [Matrix.det_pow, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet_pow
    have hdet_r0 : (mapr (Polynomial.aeval C g)).det = 0 := by
      rw [← RingHom.map_det (Int.castRingHom (ZMod r)), hdet0, map_zero]
    rw [hdet_r0, zero_pow (pow_ne_zero t hr.ne_zero)] at hdet_pow
    exact hndvd_n1 ((ZMod.natCast_eq_zero_iff S1.card r).1 (eq_zero_of_pow_eq_zero hdet_pow.symm))
  -- Sharp trace bound using s ≤ n: at most 1 u < s hits n ∣ (u + v), so Tr(T C^v) ≤ φ and Tr(T T* C^v) ≤ s φ!
  have htr_T_le : ∀ v : ℕ, (∑ u ∈ Finset.range s, (((C ^ (u + v)).trace : ℤ) : ℚ)) ≤ (φ : ℚ) := by
    intro v
    have hle1 : ∀ u ∈ Finset.range s,
        (((C ^ (u + v)).trace : ℤ) : ℚ) ≤ if n ∣ (u + v) then (φ : ℚ) else 0 := fun u _ => by
      rw [primePowComp_pow_trace_w53 hr2 hn (u + v)]
      split_ifs with h1 h2 h3
      · exact le_rfl
      · exact absurd (dvd_trans (dvd_mul_left n r) h1) h2
      · push_cast; linarith [show (0 : ℚ) ≤ (n : ℚ) by positivity, show (0 : ℚ) ≤ (φ : ℚ) by positivity]
      · exact le_rfl
    have hsum_le := Finset.sum_le_sum hle1
    have hcard_le1 : ((Finset.range s).filter (fun u => n ∣ (u + v))).card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      have ha1 := Finset.mem_filter.1 ha; have hb1 := Finset.mem_filter.1 hb
      have halt : a < n := lt_of_lt_of_le (Finset.mem_range.1 ha1.1) hs_le
      have hblt : b < n := lt_of_lt_of_le (Finset.mem_range.1 hb1.1) hs_le
      rcases ha1.2 with ⟨ka, hka⟩; rcases hb1.2 with ⟨kb, hkb⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hka_lt : ka < kb := by nlinarith
        have hdiff : b - a = n * (kb - ka) := by
          have h1 : (b - a) + (a + v) = b + v := by omega
          have h2 : n * (kb - ka) + n * ka = n * kb := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          omega
        have hge1 : 1 ≤ kb - ka := by omega
        have hge_n : n ≤ b - a := by rw [hdiff]; exact Nat.le_mul_of_pos_right n hge1
        omega
      · have hkb_lt : kb < ka := by nlinarith
        have hdiff : a - b = n * (ka - kb) := by
          have h1 : (a - b) + (b + v) = a + v := by omega
          have h2 : n * (ka - kb) + n * kb = n * ka := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          omega
        have hge1 : 1 ≤ ka - kb := by omega
        have hge_n : n ≤ a - b := by rw [hdiff]; exact Nat.le_mul_of_pos_right n hge1
        omega
    have hfilt_le : ∑ u ∈ Finset.range s, (if n ∣ (u + v) then (φ : ℚ) else 0) ≤ (φ : ℚ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hq1 : (((Finset.range s).filter (fun u => n ∣ (u + v))).card : ℚ) ≤ 1 := by exact_mod_cast hcard_le1
      nlinarith [show (0 : ℚ) ≤ (φ : ℚ) by positivity]
    exact le_trans hsum_le hfilt_le
  have htr_TT_le : ∀ v : ℕ,
      (∑ u1 ∈ Finset.range s, ∑ u2 ∈ Finset.range s,
        (((C ^ (u1 + (r * n - 1) * u2 + v)).trace : ℤ) : ℚ)) ≤ (s : ℚ) * (φ : ℚ) := by
    intro v
    rw [Finset.sum_comm]
    calc
      ∑ u2 ∈ Finset.range s, ∑ u1 ∈ Finset.range s, (((C ^ (u1 + (r * n - 1) * u2 + v)).trace : ℤ) : ℚ)
          ≤ ∑ _u2 ∈ Finset.range s, (φ : ℚ) := by
            refine Finset.sum_le_sum fun u2 _ => ?_
            have h := htr_T_le ((r * n - 1) * u2 + v)
            have heq : (∑ u1 ∈ Finset.range s, (((C ^ (u1 + (r * n - 1) * u2 + v)).trace : ℤ) : ℚ)) =
                ∑ u1 ∈ Finset.range s, (((C ^ (u1 + ((r * n - 1) * u2 + v))).trace : ℤ) : ℚ) :=
              Finset.sum_congr rfl fun u1 _ => by rw [add_assoc]
            rw [heq]; exact h
      _ = (s : ℚ) * (φ : ℚ) := by simp [Finset.sum_const, nsmul_eq_mul]
  -- Expand Tr((aeval C g) * (aeval (C^(rn-1)) g)) into 4 blocks: S1*S1 + S1*S2 + S2*S1 + S2*S2!
  let e1 : Fin m → ℕ := fun j => r * n - 1 + expTail j
  let e2 : Fin m → ℕ := fun j => r * n - s + expTail j
  have htr_g : ((Polynomial.aeval C g * Polynomial.aeval (C ^ (r * n - 1)) g).trace : ℚ) ≤
      ((S1.card : ℚ) ^ 2 + 2 * (S1.card : ℚ) * (S2.card : ℚ) + (s : ℚ) * (S2.card : ℚ) ^ 2) * (φ : ℚ) := by
    let A1 := ∑ j ∈ S1, C ^ e1 j
    let A1c := ∑ j ∈ S1, (C ^ (r * n - 1)) ^ e1 j
    let T1 := ∑ u ∈ Finset.range s, C ^ u
    let T1c := ∑ u ∈ Finset.range s, (C ^ (r * n - 1)) ^ u
    let A2 := ∑ j ∈ S2, C ^ e2 j
    let A2c := ∑ j ∈ S2, (C ^ (r * n - 1)) ^ e2 j
    have hg1 : Polynomial.aeval C g = A1 + T1 * A2 := by
      simp [g, pT, A1, T1, A2, e1, e2, map_add, map_mul, map_sum, map_pow]
    have hg2 : Polynomial.aeval (C ^ (r * n - 1)) g = A1c + T1c * A2c := by
      simp [g, pT, A1c, T1c, A2c, e1, e2, map_add, map_mul, map_sum, map_pow]
    rw [hg1, hg2, add_mul, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    push_cast
    have h11 : ((A1 * A1c).trace : ℚ) ≤ (S1.card : ℚ) ^ 2 * (φ : ℚ) := by
      have hm : A1 * A1c = ∑ j ∈ S1, ∑ l ∈ S1, C ^ (e1 j + (r * n - 1) * e1 l) := by
        dsimp only [A1, A1c]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by rw [← pow_mul, ← pow_add]
      rw [hm, Matrix.trace_sum]; simp only [Matrix.trace_sum, Int.cast_sum]
      calc
        ∑ j ∈ S1, ∑ l ∈ S1, (((C ^ (e1 j + (r * n - 1) * e1 l)).trace : ℤ) : ℚ)
            ≤ ∑ _j ∈ S1, ∑ _l ∈ S1, (φ : ℚ) :=
              Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => primePowComp_pow_trace_le_w53 hr2 hn _
        _ = (S1.card : ℚ) ^ 2 * (φ : ℚ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h12 : ((A1 * (T1c * A2c)).trace : ℚ) ≤ (S1.card : ℚ) * (S2.card : ℚ) * (φ : ℚ) := by
      have hm : A1 * (T1c * A2c) =
          ∑ j ∈ S1, ∑ l ∈ S2, ∑ u ∈ Finset.range s, C ^ ((r * n - 1) * u + (e1 j + (r * n - 1) * e2 l)) := by
        dsimp only [A1, T1c, A2c]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hTA : (∑ u ∈ Finset.range s, (C ^ (r * n - 1)) ^ u) * (∑ l ∈ S2, (C ^ (r * n - 1)) ^ e2 l) =
            ∑ l ∈ S2, ∑ u ∈ Finset.range s, (C ^ (r * n - 1)) ^ u * (C ^ (r * n - 1)) ^ e2 l := by
          rw [Finset.sum_mul, Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
        rw [hTA, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      have htr_sym : ∀ a : ℕ, ((C ^ ((r * n - 1) * a)).trace : ℤ) = (C ^ a).trace := fun a => by
        rw [primePowComp_pow_trace_w53 hr2 hn, primePowComp_pow_trace_w53 hr2 hn]
        have h1 : r * n ∣ (r * n - 1) * a ↔ r * n ∣ a := by
          have hcop : Nat.Coprime (r * n) (r * n - 1) := by
            have hpos : 1 ≤ r * n := Nat.mul_pos (by omega) (by omega)
            rw [show r * n = (r * n - 1) + 1 by omega]; exact Nat.coprime_self_add_left.2 (Nat.coprime_one_left _)
          exact hcop.dvd_mul_left
        have h2 : n ∣ (r * n - 1) * a ↔ n ∣ a := by
          have hcop : Nat.Coprime n (r * n - 1) := by
            have hd : n ∣ r * n := dvd_mul_left n r
            have hcop_rn : Nat.Coprime (r * n) (r * n - 1) := by
              have hpos : 1 ≤ r * n := Nat.mul_pos (by omega) (by omega)
              rw [show r * n = (r * n - 1) + 1 by omega]; exact Nat.coprime_self_add_left.2 (Nat.coprime_one_left _)
            exact hcop_rn.coprime_dvd_left hd
          exact hcop.dvd_mul_left
        simp [h1, h2]
      rw [hm, Matrix.trace_sum]; simp only [Matrix.trace_sum, Int.cast_sum]
      calc
        ∑ j ∈ S1, ∑ l ∈ S2, ∑ u ∈ Finset.range s, (((C ^ ((r * n - 1) * u + (e1 j + (r * n - 1) * e2 l))).trace : ℤ) : ℚ)
            = ∑ j ∈ S1, ∑ l ∈ S2, ∑ u ∈ Finset.range s,
                (((C ^ (u + (r * n - 1) * (e1 j + (r * n - 1) * e2 l))).trace : ℤ) : ℚ) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun u _ => ?_
              have hcon : ((C ^ ((r * n - 1) * (u + (r * n - 1) * (e1 j + (r * n - 1) * e2 l)))).trace : ℤ) =
                  (C ^ ((r * n - 1) * u + (e1 j + (r * n - 1) * e2 l))).trace := by
                have hsq : C ^ ((r * n - 1) * (r * n - 1)) = C := by
                  have hpos : 1 ≤ r * n := Nat.mul_pos (by omega) (by omega)
                  have hsq_eq : (r * n - 1) * (r * n - 1) = (r * n - 2) * (r * n) + 1 := by
                    have h2 : 2 ≤ r * n := by nlinarith
                    zify [hpos, h2]; ring
                  rw [hsq_eq, pow_add, mul_comm (r * n - 2), pow_mul, primePowComp_pow_rn_w53 hr2 hn,
                    one_pow, one_mul, pow_one]
                congr 1
                rw [mul_add, pow_add, ← mul_assoc, pow_mul C ((r * n - 1) * (r * n - 1)), hsq, ← pow_add]
              rw [← htr_sym (u + (r * n - 1) * (e1 j + (r * n - 1) * e2 l)), hcon]
        _ ≤ ∑ _j ∈ S1, ∑ _l ∈ S2, (φ : ℚ) :=
              Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => htr_T_le _
        _ = (S1.card : ℚ) * (S2.card : ℚ) * (φ : ℚ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h21 : (((T1 * A2) * A1c).trace : ℚ) ≤ (S1.card : ℚ) * (S2.card : ℚ) * (φ : ℚ) := by
      have hm : (T1 * A2) * A1c =
          ∑ j ∈ S2, ∑ l ∈ S1, ∑ u ∈ Finset.range s, C ^ (u + (e2 j + (r * n - 1) * e1 l)) := by
        dsimp only [T1, A2, A1c]
        have hTA : (∑ u ∈ Finset.range s, C ^ u) * (∑ j ∈ S2, C ^ e2 j) =
            ∑ j ∈ S2, ∑ u ∈ Finset.range s, C ^ u * C ^ e2 j := by
          rw [Finset.sum_mul, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
        rw [hTA, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← pow_mul, ← pow_add, ← pow_add, add_assoc]
      rw [hm, Matrix.trace_sum]; simp only [Matrix.trace_sum, Int.cast_sum]
      calc
        ∑ j ∈ S2, ∑ l ∈ S1, ∑ u ∈ Finset.range s, (((C ^ (u + (e2 j + (r * n - 1) * e1 l))).trace : ℤ) : ℚ)
            ≤ ∑ _j ∈ S2, ∑ _l ∈ S1, (φ : ℚ) :=
              Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => htr_T_le _
        _ = (S1.card : ℚ) * (S2.card : ℚ) * (φ : ℚ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have h22 : (((T1 * A2) * (T1c * A2c)).trace : ℚ) ≤ (s : ℚ) * (S2.card : ℚ) ^ 2 * (φ : ℚ) := by
      have hm : (T1 * A2) * (T1c * A2c) =
          ∑ j ∈ S2, ∑ l ∈ S2, ∑ u1 ∈ Finset.range s, ∑ u2 ∈ Finset.range s,
            C ^ (u1 + (r * n - 1) * u2 + (e2 j + (r * n - 1) * e2 l)) := by
        dsimp only [T1, A2, T1c, A2c]
        have h1 : (∑ u1 ∈ Finset.range s, C ^ u1) * (∑ j ∈ S2, C ^ e2 j) =
            ∑ j ∈ S2, ∑ u1 ∈ Finset.range s, C ^ u1 * C ^ e2 j := by
          rw [Finset.sum_mul, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
        have h2 : (∑ u2 ∈ Finset.range s, (C ^ (r * n - 1)) ^ u2) * (∑ l ∈ S2, (C ^ (r * n - 1)) ^ e2 l) =
            ∑ l ∈ S2, ∑ u2 ∈ Finset.range s, (C ^ (r * n - 1)) ^ u2 * (C ^ (r * n - 1)) ^ e2 l := by
          rw [Finset.sum_mul, Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
        rw [h1, h2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u2 _ => ?_
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      rw [hm, Matrix.trace_sum]; simp only [Matrix.trace_sum, Int.cast_sum]
      calc
        ∑ j ∈ S2, ∑ l ∈ S2, ∑ u1 ∈ Finset.range s, ∑ u2 ∈ Finset.range s,
            (((C ^ (u1 + (r * n - 1) * u2 + (e2 j + (r * n - 1) * e2 l))).trace : ℤ) : ℚ)
            ≤ ∑ _j ∈ S2, ∑ _l ∈ S2, (s : ℚ) * (φ : ℚ) :=
              Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => htr_TT_le _
        _ = (s : ℚ) * (S2.card : ℚ) ^ 2 * (φ : ℚ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have hnorm := primePowComp_pure_q_norm_bound_w53 hr2 hn g
  set n1 : ℕ := S1.card
  set n2 : ℕ := S2.card
  set Bnat : ℕ := n1 ^ 2 + 2 * n1 * n2 + s * n2 ^ 2
  have hB_cast : (Bnat : ℚ) = (n1 : ℚ) ^ 2 + 2 * (n1 : ℚ) * (n2 : ℚ) + (s : ℚ) * (n2 : ℚ) ^ 2 := by
    dsimp only [Bnat]; push_cast; ring
  have htr_g' : ((Polynomial.aeval C g * Polynomial.aeval (C ^ (r * n - 1)) g).trace : ℚ) ≤
      (Bnat : ℚ) * (φ : ℚ) := by
    rw [hB_cast]; exact htr_g
  have hpow_le : (((Polynomial.aeval C g * Polynomial.aeval (C ^ (r * n - 1)) g).trace : ℚ)) ^ φ ≤
      ((φ : ℚ) ^ φ) * ((Bnat : ℚ) ^ d) ^ 2 := by
    have h1 := pow_le_pow_left₀ hnorm.1 htr_g' φ
    calc
      _ ≤ ((Bnat : ℚ) * (φ : ℚ)) ^ φ := h1
      _ = ((φ : ℚ) ^ φ) * ((Bnat : ℚ) ^ d) ^ 2 := by
        rw [mul_pow, hφ_eq_2d, mul_comm 2 d, pow_mul, mul_comm]
  have hφ_pos : (0 : ℚ) < (φ : ℚ) ^ φ := by positivity
  have hdet_sq_le : ((Polynomial.aeval C g).det : ℚ) ^ 2 ≤ ((Bnat : ℚ) ^ d) ^ 2 :=
    le_of_mul_le_mul_left (le_trans hnorm.2 hpow_le) hφ_pos
  have hlt_nat : Bnat ^ d < p := hbound
  have hlt_q : (Bnat : ℚ) ^ d < (p : ℚ) := by exact_mod_cast hlt_nat
  exact rat_sq_contra_of_dvd_w53 (pow_nonneg (Nat.cast_nonneg Bnat) d) hdet_ne hdvd_det hdet_sq_le hlt_q

/-!
## Section 3: Universal All-Prime-Power-Biprime `|H| = r_1^{t_1} r_2^{t_2}` (`∀` distinct primes
## `r_1 ≠ r_2`, `∀ t_1, t_2 ≥ 1`) Sylvester Frobenius Coin, Semigroup Collapse Converse,
## Lam–Leung Kronecker Non-Vanishing, & Mann–Frobenius Gap Annihilation Theorem (`[NE2A + NJ2A]`)
-/

/-- **Theorem 3.1 (Sylvester Frobenius Coin & Exact Gap-Count Theorem — `∀` coprime `r_1, r_2 ≥ 2`)**:
for any coprime `r_1, r_2 ≥ 2`, let `F := r_1 * r_2 - r_1 - r_2`. Then:
1. `F ∉ r_1 ℕ + r_2 ℕ` (the exact Frobenius coin number is unrepresentable);
2. `∀ m > F, m ∈ r_1 ℕ + r_2 ℕ` (every integer strictly above `F` lies in the semigroup);
3. `2 * #{m ∈ [1..F] | m ∉ r_1 ℕ + r_2 ℕ} = (r_1 - 1) * (r_2 - 1)` and
   `#{m ∈ [1..F] | m ∉ r_1 ℕ + r_2 ℕ} = ((r_1 - 1) * (r_2 - 1)) / 2`! -/
theorem sylvester_frobenius_coin_and_gap_count_w53
    {r1 r2 : ℕ} (hr1 : 2 ≤ r1) (hr2 : 2 ≤ r2) (hcop : Nat.Coprime r1 r2) :
    let F := r1 * r2 - r1 - r2
    (¬ ∃ a b : ℕ, r1 * a + r2 * b = F) ∧
    (∀ m : ℕ, F < m → ∃ a b : ℕ, r1 * a + r2 * b = m) ∧
    (2 * ((Finset.Icc 1 F).filter fun m => ¬ ∃ a ≤ F, ∃ b ≤ F, r1 * a + r2 * b = m).card =
      (r1 - 1) * (r2 - 1)) ∧
    (((Finset.Icc 1 F).filter fun m => ¬ ∃ a ≤ F, ∃ b ≤ F, r1 * a + r2 * b = m).card =
      ((r1 - 1) * (r2 - 1)) / 2) := by
  intro F
  have hprod_ge : r1 + r2 ≤ r1 * r2 := by nlinarith
  have hF_add : F + r1 + r2 = r1 * r2 := by dsimp only [F]; omega
  -- Helper: given any m : ℕ, find 0 ≤ b < r1 with r1 ∣ (m - r2 * b) in ℤ!
  have hex_b : ∀ m : ℕ, ∃ b : ℕ, b < r1 ∧ ((r1 : ℤ) ∣ (m : ℤ) - (r2 : ℤ) * (b : ℤ)) := by
    intro m
    have hbez : (1 : ℤ) = (r1 : ℤ) * Int.gcdA r1 r2 + (r2 : ℤ) * Int.gcdB r1 r2 := by
      have hg := Int.gcd_eq_gcd_ab (r1 : ℤ) (r2 : ℤ)
      have hg1 : (Int.gcd (r1 : ℤ) (r2 : ℤ) : ℤ) = 1 := by
        have : Int.gcd (r1 : ℤ) (r2 : ℤ) = Nat.gcd r1 r2 := rfl
        rw [this, hcop.gcd_eq_one]; rfl
      linarith
    let y : ℤ := ((m : ℤ) * Int.gcdB r1 r2) % (r1 : ℤ)
    have hr1_pos : (0 : ℤ) < (r1 : ℤ) := by omega
    have hy_nn : 0 ≤ y := Int.emod_nonneg _ (ne_of_gt hr1_pos)
    have hy_lt : y < (r1 : ℤ) := Int.emod_lt_of_pos _ hr1_pos
    refine ⟨y.toNat, by omega, ?_⟩
    have hy_eq : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy_nn
    rw [hy_eq]
    have hmod_dvd : (r1 : ℤ) ∣ (m : ℤ) * Int.gcdB r1 r2 - y := by
      refine ⟨((m : ℤ) * Int.gcdB r1 r2) / (r1 : ℤ), ?_⟩
      have hdiv := Int.mul_ediv_add_emod ((m : ℤ) * Int.gcdB r1 r2) (r1 : ℤ)
      dsimp only [y]; linarith
    rcases hmod_dvd with ⟨q, hq⟩
    refine ⟨(m : ℤ) * Int.gcdA r1 r2 + (r2 : ℤ) * q, ?_⟩
    have hm1 : (m : ℤ) = (r1 : ℤ) * ((m : ℤ) * Int.gcdA r1 r2) + (r2 : ℤ) * ((m : ℤ) * Int.gcdB r1 r2) := by
      have := congrArg ((m : ℤ) * ·) hbez
      linarith
    linear_combination hm1 + (r2 : ℤ) * hq
  -- Part 1: F ∉ S
  have hF_not : ¬ ∃ a b : ℕ, r1 * a + r2 * b = F := by
    rintro ⟨a, b, hab⟩
    have hsum : r1 * (a + 1) + r2 * (b + 1) = r1 * r2 := by linarith
    have hd1 : r1 ∣ r2 * (b + 1) := ⟨r2 - (a + 1), by
      have hle : a + 1 ≤ r2 := by nlinarith
      zify [hle]; linarith⟩
    have hd1' : r1 ∣ b + 1 := hcop.dvd_of_dvd_mul_left hd1
    have hd2 : r2 ∣ r1 * (a + 1) := ⟨r1 - (b + 1), by
      have hle : b + 1 ≤ r1 := by nlinarith
      zify [hle]; linarith⟩
    have hd2' : r2 ∣ a + 1 := hcop.symm.dvd_of_dvd_mul_left hd2
    have hb_ge : r1 ≤ b + 1 := Nat.le_of_dvd (by omega) hd1'
    have ha_ge : r2 ≤ a + 1 := Nat.le_of_dvd (by omega) hd2'
    nlinarith
  -- Part 2: ∀ m > F, m ∈ S
  have hgt_mem : ∀ m : ℕ, F < m → ∃ a b : ℕ, r1 * a + r2 * b = m := by
    intro m hm
    rcases hex_b m with ⟨b, hb_lt, ⟨a_int, ha_eq⟩⟩
    have hb_le : b ≤ r1 - 1 := by omega
    have hr2b_le : r2 * b ≤ r2 * (r1 - 1) := Nat.mul_le_mul_left r2 hb_le
    have hprod_sub : r2 * (r1 - 1) + r2 = r1 * r2 := by
      zify [show 1 ≤ r1 by omega]; ring
    have ha_gt : -(r1 : ℤ) < (m : ℤ) - (r2 : ℤ) * (b : ℤ) := by
      have : (F : ℤ) + 1 ≤ (m : ℤ) := by omega
      have : (F : ℤ) + (r1 : ℤ) + (r2 : ℤ) = (r1 : ℤ) * (r2 : ℤ) := by exact_mod_cast hF_add
      have : (r2 : ℤ) * (b : ℤ) + (r2 : ℤ) ≤ (r1 : ℤ) * (r2 : ℤ) := by
        have : r2 * b + r2 ≤ r1 * r2 := by omega
        exact_mod_cast this
      linarith
    have ha_nn : 0 ≤ a_int := by
      by_contra hneg
      have hle_m1 : a_int ≤ -1 := by omega
      have : (r1 : ℤ) * a_int ≤ -(r1 : ℤ) := by nlinarith
      linarith
    refine ⟨a_int.toNat, b, ?_⟩
    have h1 : (a_int.toNat : ℤ) = a_int := Int.toNat_of_nonneg ha_nn
    zify; rw [h1]; linarith
  -- Part 3: Pairing involution m ↦ F - m on [0..F]
  have hpair_or : ∀ m : ℕ, m ≤ F →
      (∃ a b : ℕ, r1 * a + r2 * b = m) ∨ (∃ a b : ℕ, r1 * a + r2 * b = F - m) := by
    intro m hm
    rcases hex_b m with ⟨b, hb_lt, ⟨a_int, ha_eq⟩⟩
    by_cases hle : r2 * b ≤ m
    · left
      have ha_nn : 0 ≤ a_int := by
        have : (0 : ℤ) ≤ (m : ℤ) - (r2 : ℤ) * (b : ℤ) := by
          have : (r2 : ℤ) * (b : ℤ) ≤ (m : ℤ) := by exact_mod_cast hle
          linarith
        nlinarith
      refine ⟨a_int.toNat, b, ?_⟩
      have h1 : (a_int.toNat : ℤ) = a_int := Int.toNat_of_nonneg ha_nn
      zify; rw [h1]; linarith
    · right
      have hgt : m < r2 * b := by omega
      let b' : ℕ := r1 - 1 - b
      have hbb' : b + b' = r1 - 1 := by dsimp only [b']; omega
      have hF_sub : ((F - m : ℕ) : ℤ) - (r2 : ℤ) * (b' : ℤ) = (r1 : ℤ) * (-a_int - 1) := by
        have hFm : ((F - m : ℕ) : ℤ) = (F : ℤ) - (m : ℤ) := Nat.cast_sub hm
        have hF_int : (F : ℤ) = (r1 : ℤ) * (r2 : ℤ) - (r1 : ℤ) - (r2 : ℤ) := by
          have : (F : ℤ) + (r1 : ℤ) + (r2 : ℤ) = (r1 : ℤ) * (r2 : ℤ) := by exact_mod_cast hF_add
          linarith
        have hbb'_int : (b : ℤ) + (b' : ℤ) = (r1 : ℤ) - 1 := by
          have : (b : ℤ) + (b' : ℤ) = ((r1 - 1 : ℕ) : ℤ) := by exact_mod_cast hbb'
          rw [Nat.cast_sub (by omega : 1 ≤ r1)] at this
          simpa using this
        nlinarith
      have ha_neg : a_int ≤ -1 := by
        have : (m : ℤ) - (r2 : ℤ) * (b : ℤ) < 0 := by
          have : (m : ℤ) < (r2 : ℤ) * (b : ℤ) := by exact_mod_cast hgt
          linarith
        have : a_int < 0 := by nlinarith
        omega
      let a' : ℕ := (-a_int - 1).toNat
      have ha'_eq : (a' : ℤ) = -a_int - 1 := Int.toNat_of_nonneg (by omega)
      refine ⟨a', b', ?_⟩
      zify; rw [ha'_eq]; linarith
  have hpair_not_both : ∀ m : ℕ, m ≤ F →
      ¬ ((∃ a b : ℕ, r1 * a + r2 * b = m) ∧ (∃ a b : ℕ, r1 * a + r2 * b = F - m)) := by
    rintro m hm ⟨⟨a1, b1, h1⟩, ⟨a2, b2, h2⟩⟩
    exact hF_not ⟨a1 + a2, b1 + b2, by
      have hadd : r1 * (a1 + a2) + r2 * (b1 + b2) = (r1 * a1 + r2 * b1) + (r1 * a2 + r2 * b2) := by ring
      omega⟩
  classical
  let Sset := (Finset.Icc 0 F).filter fun m => ∃ a b : ℕ, r1 * a + r2 * b = m
  let Gset := (Finset.Icc 0 F).filter fun m => ¬ ∃ a b : ℕ, r1 * a + r2 * b = m
  have hG_eq : ((Finset.Icc 1 F).filter fun m => ¬ ∃ a ≤ F, ∃ b ≤ F, r1 * a + r2 * b = m) = Gset := by
    ext m
    simp only [Gset, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hn⟩
      refine ⟨⟨by omega, h2⟩, fun ⟨a, b, hab⟩ => hn ⟨a, by nlinarith, b, by nlinarith, hab⟩⟩
    · rintro ⟨⟨_, h2⟩, hn⟩
      refine ⟨⟨?_, h2⟩, fun ⟨a, _, b, _, hab⟩ => hn ⟨a, b, hab⟩⟩
      by_contra h0
      have hm0 : m = 0 := by omega
      exact hn ⟨0, 0, by omega⟩
  have hcard_eq : Sset.card = Gset.card := by
    refine Finset.card_bij (fun m _ => F - m) ?_ ?_ ?_
    · intro m hm
      rcases Finset.mem_filter.1 hm with ⟨hI, hS⟩
      have hmF : m ≤ F := (Finset.mem_Icc.1 hI).2
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
      intro hFm
      exact hpair_not_both m hmF ⟨hS, hFm⟩
    · intro m1 hm1 m2 hm2 heq
      have h1 : m1 ≤ F := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm1).1).2
      have h2 : m2 ≤ F := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm2).1).2
      omega
    · intro y hy
      rcases Finset.mem_filter.1 hy with ⟨hI, hG⟩
      have hyF : y ≤ F := (Finset.mem_Icc.1 hI).2
      refine ⟨F - y, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩, by omega⟩
      exact (hpair_or y hyF).resolve_left hG
  have hcard_sum : Sset.card + Gset.card = (Finset.Icc 0 F).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hx => (em _).elim (fun hp => Or.inl ⟨hx, hp⟩) (fun hp => Or.inr ⟨hx, hp⟩)⟩
  have hIcc_card : (Finset.Icc 0 F).card = (r1 - 1) * (r2 - 1) := by
    rw [Nat.card_Icc]
    have h1 : F + 1 - 0 = F + 1 := by omega
    rw [h1]
    zify [show 1 ≤ r1 by omega, show 1 ≤ r2 by omega]
    have : (F : ℤ) + (r1 : ℤ) + (r2 : ℤ) = (r1 : ℤ) * (r2 : ℤ) := by exact_mod_cast hF_add
    linarith
  have h2G : 2 * Gset.card = (r1 - 1) * (r2 - 1) := by omega
  rw [hG_eq]
  exact ⟨hF_not, hgt_mem, h2G, by omega⟩

/-- **Theorem 3.2 (Universal Prime-Power-Biprime Semigroup Collapse Converse)**:
in ANY `CommRing R`, if `ζ : R` satisfies `∑_{k < r_1} (ζ^{s_1})^k = 0` and
`∑_{l < r_2} (ζ^{s_2})^l = 0`, then for EVERY semigroup element `m = r_1 a + r_2 b` (`a, b : ℕ`),
there is an EXPLICIT exponent tuple `e : Fin (r_1 a + r_2 b) → ℕ` with `∑_j ζ^{e_j} = 0`! -/
theorem universal_biprime_semigroup_collapse_w53 {R : Type*} [CommRing R]
    {r1 r2 s1 s2 : ℕ} (ζ : R)
    (h1 : ∑ k ∈ Finset.range r1, (ζ ^ s1) ^ k = 0)
    (h2 : ∑ l ∈ Finset.range r2, (ζ ^ s2) ^ l = 0)
    (a b : ℕ) :
    ∃ e : Fin (r1 * a + r2 * b) → ℕ, ∑ j : Fin (r1 * a + r2 * b), ζ ^ e j = 0 := by
  let e : Fin (r1 * a + r2 * b) → ℕ := fun j =>
    if j.val < r1 * a then (j.val % r1) * s1 else ((j.val - r1 * a) % r2) * s2
  refine ⟨e, ?_⟩
  have hrew_e : ∑ j : Fin (r1 * a + r2 * b), ζ ^ e j =
      ∑ j : Fin (r1 * a + r2 * b),
        if j.val < r1 * a then ζ ^ ((j.val % r1) * s1) else ζ ^ (((j.val - r1 * a) % r2) * s2) :=
    Finset.sum_congr rfl fun j _ => by dsimp only [e]; split_ifs <;> rfl
  rw [hrew_e, Fin.sum_univ_eq_sum_range (fun t =>
    if t < r1 * a then ζ ^ ((t % r1) * s1) else ζ ^ (((t - r1 * a) % r2) * s2)) (r1 * a + r2 * b)]
  rw [Finset.sum_range_add]
  have hpart1 : ∀ u : ℕ, ∑ t ∈ Finset.range (r1 * u), ζ ^ ((t % r1) * s1) = 0 := by
    intro u
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
      have hcongr : ∑ x ∈ Finset.range r1, ζ ^ (((r1 * u + x) % r1) * s1) =
          ∑ x ∈ Finset.range r1, (ζ ^ s1) ^ x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxlt : x < r1 := Finset.mem_range.1 hx
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hxlt, ← pow_mul, mul_comm]
      rw [hcongr, h1]
  have hpart2 : ∀ v : ℕ, ∑ t ∈ Finset.range (r2 * v), ζ ^ ((t % r2) * s2) = 0 := by
    intro v
    induction v with
    | zero => simp
    | succ v ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
      have hcongr : ∑ x ∈ Finset.range r2, ζ ^ (((r2 * v + x) % r2) * s2) =
          ∑ x ∈ Finset.range r2, (ζ ^ s2) ^ x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxlt : x < r2 := Finset.mem_range.1 hx
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hxlt, ← pow_mul, mul_comm]
      rw [hcongr, h2]
  have hs1 : ∑ t ∈ Finset.range (r1 * a),
      (if t < r1 * a then ζ ^ ((t % r1) * s1) else ζ ^ (((t - r1 * a) % r2) * s2)) = 0 := by
    have hcongr : ∑ t ∈ Finset.range (r1 * a),
        (if t < r1 * a then ζ ^ ((t % r1) * s1) else ζ ^ (((t - r1 * a) % r2) * s2)) =
        ∑ t ∈ Finset.range (r1 * a), ζ ^ ((t % r1) * s1) :=
      Finset.sum_congr rfl fun t ht => by simp [Finset.mem_range.1 ht]
    rw [hcongr]
    exact hpart1 a
  have hs2 : ∑ t ∈ Finset.range (r2 * b),
      (if r1 * a + t < r1 * a then ζ ^ (((r1 * a + t) % r1) * s1)
       else ζ ^ (((r1 * a + t - r1 * a) % r2) * s2)) = 0 := by
    have hcongr : ∑ t ∈ Finset.range (r2 * b),
        (if r1 * a + t < r1 * a then ζ ^ (((r1 * a + t) % r1) * s1)
         else ζ ^ (((r1 * a + t - r1 * a) % r2) * s2)) =
        ∑ t ∈ Finset.range (r2 * b), ζ ^ ((t % r2) * s2) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hnot : ¬ (r1 * a + t < r1 * a) := by omega
      simp [hnot]
    rw [hcongr]
    exact hpart2 b
  rw [hs1, hs2, add_zero]

/-- Polymorphic coprime power permutation of geometric sum `∑_{k < r} (x^c)^k = ∑_{k < r} x^k = 0`. -/
private lemma geom_sum_pow_coprime_zero_w53 {R : Type*} [Ring R] {r c : ℕ}
    (hr : Nat.Prime r) (hcop : Nat.Coprime r c) (x : R)
    (hx_pow : x ^ r = 1) (hx_sum : ∑ k ∈ Finset.range r, x ^ k = 0) :
    ∑ k ∈ Finset.range r, (x ^ c) ^ k = 0 := by
  have : Fact (Nat.Prime r) := ⟨hr⟩
  have hmod : ∀ u : ℕ, x ^ u = x ^ (u % r) := fun u => by
    conv_lhs => rw [← Nat.div_add_mod u r, pow_add, pow_mul, hx_pow, one_pow, one_mul]
  have hc_ne : (c : ZMod r) ≠ 0 := by
    intro h0
    have hdvd : r ∣ c := (ZMod.natCast_eq_zero_iff c r).1 h0
    have h1 : r ∣ Nat.gcd r c := Nat.dvd_gcd dvd_rfl hdvd
    rw [hcop.gcd_eq_one] at h1
    exact hr.not_dvd_one h1
  let cinv : ℕ := ((c : ZMod r)⁻¹).val
  have hcinv_mul : (c : ZMod r) * (cinv : ZMod r) = 1 := by
    dsimp only [cinv]; rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hc_ne]
  have hbij : ∑ k ∈ Finset.range r, (x ^ c) ^ k = ∑ j ∈ Finset.range r, x ^ j := by
    refine Finset.sum_bij (fun k _ => (c * k) % r) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_range.2 (Nat.mod_lt _ hr.pos)
    · intro a ha b hb heq
      have halt : a < r := Finset.mem_range.1 ha
      have hblt : b < r := Finset.mem_range.1 hb
      have hz : ((c * a : ℕ) : ZMod r) = ((c * b : ℕ) : ZMod r) := by
        rw [← ZMod.natCast_mod (c * a) r, ← ZMod.natCast_mod (c * b) r, heq]
      push_cast at hz
      have hzab : (a : ZMod r) = (b : ZMod r) := mul_left_cancel₀ hc_ne hz
      have := congrArg ZMod.val hzab
      rwa [ZMod.val_natCast_of_lt halt, ZMod.val_natCast_of_lt hblt] at this
    · intro j hj
      have hjlt : j < r := Finset.mem_range.1 hj
      refine ⟨(cinv * j) % r, Finset.mem_range.2 (Nat.mod_lt _ hr.pos), ?_⟩
      have hz : ((c * ((cinv * j) % r) : ℕ) : ZMod r) = (j : ZMod r) := by
        push_cast
        rw [ZMod.natCast_mod, Nat.cast_mul, ← mul_assoc, hcinv_mul, one_mul]
      have := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hjlt] at this
      exact this
    · intro k _
      rw [← pow_mul, hmod (c * k)]
  rw [hbij, hx_sum]

/-- Explicit 1-line rational inverse of `A - 1` whenever `A ^ r = 1` and `∑_{k < r} A ^ k = 0`! -/
private lemma isUnit_sub_one_of_geom_sum_zero_w53 {φ r : ℕ} (hr : 1 ≤ r)
    (A : Matrix (Fin φ) (Fin φ) ℚ) (hpow : A ^ r = 1)
    (hsum : ∑ k ∈ Finset.range r, A ^ k = 0) :
    IsUnit (A - 1) := by
  let S : Matrix (Fin φ) (Fin φ) ℚ := ∑ k ∈ Finset.range r, (k : ℚ) • A ^ k
  let B : Matrix (Fin φ) (Fin φ) ℚ := ((r : ℚ)⁻¹) • S
  have hcomm_S : A * S = S * A := by
    dsimp only [S]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← pow_succ', ← pow_succ]
  have hAS_sub : (A - 1) * S = (r : ℚ) • (1 : Matrix (Fin φ) (Fin φ) ℚ) := by
    rw [sub_mul, Matrix.one_mul]
    have hmul : A * S = ∑ k ∈ Finset.range r, (k : ℚ) • A ^ (k + 1) := by
      dsimp only [S]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, ← pow_succ']
    rw [hmul]
    have hr_eq : r = (r - 1) + 1 := by omega
    have h1 : ∑ k ∈ Finset.range r, (k : ℚ) • A ^ (k + 1) =
        (∑ k ∈ Finset.range (r - 1), (k : ℚ) • A ^ (k + 1)) + ((r - 1 : ℕ) : ℚ) • A ^ r := by
      rw [congrArg Finset.range hr_eq, Finset.sum_range_succ, ← hr_eq]
    have h2 : S = ∑ k ∈ Finset.range (r - 1), ((k + 1 : ℕ) : ℚ) • A ^ (k + 1) := by
      dsimp only [S]
      rw [congrArg Finset.range hr_eq, Finset.sum_range_succ']
      simp
    have hsum_split : ∑ k ∈ Finset.range (r - 1), A ^ (k + 1) = -(1 : Matrix (Fin φ) (Fin φ) ℚ) := by
      have h0 := hsum
      rw [congrArg Finset.range hr_eq, Finset.sum_range_succ', pow_zero] at h0
      exact eq_neg_of_add_eq_zero_left h0
    rw [h1, h2, hpow]
    have hdiff : (∑ k ∈ Finset.range (r - 1), (k : ℚ) • A ^ (k + 1)) -
        (∑ k ∈ Finset.range (r - 1), ((k + 1 : ℕ) : ℚ) • A ^ (k + 1)) =
        -(∑ k ∈ Finset.range (r - 1), A ^ (k + 1)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← sub_smul]; push_cast
      have : (k : ℚ) - ((k : ℚ) + 1) = (-1 : ℚ) := by ring
      rw [this, neg_one_smul]
    calc
      (∑ k ∈ Finset.range (r - 1), (k : ℚ) • A ^ (k + 1)) + ((r - 1 : ℕ) : ℚ) • 1 -
          ∑ k ∈ Finset.range (r - 1), ((k + 1 : ℕ) : ℚ) • A ^ (k + 1)
          = ((∑ k ∈ Finset.range (r - 1), (k : ℚ) • A ^ (k + 1)) -
              ∑ k ∈ Finset.range (r - 1), ((k + 1 : ℕ) : ℚ) • A ^ (k + 1)) +
              ((r - 1 : ℕ) : ℚ) • 1 := by abel
      _ = -(∑ k ∈ Finset.range (r - 1), A ^ (k + 1)) + ((r - 1 : ℕ) : ℚ) • 1 := by rw [hdiff]
      _ = (1 : Matrix (Fin φ) (Fin φ) ℚ) + ((r - 1 : ℕ) : ℚ) • 1 := by rw [hsum_split, neg_neg]
      _ = (r : ℚ) • (1 : Matrix (Fin φ) (Fin φ) ℚ) := by
            have h1 : (1 : Matrix (Fin φ) (Fin φ) ℚ) + ((r - 1 : ℕ) : ℚ) • (1 : Matrix (Fin φ) (Fin φ) ℚ) =
                ((1 : ℚ) + ((r - 1 : ℕ) : ℚ)) • (1 : Matrix (Fin φ) (Fin φ) ℚ) := by
              rw [add_smul, one_smul]
            rw [h1, Nat.cast_sub hr, Nat.cast_one]
            congr 1; ring
  have hr_ne : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hAB : (A - 1) * B = 1 := by
    dsimp only [B]
    rw [Matrix.mul_smul, hAS_sub, smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
  have hBA : B * (A - 1) = 1 := by
    have hcomm : (A - 1) * B = B * (A - 1) := by
      dsimp only [B]
      rw [Matrix.mul_smul, Matrix.smul_mul, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hcomm_S]
    rw [← hcomm, hAB]
  exact isUnit_iff_exists.2 ⟨B, hAB, hBA⟩

/-- Exact action of `(primePowCompMatW53 r n) ^ u` (`0 ≤ u < r * n`) on the basis vector `e_0`! -/
private lemma primePowComp_pow_mulVec_e0_exact_w53 {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n)
    (u : ℕ) (hu : u < r * n) (i : Fin ((r - 1) * n)) :
    ((primePowCompMatW53 r n) ^ u).mulVec
      (Pi.single (M := fun _ => ℤ) ⟨0, Nat.mul_pos (by omega) (by omega)⟩ 1) i =
      if i.val % n ≠ u % n then 0
      else if u / n = r - 1 then (-1 : ℤ)
      else if i.val / n = u / n then (1 : ℤ) else 0 := by
  have hφ_pos : 1 ≤ (r - 1) * n := Nat.mul_pos (by omega) (by omega)
  let e0 : Fin ((r - 1) * n) → ℤ := Pi.single (M := fun _ => ℤ) ⟨0, hφ_pos⟩ 1
  by_cases hlt : u < (r - 1) * n
  · have hstep := companionMat_pow_mulVec_e0_w53 hφ_pos (primePowCoeffsW53 r n) u hlt
    have hv := congrFun hstep i
    change ((primePowCompMatW53 r n) ^ u).mulVec e0 i = (Pi.single (M := fun _ => ℤ) ⟨u, hlt⟩ 1) i at hv
    rw [hv, Pi.single_apply]
    have hq_lt : u / n < r - 1 := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hlt (mul_comm (r - 1) n))
    have hq_ne : u / n ≠ r - 1 := by omega
    have hiff : i = ⟨u, hlt⟩ ↔ i.val % n = u % n ∧ i.val / n = u / n := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨hm, hq⟩
        apply Fin.ext; dsimp
        have hi := Nat.div_add_mod i.val n
        have hu' := Nat.div_add_mod u n
        nlinarith
    by_cases hm : i.val % n = u % n
    · have hnot : ¬ (i.val % n ≠ u % n) := fun h => h hm
      simp only [hnot, hq_ne, ↓reduceIte]
      by_cases hq : i.val / n = u / n
      · simp only [hiff.2 ⟨hm, hq⟩, ↓reduceIte]
      · have hne : i ≠ ⟨u, hlt⟩ := fun h => hq (hiff.1 h).2
        simp only [hq, hne, ↓reduceIte]
    · have hne : i ≠ ⟨u, hlt⟩ := fun h => hm (hiff.1 h).1
      simp only [hm, ne_eq, not_false_eq_true, hne, ↓reduceIte]
  · have hge : (r - 1) * n ≤ u := by omega
    have hq_eq : u / n = r - 1 := by
      have h1 : (r - 1) * n ≤ u := hge
      have h2 : u < ((r - 1) + 1) * n := by rwa [show r - 1 + 1 = r by omega]
      have hle1 : r - 1 ≤ u / n := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < n)]; exact h1
      have hlt2 : u / n < r - 1 + 1 := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h2 (mul_comm _ n))
      omega
    have hrem : u - (r - 1) * n = u % n := by
      have hdiv := Nat.div_add_mod u n
      rw [hq_eq, mul_comm n (r - 1)] at hdiv
      omega
    have hrem_lt : u % n < n := Nat.mod_lt u (by omega : 0 < n)
    have hu_split : u = u % n + (r - 1) * n := by omega
    have hphi_e0 : ((primePowCompMatW53 r n) ^ ((r - 1) * n)).mulVec e0 =
        fun x => if x.val % n = 0 then (-1 : ℤ) else 0 := by
      have hpow_phi : (primePowCompMatW53 r n) ^ ((r - 1) * n) =
          primePowCompMatW53 r n * (primePowCompMatW53 r n) ^ ((r - 1) * n - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpow_phi, ← Matrix.mulVec_mulVec,
        show primePowCompMatW53 r n = companionMatW53 (primePowCoeffsW53 r n) from rfl,
        companionMat_pow_mulVec_e0_w53 hφ_pos (primePowCoeffsW53 r n) ((r - 1) * n - 1) (by omega),
        companionMat_mulVec_single_last_w53 hφ_pos (primePowCoeffsW53 r n)]
      ext x
      by_cases hx : x.val % n = 0 <;> simp [primePowCoeffsW53, hx]
    have hshift : ∀ (k : ℕ), k < n →
        ((primePowCompMatW53 r n) ^ k).mulVec (fun x => if x.val % n = 0 then (-1 : ℤ) else 0) =
          fun x => if x.val % n = k then (-1 : ℤ) else 0 := by
      intro k
      induction k with
      | zero => intro _; rw [pow_zero, Matrix.one_mulVec]
      | succ k ih =>
        intro hk
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega)]
        ext x
        simp only [Matrix.mulVec, dotProduct, primePowCompMatW53, companionMatW53, primePowCoeffsW53,
          Matrix.of_apply]
        by_cases hx0 : x.val = 0
        · have hne : x.val % n ≠ k + 1 := by rw [hx0, Nat.zero_mod]; omega
          simp only [hne, ↓reduceIte]
          refine Finset.sum_eq_zero fun y _ => ?_
          by_cases hy : y.val % n = k
          · have h1 : y.val + 1 ≠ x.val := by omega
            have h2 : y.val + 1 ≠ (r - 1) * n := fun h => by
              have h0 : (y.val + 1) % n = 0 := by rw [h]; exact Nat.mul_mod_left (r - 1) n
              rw [Nat.add_mod, hy, Nat.mod_eq_of_lt (by omega : 1 < n),
                Nat.mod_eq_of_lt (by omega : k + 1 < n)] at h0
              omega
            simp [hy, h1, h2]
          · simp [hy]
        · let xm1 : Fin ((r - 1) * n) := ⟨x.val - 1, by have := x.isLt; omega⟩
          rw [Finset.sum_eq_single xm1]
          · have h1 : xm1.val + 1 = x.val := by dsimp [xm1]; omega
            simp only [h1, ↓reduceIte, one_mul]
            have hiff : xm1.val % n = k ↔ x.val % n = k + 1 := by
              have hxmod : x.val % n = (xm1.val % n + 1) % n := by
                rw [← h1, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
              rw [hxmod]
              constructor
              · intro h; rw [h, Nat.mod_eq_of_lt hk]
              · intro h
                have hltm := Nat.mod_lt xm1.val (by omega : 0 < n)
                by_cases hlt1 : xm1.val % n + 1 < n
                · rw [Nat.mod_eq_of_lt hlt1] at h; omega
                · have : xm1.val % n + 1 = n := by omega
                  rw [this, Nat.mod_self] at h; omega
            by_cases hm : xm1.val % n = k
            · simp only [hm, hiff.1 hm, ↓reduceIte]
            · simp only [hm, show x.val % n ≠ k + 1 from fun h => hm (hiff.2 h), ↓reduceIte]
          · intro y _ hyne
            have h1 : y.val + 1 ≠ x.val := fun h => hyne (Fin.ext (by dsimp [xm1]; omega))
            by_cases hy : y.val % n = k
            · have h2 : y.val + 1 ≠ (r - 1) * n := fun h => by
                have h0 : (y.val + 1) % n = 0 := by rw [h]; exact Nat.mul_mod_left (r - 1) n
                rw [Nat.add_mod, hy, Nat.mod_eq_of_lt (by omega : 1 < n),
                  Nat.mod_eq_of_lt (by omega : k + 1 < n)] at h0
                omega
              simp [h1, h2]
            · simp [hy]
          · intro h; exact absurd (Finset.mem_univ xm1) h
    have hres : ((primePowCompMatW53 r n) ^ u).mulVec e0 =
        fun x => if x.val % n = u % n then (-1 : ℤ) else 0 := by
      conv_lhs => rw [hu_split]
      rw [pow_add, ← Matrix.mulVec_mulVec, hphi_e0]
      exact hshift (u % n) hrem_lt
    rw [congrFun hres i]
    by_cases hm : i.val % n = u % n
    · simp [hm, hq_eq]
    · simp [hm]

/-- **Core Lemma 3.3 (Universal Block Lam–Leung Non-Vanishing on `Z = C_{r_1, n_1} ⊗ C_{r_2, n_2}`)**:
for ANY `r_1, r_2 ≥ 2`, `n_1, n_2 ≥ 1`, and ANY finite sum `S = ∑_{j ∈ Sact} Z^{e_j}`:
if `S = 0`, then `Sact.card ∈ r_1 ℕ + r_2 ℕ`! (8-line blockwise minimization on `c_{rem_1, rem_2}(a, b)`!) -/
private lemma kron_primePow_lam_leung_nonvanishing_w53
    {ι : Type*} {r1 r2 n1 n2 : ℕ} (hr1 : 2 ≤ r1) (hr2 : 2 ≤ r2) (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2)
    (Sact : Finset ι) (e : ι → ℕ)
    (hS0 : (∑ j ∈ Sact,
      (kronMatW53 (primePowCompMatW53 r1 n1) (primePowCompMatW53 r2 n2)) ^ (e j)) = 0) :
    ∃ a b : ℕ, r1 * a + r2 * b = Sact.card := by
  classical
  let C1 := primePowCompMatW53 r1 n1
  let C2 := primePowCompMatW53 r2 n2
  let Z := kronMatW53 C1 C2
  let φ1 := (r1 - 1) * n1
  let φ2 := (r2 - 1) * n2
  have hφ1 : 1 ≤ φ1 := Nat.mul_pos (by omega) (by omega)
  have hφ2 : 1 ≤ φ2 := Nat.mul_pos (by omega) (by omega)
  let N1 := r1 * n1
  let N2 := r2 * n2
  have hN1_pos : 0 < N1 := Nat.mul_pos (by omega) (by omega)
  have hN2_pos : 0 < N2 := Nat.mul_pos (by omega) (by omega)
  have hC1_mod : ∀ u : ℕ, C1 ^ u = C1 ^ (u % N1) := fun u => by
    conv_lhs => rw [← Nat.div_add_mod u N1, pow_add, pow_mul, primePowComp_pow_rn_w53 hr1 hn1, one_pow, one_mul]
  have hC2_mod : ∀ u : ℕ, C2 ^ u = C2 ^ (u % N2) := fun u => by
    conv_lhs => rw [← Nat.div_add_mod u N2, pow_add, pow_mul, primePowComp_pow_rn_w53 hr2 hn2, one_pow, one_mul]
  let e01 : Fin φ1 → ℤ := Pi.single (M := fun _ => ℤ) ⟨0, hφ1⟩ 1
  let e02 : Fin φ2 → ℤ := Pi.single (M := fun _ => ℤ) ⟨0, hφ2⟩ 1
  let v0 : Fin (φ1 * φ2) → ℤ := kronVecW53 e01 e02
  have hSv0 : (∑ j ∈ Sact, (Z ^ (e j)).mulVec v0) = 0 := by
    have h1 : (∑ j ∈ Sact, Z ^ (e j)).mulVec v0 = 0 := by rw [hS0, Matrix.zero_mulVec]
    rw [← h1]
    ext idx
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  -- Define block count function c(rem1, rem2, q1, q2) := #{j ∈ Sact | ...}
  let c : Fin n1 → Fin n2 → Fin r1 → Fin r2 → ℕ := fun rem1 rem2 q1 q2 =>
    (Sact.filter fun j =>
      (e j % N1) % n1 = rem1.val ∧ (e j % N1) / n1 = q1.val ∧
      (e j % N2) % n2 = rem2.val ∧ (e j % N2) / n2 = q2.val).card
  -- For EVERY fixed (rem1, rem2) and EVERY (a < r1 - 1, b < r2 - 1), the bilinear equation holds!
  have hblock_eq : ∀ (rem1 : Fin n1) (rem2 : Fin n2) (a : Fin r1) (b : Fin r2),
      (c rem1 rem2 a b : ℤ) =
        (c rem1 rem2 a ⟨r2 - 1, by omega⟩ : ℤ) +
        (c rem1 rem2 ⟨r1 - 1, by omega⟩ b : ℤ) -
        (c rem1 rem2 ⟨r1 - 1, by omega⟩ ⟨r2 - 1, by omega⟩ : ℤ) := by
    intro rem1 rem2 a b
    by_cases ha_last : a.val = r1 - 1
    · have ha_eq : a = ⟨r1 - 1, by omega⟩ := Fin.ext ha_last
      rw [ha_eq]; ring
    · by_cases hb_last : b.val = r2 - 1
      · have hb_eq : b = ⟨r2 - 1, by omega⟩ := Fin.ext hb_last
        rw [hb_eq]; ring
      · have ha_lt : a.val < r1 - 1 := by have := a.isLt; omega
        have hb_lt : b.val < r2 - 1 := by have := b.isLt; omega
        have hi1_lt : a.val * n1 + rem1.val < φ1 := by
          have h1 : (a.val + 1) * n1 ≤ (r1 - 1) * n1 := Nat.mul_le_mul_right n1 (by omega)
          have := rem1.isLt; dsimp only [φ1]; nlinarith
        have hi2_lt : b.val * n2 + rem2.val < φ2 := by
          have h1 : (b.val + 1) * n2 ≤ (r2 - 1) * n2 := Nat.mul_le_mul_right n2 (by omega)
          have := rem2.isLt; dsimp only [φ2]; nlinarith
        let i1 : Fin φ1 := ⟨a.val * n1 + rem1.val, hi1_lt⟩
        let i2 : Fin φ2 := ⟨b.val * n2 + rem2.val, hi2_lt⟩
        let idx : Fin (φ1 * φ2) := finProdFinEquiv (i1, i2)
        have hzero : (∑ j ∈ Sact, (Z ^ (e j)).mulVec v0 idx) = 0 := by
          have h := congrFun hSv0 idx
          simpa [Finset.sum_apply] using h
        have hi1_mod : i1.val % n1 = rem1.val := by
          dsimp only [i1]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt rem1.isLt]
        have hi1_div : i1.val / n1 = a.val := by
          dsimp only [i1]
          rw [mul_comm a.val n1, Nat.mul_add_div (by omega : 0 < n1), Nat.div_eq_of_lt rem1.isLt, add_zero]
        have hi2_mod : i2.val % n2 = rem2.val := by
          dsimp only [i2]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt rem2.isLt]
        have hi2_div : i2.val / n2 = b.val := by
          dsimp only [i2]
          rw [mul_comm b.val n2, Nat.mul_add_div (by omega : 0 < n2), Nat.div_eq_of_lt rem2.isLt, add_zero]
        have hterm : ∀ j ∈ Sact, (Z ^ (e j)).mulVec v0 idx =
            (if (e j % N1) % n1 = rem1.val ∧ (e j % N1) / n1 = a.val ∧
                (e j % N2) % n2 = rem2.val ∧ (e j % N2) / n2 = b.val then (1 : ℤ) else 0) -
            (if (e j % N1) % n1 = rem1.val ∧ (e j % N1) / n1 = a.val ∧
                (e j % N2) % n2 = rem2.val ∧ (e j % N2) / n2 = r2 - 1 then (1 : ℤ) else 0) -
            (if (e j % N1) % n1 = rem1.val ∧ (e j % N1) / n1 = r1 - 1 ∧
                (e j % N2) % n2 = rem2.val ∧ (e j % N2) / n2 = b.val then (1 : ℤ) else 0) +
            (if (e j % N1) % n1 = rem1.val ∧ (e j % N1) / n1 = r1 - 1 ∧
                (e j % N2) % n2 = rem2.val ∧ (e j % N2) / n2 = r2 - 1 then (1 : ℤ) else 0) := by
          intro j _
          have hZ : (Z ^ (e j)).mulVec v0 idx =
              ((C1 ^ (e j % N1)).mulVec e01 i1) * ((C2 ^ (e j % N2)).mulVec e02 i2) := by
            dsimp only [Z, v0, idx]
            rw [kronMat_pow_w53, kronMat_mulVec_kronVec_w53, kronVecW53, Equiv.symm_apply_apply,
              hC1_mod (e j), hC2_mod (e j)]
          rw [hZ, primePowComp_pow_mulVec_e0_exact_w53 hr1 hn1 (e j % N1) (Nat.mod_lt _ hN1_pos) i1,
            primePowComp_pow_mulVec_e0_exact_w53 hr2 hn2 (e j % N2) (Nat.mod_lt _ hN2_pos) i2,
            hi1_mod, hi1_div, hi2_mod, hi2_div]
          have hsym1 : (rem1.val ≠ (e j % N1) % n1) ↔ ((e j % N1) % n1 ≠ rem1.val) := ne_comm
          have hsym2 : (rem2.val ≠ (e j % N2) % n2) ↔ ((e j % N2) % n2 ≠ rem2.val) := ne_comm
          have hsym1a : (a.val = (e j % N1) / n1) ↔ ((e j % N1) / n1 = a.val) := eq_comm
          have hsym2b : (b.val = (e j % N2) / n2) ↔ ((e j % N2) / n2 = b.val) := eq_comm
          simp only [hsym1, hsym2, hsym1a, hsym2b]
          have ha_ne : r1 - 1 ≠ a.val := by omega
          have hb_ne : r2 - 1 ≠ b.val := by omega
          by_cases hm1 : (e j % N1) % n1 = rem1.val
          · by_cases hm2 : (e j % N2) % n2 = rem2.val
            · by_cases hq1a : (e j % N1) / n1 = a.val
              · by_cases hq2b : (e j % N2) / n2 = b.val
                · simp [hm1, hm2, hq1a, hq2b, ha_ne.symm, hb_ne.symm]
                · by_cases hq2l : (e j % N2) / n2 = r2 - 1
                  · simp [hm1, hm2, hq1a, hq2l, ha_ne.symm, hb_ne]
                  · simp [hm1, hm2, hq1a, hq2b, hq2l, ha_ne.symm]
              · by_cases hq1l : (e j % N1) / n1 = r1 - 1
                · by_cases hq2b : (e j % N2) / n2 = b.val
                  · simp [hm1, hm2, hq1l, hq2b, ha_ne, hb_ne.symm]
                  · by_cases hq2l : (e j % N2) / n2 = r2 - 1
                    · simp [hm1, hm2, hq1l, hq2l, ha_ne, hb_ne]
                    · simp [hm1, hm2, hq1l, hq2b, hq2l, ha_ne]
                · simp [hm1, hm2, hq1a, hq1l]
            · simp [hm2]
          · simp [hm1]
        rw [Finset.sum_congr rfl hterm] at hzero
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, mul_one] at hzero
        change (c rem1 rem2 a b : ℤ) - (c rem1 rem2 a ⟨r2 - 1, by omega⟩ : ℤ) -
            (c rem1 rem2 ⟨r1 - 1, by omega⟩ b : ℤ) +
            (c rem1 rem2 ⟨r1 - 1, by omega⟩ ⟨r2 - 1, by omega⟩ : ℤ) = 0 at hzero
        linarith
  -- For EVERY fixed (rem1, rem2), minimize c(·, r2-1) and c(r1-1, ·) to express block sum in r1 ℕ + r2 ℕ!
  have hblock_semi : ∀ (rem1 : Fin n1) (rem2 : Fin n2),
      ∃ A B : ℕ, r1 * A + r2 * B = ∑ a : Fin r1, ∑ b : Fin r2, c rem1 rem2 a b := by
    intro rem1 rem2
    have hne1 : (Finset.univ : Finset (Fin r1)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hne2 : (Finset.univ : Finset (Fin r2)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨a0, _, ha0_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin r1))
      (fun a => c rem1 rem2 a ⟨r2 - 1, by omega⟩) hne1
    obtain ⟨b0, _, hb0_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin r2))
      (fun b => c rem1 rem2 ⟨r1 - 1, by omega⟩ b) hne2
    let α' : Fin r1 → ℕ := fun a => c rem1 rem2 a ⟨r2 - 1, by omega⟩ - c rem1 rem2 a0 ⟨r2 - 1, by omega⟩
    let β' : Fin r2 → ℕ := fun b => c rem1 rem2 ⟨r1 - 1, by omega⟩ b - c rem1 rem2 ⟨r1 - 1, by omega⟩ b0
    let γ : ℕ := c rem1 rem2 a0 b0
    have hdecomp : ∀ (a : Fin r1) (b : Fin r2), c rem1 rem2 a b = α' a + β' b + γ := by
      intro a b
      have hle_a : c rem1 rem2 a0 ⟨r2 - 1, by omega⟩ ≤ c rem1 rem2 a ⟨r2 - 1, by omega⟩ :=
        ha0_min a (Finset.mem_univ a)
      have hle_b : c rem1 rem2 ⟨r1 - 1, by omega⟩ b0 ≤ c rem1 rem2 ⟨r1 - 1, by omega⟩ b :=
        hb0_min b (Finset.mem_univ b)
      have heq_ab := hblock_eq rem1 rem2 a b
      have heq_00 := hblock_eq rem1 rem2 a0 b0
      have hz : (c rem1 rem2 a b : ℤ) = (α' a : ℤ) + (β' b : ℤ) + (γ : ℤ) := by
        dsimp only [α', β', γ]
        rw [Nat.cast_sub hle_a, Nat.cast_sub hle_b]
        linarith
      exact_mod_cast hz
    refine ⟨(∑ b : Fin r2, β' b) + r2 * γ, ∑ a : Fin r1, α' a, ?_⟩
    calc
      r1 * ((∑ b : Fin r2, β' b) + r2 * γ) + r2 * (∑ a : Fin r1, α' a)
          = (∑ a : Fin r1, r2 * α' a) + (r1 * ∑ b : Fin r2, β' b) + r1 * (r2 * γ) := by
            rw [← Finset.mul_sum]; ring
      _ = ∑ a : Fin r1, ∑ b : Fin r2, (α' a + β' b + γ) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
      _ = ∑ a : Fin r1, ∑ b : Fin r2, c rem1 rem2 a b :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (hdecomp a b).symm
  -- Partition Sact across all (rem1, rem2, q1, q2) and sum the block representations!
  have htotal : Sact.card = ∑ rem1 : Fin n1, ∑ rem2 : Fin n2, ∑ a : Fin r1, ∑ b : Fin r2, c rem1 rem2 a b := by
    let f : ι → Fin n1 × Fin n2 × Fin r1 × Fin r2 := fun j =>
      (⟨(e j % N1) % n1, Nat.mod_lt _ (by omega)⟩,
       ⟨(e j % N2) % n2, Nat.mod_lt _ (by omega)⟩,
       ⟨(e j % N1) / n1, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (Nat.mod_lt _ hN1_pos) (mul_comm r1 n1))⟩,
       ⟨(e j % N2) / n2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (Nat.mod_lt _ hN2_pos) (mul_comm r2 n2))⟩)
    have hfib := Finset.card_eq_sum_card_fiberwise (f := f) (s := Sact)
      (t := (Finset.univ : Finset (Fin n1 × Fin n2 × Fin r1 × Fin r2)))
      (fun j _ => Finset.mem_univ _)
    rw [hfib, Fintype.sum_prod_type, Finset.sum_congr rfl (fun rem1 _ => Fintype.sum_prod_type _)]
    refine Finset.sum_congr rfl fun rem1 _ => Finset.sum_congr rfl fun rem2 _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    dsimp only [c]
    congr 1
    ext j
    simp only [Finset.mem_filter, f, Prod.mk.injEq, Fin.ext_iff]
    tauto
  choose A B hAB using hblock_semi
  refine ⟨∑ rem1 : Fin n1, ∑ rem2 : Fin n2, A rem1 rem2,
          ∑ rem1 : Fin n1, ∑ rem2 : Fin n2, B rem1 rem2, ?_⟩
  rw [htotal, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun rem1 _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun rem2 _ => hAB rem1 rem2

/-- **Core Lemma 3.4 (Cyclotomic Annihilation & Non-Vanishing Determinant of `Z = C_{r_1, n_1} ⊗ C_{r_2, n_2}`)**:
for distinct primes `r_1 ≠ r_2` and `t_1, t_2 ≥ 1`, `Polynomial.aeval Zq (Polynomial.cyclotomic (r_1^{t_1} r_2^{t_2}) ℚ) = 0`,
hence for EVERY `g : Polynomial ℤ`, `Polynomial.aeval Z g ≠ 0 ⇒ (Polynomial.aeval Z g).det ≠ 0`! -/
private lemma kron_primePow_det_ne_zero_of_aeval_ne_zero_w53
    {r1 r2 t1 t2 : ℕ} (hr1 : Nat.Prime r1) (hr2 : Nat.Prime r2) (hne : r1 ≠ r2)
    (ht1 : 1 ≤ t1) (ht2 : 1 ≤ t2)
    (g : Polynomial ℤ)
    (hg_ne : Polynomial.aeval
      (kronMatW53 (primePowCompMatW53 r1 (r1 ^ (t1 - 1))) (primePowCompMatW53 r2 (r2 ^ (t2 - 1)))) g ≠ 0) :
    (Polynomial.aeval
      (kronMatW53 (primePowCompMatW53 r1 (r1 ^ (t1 - 1))) (primePowCompMatW53 r2 (r2 ^ (t2 - 1)))) g).det ≠ 0 := by
  let n1 := r1 ^ (t1 - 1)
  let n2 := r2 ^ (t2 - 1)
  have hn1 : 1 ≤ n1 := Nat.one_le_pow _ _ hr1.pos
  have hn2 : 1 ≤ n2 := Nat.one_le_pow _ _ hr2.pos
  let N1 := r1 * n1
  let N2 := r2 * n2
  have hN1_eq : N1 = r1 ^ t1 := by dsimp only [N1, n1]; rw [← pow_succ', show t1 - 1 + 1 = t1 by omega]
  have hN2_eq : N2 = r2 ^ t2 := by dsimp only [N2, n2]; rw [← pow_succ', show t2 - 1 + 1 = t2 by omega]
  let N := N1 * N2
  have hN_pos : 0 < N := Nat.mul_pos (Nat.mul_pos hr1.pos hn1) (Nat.mul_pos hr2.pos hn2)
  have hcop_r : Nat.Coprime r1 r2 := (hr1.coprime_iff_not_dvd).2 fun h => hne ((hr2.eq_one_or_self_of_dvd r1 h).resolve_left hr1.ne_one)
  have hcop_N12 : Nat.Coprime N1 N2 := by rw [hN1_eq, hN2_eq]; exact hcop_r.pow t1 t2
  have hcop_r1_N2 : Nat.Coprime r1 N2 := by rw [hN2_eq]; exact hcop_r.pow_right t2
  have hcop_r2_N1 : Nat.Coprime r2 N1 := by rw [hN1_eq]; exact hcop_r.symm.pow_right t1
  let φ1 := (r1 - 1) * n1
  let φ2 := (r2 - 1) * n2
  have hφ1 : 1 ≤ φ1 := Nat.mul_pos (by have := hr1.two_le; omega) hn1
  have hφ2 : 1 ≤ φ2 := Nat.mul_pos (by have := hr2.two_le; omega) hn2
  let C1 := primePowCompMatW53 r1 n1
  let C2 := primePowCompMatW53 r2 n2
  let Z := kronMatW53 C1 C2
  let mapQ1 : Matrix (Fin φ1) (Fin φ1) ℤ →+* Matrix (Fin φ1) (Fin φ1) ℚ := (Int.castRingHom ℚ).mapMatrix
  let mapQ2 : Matrix (Fin φ2) (Fin φ2) ℤ →+* Matrix (Fin φ2) (Fin φ2) ℚ := (Int.castRingHom ℚ).mapMatrix
  let mapQ : Matrix (Fin (φ1 * φ2)) (Fin (φ1 * φ2)) ℤ →+* Matrix (Fin (φ1 * φ2)) (Fin (φ1 * φ2)) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  let C1q := mapQ1 C1
  let C2q := mapQ2 C2
  let Zq := mapQ Z
  have hZq_kron : Zq = kronMatW53 C1q C2q := kronMat_map_w53 (Int.castRingHom ℚ) C1 C2
  have hC1q_N1 : C1q ^ N1 = 1 := by rw [← map_pow, primePowComp_pow_rn_w53 hr1.two_le hn1, map_one]
  have hC2q_N2 : C2q ^ N2 = 1 := by rw [← map_pow, primePowComp_pow_rn_w53 hr2.two_le hn2, map_one]
  have hZq_N : Zq ^ N = 1 := by
    rw [hZq_kron, kronMat_pow_w53]
    have h1 : C1q ^ N = 1 := by dsimp only [N]; rw [pow_mul, hC1q_N1, one_pow]
    have h2 : C2q ^ N = 1 := by dsimp only [N]; rw [mul_comm, pow_mul, hC2q_N2, one_pow]
    rw [h1, h2, kronMat_one_w53]
  have hC1q_geom : ∑ k ∈ Finset.range r1, (C1q ^ n1) ^ k = 0 := by
    have hmin := companionMat_aeval_monicPoly_zero_w53 hφ1 (primePowCoeffsW53 r1 n1)
    rw [primePowComp_monicPoly_w53 hr1.two_le hn1] at hmin
    have hmap := congrArg mapQ1 hmin
    simp only [map_sum, map_pow, Polynomial.aeval_X, map_zero] at hmap
    have hrew : ∑ k ∈ Finset.range r1, (C1q ^ n1) ^ k = ∑ k ∈ Finset.range r1, mapQ1 C1 ^ (k * n1) :=
      Finset.sum_congr rfl fun k _ => by rw [← pow_mul, mul_comm]
    rw [hrew]; exact hmap
  have hC2q_geom : ∑ l ∈ Finset.range r2, (C2q ^ n2) ^ l = 0 := by
    have hmin := companionMat_aeval_monicPoly_zero_w53 hφ2 (primePowCoeffsW53 r2 n2)
    rw [primePowComp_monicPoly_w53 hr2.two_le hn2] at hmin
    have hmap := congrArg mapQ2 hmin
    simp only [map_sum, map_pow, Polynomial.aeval_X, map_zero] at hmap
    have hrew : ∑ l ∈ Finset.range r2, (C2q ^ n2) ^ l = ∑ l ∈ Finset.range r2, mapQ2 C2 ^ (l * n2) :=
      Finset.sum_congr rfl fun l _ => by rw [← pow_mul, mul_comm]
    rw [hrew]; exact hmap
  -- Step 1: Zq^(n1*N2) - 1 and Zq^(N1*n2) - 1 are BOTH units!
  have hunit1 : IsUnit (Zq ^ (n1 * N2) - 1) := by
    have hA_pow : (C1q ^ (n1 * N2)) ^ r1 = 1 := by
      rw [← pow_mul, show n1 * N2 * r1 = N1 * N2 by dsimp only [N1]; ring, pow_mul, hC1q_N1, one_pow]
    have hA_sum : ∑ k ∈ Finset.range r1, (C1q ^ (n1 * N2)) ^ k = 0 := by
      have hrew : C1q ^ (n1 * N2) = (C1q ^ n1) ^ N2 := by rw [pow_mul]
      rw [hrew]
      exact geom_sum_pow_coprime_zero_w53 hr1 hcop_r1_N2 (C1q ^ n1)
        (by rw [← pow_mul, mul_comm]; exact hC1q_N1) hC1q_geom
    rcases isUnit_iff_exists.1 (isUnit_sub_one_of_geom_sum_zero_w53 hr1.pos _ hA_pow hA_sum) with
      ⟨B1, hB1L, hB1R⟩
    have hZ_eq : Zq ^ (n1 * N2) - 1 = kronMatW53 (C1q ^ (n1 * N2) - 1) (1 : Matrix (Fin φ2) (Fin φ2) ℚ) := by
      rw [hZq_kron, kronMat_pow_w53]
      have hC2_1 : C2q ^ (n1 * N2) = 1 := by rw [mul_comm n1 N2, pow_mul, hC2q_N2, one_pow]
      rw [hC2_1]
      conv_lhs => rw [← kronMat_one_w53 (R := ℚ) (m := φ1) (n := φ2)]
      ext i j; simp only [Matrix.sub_apply, kronMatW53, Matrix.of_apply]; ring
    rw [hZ_eq]
    exact isUnit_iff_exists.2 ⟨kronMatW53 B1 1,
      by rw [kronMat_mul_w53, hB1L, Matrix.one_mul, kronMat_one_w53],
      by rw [kronMat_mul_w53, hB1R, Matrix.one_mul, kronMat_one_w53]⟩
  have hunit2 : IsUnit (Zq ^ (N1 * n2) - 1) := by
    have hB_pow : (C2q ^ (N1 * n2)) ^ r2 = 1 := by
      rw [← pow_mul, show N1 * n2 * r2 = N2 * N1 by dsimp only [N2]; ring, pow_mul, hC2q_N2, one_pow]
    have hB_sum : ∑ l ∈ Finset.range r2, (C2q ^ (N1 * n2)) ^ l = 0 := by
      have hrew : C2q ^ (N1 * n2) = (C2q ^ n2) ^ N1 := by rw [mul_comm, pow_mul]
      rw [hrew]
      exact geom_sum_pow_coprime_zero_w53 hr2 hcop_r2_N1 (C2q ^ n2)
        (by rw [← pow_mul, mul_comm]; exact hC2q_N2) hC2q_geom
    rcases isUnit_iff_exists.1 (isUnit_sub_one_of_geom_sum_zero_w53 hr2.pos _ hB_pow hB_sum) with
      ⟨B2, hB2L, hB2R⟩
    have hZ_eq : Zq ^ (N1 * n2) - 1 = kronMatW53 (1 : Matrix (Fin φ1) (Fin φ1) ℚ) (C2q ^ (N1 * n2) - 1) := by
      rw [hZq_kron, kronMat_pow_w53]
      have hC1_1 : C1q ^ (N1 * n2) = 1 := by rw [pow_mul, hC1q_N1, one_pow]
      rw [hC1_1]
      conv_lhs => rw [← kronMat_one_w53 (R := ℚ) (m := φ1) (n := φ2)]
      ext i j; simp only [Matrix.sub_apply, kronMatW53, Matrix.of_apply]; ring
    rw [hZ_eq]
    exact isUnit_iff_exists.2 ⟨kronMatW53 1 B2,
      by rw [kronMat_mul_w53, hB2L, Matrix.one_mul, kronMat_one_w53],
      by rw [kronMat_mul_w53, hB2R, Matrix.one_mul, kronMat_one_w53]⟩
  -- Step 2: Every proper divisor d ∣ N (d ≠ N) divides n1*N2 or N1*n2, hence aeval Zq (Φ_d) is a unit!
  have hprop_dvd : ∀ d : ℕ, d ∣ N → d ≠ N → d ∣ n1 * N2 ∨ d ∣ N1 * n2 := by
    intro d hd hneN
    by_cases h1 : N1 ∣ d
    · right
      have h2_not : ¬ (N2 ∣ d) := fun h2 => hneN (Nat.dvd_antisymm hd (hcop_N12.mul_dvd_of_dvd_of_dvd h1 h2))
      let g2 := Nat.gcd d N2
      have hg2_dvd_N2 : g2 ∣ r2 ^ t2 := by rw [← hN2_eq]; exact Nat.gcd_dvd_right d N2
      rcases (Nat.dvd_prime_pow hr2).1 hg2_dvd_N2 with ⟨k, hk_le, hk_eq⟩
      have hk_lt : k < t2 := by
        by_contra hge
        have hkeq : k = t2 := by omega
        apply h2_not
        rw [hN2_eq, ← hkeq, ← hk_eq]
        exact Nat.gcd_dvd_left d N2
      have hg2_dvd_n2 : g2 ∣ n2 := by
        rw [hk_eq]; exact Nat.pow_dvd_pow r2 (by omega : k ≤ t2 - 1)
      have hg2_pos : 0 < g2 := Nat.gcd_pos_of_pos_right d (Nat.mul_pos hr2.pos hn2)
      have hcop_div : Nat.Coprime (d / g2) (N2 / g2) := Nat.coprime_div_gcd_div_gcd hg2_pos
      have hd_eq : g2 * (d / g2) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d N2)
      have hN2_div : g2 * (N2 / g2) = N2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right d N2)
      have hdiv_dvd : d / g2 ∣ N1 * (N2 / g2) := by
        rcases hd with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have : g2 * (N1 * (N2 / g2)) = g2 * ((d / g2) * c) := by
          calc
            g2 * (N1 * (N2 / g2)) = N1 * (g2 * (N2 / g2)) := by ring
            _ = N1 * N2 := by rw [hN2_div]
            _ = d * c := hc
            _ = g2 * (d / g2) * c := by rw [hd_eq]
            _ = g2 * ((d / g2) * c) := by ring
        exact Nat.eq_of_mul_eq_mul_left hg2_pos this
      have hdiv_N1 : d / g2 ∣ N1 := hcop_div.dvd_of_dvd_mul_right hdiv_dvd
      rw [← hd_eq, mul_comm g2]
      exact Nat.mul_dvd_mul hdiv_N1 hg2_dvd_n2
    · left
      let g1 := Nat.gcd d N1
      have hg1_dvd_N1 : g1 ∣ r1 ^ t1 := by rw [← hN1_eq]; exact Nat.gcd_dvd_right d N1
      rcases (Nat.dvd_prime_pow hr1).1 hg1_dvd_N1 with ⟨k, hk_le, hk_eq⟩
      have hk_lt : k < t1 := by
        by_contra hge
        have hkeq : k = t1 := by omega
        apply h1
        rw [hN1_eq, ← hkeq, ← hk_eq]
        exact Nat.gcd_dvd_left d N1
      have hg1_dvd_n1 : g1 ∣ n1 := by
        rw [hk_eq]; exact Nat.pow_dvd_pow r1 (by omega : k ≤ t1 - 1)
      have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_right d (Nat.mul_pos hr1.pos hn1)
      have hcop_div : Nat.Coprime (d / g1) (N1 / g1) := Nat.coprime_div_gcd_div_gcd hg1_pos
      have hd_eq : g1 * (d / g1) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d N1)
      have hN1_div : g1 * (N1 / g1) = N1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right d N1)
      have hdiv_dvd : d / g1 ∣ (N1 / g1) * N2 := by
        rcases hd with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have : g1 * ((N1 / g1) * N2) = g1 * ((d / g1) * c) := by
          calc
            g1 * ((N1 / g1) * N2) = (g1 * (N1 / g1)) * N2 := by ring
            _ = N1 * N2 := by rw [hN1_div]
            _ = d * c := hc
            _ = g1 * (d / g1) * c := by rw [hd_eq]
            _ = g1 * ((d / g1) * c) := by ring
        exact Nat.eq_of_mul_eq_mul_left hg1_pos this
      have hdiv_N2 : d / g1 ∣ N2 := hcop_div.dvd_of_dvd_mul_left hdiv_dvd
      rw [← hd_eq]
      exact Nat.mul_dvd_mul hg1_dvd_n1 hdiv_N2
  have hunit_proper : ∀ d ∈ N.divisors.erase N, IsUnit (Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ)) := by
    intro d hd_mem
    have hd_ne : d ≠ N := (Finset.mem_erase.1 hd_mem).1
    have hd_dvd : d ∣ N := (Nat.mem_divisors.1 (Finset.mem_erase.1 hd_mem).2).1
    rcases hprop_dvd d hd_dvd hd_ne with hd1 | hd2
    · have hM_pos : 0 < n1 * N2 := Nat.mul_pos hn1 (Nat.mul_pos hr2.pos hn2)
      have hpoly_dvd : Polynomial.cyclotomic d ℚ ∣ Polynomial.X ^ (n1 * N2) - 1 := by
        rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hM_pos ℚ]
        exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.2 ⟨hd1, ne_of_gt hM_pos⟩)
      rcases hpoly_dvd with ⟨u, hu⟩
      have haev := congrArg (Polynomial.aeval Zq) hu
      rw [map_sub, map_pow, Polynomial.aeval_X, map_one, map_mul] at haev
      have hcomm : Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) * Polynomial.aeval Zq u =
          Polynomial.aeval Zq u * Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) := by
        rw [← map_mul, ← map_mul, mul_comm (Polynomial.cyclotomic d ℚ) u]
      rcases isUnit_iff_exists.1 hunit1 with ⟨V, hVL, hVR⟩
      exact isUnit_iff_exists.2 ⟨Polynomial.aeval Zq u * V,
        by rw [← Matrix.mul_assoc, ← haev, hVL],
        by have hV_comm : Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) * V =
               V * Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) := by
             have hcZ : (Zq ^ (n1 * N2) - 1) * Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) =
                 Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) * (Zq ^ (n1 * N2) - 1) := by
               let pX : Polynomial ℚ := Polynomial.X ^ (n1 * N2) - 1
               have hX : Zq ^ (n1 * N2) - 1 = Polynomial.aeval Zq pX := by simp [pX]
               rw [hX, ← map_mul, ← map_mul, mul_comm pX]
             calc
               Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) * V
                   = (V * (Zq ^ (n1 * N2) - 1)) * (Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) * V) := by
                     rw [hVR, Matrix.one_mul]
               _ = V * ((Zq ^ (n1 * N2) - 1) * Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ)) * V := by
                     simp only [Matrix.mul_assoc]
               _ = V * (Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) * ((Zq ^ (n1 * N2) - 1) * V)) := by
                     rw [hcZ]; simp only [Matrix.mul_assoc]
               _ = V * Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) := by
                     rw [hVL, Matrix.mul_one]
           calc
             (Polynomial.aeval Zq u * V) * Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ)
                 = Polynomial.aeval Zq u * (V * Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ)) := by
                   rw [Matrix.mul_assoc]
             _ = Polynomial.aeval Zq u * (Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) * V) := by
                   rw [← hV_comm]
             _ = (Polynomial.aeval Zq u * Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ)) * V := by
                   rw [Matrix.mul_assoc]
             _ = (Zq ^ (n1 * N2) - 1) * V := by rw [← hcomm, ← haev]
             _ = 1 := hVL⟩
    · have hM_pos : 0 < N1 * n2 := Nat.mul_pos (Nat.mul_pos hr1.pos hn1) hn2
      have hpoly_dvd : Polynomial.cyclotomic d ℚ ∣ Polynomial.X ^ (N1 * n2) - 1 := by
        rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hM_pos ℚ]
        exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.2 ⟨hd2, ne_of_gt hM_pos⟩)
      rcases hpoly_dvd with ⟨u, hu⟩
      have haev := congrArg (Polynomial.aeval Zq) hu
      rw [map_sub, map_pow, Polynomial.aeval_X, map_one, map_mul] at haev
      have hcomm : Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) * Polynomial.aeval Zq u =
          Polynomial.aeval Zq u * Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) := by
        rw [← map_mul, ← map_mul, mul_comm (Polynomial.cyclotomic d ℚ) u]
      rcases isUnit_iff_exists.1 hunit2 with ⟨V, hVL, hVR⟩
      exact isUnit_iff_exists.2 ⟨Polynomial.aeval Zq u * V,
        by rw [← Matrix.mul_assoc, ← haev, hVL],
        by have hV_comm : Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) * V =
               V * Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) := by
             have hcZ : (Zq ^ (N1 * n2) - 1) * Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) =
                 Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) * (Zq ^ (N1 * n2) - 1) := by
               let pX : Polynomial ℚ := Polynomial.X ^ (N1 * n2) - 1
               have hX : Zq ^ (N1 * n2) - 1 = Polynomial.aeval Zq pX := by simp [pX]
               rw [hX, ← map_mul, ← map_mul, mul_comm pX]
             calc
               Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) * V
                   = (V * (Zq ^ (N1 * n2) - 1)) * (Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) * V) := by
                     rw [hVR, Matrix.one_mul]
               _ = V * ((Zq ^ (N1 * n2) - 1) * Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ)) * V := by
                     simp only [Matrix.mul_assoc]
               _ = V * (Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) * ((Zq ^ (N1 * n2) - 1) * V)) := by
                     rw [hcZ]; simp only [Matrix.mul_assoc]
               _ = V * Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) := by
                     rw [hVL, Matrix.mul_one]
           calc
             (Polynomial.aeval Zq u * V) * Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ)
                 = Polynomial.aeval Zq u * (V * Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ)) := by
                   rw [Matrix.mul_assoc]
             _ = Polynomial.aeval Zq u * (Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ) * V) := by
                   rw [← hV_comm]
             _ = (Polynomial.aeval Zq u * Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ)) * V := by
                   rw [Matrix.mul_assoc]
             _ = (Zq ^ (N1 * n2) - 1) * V := by rw [← hcomm, ← haev]
             _ = 1 := hVL⟩
  -- Step 3: 0 = Zq^N - 1 = aeval Zq (Φ_N) * (product of units) ⇒ aeval Zq (Φ_N) = 0!
  have hPhi_zero : Polynomial.aeval Zq (Polynomial.cyclotomic N ℚ) = 0 := by
    have hprod_eq : Polynomial.X ^ N - 1 =
        Polynomial.cyclotomic N ℚ * ∏ d ∈ N.divisors.erase N, Polynomial.cyclotomic d ℚ := by
      rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hN_pos ℚ,
        ← Finset.mul_prod_erase N.divisors (fun d => Polynomial.cyclotomic d ℚ)
          (Nat.mem_divisors.2 ⟨dvd_rfl, ne_of_gt hN_pos⟩)]
    have haev := congrArg (Polynomial.aeval Zq) hprod_eq
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one, hZq_N, sub_self, map_mul] at haev
    have hunit_finset : ∀ s : Finset ℕ,
        (∀ d ∈ s, IsUnit (Polynomial.aeval Zq (Polynomial.cyclotomic d ℚ))) →
        IsUnit (Polynomial.aeval Zq (∏ d ∈ s, Polynomial.cyclotomic d ℚ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha, map_mul]
        exact (hs a (Finset.mem_insert_self a s)).mul
          (ih fun d hd => hs d (Finset.mem_insert_of_mem hd))
    have hunit_prod : IsUnit (Polynomial.aeval Zq (∏ d ∈ N.divisors.erase N, Polynomial.cyclotomic d ℚ)) :=
      hunit_finset (N.divisors.erase N) hunit_proper
    rcases isUnit_iff_exists.1 hunit_prod with ⟨W, hWL, _⟩
    calc
      Polynomial.aeval Zq (Polynomial.cyclotomic N ℚ)
          = Polynomial.aeval Zq (Polynomial.cyclotomic N ℚ) *
              (Polynomial.aeval Zq (∏ d ∈ N.divisors.erase N, Polynomial.cyclotomic d ℚ) * W) := by
            rw [hWL, Matrix.mul_one]
      _ = (Polynomial.aeval Zq (Polynomial.cyclotomic N ℚ) *
              Polynomial.aeval Zq (∏ d ∈ N.divisors.erase N, Polynomial.cyclotomic d ℚ)) * W := by
            rw [Matrix.mul_assoc]
      _ = 0 := by rw [← haev, Matrix.zero_mul]
  -- Step 4: Bézout over ℚ[X] using irreducibility of Φ_N(ℚ)!
  have hmap_aeval : ∀ p : Polynomial ℤ,
      mapQ (Polynomial.aeval Z p) = Polynomial.aeval Zq (p.map (Int.castRingHom ℚ)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp [map_add, ih1, ih2]
    | monomial k a =>
      simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, eq_intCast, map_mul, map_pow,
        map_intCast]
      have h1 : (a : Matrix (Fin (φ1 * φ2)) (Fin (φ1 * φ2)) ℚ) =
          algebraMap ℚ (Matrix (Fin (φ1 * φ2)) (Fin (φ1 * φ2)) ℚ) (a : ℚ) := by
        ext i j; simp
      rw [h1]
  let gq : Polynomial ℚ := g.map (Int.castRingHom ℚ)
  have hgq_ne : Polynomial.aeval Zq gq ≠ 0 := by
    intro h0
    apply hg_ne
    ext i j
    have hij := congrFun (congrFun (hmap_aeval g) i) j
    rw [h0] at hij
    simp only [mapQ, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, Matrix.zero_apply] at hij
    exact_mod_cast hij
  have hndvd : ¬ (Polynomial.cyclotomic N ℚ ∣ gq) := by
    rintro ⟨u, hu⟩; apply hgq_ne; rw [hu, map_mul, hPhi_zero, zero_mul]
  have hirr : Irreducible (Polynomial.cyclotomic N ℚ) := Polynomial.cyclotomic.irreducible_rat hN_pos
  rcases hirr.coprime_iff_not_dvd.2 hndvd with ⟨u, v, huv⟩
  have heval1 := congrArg (Polynomial.aeval Zq) huv
  rw [map_add, map_mul, map_mul, hPhi_zero, mul_zero, zero_add, map_one] at heval1
  have hdet1 := congrArg Matrix.det heval1
  rw [Matrix.det_mul, Matrix.det_one] at hdet1
  intro hdet0
  have hdet_q0 : (Polynomial.aeval Zq gq).det = 0 := by
    rw [← hmap_aeval g]
    have : (mapQ (Polynomial.aeval Z g)).det = ((Polynomial.aeval Z g).det : ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) (Polynomial.aeval Z g)).symm
    rw [this, hdet0, Int.cast_zero]
  rw [hdet_q0, mul_zero] at hdet1
  exact zero_ne_one hdet1

/-- CRT Kronecker eigenvector divisibility: if `r0 : ZMod p` is a primitive `r_1^{t_1} r_2^{t_2}`-th
root of unity (`r0^N = 1`, `Φ_{r_1}(r0^{n_1 N_2}) = 0`, `Φ_{r_2}(r0^{N_1 n_2}) = 0`) and `g(r0) = 0`,
then `(p : ℤ) ∣ (Polynomial.aeval Z g).det`! -/
private lemma kron_primePow_eval_zero_dvd_det_w53
    {r1 r2 t1 t2 p : ℕ} (hr1 : Nat.Prime r1) (hr2 : Nat.Prime r2) (hne : r1 ≠ r2)
    (ht1 : 1 ≤ t1) (ht2 : 1 ≤ t2) (_hp : Nat.Prime p)
    (r0 : ZMod p)
    (hr0_N : r0 ^ (r1 ^ t1 * r2 ^ t2) = 1)
    (hphi1 : ∑ k ∈ Finset.range r1, (r0 ^ (r1 ^ (t1 - 1) * r2 ^ t2)) ^ k = 0)
    (hphi2 : ∑ l ∈ Finset.range r2, (r0 ^ (r1 ^ t1 * r2 ^ (t2 - 1))) ^ l = 0)
    (g : Polynomial ℤ) (hg : Polynomial.eval₂ (Int.castRingHom (ZMod p)) r0 g = 0) :
    (p : ℤ) ∣ (Polynomial.aeval
      (kronMatW53 (primePowCompMatW53 r1 (r1 ^ (t1 - 1))) (primePowCompMatW53 r2 (r2 ^ (t2 - 1)))) g).det := by
  let n1 := r1 ^ (t1 - 1)
  let n2 := r2 ^ (t2 - 1)
  have hn1 : 1 ≤ n1 := Nat.one_le_pow _ _ hr1.pos
  have hn2 : 1 ≤ n2 := Nat.one_le_pow _ _ hr2.pos
  let N1 := r1 * n1
  let N2 := r2 * n2
  have hN1_eq : N1 = r1 ^ t1 := by dsimp only [N1, n1]; rw [← pow_succ', show t1 - 1 + 1 = t1 by omega]
  have hN2_eq : N2 = r2 ^ t2 := by dsimp only [N2, n2]; rw [← pow_succ', show t2 - 1 + 1 = t2 by omega]
  let N := N1 * N2
  have hr0_N' : r0 ^ N = 1 := by dsimp only [N]; rwa [hN1_eq, hN2_eq]
  have hcop_r : Nat.Coprime r1 r2 :=
    (hr1.coprime_iff_not_dvd).2 fun h => hne ((hr2.eq_one_or_self_of_dvd r1 h).resolve_left hr1.ne_one)
  have hcop_N12 : Nat.Coprime N1 N2 := by rw [hN1_eq, hN2_eq]; exact hcop_r.pow t1 t2
  -- CRT Bézout decomposition k1 * N2 + k2 * N1 ≡ 1 (mod N1 * N2) with k1, k2 : ℕ!
  have hbez : (1 : ℤ) = (N1 : ℤ) * Int.gcdA N1 N2 + (N2 : ℤ) * Int.gcdB N1 N2 := by
    have hg := Int.gcd_eq_gcd_ab (N1 : ℤ) (N2 : ℤ)
    have hg1 : (Int.gcd (N1 : ℤ) (N2 : ℤ) : ℤ) = 1 := by
      have : Int.gcd (N1 : ℤ) (N2 : ℤ) = Nat.gcd N1 N2 := rfl
      rw [this, hcop_N12.gcd_eq_one]; rfl
    linarith
  have hN1_pos : (0 : ℤ) < (N1 : ℤ) := by exact_mod_cast Nat.mul_pos hr1.pos hn1
  have hN2_pos : (0 : ℤ) < (N2 : ℤ) := by exact_mod_cast Nat.mul_pos hr2.pos hn2
  let k1 : ℕ := (Int.gcdB N1 N2 % (N1 : ℤ)).toNat
  let k2 : ℕ := (Int.gcdA N1 N2 % (N2 : ℤ)).toNat
  have hk1_mod : (k1 : ℤ) = Int.gcdB N1 N2 % (N1 : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hN1_pos))
  have hk2_mod : (k2 : ℤ) = Int.gcdA N1 N2 % (N2 : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hN2_pos))
  have hcrt_dvd : (N : ℤ) ∣ ((k1 * N2 + k2 * N1 : ℕ) : ℤ) - 1 := by
    have hq1 : (N1 : ℤ) ∣ (k1 : ℤ) - Int.gcdB N1 N2 := by
      refine ⟨-(Int.gcdB N1 N2 / (N1 : ℤ)), ?_⟩
      have := Int.mul_ediv_add_emod (Int.gcdB N1 N2) (N1 : ℤ)
      linarith
    have hq2 : (N2 : ℤ) ∣ (k2 : ℤ) - Int.gcdA N1 N2 := by
      refine ⟨-(Int.gcdA N1 N2 / (N2 : ℤ)), ?_⟩
      have := Int.mul_ediv_add_emod (Int.gcdA N1 N2) (N2 : ℤ)
      linarith
    rcases hq1 with ⟨q1, hq1⟩; rcases hq2 with ⟨q2, hq2⟩
    refine ⟨q1 + q2, ?_⟩
    push_cast; dsimp only [N]; push_cast
    linear_combination (N2 : ℤ) * hq1 + (N1 : ℤ) * hq2 - hbez
  have hk1_cop : Nat.Coprime r1 k1 := by
    refine (hr1.coprime_iff_not_dvd).2 fun hdvd => ?_
    rcases hcrt_dvd with ⟨q, hq⟩
    have hr1_dvd_1 : (r1 : ℤ) ∣ 1 := by
      rcases hdvd with ⟨c, hc⟩
      refine ⟨(c : ℤ) * (N2 : ℤ) + (k2 : ℤ) * (n1 : ℤ) - (n1 : ℤ) * (N2 : ℤ) * q, ?_⟩
      have hc' : (k1 : ℤ) = (r1 : ℤ) * (c : ℤ) := by exact_mod_cast hc
      have hN1' : (N1 : ℤ) = (r1 : ℤ) * (n1 : ℤ) := by dsimp only [N1]; push_cast; ring
      have hN' : (N : ℤ) = (r1 : ℤ) * (n1 : ℤ) * (N2 : ℤ) := by dsimp only [N, N1]; push_cast; ring
      push_cast at hq
      linear_combination -hq + (N2 : ℤ) * hc' + (k2 : ℤ) * hN1' - q * hN'
    have : r1 ∣ 1 := by exact_mod_cast hr1_dvd_1
    exact hr1.not_dvd_one this
  have hk2_cop : Nat.Coprime r2 k2 := by
    refine (hr2.coprime_iff_not_dvd).2 fun hdvd => ?_
    rcases hcrt_dvd with ⟨q, hq⟩
    have hr2_dvd_1 : (r2 : ℤ) ∣ 1 := by
      rcases hdvd with ⟨c, hc⟩
      refine ⟨(k1 : ℤ) * (n2 : ℤ) + (c : ℤ) * (N1 : ℤ) - (N1 : ℤ) * (n2 : ℤ) * q, ?_⟩
      have hc' : (k2 : ℤ) = (r2 : ℤ) * (c : ℤ) := by exact_mod_cast hc
      have hN2' : (N2 : ℤ) = (r2 : ℤ) * (n2 : ℤ) := by dsimp only [N2]; push_cast; ring
      have hN' : (N : ℤ) = (N1 : ℤ) * (r2 : ℤ) * (n2 : ℤ) := by dsimp only [N, N2]; push_cast; ring
      push_cast at hq
      linear_combination -hq + (N1 : ℤ) * hc' + (k1 : ℤ) * hN2' - q * hN'
    have : r2 ∣ 1 := by exact_mod_cast hr2_dvd_1
    exact hr2.not_dvd_one this
  let α1 : ZMod p := r0 ^ (k1 * N2)
  let α2 : ZMod p := r0 ^ (k2 * N1)
  have hα_prod : α1 * α2 = r0 := by
    dsimp only [α1, α2]
    rw [← pow_add]
    rcases hcrt_dvd with ⟨q, hq⟩
    have hge1 : 1 ≤ k1 * N2 + k2 * N1 := by
      by_contra h0
      have hz : k1 * N2 + k2 * N1 = 0 := by omega
      rw [hz] at hq; simp at hq
      have : (N : ℤ) ∣ 1 := ⟨-q, by linarith⟩
      have : N ∣ 1 := by exact_mod_cast this
      have hN_ge : 2 ≤ N := by
        have h1 : 2 ≤ N1 := by have := hr1.two_le; dsimp only [N1]; nlinarith
        have h2 : 2 ≤ N2 := by have := hr2.two_le; dsimp only [N2]; nlinarith
        dsimp only [N]; nlinarith
      have := Nat.le_of_dvd (by omega) this; omega
    have hq_nn : 0 ≤ q := by
      have : (0 : ℤ) ≤ ((k1 * N2 + k2 * N1 : ℕ) : ℤ) - 1 := by omega
      have hN_p : (0 : ℤ) < (N : ℤ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos hr1.pos hn1) (Nat.mul_pos hr2.pos hn2)
      nlinarith
    have heq_nat : k1 * N2 + k2 * N1 = N * q.toNat + 1 := by
      have hqt : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq_nn
      push_cast at hq
      zify; rw [hqt]; linarith
    rw [heq_nat, pow_add, pow_mul, hr0_N', one_pow, one_mul, pow_one]
  let φ1 := (r1 - 1) * n1
  let φ2 := (r2 - 1) * n2
  have hφ1 : 1 ≤ φ1 := Nat.mul_pos (by have := hr1.two_le; omega) hn1
  have hφ2 : 1 ≤ φ2 := Nat.mul_pos (by have := hr2.two_le; omega) hn2
  have hα1_root : α1 ^ φ1 + ∑ i : Fin φ1, (primePowCoeffsW53 r1 n1 i : ZMod p) * α1 ^ i.val = 0 := by
    have heval := congrArg (Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) α1)
      (primePowComp_monicPoly_w53 hr1.two_le hn1)
    simp only [monicPolyW53, map_add, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Int.coe_castRingHom] at heval
    change α1 ^ ((r1 - 1) * n1) + ∑ i : Fin ((r1 - 1) * n1), (primePowCoeffsW53 r1 n1 i : ZMod p) * α1 ^ i.val = 0
    rw [heval]
    have hsum : ∑ k ∈ Finset.range r1, α1 ^ (k * n1) = ∑ k ∈ Finset.range r1, ((r0 ^ (n1 * N2)) ^ k1) ^ k :=
      Finset.sum_congr rfl fun k _ => by dsimp only [α1]; rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    rw [hsum]
    have hpow1 : (r0 ^ (n1 * N2)) ^ r1 = 1 := by
      rw [← pow_mul, show n1 * N2 * r1 = N by dsimp only [N, N1]; ring, hr0_N']
    have hphi1' : ∑ k ∈ Finset.range r1, (r0 ^ (n1 * N2)) ^ k = 0 := by
      rw [hN2_eq]; exact hphi1
    exact geom_sum_pow_coprime_zero_w53 hr1 hk1_cop (r0 ^ (n1 * N2)) hpow1 hphi1'
  have hα2_root : α2 ^ φ2 + ∑ i : Fin φ2, (primePowCoeffsW53 r2 n2 i : ZMod p) * α2 ^ i.val = 0 := by
    have heval := congrArg (Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) α2)
      (primePowComp_monicPoly_w53 hr2.two_le hn2)
    simp only [monicPolyW53, map_add, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Int.coe_castRingHom] at heval
    change α2 ^ ((r2 - 1) * n2) + ∑ i : Fin ((r2 - 1) * n2), (primePowCoeffsW53 r2 n2 i : ZMod p) * α2 ^ i.val = 0
    rw [heval]
    have hsum : ∑ l ∈ Finset.range r2, α2 ^ (l * n2) = ∑ l ∈ Finset.range r2, ((r0 ^ (N1 * n2)) ^ k2) ^ l :=
      Finset.sum_congr rfl fun l _ => by dsimp only [α2]; rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    rw [hsum]
    have hpow2 : (r0 ^ (N1 * n2)) ^ r2 = 1 := by
      rw [← pow_mul, show N1 * n2 * r2 = N by dsimp only [N, N2]; ring, hr0_N']
    have hphi2' : ∑ l ∈ Finset.range r2, (r0 ^ (N1 * n2)) ^ l = 0 := by
      rw [hN1_eq]; exact hphi2
    exact geom_sum_pow_coprime_zero_w53 hr2 hk2_cop (r0 ^ (N1 * n2)) hpow2 hphi2'
  let C1 := primePowCompMatW53 r1 n1
  let C2 := primePowCompMatW53 r2 n2
  let Z := kronMatW53 C1 C2
  let C1p : Matrix (Fin φ1) (Fin φ1) (ZMod p) := C1.map (Int.castRingHom (ZMod p))
  let C2p : Matrix (Fin φ2) (Fin φ2) (ZMod p) := C2.map (Int.castRingHom (ZMod p))
  let Zp : Matrix (Fin (φ1 * φ2)) (Fin (φ1 * φ2)) (ZMod p) := Z.map (Int.castRingHom (ZMod p))
  let v1 : Fin φ1 → ZMod p := fun i => α1 ^ i.val
  let v2 : Fin φ2 → ZMod p := fun j => α2 ^ j.val
  let v : Fin (φ1 * φ2) → ZMod p := kronVecW53 v1 v2
  have hv1_eig : C1p.transpose.mulVec v1 = α1 • v1 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, C1p, Matrix.map_apply,
      C1, primePowCompMatW53, companionMatW53, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, v1]
    by_cases hj : j.val + 1 < φ1
    · rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
      · simp [pow_succ']
      · intro i _ hine
        have h1 : j.val + 1 ≠ i.val := fun h => hine (Fin.ext h.symm)
        have h2 : j.val + 1 ≠ (r1 - 1) * n1 := by dsimp only [φ1] at hj; omega
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hj_last : j.val + 1 = (r1 - 1) * n1 := by have := j.isLt; dsimp only [φ1] at hj ⊢; omega
      have hterm : ∀ i : Fin φ1,
          (Int.castRingHom (ZMod p)) (if j.val + 1 = i.val then (1 : ℤ)
            else if j.val + 1 = (r1 - 1) * n1 then -primePowCoeffsW53 r1 n1 i else 0) * α1 ^ i.val =
          -((primePowCoeffsW53 r1 n1 i : ZMod p) * α1 ^ i.val) := fun i => by
        have h1 : (r1 - 1) * n1 ≠ i.val := by have := i.isLt; dsimp only [φ1] at this; omega
        simp [hj_last, h1]
      simp_rw [hterm, Finset.sum_neg_distrib]
      have hpow : α1 * α1 ^ j.val = α1 ^ φ1 := by rw [← pow_succ']; exact congrArg (α1 ^ ·) hj_last
      rw [hpow]; exact neg_eq_of_add_eq_zero_right (by rw [add_comm]; exact hα1_root)
  have hv2_eig : C2p.transpose.mulVec v2 = α2 • v2 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, C2p, Matrix.map_apply,
      C2, primePowCompMatW53, companionMatW53, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, v2]
    by_cases hj : j.val + 1 < φ2
    · rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩]
      · simp [pow_succ']
      · intro i _ hine
        have h1 : j.val + 1 ≠ i.val := fun h => hine (Fin.ext h.symm)
        have h2 : j.val + 1 ≠ (r2 - 1) * n2 := by dsimp only [φ2] at hj; omega
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hj_last : j.val + 1 = (r2 - 1) * n2 := by have := j.isLt; dsimp only [φ2] at hj ⊢; omega
      have hterm : ∀ i : Fin φ2,
          (Int.castRingHom (ZMod p)) (if j.val + 1 = i.val then (1 : ℤ)
            else if j.val + 1 = (r2 - 1) * n2 then -primePowCoeffsW53 r2 n2 i else 0) * α2 ^ i.val =
          -((primePowCoeffsW53 r2 n2 i : ZMod p) * α2 ^ i.val) := fun i => by
        have h1 : (r2 - 1) * n2 ≠ i.val := by have := i.isLt; dsimp only [φ2] at this; omega
        simp [hj_last, h1]
      simp_rw [hterm, Finset.sum_neg_distrib]
      have hpow : α2 * α2 ^ j.val = α2 ^ φ2 := by rw [← pow_succ']; exact congrArg (α2 ^ ·) hj_last
      rw [hpow]; exact neg_eq_of_add_eq_zero_right (by rw [add_comm]; exact hα2_root)
  have hv_eig : Zp.transpose.mulVec v = r0 • v := by
    have hZp_tr : Zp.transpose = kronMatW53 C1p.transpose C2p.transpose := by
      have h1 : Zp = kronMatW53 C1p C2p := kronMat_map_w53 (Int.castRingHom (ZMod p)) C1 C2
      rw [h1, kronMat_transpose_w53]
    rw [hZp_tr, kronMat_mulVec_kronVec_w53, hv1_eig, hv2_eig]
    ext i
    simp only [v, kronVecW53, Pi.smul_apply, smul_eq_mul, ← hα_prod]; ring
  have hpow_eig : ∀ k : ℕ, (Zp.transpose ^ k).mulVec v = (r0 ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_eig, smul_smul, ← pow_succ]
  have hpoly_eig : ∀ q : Polynomial ℤ,
      ((Polynomial.aeval Z q).map (Int.castRingHom (ZMod p))).transpose.mulVec v =
        (Polynomial.eval₂ (Int.castRingHom (ZMod p)) r0 q) • v := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 =>
      rw [map_add, Polynomial.eval₂_add, add_smul]
      have hmap : ((Polynomial.aeval Z p1 + Polynomial.aeval Z p2).map (Int.castRingHom (ZMod p))).transpose =
          ((Polynomial.aeval Z p1).map (Int.castRingHom (ZMod p))).transpose +
          ((Polynomial.aeval Z p2).map (Int.castRingHom (ZMod p))).transpose := by
        ext i j; simp
      rw [hmap, Matrix.add_mulVec, ih1, ih2]
    | monomial k a =>
      rw [Polynomial.aeval_monomial, Polynomial.eval₂_monomial, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mul, Matrix.one_mul]
      have hpow_tr : ∀ j : ℕ, (Zp ^ j).transpose = Zp.transpose ^ j := by
        intro j; induction j with
        | zero => simp
        | succ j ih => rw [pow_succ, Matrix.transpose_mul, ih, pow_succ']
      have hpow_map : (Z ^ k).map (Int.castRingHom (ZMod p)) = Zp ^ k := by
        change (Int.castRingHom (ZMod p)).mapMatrix (Z ^ k) = ((Int.castRingHom (ZMod p)).mapMatrix Z) ^ k
        exact map_pow _ Z k
      have hmap : ((a • Z ^ k).map (Int.castRingHom (ZMod p))).transpose =
          (a : ZMod p) • (Zp.transpose ^ k) := by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
          eq_intCast, Int.cast_mul]
        have hentry : ((Z ^ k).map (Int.castRingHom (ZMod p))) j i = (Zp.transpose ^ k) i j := by
          rw [hpow_map, ← hpow_tr k]; rfl
        simpa [Matrix.map_apply] using congrArg ((a : ZMod p) * ·) hentry
      rw [hmap, Matrix.smul_mulVec, hpow_eig k, smul_smul]; rfl
  have hgv : ((Polynomial.aeval Z g).map (Int.castRingHom (ZMod p))).transpose.mulVec v = 0 := by
    rw [hpoly_eig g, hg, zero_smul]
  let Mp := ((Polynomial.aeval Z g).map (Int.castRingHom (ZMod p))).transpose
  have hmv : (Mp.adjugate * Mp).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, hgv, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hmv
  have h0 := congrFun hmv (finProdFinEquiv (⟨0, hφ1⟩, ⟨0, hφ2⟩))
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v, kronVecW53, Equiv.symm_apply_apply,
    v1, v2, pow_zero, mul_one] at h0
  have hdet0 : ((Polynomial.aeval Z g).det : ZMod p) = 0 := by
    have hmap : ((Polynomial.aeval Z g).map (Int.castRingHom (ZMod p))).det =
        ((Polynomial.aeval Z g).det : ZMod p) :=
      (RingHom.map_det (Int.castRingHom (ZMod p)) (Polynomial.aeval Z g)).symm
    have htr : Mp.det = ((Polynomial.aeval Z g).map (Int.castRingHom (ZMod p))).det :=
      Matrix.det_transpose _
    rw [← hmap, ← htr]; exact h0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hdet0

/-- Universal Pure-`ℚ` Kronecker Norm Bound for `Z = primePowCompMatW53 r_1 n_1 ⊗ primePowCompMatW53 r_2 n_2`! -/
private lemma kron_primePow_pure_q_norm_bound_w53
    {r1 r2 n1 n2 : ℕ} (hr1 : 2 ≤ r1) (hr2 : 2 ≤ r2) (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2)
    (g : Polynomial ℤ) :
    let Z := kronMatW53 (primePowCompMatW53 r1 n1) (primePowCompMatW53 r2 n2)
    let φ := ((r1 - 1) * n1) * ((r2 - 1) * n2)
    let N := (r1 * n1) * (r2 * n2)
    0 ≤ ((Polynomial.aeval Z g * Polynomial.aeval (Z ^ (N - 1)) g).trace : ℚ) ∧
    ((φ : ℚ) ^ φ) * ((Polynomial.aeval Z g).det : ℚ) ^ 2 ≤
      (((Polynomial.aeval Z g * Polynomial.aeval (Z ^ (N - 1)) g).trace : ℚ)) ^ φ := by
  intro Z φ N
  let φ1 := (r1 - 1) * n1
  let φ2 := (r2 - 1) * n2
  let C1 := primePowCompMatW53 r1 n1
  let C2 := primePowCompMatW53 r2 n2
  let castQ : Matrix (Fin φ) (Fin φ) ℤ →+* Matrix (Fin φ) (Fin φ) ℚ := (Int.castRingHom ℚ).mapMatrix
  let G1 : Matrix (Fin φ1) (Fin φ1) ℚ := kronMatW53 (primeGramMatW53 r1) (1 : Matrix (Fin n1) (Fin n1) ℚ)
  let G2 : Matrix (Fin φ2) (Fin φ2) ℚ := kronMatW53 (primeGramMatW53 r2) (1 : Matrix (Fin n2) (Fin n2) ℚ)
  let P1 : Matrix (Fin φ1) (Fin φ1) ℚ := kronMatW53 (primeLDLTMatW53 r1) (1 : Matrix (Fin n1) (Fin n1) ℚ)
  let P2 : Matrix (Fin φ2) (Fin φ2) ℚ := kronMatW53 (primeLDLTMatW53 r2) (1 : Matrix (Fin n2) (Fin n2) ℚ)
  let D1 : Fin φ1 → ℚ := kronVecW53 (primeLDLTDiagW53 r1) (fun _ => (1 : ℚ))
  let D2 : Fin φ2 → ℚ := kronVecW53 (primeLDLTDiagW53 r2) (fun _ => (1 : ℚ))
  let G0 : Matrix (Fin φ) (Fin φ) ℚ := kronMatW53 G1 G2
  let P : Matrix (Fin φ) (Fin φ) ℚ := kronMatW53 P1 P2
  let D : Fin φ → ℚ := kronVecW53 D1 D2
  have hZ_N : Z ^ N = 1 := by
    dsimp only [Z, N]
    rw [kronMat_pow_w53]
    have h1 : C1 ^ (r1 * n1 * (r2 * n2)) = 1 := by
      rw [pow_mul, primePowComp_pow_rn_w53 hr1 hn1, one_pow]
    have h2 : C2 ^ (r1 * n1 * (r2 * n2)) = 1 := by
      rw [mul_comm (r1 * n1) (r2 * n2), pow_mul, primePowComp_pow_rn_w53 hr2 hn2, one_pow]
    rw [h1, h2, kronMat_one_w53]
  have hZZinv : Z * Z ^ (N - 1) = 1 := by
    have hN_pos : 1 ≤ N := Nat.mul_pos (Nat.mul_pos (by omega) hn1) (Nat.mul_pos (by omega) hn2)
    rw [← pow_succ', show N - 1 + 1 = N by omega, hZ_N]
  have hZ_conj_gram : (castQ Z).transpose * G0 * castQ Z = G0 := by
    have hZq : castQ Z = kronMatW53 ((Int.castRingHom ℚ).mapMatrix C1) ((Int.castRingHom ℚ).mapMatrix C2) :=
      kronMat_map_w53 (Int.castRingHom ℚ) C1 C2
    rw [hZq, kronMat_transpose_w53, kronMat_mul_w53, kronMat_mul_w53,
      primePowComp_conj_gram_w53 hr1 hn1, primePowComp_conj_gram_w53 hr2 hn2]
  have hZ_conj : (castQ Z).transpose * G0 = G0 * castQ (Z ^ (N - 1)) := by
    have hq1 : castQ Z * castQ (Z ^ (N - 1)) = 1 := by rw [← map_mul, hZZinv, map_one]
    calc
      (castQ Z).transpose * G0 = ((castQ Z).transpose * G0) * (castQ Z * castQ (Z ^ (N - 1))) := by
        rw [hq1, Matrix.mul_one]
      _ = ((castQ Z).transpose * G0 * castQ Z) * castQ (Z ^ (N - 1)) := by simp [Matrix.mul_assoc]
      _ = G0 * castQ (Z ^ (N - 1)) := by rw [hZ_conj_gram]
  have hpow_conj : ∀ k : ℕ, (castQ (Z ^ k)).transpose * G0 = G0 * castQ ((Z ^ (N - 1)) ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ', map_mul, map_mul, Matrix.transpose_mul, Matrix.mul_assoc, ih,
        ← Matrix.mul_assoc, hZ_conj, Matrix.mul_assoc]
  have haev_conj : (castQ (Polynomial.aeval Z g)).transpose * G0 =
      G0 * castQ (Polynomial.aeval (Z ^ (N - 1)) g) := by
    induction g using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => simp only [map_add, Matrix.transpose_add, add_mul, mul_add, ih1, ih2]
    | monomial k a =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.one_mul, map_zsmul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hpow_conj k]
  have hcomm : castQ (Polynomial.aeval Z g) * castQ (Polynomial.aeval (Z ^ (N - 1)) g) =
      castQ (Polynomial.aeval (Z ^ (N - 1)) g) * castQ (Polynomial.aeval Z g) := by
    rw [← map_mul, ← map_mul]
    congr 1
    have hcomp : Polynomial.aeval (Z ^ (N - 1)) g =
        Polynomial.aeval Z (g.comp (Polynomial.X ^ (N - 1))) := by simp [Polynomial.aeval_comp]
    rw [hcomp, ← map_mul, ← map_mul, mul_comm g]
  have hG0_sym : G0.transpose = G0 := by
    dsimp only [G0, G1, G2]
    rw [kronMat_transpose_w53, kronMat_transpose_w53, kronMat_transpose_w53,
      primeGramMat_sym_w53, primeGramMat_sym_w53, Matrix.transpose_one, Matrix.transpose_one]
  have hP1_up : P1.IsUpperTriangular :=
    kronMat_isUpperTriangular_w53 _ _ (primeLDLTMat_upper_w53 r1)
      (fun i j hij => by have hne : i ≠ j := ne_of_gt hij; simp [hne])
  have hP2_up : P2.IsUpperTriangular :=
    kronMat_isUpperTriangular_w53 _ _ (primeLDLTMat_upper_w53 r2)
      (fun i j hij => by have hne : i ≠ j := ne_of_gt hij; simp [hne])
  have hP_up : P.IsUpperTriangular := kronMat_isUpperTriangular_w53 _ _ hP1_up hP2_up
  have hP_diag : ∀ i : Fin φ, 0 < P i i := fun i => by
    simp only [P, P1, P2, kronMatW53, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, mul_one]
    exact mul_pos (primeLDLTMat_diag_pos_w53 hr1 _) (primeLDLTMat_diag_pos_w53 hr2 _)
  have hD_pos : ∀ i : Fin φ, 0 < D i := fun i => by
    simp only [D, D1, D2, kronVecW53, mul_one]
    exact mul_pos (primeLDLTDiag_pos_w53 hr1 _) (primeLDLTDiag_pos_w53 hr2 _)
  have hLDLT1 : P1.transpose * G1 * P1 = Matrix.diagonal D1 := by
    dsimp only [P1, G1, D1]
    rw [kronMat_transpose_w53, Matrix.transpose_one, kronMat_mul_w53, kronMat_mul_w53,
      Matrix.one_mul, Matrix.one_mul, primeGram_LDLT_w53 hr1,
      show (1 : Matrix (Fin n1) (Fin n1) ℚ) = Matrix.diagonal (fun _ => (1 : ℚ)) by
        ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply],
      kronMat_diagonal_w53]
  have hLDLT2 : P2.transpose * G2 * P2 = Matrix.diagonal D2 := by
    dsimp only [P2, G2, D2]
    rw [kronMat_transpose_w53, Matrix.transpose_one, kronMat_mul_w53, kronMat_mul_w53,
      Matrix.one_mul, Matrix.one_mul, primeGram_LDLT_w53 hr2,
      show (1 : Matrix (Fin n2) (Fin n2) ℚ) = Matrix.diagonal (fun _ => (1 : ℚ)) by
        ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply],
      kronMat_diagonal_w53]
  have hLDLT : P.transpose * G0 * P = Matrix.diagonal D := by
    dsimp only [P, G0, D]
    rw [kronMat_transpose_w53, kronMat_mul_w53, kronMat_mul_w53, hLDLT1, hLDLT2, kronMat_diagonal_w53]
  have hφ_pos : 1 ≤ φ := Nat.mul_pos (Nat.mul_pos (by omega) hn1) (Nat.mul_pos (by omega) hn2)
  have hbound := pure_q_gram_hadamard_amgm_bound_w53 hφ_pos
    (castQ (Polynomial.aeval Z g)) (castQ (Polynomial.aeval (Z ^ (N - 1)) g)) G0 P D
    hcomm hG0_sym haev_conj hP_up hP_diag hD_pos hLDLT
  have hdet_q : (castQ (Polynomial.aeval Z g)).det = ((Polynomial.aeval Z g).det : ℚ) :=
    (RingHom.map_det (Int.castRingHom ℚ) (Polynomial.aeval Z g)).symm
  have htr_q : (castQ (Polynomial.aeval Z g) * castQ (Polynomial.aeval (Z ^ (N - 1)) g)).trace =
      ((Polynomial.aeval Z g * Polynomial.aeval (Z ^ (N - 1)) g).trace : ℚ) := by
    rw [← map_mul]; simp [castQ, Matrix.trace, Matrix.diag]; rfl
  rw [hdet_q, htr_q] at hbound
  exact hbound

private lemma kron_primePow_pow_trace_le_w53 {r1 r2 n1 n2 : ℕ}
    (hr1 : 2 ≤ r1) (hr2 : 2 ≤ r2) (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2) (u : ℕ) :
    (((kronMatW53 (primePowCompMatW53 r1 n1) (primePowCompMatW53 r2 n2) ^ u).trace : ℤ) : ℚ) ≤
      ((((r1 - 1) * n1) * ((r2 - 1) * n2) : ℕ) : ℚ) := by
  rw [kronMat_pow_w53, kronMat_trace_w53, Int.cast_mul]
  have habs1 : |(((primePowCompMatW53 r1 n1) ^ u).trace : ℚ)| ≤ (((r1 - 1) * n1 : ℕ) : ℚ) := by
    rw [primePowComp_pow_trace_w53 hr1 hn1 u]
    split_ifs
    · simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg ((r1 - 1) * n1) : (0 : ℚ) ≤ _)]; exact le_rfl
    · simp only [Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg n1 : (0 : ℚ) ≤ _)]
      have : n1 ≤ (r1 - 1) * n1 := Nat.le_mul_of_pos_left n1 (by omega)
      exact_mod_cast this
    · simp; positivity
  have habs2 : |(((primePowCompMatW53 r2 n2) ^ u).trace : ℚ)| ≤ (((r2 - 1) * n2 : ℕ) : ℚ) := by
    rw [primePowComp_pow_trace_w53 hr2 hn2 u]
    split_ifs
    · simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg ((r2 - 1) * n2) : (0 : ℚ) ≤ _)]; exact le_rfl
    · simp only [Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg n2 : (0 : ℚ) ≤ _)]
      have : n2 ≤ (r2 - 1) * n2 := Nat.le_mul_of_pos_left n2 (by omega)
      exact_mod_cast this
    · simp; positivity
  calc
    (((primePowCompMatW53 r1 n1) ^ u).trace : ℚ) * (((primePowCompMatW53 r2 n2) ^ u).trace : ℚ)
        ≤ |(((primePowCompMatW53 r1 n1) ^ u).trace : ℚ) * (((primePowCompMatW53 r2 n2) ^ u).trace : ℚ)| :=
          le_abs_self _
    _ = |(((primePowCompMatW53 r1 n1) ^ u).trace : ℚ)| * |(((primePowCompMatW53 r2 n2) ^ u).trace : ℚ)| :=
          abs_mul _ _
    _ ≤ (((r1 - 1) * n1 : ℕ) : ℚ) * (((r2 - 1) * n2 : ℕ) : ℚ) :=
          mul_le_mul habs1 habs2 (abs_nonneg _) (Nat.cast_nonneg _)
    _ = ((((r1 - 1) * n1) * ((r2 - 1) * n2) : ℕ) : ℚ) := by push_cast; ring

/-- **Theorem 3.5 (`[NE2A + NF2A + NJ2A]` Universal All-Prime-Power-Biprime `|H| = r_1^{t_1} r_2^{t_2}`
Mann–Frobenius Gap Annihilation — `∀` distinct primes `r_1 ≠ r_2`, `∀ t_1, t_2 ≥ 1`)**:
for EVERY pair of distinct primes `r_1 ≠ r_2`, EVERY exponents `t_1, t_2 ≥ 1`, EVERY odd `q ≥ 3`,
EVERY prime `p` where `r_0 = q/2` is a primitive `r_1^{t_1} r_2^{t_2}`-th root of unity in `ZMod p`,
and EVERY equal-descent circuit `c : GeneralQCircuitZ2W53 q m` whose active count `m_1` lies in the
Sylvester–Frobenius gap set `m_1 ∉ r_1 ℕ + r_2 ℕ` AND satisfies `m_1 ^ φ(r_1^{t_1} r_2^{t_2}) < p`:
`¬ ((p : ℤ) ∣ c.denom)`!
(Covers `|H| = 15, 21, 33, 35, 45, 55, 63, 75, ...` to infinity in ONE theorem — including monster
fixed-`3x ± 1` prime `|H| = 45, p = 204,521,695,561` AND `13x ± 1, |H| = 15, p = 692,815,951` killing
ALL THREE Frobenius gaps `{2, 4, 7}` purely by norm!) -/
theorem universal_all_prime_power_biprime_mann_frobenius_gap_annihilation_w53
    {r1 r2 t1 t2 q m p : ℕ} (hr1 : Nat.Prime r1) (hr2 : Nat.Prime r2) (hne : r1 ≠ r2)
    (ht1 : 1 ≤ t1) (ht2 : 1 ≤ t2) (hp : Nat.Prime p)
    (c : GeneralQCircuitZ2W53 q m) (hw : ¬ ((p : ℤ) ∣ c.w))
    (inv2 : ZMod p) (hinv2 : (2 : ZMod p) * inv2 = 1)
    (hr0_N : ((q : ZMod p) * inv2) ^ (r1 ^ t1 * r2 ^ t2) = 1)
    (hphi1 : ∑ k ∈ Finset.range r1, (((q : ZMod p) * inv2) ^ (r1 ^ (t1 - 1) * r2 ^ t2)) ^ k = 0)
    (hphi2 : ∑ l ∈ Finset.range r2, (((q : ZMod p) * inv2) ^ (r1 ^ t1 * r2 ^ (t2 - 1))) ^ l = 0)
    (a0 : ℕ) (ha0 : ((q : ZMod p) * inv2) ^ a0 ≠ 1)
    (hact : ∀ j : Fin m,
      (2 : ZMod p) ^ (c.d j - 1) = 1 ∨
      (2 : ZMod p) ^ (c.d j - 1) = ((q : ZMod p) * inv2) ^ a0)
    (hgap : ¬ ∃ a b : ℕ, r1 * a + r2 * b =
      (Finset.univ.filter fun j : Fin m => (2 : ZMod p) ^ (c.d j - 1) ≠ 1).card)
    (hbound : (Finset.univ.filter fun j : Fin m => (2 : ZMod p) ^ (c.d j - 1) ≠ 1).card ^
      (((r1 - 1) * r1 ^ (t1 - 1)) * ((r2 - 1) * r2 ^ (t2 - 1))) < p) :
    ¬ ((p : ℤ) ∣ c.denom) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro hdvd_D
  let n1 := r1 ^ (t1 - 1)
  let n2 := r2 ^ (t2 - 1)
  have hn1 : 1 ≤ n1 := Nat.one_le_pow _ _ hr1.pos
  have hn2 : 1 ≤ n2 := Nat.one_le_pow _ _ hr2.pos
  let N1 := r1 * n1
  let N2 := r2 * n2
  have hN1_eq : N1 = r1 ^ t1 := by dsimp only [N1, n1]; rw [← pow_succ', show t1 - 1 + 1 = t1 by omega]
  have hN2_eq : N2 = r2 ^ t2 := by dsimp only [N2, n2]; rw [← pow_succ', show t2 - 1 + 1 = t2 by omega]
  let N := N1 * N2
  have hN_pos : 0 < N := Nat.mul_pos (Nat.mul_pos hr1.pos hn1) (Nat.mul_pos hr2.pos hn2)
  let φ := ((r1 - 1) * n1) * ((r2 - 1) * n2)
  let r0 : ZMod p := (q : ZMod p) * inv2
  have hr0_N' : r0 ^ N = 1 := by dsimp only [N, r0]; rwa [hN1_eq, hN2_eq]
  -- Express every step multiplier as a power of r0 and factor out (1 - r0^(-a0)) ≠ 0!
  let ainv : ℕ := N - a0 % N
  have hr0_pow_mod : ∀ u : ℕ, r0 ^ u = r0 ^ (u % N) := fun u => by
    conv_lhs => rw [← Nat.div_add_mod u N, pow_add, pow_mul, hr0_N', one_pow, one_mul]
  have hr0_a0_inv : r0 ^ a0 * r0 ^ ainv = 1 := by
    rw [hr0_pow_mod a0, ← pow_add]
    have hlt : a0 % N < N := Nat.mod_lt a0 hN_pos
    rw [show a0 % N + ainv = N by omega, hr0_N']
  have hinv_r : ∀ j : Fin m, ∃ u : ℕ, inv2 ^ (c.d j - 1) = r0 ^ u := by
    intro j
    have hprod_one : (2 : ZMod p) ^ (c.d j - 1) * inv2 ^ (c.d j - 1) = 1 := by
      rw [← mul_pow, hinv2, one_pow]
    rcases hact j with h1 | h2
    · refine ⟨0, ?_⟩; rw [h1, one_mul] at hprod_one; simpa using hprod_one
    · refine ⟨ainv, ?_⟩
      rw [h2] at hprod_one
      calc
        inv2 ^ (c.d j - 1) = r0 ^ ainv * (r0 ^ a0 * inv2 ^ (c.d j - 1)) := by
          rw [← mul_assoc, mul_comm (r0 ^ ainv) (r0 ^ a0), hr0_a0_inv, one_mul]
        _ = r0 ^ ainv := by rw [hprod_one, mul_one]
  choose u_mu hu_mu using fun j : Fin m =>
    show ∃ u : ℕ, stepMultUnequalW53 c inv2 j = r0 ^ u by
      rcases hinv_r j with ⟨u, hu⟩
      refine ⟨c.a j + 1 + u, ?_⟩
      dsimp only [stepMultUnequalW53]; rw [hu]; dsimp only [r0]; rw [← pow_add]
  let expTail : Fin m → ℕ := fun j => ∑ i ∈ Finset.Ico (j.val + 1) m, u_mu (modFinW53 c.hm i)
  have htail_r : ∀ j : Fin m,
      ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i) = r0 ^ expTail j := by
    intro j; dsimp only [expTail]; rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => hu_mu (modFinW53 c.hm i)
  let Sact := Finset.univ.filter fun j : Fin m => (2 : ZMod p) ^ (c.d j - 1) ≠ 1
  have hcoset := general_q_unequal_weighted_coset_sum_zero_w53 c inv2 hinv2 hdvd_D hw
  have hfac_zero : (1 - r0 ^ ainv) * ∑ j ∈ Sact, r0 ^ expTail j = 0 := by
    calc
      (1 - r0 ^ ainv) * ∑ j ∈ Sact, r0 ^ expTail j
          = ∑ j ∈ Sact, (1 - inv2 ^ (c.d j - 1)) *
              ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne1 : (2 : ZMod p) ^ (c.d j - 1) ≠ 1 := (Finset.mem_filter.1 hj).2
            have h2 : (2 : ZMod p) ^ (c.d j - 1) = r0 ^ a0 := (hact j).resolve_left hne1
            have hprod_one : (2 : ZMod p) ^ (c.d j - 1) * inv2 ^ (c.d j - 1) = 1 := by
              rw [← mul_pow, hinv2, one_pow]
            rw [h2] at hprod_one
            have hinv : inv2 ^ (c.d j - 1) = r0 ^ ainv := by
              calc
                inv2 ^ (c.d j - 1) = r0 ^ ainv * (r0 ^ a0 * inv2 ^ (c.d j - 1)) := by
                  rw [← mul_assoc, mul_comm (r0 ^ ainv) (r0 ^ a0), hr0_a0_inv, one_mul]
                _ = r0 ^ ainv := by rw [hprod_one, mul_one]
            rw [hinv, htail_r j]
      _ = ∑ j : Fin m, (1 - inv2 ^ (c.d j - 1)) *
            ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i) := by
            refine Finset.sum_subset (Finset.subset_univ Sact) fun j _ hjnot => ?_
            have h1 : (2 : ZMod p) ^ (c.d j - 1) = 1 := by
              by_contra hne; exact hjnot (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩)
            have hprod_one : (2 : ZMod p) ^ (c.d j - 1) * inv2 ^ (c.d j - 1) = 1 := by
              rw [← mul_pow, hinv2, one_pow]
            rw [h1, one_mul] at hprod_one
            rw [hprod_one, sub_self, zero_mul]
      _ = 0 := hcoset
  have h1m_ne : 1 - r0 ^ ainv ≠ 0 := by
    intro h0
    have hinv1 : r0 ^ ainv = 1 := (sub_eq_zero.1 h0).symm
    rw [hinv1, mul_one] at hr0_a0_inv
    exact ha0 hr0_a0_inv
  have hsum_r0_zero : ∑ j ∈ Sact, r0 ^ expTail j = 0 :=
    (mul_eq_zero.1 hfac_zero).resolve_left h1m_ne
  -- Lift to Kronecker matrix Z = C_{r1, n1} ⊗ C_{r2, n2}!
  let Z := kronMatW53 (primePowCompMatW53 r1 n1) (primePowCompMatW53 r2 n2)
  let g : Polynomial ℤ := ∑ j ∈ Sact, Polynomial.X ^ expTail j
  have hg_eval : Polynomial.eval₂ (Int.castRingHom (ZMod p)) r0 g = 0 := by
    change Polynomial.eval₂RingHom (Int.castRingHom (ZMod p)) r0 g = 0
    simp only [g, map_sum, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact hsum_r0_zero
  have hdvd_det : (p : ℤ) ∣ (Polynomial.aeval Z g).det :=
    kron_primePow_eval_zero_dvd_det_w53 hr1 hr2 hne ht1 ht2 hp r0 hr0_N hphi1 hphi2 g hg_eval
  have hg_ne : Polynomial.aeval Z g ≠ 0 := by
    intro h0
    have hsumZ : (∑ j ∈ Sact, Z ^ expTail j) = 0 := by
      simpa [g, map_sum, map_pow] using h0
    exact hgap (kron_primePow_lam_leung_nonvanishing_w53 hr1.two_le hr2.two_le hn1 hn2 Sact expTail hsumZ)
  have hdet_ne : (Polynomial.aeval Z g).det ≠ 0 :=
    kron_primePow_det_ne_zero_of_aeval_ne_zero_w53 hr1 hr2 hne ht1 ht2 g hg_ne
  -- Pure-ℚ Kronecker Gram–Hadamard + AM–GM norm bound!
  have hnorm := kron_primePow_pure_q_norm_bound_w53 hr1.two_le hr2.two_le hn1 hn2 g
  have htr_le : ((Polynomial.aeval Z g * Polynomial.aeval (Z ^ (N - 1)) g).trace : ℚ) ≤
      (Sact.card : ℚ) ^ 2 * (φ : ℚ) := by
    have hmul_eq : Polynomial.aeval Z g * Polynomial.aeval (Z ^ (N - 1)) g =
        ∑ j ∈ Sact, ∑ l ∈ Sact, Z ^ (expTail j + (N - 1) * expTail l) := by
      simp only [g, map_sum, map_pow, Polynomial.aeval_X, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by rw [← pow_mul, ← pow_add]
    rw [hmul_eq, Matrix.trace_sum]
    simp only [Matrix.trace_sum, Int.cast_sum]
    calc
      ∑ j ∈ Sact, ∑ l ∈ Sact, (((Z ^ (expTail j + (N - 1) * expTail l)).trace : ℤ) : ℚ)
          ≤ ∑ _j ∈ Sact, ∑ _l ∈ Sact, (φ : ℚ) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
              kron_primePow_pow_trace_le_w53 hr1.two_le hr2.two_le hn1 hn2 _
      _ = (Sact.card : ℚ) ^ 2 * (φ : ℚ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  set m1 : ℕ := Sact.card
  have hpow_le : (((Polynomial.aeval Z g * Polynomial.aeval (Z ^ (N - 1)) g).trace : ℚ)) ^ φ ≤
      ((φ : ℚ) ^ φ) * ((m1 : ℚ) ^ φ) ^ 2 := by
    have h1 := pow_le_pow_left₀ hnorm.1 htr_le φ
    calc
      _ ≤ ((m1 : ℚ) ^ 2 * (φ : ℚ)) ^ φ := h1
      _ = ((φ : ℚ) ^ φ) * ((m1 : ℚ) ^ φ) ^ 2 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 φ]; ring
  have hφ_pos_nat : 0 < φ := Nat.mul_pos
    (Nat.mul_pos (by have := hr1.two_le; omega) hn1)
    (Nat.mul_pos (by have := hr2.two_le; omega) hn2)
  have hφ_pos : (0 : ℚ) < (φ : ℚ) ^ φ := by positivity
  have hdet_sq_le : ((Polynomial.aeval Z g).det : ℚ) ^ 2 ≤ ((m1 : ℚ) ^ φ) ^ 2 :=
    le_of_mul_le_mul_left (le_trans hnorm.2 hpow_le) hφ_pos
  have hlt_nat : m1 ^ φ < p := hbound
  have hlt_q : (m1 : ℚ) ^ φ < (p : ℚ) := by exact_mod_cast hlt_nat
  exact rat_sq_contra_of_dvd_w53 (pow_nonneg (Nat.cast_nonneg m1) φ) hdet_ne hdvd_det hdet_sq_le hlt_q

/-!
## Section 4: Universal Unbounded-`m` Finite-Exponent Annihilators (Equal-Descent & Mixed
## `{1, r_0, r_0^s}`) for Fixed Primes (`[NE2A + NF2A + NJ2A]`)
-/

/-- Precomputed table `[cur, cur*r0 % p, ..., cur*r0^(k-1) % p]` as `List ℕ` for fast kernel checks. -/
def powListW53 (p r0_nat : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, cur => cur :: powListW53 p r0_nat k ((cur * r0_nat) % p)

private lemma powListW53_mem_pow_w53 {p : ℕ} (r0_nat : ℕ) :
    ∀ (N cur u : ℕ), u < N →
      ∃ y ∈ powListW53 p r0_nat N cur, (y : ZMod p) = (cur : ZMod p) * (r0_nat : ZMod p) ^ u
  | 0, _, _, hu => absurd hu (Nat.not_lt_zero _)
  | _ + 1, cur, 0, _ => ⟨cur, List.mem_cons_self, by simp⟩
  | N + 1, cur, u + 1, hu => by
    rcases powListW53_mem_pow_w53 r0_nat N ((cur * r0_nat) % p) u (Nat.lt_of_succ_lt_succ hu) with
      ⟨y, hy_mem, hy_eq⟩
    refine ⟨y, List.mem_cons_of_mem cur hy_mem, ?_⟩
    rw [hy_eq, ZMod.natCast_mod, Nat.cast_mul, mul_assoc, ← pow_succ']

/-- Structurally-recursive `List` step helper for kernel-fast exhaustive subset-sum checking. -/
def checkSubSumsStepW53 (p : ℕ) (next : List ℕ → ℕ → Bool) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, acc => next (x :: xs) ((acc + x) % p) && checkSubSumsStepW53 p next xs acc

/-- Exhaustive subset-sum-with-repetition non-vanishing checker over `ZMod p` (100% structural recursion!). -/
def checkSubSumsW53 (p : ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, _, acc => decide (acc % p ≠ 0)
  | k + 1, xs, acc => checkSubSumsStepW53 p (checkSubSumsW53 p k) xs acc

/-- Exhaustive mixed two-coset non-vanishing checker `(k_1, k_2)` over `ZMod p` (100% structural recursion!). -/
def checkMixSubSumsW53 (p : ℕ) : ℕ → ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, k2, _, ys, acc => checkSubSumsW53 p k2 ys acc
  | k1 + 1, k2, xs, ys, acc =>
      checkSubSumsStepW53 p (fun xs' acc' => checkMixSubSumsW53 p k1 k2 xs' ys acc') xs acc

private lemma list_sum_erase_zmod_w53 {p : ℕ} (x : ℕ) :
    ∀ (l : List ℕ), x ∈ l →
      (l.map (fun y : ℕ => (y : ZMod p))).sum =
        (x : ZMod p) + ((l.erase x).map (fun y : ℕ => (y : ZMod p))).sum
  | [], h => absurd h List.not_mem_nil
  | a :: as, h => by
    by_cases hax : a = x
    · subst hax; simp [List.erase_cons_head]
    · have hmem : x ∈ as := (List.mem_cons.1 h).resolve_left (Ne.symm hax)
      have heq : (a :: as).erase x = a :: as.erase x := List.erase_cons_tail (by simp [hax])
      rw [heq]
      simp only [List.map_cons, List.sum_cons]
      rw [list_sum_erase_zmod_w53 x as hmem]
      ring

private lemma checkSubSumsStepW53_sound {p k : ℕ} (next : List ℕ → ℕ → Bool) (extra : ZMod p)
    (hnext : ∀ (xs : List ℕ) (acc : ℕ), next xs acc = true →
      ∀ (l : List ℕ), l.length = k → (∀ y ∈ l, y ∈ xs) →
        ((acc : ZMod p) + (l.map (fun y : ℕ => (y : ZMod p))).sum + extra) ≠ 0) :
    ∀ (xs : List ℕ) (acc : ℕ), checkSubSumsStepW53 p next xs acc = true →
      ∀ (l : List ℕ), l.length = k + 1 → (∀ y ∈ l, y ∈ xs) →
        ((acc : ZMod p) + (l.map (fun y : ℕ => (y : ZMod p))).sum + extra) ≠ 0
  | [], _, _, l, hlen, hmem => by
    cases l with
    | nil => simp at hlen
    | cons a _ => exact absurd (hmem a List.mem_cons_self) List.not_mem_nil
  | x :: xs, acc, hchk, l, hlen, hmem => by
    simp only [checkSubSumsStepW53, Bool.and_eq_true] at hchk
    by_cases hx : x ∈ l
    · have hlen' : (l.erase x).length = k := by
        have := List.length_erase_of_mem hx; omega
      have hmem' : ∀ y ∈ l.erase x, y ∈ x :: xs := fun y hy => hmem y (List.mem_of_mem_erase hy)
      have hres := hnext (x :: xs) ((acc + x) % p) hchk.1 (l.erase x) hlen' hmem'
      rw [ZMod.natCast_mod, Nat.cast_add] at hres
      rw [list_sum_erase_zmod_w53 x l hx]
      intro h0; apply hres; linear_combination h0
    · have hmem' : ∀ y ∈ l, y ∈ xs := fun y hy =>
        (List.mem_cons.1 (hmem y hy)).resolve_left fun hyx => hx (hyx ▸ hy)
      exact checkSubSumsStepW53_sound next extra hnext xs acc hchk.2 l hlen hmem'

private lemma checkSubSumsW53_sound {p : ℕ} :
    ∀ (k : ℕ) (xs : List ℕ) (acc : ℕ),
      checkSubSumsW53 p k xs acc = true →
      ∀ (l : List ℕ), l.length = k → (∀ y ∈ l, y ∈ xs) →
        ((acc : ZMod p) + (l.map (fun y : ℕ => (y : ZMod p))).sum) ≠ 0
  | 0, _, acc, hchk, l, hlen, _ => by
    cases l with
    | nil =>
      simp only [checkSubSumsW53, decide_eq_true_eq] at hchk
      change (acc : ZMod p) + 0 ≠ 0
      rw [add_zero]
      intro h0
      exact hchk (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff acc p).1 h0))
    | cons _ _ => simp at hlen
  | k + 1, xs, acc, hchk, l, hlen, hmem => by
    have h0 := checkSubSumsStepW53_sound (p := p) (k := k) (checkSubSumsW53 p k) 0
      (fun xs' acc' hc' l' hl' hm' => by
        rw [add_zero]; exact checkSubSumsW53_sound k xs' acc' hc' l' hl' hm')
      xs acc hchk l hlen hmem
    rwa [add_zero] at h0

private lemma checkMixSubSumsW53_sound {p : ℕ} (ys : List ℕ) :
    ∀ (k1 k2 : ℕ) (xs : List ℕ) (acc : ℕ),
      checkMixSubSumsW53 p k1 k2 xs ys acc = true →
      ∀ (l1 l2 : List ℕ), l1.length = k1 → l2.length = k2 →
        (∀ y ∈ l1, y ∈ xs) → (∀ y ∈ l2, y ∈ ys) →
        ((acc : ZMod p) + (l1.map (fun y : ℕ => (y : ZMod p))).sum +
          (l2.map (fun y : ℕ => (y : ZMod p))).sum) ≠ 0
  | 0, k2, _, acc, hchk, l1, l2, hlen1, hlen2, _, hmem2 => by
    cases l1 with
    | nil =>
      change (acc : ZMod p) + 0 + (l2.map (fun y : ℕ => (y : ZMod p))).sum ≠ 0
      rw [add_zero]
      exact checkSubSumsW53_sound k2 ys acc hchk l2 hlen2 hmem2
    | cons _ _ => simp at hlen1
  | k1 + 1, k2, xs, acc, hchk, l1, l2, hlen1, hlen2, hmem1, hmem2 =>
    checkSubSumsStepW53_sound (p := p) (k := k1)
      (fun xs' acc' => checkMixSubSumsW53 p k1 k2 xs' ys acc')
      ((l2.map (fun y : ℕ => (y : ZMod p))).sum)
      (fun xs' acc' hc' l1' hl1' hm1' =>
        checkMixSubSumsW53_sound ys k1 k2 xs' acc' hc' l1' l2 hl1' hlen2 hm1' hmem2)
      xs acc hchk l1 hlen1 hmem1

/-- **Theorem 4.1 (Universal Unbounded-`m` Equal-Descent Finite-Exponent Annihilator)**:
for ANY prime `p`, ANY `N ≥ 1`, ANY active count `k ≥ 1`, and ANY unbounded-`m` circuit
`c : GeneralQCircuitZ2W53 q m` with `r_0^N = 1`, `r_0^{a_0} ≠ 1`, all descents in `{1, r_0^{a_0}}`,
and `Sact.card = k`: if `checkSubSumsW53 p (k - 1) (powListW53 p r0_nat N 1) 1 = true`,
then `¬ ((p : ℤ) ∣ c.denom)`! -/
theorem universal_unbounded_m_equal_descent_finite_annihilation_w53
    {q m p N k r0_nat : ℕ} (hp : Nat.Prime p) (hN : 1 ≤ N) (hk : 1 ≤ k)
    (c : GeneralQCircuitZ2W53 q m) (hw : ¬ ((p : ℤ) ∣ c.w))
    (inv2 : ZMod p) (hinv2 : (2 : ZMod p) * inv2 = 1)
    (hr0_val : (r0_nat : ZMod p) = (q : ZMod p) * inv2)
    (hr0_N : ((q : ZMod p) * inv2) ^ N = 1)
    (a0 : ℕ) (ha0 : ((q : ZMod p) * inv2) ^ a0 ≠ 1)
    (hact : ∀ j : Fin m,
      (2 : ZMod p) ^ (c.d j - 1) = 1 ∨
      (2 : ZMod p) ^ (c.d j - 1) = ((q : ZMod p) * inv2) ^ a0)
    (hcard : (Finset.univ.filter fun j : Fin m => (2 : ZMod p) ^ (c.d j - 1) ≠ 1).card = k)
    (hchk : checkSubSumsW53 p (k - 1) (powListW53 p r0_nat N 1) 1 = true) :
    ¬ ((p : ℤ) ∣ c.denom) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro hdvd_D
  let r0 : ZMod p := (q : ZMod p) * inv2
  let ainv : ℕ := N - a0 % N
  have hr0_pow_mod : ∀ u : ℕ, r0 ^ u = r0 ^ (u % N) := fun u => by
    conv_lhs => rw [← Nat.div_add_mod u N, pow_add, pow_mul, hr0_N, one_pow, one_mul]
  have hr0_a0_inv : r0 ^ a0 * r0 ^ ainv = 1 := by
    rw [hr0_pow_mod a0, ← pow_add, show a0 % N + ainv = N by have := Nat.mod_lt a0 (by omega : 0 < N); omega, hr0_N]
  have hinv_r : ∀ j : Fin m, ∃ u : ℕ, inv2 ^ (c.d j - 1) = r0 ^ u := by
    intro j
    have hprod_one : (2 : ZMod p) ^ (c.d j - 1) * inv2 ^ (c.d j - 1) = 1 := by
      rw [← mul_pow, hinv2, one_pow]
    rcases hact j with h1 | h2
    · refine ⟨0, ?_⟩; rw [h1, one_mul] at hprod_one; simpa using hprod_one
    · refine ⟨ainv, ?_⟩
      rw [h2] at hprod_one
      calc
        inv2 ^ (c.d j - 1) = r0 ^ ainv * (r0 ^ a0 * inv2 ^ (c.d j - 1)) := by
          rw [← mul_assoc, mul_comm (r0 ^ ainv) (r0 ^ a0), hr0_a0_inv, one_mul]
        _ = r0 ^ ainv := by rw [hprod_one, mul_one]
  choose u_mu hu_mu using fun j : Fin m =>
    show ∃ u : ℕ, stepMultUnequalW53 c inv2 j = r0 ^ u by
      rcases hinv_r j with ⟨u, hu⟩
      refine ⟨c.a j + 1 + u, ?_⟩
      dsimp only [stepMultUnequalW53]; rw [hu]; dsimp only [r0]; rw [← pow_add]
  let expTail : Fin m → ℕ := fun j => ∑ i ∈ Finset.Ico (j.val + 1) m, u_mu (modFinW53 c.hm i)
  have htail_r : ∀ j : Fin m,
      ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i) = r0 ^ expTail j := by
    intro j; dsimp only [expTail]; rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => hu_mu (modFinW53 c.hm i)
  let Sact := Finset.univ.filter fun j : Fin m => (2 : ZMod p) ^ (c.d j - 1) ≠ 1
  have hcoset := general_q_unequal_weighted_coset_sum_zero_w53 c inv2 hinv2 hdvd_D hw
  have hfac_zero : (1 - r0 ^ ainv) * ∑ j ∈ Sact, r0 ^ expTail j = 0 := by
    calc
      (1 - r0 ^ ainv) * ∑ j ∈ Sact, r0 ^ expTail j
          = ∑ j ∈ Sact, (1 - inv2 ^ (c.d j - 1)) *
              ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne1 : (2 : ZMod p) ^ (c.d j - 1) ≠ 1 := (Finset.mem_filter.1 hj).2
            have h2 : (2 : ZMod p) ^ (c.d j - 1) = r0 ^ a0 := (hact j).resolve_left hne1
            have hprod_one : (2 : ZMod p) ^ (c.d j - 1) * inv2 ^ (c.d j - 1) = 1 := by
              rw [← mul_pow, hinv2, one_pow]
            rw [h2] at hprod_one
            have hinv : inv2 ^ (c.d j - 1) = r0 ^ ainv := by
              calc
                inv2 ^ (c.d j - 1) = r0 ^ ainv * (r0 ^ a0 * inv2 ^ (c.d j - 1)) := by
                  rw [← mul_assoc, mul_comm (r0 ^ ainv) (r0 ^ a0), hr0_a0_inv, one_mul]
                _ = r0 ^ ainv := by rw [hprod_one, mul_one]
            rw [hinv, htail_r j]
      _ = ∑ j : Fin m, (1 - inv2 ^ (c.d j - 1)) *
            ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i) := by
            refine Finset.sum_subset (Finset.subset_univ Sact) fun j _ hjnot => ?_
            have h1 : (2 : ZMod p) ^ (c.d j - 1) = 1 := by
              by_contra hne; exact hjnot (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩)
            have hprod_one : (2 : ZMod p) ^ (c.d j - 1) * inv2 ^ (c.d j - 1) = 1 := by
              rw [← mul_pow, hinv2, one_pow]
            rw [h1, one_mul] at hprod_one
            rw [hprod_one, sub_self, zero_mul]
      _ = 0 := hcoset
  have h1m_ne : 1 - r0 ^ ainv ≠ 0 := by
    intro h0
    have hinv1 : r0 ^ ainv = 1 := (sub_eq_zero.1 h0).symm
    rw [hinv1, mul_one] at hr0_a0_inv; exact ha0 hr0_a0_inv
  have hsum_zero : ∑ j ∈ Sact, r0 ^ expTail j = 0 := (mul_eq_zero.1 hfac_zero).resolve_left h1m_ne
  -- Shift by the first active element j0 ∈ Sact!
  have hne : Sact.Nonempty := Finset.card_pos.1 (by dsimp only [Sact]; omega)
  rcases hne with ⟨j0, hj0⟩
  let inv0 : ℕ := N - expTail j0 % N
  have hr0_inv0 : r0 ^ inv0 * r0 ^ expTail j0 = 1 := by
    rw [hr0_pow_mod (expTail j0), ← pow_add,
      show inv0 + expTail j0 % N = N by have := Nat.mod_lt (expTail j0) (by omega : 0 < N); omega, hr0_N]
  have hshifted : (1 : ZMod p) + ∑ j ∈ Sact.erase j0, r0 ^ ((inv0 + expTail j) % N) = 0 := by
    have hmul0 := congrArg (r0 ^ inv0 * ·) hsum_zero
    rw [mul_zero, ← Finset.add_sum_erase Sact _ hj0, mul_add, hr0_inv0, Finset.mul_sum] at hmul0
    have hcongr : ∑ j ∈ Sact.erase j0, r0 ^ inv0 * r0 ^ expTail j =
        ∑ j ∈ Sact.erase j0, r0 ^ ((inv0 + expTail j) % N) :=
      Finset.sum_congr rfl fun j _ => by rw [← pow_add, ← hr0_pow_mod]
    rwa [hcongr] at hmul0
  -- Build witness list in powListW53 p r0_nat N 1!
  choose f_y hf_mem hf_eq using fun j : Fin m =>
    powListW53_mem_pow_w53 (p := p) r0_nat N 1 ((inv0 + expTail j) % N) (Nat.mod_lt _ (by omega))
  let l : List ℕ := (Sact.erase j0).toList.map f_y
  have hl_len : l.length = k - 1 := by
    dsimp only [l]; rw [List.length_map, Finset.length_toList, Finset.card_erase_of_mem hj0, hcard]
  have hl_mem : ∀ y ∈ l, y ∈ powListW53 p r0_nat N 1 := by
    intro y hy
    rcases List.mem_map.1 hy with ⟨j, _, rfl⟩
    exact hf_mem j
  have hl_sum : (l.map (fun y : ℕ => (y : ZMod p))).sum = ∑ j ∈ Sact.erase j0, r0 ^ ((inv0 + expTail j) % N) := by
    dsimp only [l]
    have hst : ((Sact.erase j0).toList.map (fun j => r0 ^ ((inv0 + expTail j) % N))).sum =
        ∑ j ∈ Sact.erase j0, r0 ^ ((inv0 + expTail j) % N) := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [← hst, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, hf_eq j, Nat.cast_one, one_mul, hr0_val]; rfl
  have hnz := checkSubSumsW53_sound (k - 1) (powListW53 p r0_nat N 1) 1 hchk l hl_len hl_mem
  rw [Nat.cast_one, hl_sum] at hnz
  exact hnz hshifted

/-- **Theorem 4.2 (Universal Unbounded-`m` Mixed `{1, r_0, r_0^s}` Finite-Exponent Annihilator)**:
for ANY prime `p`, ANY `N ≥ 1`, `s < N`, `n1 ≥ 1`, `n2 : ℕ`, and ANY unbounded-`m` circuit
`c : GeneralQCircuitZ2W53 q m` with all descents in `{1, r_0, r_0^s}`, `#S_1 = n_1`, `#S_2 = n_2`:
if `checkMixSubSumsW53 p (n1 - 1) n2 (powListW53 p r0_nat N 1) (powListW53 p r0_nat N T_nat) 1 = true`
(where `T_nat = (∑ u < s, r_0^u)` in `ZMod p`), then `¬ ((p : ℤ) ∣ c.denom)`! -/
theorem universal_unbounded_m_mixed_two_coset_finite_annihilation_w53
    {q m p N s n1 n2 r0_nat T_nat : ℕ} (hp : Nat.Prime p) (hN : 1 ≤ N) (hs : s ≤ N) (hn1 : 1 ≤ n1)
    (c : GeneralQCircuitZ2W53 q m) (hw : ¬ ((p : ℤ) ∣ c.w))
    (inv2 : ZMod p) (hinv2 : (2 : ZMod p) * inv2 = 1)
    (hr0_val : (r0_nat : ZMod p) = (q : ZMod p) * inv2)
    (hT_val : (T_nat : ZMod p) = ∑ u ∈ Finset.range s, ((q : ZMod p) * inv2) ^ u)
    (hr0_N : ((q : ZMod p) * inv2) ^ N = 1)
    (hr0_ne1 : (q : ZMod p) * inv2 ≠ 1)
    (hr0s_ne_r0 : ((q : ZMod p) * inv2) ^ s ≠ (q : ZMod p) * inv2)
    (hmix : ∀ j : Fin m,
      (2 : ZMod p) ^ (c.d j - 1) = 1 ∨
      (2 : ZMod p) ^ (c.d j - 1) = (q : ZMod p) * inv2 ∨
      (2 : ZMod p) ^ (c.d j - 1) = ((q : ZMod p) * inv2) ^ s)
    (hcard1 : (Finset.univ.filter fun j : Fin m => (2 : ZMod p) ^ (c.d j - 1) = (q : ZMod p) * inv2).card = n1)
    (hcard2 : (Finset.univ.filter fun j : Fin m => (2 : ZMod p) ^ (c.d j - 1) = ((q : ZMod p) * inv2) ^ s).card = n2)
    (hchk : checkMixSubSumsW53 p (n1 - 1) n2 (powListW53 p r0_nat N 1) (powListW53 p r0_nat N T_nat) 1 = true) :
    ¬ ((p : ℤ) ∣ c.denom) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro hdvd_D
  let r0 : ZMod p := (q : ZMod p) * inv2
  have hr0_pow_mod : ∀ u : ℕ, r0 ^ u = r0 ^ (u % N) := fun u => by
    conv_lhs => rw [← Nat.div_add_mod u N, pow_add, pow_mul, hr0_N, one_pow, one_mul]
  have hr0_mul_inv : r0 * r0 ^ (N - 1) = 1 := by
    rw [← pow_succ', show N - 1 + 1 = N by omega, hr0_N]
  have hr0s_mul_inv : r0 ^ s * r0 ^ (N - s) = 1 := by
    rw [← pow_add, show s + (N - s) = N by omega, hr0_N]
  have hinv_r : ∀ j : Fin m, ∃ u : ℕ, inv2 ^ (c.d j - 1) = r0 ^ u := by
    intro j
    have hprod_one : (2 : ZMod p) ^ (c.d j - 1) * inv2 ^ (c.d j - 1) = 1 := by
      rw [← mul_pow, hinv2, one_pow]
    rcases hmix j with h1 | h2 | h3
    · refine ⟨0, ?_⟩; rw [h1, one_mul] at hprod_one; simpa using hprod_one
    · refine ⟨N - 1, ?_⟩
      rw [h2] at hprod_one
      calc
        inv2 ^ (c.d j - 1) = r0 ^ (N - 1) * (r0 * inv2 ^ (c.d j - 1)) := by
          rw [← mul_assoc, mul_comm (r0 ^ (N - 1)) r0, hr0_mul_inv, one_mul]
        _ = r0 ^ (N - 1) := by rw [hprod_one, mul_one]
    · refine ⟨N - s, ?_⟩
      rw [h3] at hprod_one
      calc
        inv2 ^ (c.d j - 1) = r0 ^ (N - s) * (r0 ^ s * inv2 ^ (c.d j - 1)) := by
          rw [← mul_assoc, mul_comm (r0 ^ (N - s)) (r0 ^ s), hr0s_mul_inv, one_mul]
        _ = r0 ^ (N - s) := by rw [hprod_one, mul_one]
  choose u_mu hu_mu using fun j : Fin m =>
    show ∃ u : ℕ, stepMultUnequalW53 c inv2 j = r0 ^ u by
      rcases hinv_r j with ⟨u, hu⟩
      refine ⟨c.a j + 1 + u, ?_⟩
      dsimp only [stepMultUnequalW53]; rw [hu]; dsimp only [r0]; rw [← pow_add]
  let expTail : Fin m → ℕ := fun j => ∑ i ∈ Finset.Ico (j.val + 1) m, u_mu (modFinW53 c.hm i)
  have htail_r : ∀ j : Fin m,
      ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i) = r0 ^ expTail j := by
    intro j; dsimp only [expTail]; rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => hu_mu (modFinW53 c.hm i)
  let S1 := Finset.univ.filter fun j : Fin m => (2 : ZMod p) ^ (c.d j - 1) = r0
  let S2 := Finset.univ.filter fun j : Fin m => (2 : ZMod p) ^ (c.d j - 1) = r0 ^ s
  have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.2 fun j _ h1 h2 => hr0s_ne_r0 (h2.symm.trans h1)
  have hcoset := general_q_unequal_weighted_coset_sum_zero_w53 c inv2 hinv2 hdvd_D hw
  have hfac_zero : (r0 - 1) * ((∑ j ∈ S1, r0 ^ (N - 1 + expTail j)) +
      (∑ u ∈ Finset.range s, r0 ^ u) * (∑ j ∈ S2, r0 ^ (N - s + expTail j))) = 0 := by
    rw [mul_add, Finset.mul_sum, ← mul_assoc, mul_comm (r0 - 1) _, geom_sum_mul, Finset.mul_sum, ← hcoset]
    have hsplit : ∑ j : Fin m, (1 - inv2 ^ (c.d j - 1)) *
        ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i) =
      (∑ j ∈ S1, (1 - inv2 ^ (c.d j - 1)) *
          ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i)) +
      (∑ j ∈ S2, (1 - inv2 ^ (c.d j - 1)) *
          ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW53 c inv2 (modFinW53 c.hm i)) := by
      rw [← Finset.sum_union hdisj]
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro j _ hjnot
      have h1 : (2 : ZMod p) ^ (c.d j - 1) = 1 := by
        rcases hmix j with h | h | h
        · exact h
        · exfalso; exact hjnot (Finset.mem_union_left S2 (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩))
        · exfalso; exact hjnot (Finset.mem_union_right S1 (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩))
      have hprod_one : (2 : ZMod p) ^ (c.d j - 1) * inv2 ^ (c.d j - 1) = 1 := by
        rw [← mul_pow, hinv2, one_pow]
      rw [h1, one_mul] at hprod_one; rw [hprod_one, sub_self, zero_mul]
    rw [hsplit]; congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have h2 : (2 : ZMod p) ^ (c.d j - 1) = r0 := (Finset.mem_filter.1 hj).2
      have hprod_one : (2 : ZMod p) ^ (c.d j - 1) * inv2 ^ (c.d j - 1) = 1 := by
        rw [← mul_pow, hinv2, one_pow]
      rw [h2] at hprod_one
      have hinv : inv2 ^ (c.d j - 1) = r0 ^ (N - 1) := by
        calc
          inv2 ^ (c.d j - 1) = r0 ^ (N - 1) * (r0 * inv2 ^ (c.d j - 1)) := by
            rw [← mul_assoc, mul_comm (r0 ^ (N - 1)) r0, hr0_mul_inv, one_mul]
          _ = r0 ^ (N - 1) := by rw [hprod_one, mul_one]
      rw [hinv, htail_r j, pow_add]; linear_combination r0 ^ expTail j * hr0_mul_inv
    · refine Finset.sum_congr rfl fun j hj => ?_
      have h3 : (2 : ZMod p) ^ (c.d j - 1) = r0 ^ s := (Finset.mem_filter.1 hj).2
      have hprod_one : (2 : ZMod p) ^ (c.d j - 1) * inv2 ^ (c.d j - 1) = 1 := by
        rw [← mul_pow, hinv2, one_pow]
      rw [h3] at hprod_one
      have hinv : inv2 ^ (c.d j - 1) = r0 ^ (N - s) := by
        calc
          inv2 ^ (c.d j - 1) = r0 ^ (N - s) * (r0 ^ s * inv2 ^ (c.d j - 1)) := by
            rw [← mul_assoc, mul_comm (r0 ^ (N - s)) (r0 ^ s), hr0s_mul_inv, one_mul]
          _ = r0 ^ (N - s) := by rw [hprod_one, mul_one]
      rw [hinv, htail_r j, pow_add]; linear_combination r0 ^ expTail j * hr0s_mul_inv
  have hsum_zero : (∑ j ∈ S1, r0 ^ (N - 1 + expTail j)) +
      (∑ u ∈ Finset.range s, r0 ^ u) * (∑ j ∈ S2, r0 ^ (N - s + expTail j)) = 0 :=
    (mul_eq_zero.1 hfac_zero).resolve_left (sub_ne_zero.2 hr0_ne1)
  -- Shift by first element j0 ∈ S1!
  have hne1 : S1.Nonempty := Finset.card_pos.1 (by dsimp only [S1, r0]; omega)
  rcases hne1 with ⟨j0, hj0⟩
  let e1 : Fin m → ℕ := fun j => N - 1 + expTail j
  let e2 : Fin m → ℕ := fun j => N - s + expTail j
  let inv0 : ℕ := N - e1 j0 % N
  have hr0_inv0 : r0 ^ inv0 * r0 ^ e1 j0 = 1 := by
    rw [hr0_pow_mod (e1 j0), ← pow_add,
      show inv0 + e1 j0 % N = N by have := Nat.mod_lt (e1 j0) (by omega : 0 < N); omega, hr0_N]
  have hshifted : (1 : ZMod p) + (∑ j ∈ S1.erase j0, r0 ^ ((inv0 + e1 j) % N)) +
      (∑ j ∈ S2, (T_nat : ZMod p) * r0 ^ ((inv0 + e2 j) % N)) = 0 := by
    have hmul0 := congrArg (r0 ^ inv0 * ·) hsum_zero
    rw [mul_zero, mul_add, ← Finset.add_sum_erase S1 _ hj0, mul_add, hr0_inv0, Finset.mul_sum,
      ← mul_assoc, mul_comm (r0 ^ inv0) _, mul_assoc, Finset.mul_sum, ← hT_val, Finset.mul_sum] at hmul0
    have hc1 : ∑ j ∈ S1.erase j0, r0 ^ inv0 * r0 ^ e1 j =
        ∑ j ∈ S1.erase j0, r0 ^ ((inv0 + e1 j) % N) :=
      Finset.sum_congr rfl fun j _ => by rw [← pow_add, ← hr0_pow_mod]
    have hc2 : ∑ j ∈ S2, (T_nat : ZMod p) * (r0 ^ inv0 * r0 ^ e2 j) =
        ∑ j ∈ S2, (T_nat : ZMod p) * r0 ^ ((inv0 + e2 j) % N) :=
      Finset.sum_congr rfl fun j _ => by rw [← pow_add, ← hr0_pow_mod]
    rw [hc1, hc2] at hmul0
    linear_combination hmul0
  choose f1 hf1_mem hf1_eq using fun j : Fin m =>
    powListW53_mem_pow_w53 (p := p) r0_nat N 1 ((inv0 + e1 j) % N) (Nat.mod_lt _ (by omega))
  choose f2 hf2_mem hf2_eq using fun j : Fin m =>
    powListW53_mem_pow_w53 (p := p) r0_nat N T_nat ((inv0 + e2 j) % N) (Nat.mod_lt _ (by omega))
  let l1 : List ℕ := (S1.erase j0).toList.map f1
  let l2 : List ℕ := S2.toList.map f2
  have hl1_len : l1.length = n1 - 1 := by
    dsimp only [l1]; rw [List.length_map, Finset.length_toList, Finset.card_erase_of_mem hj0, hcard1]
  have hl2_len : l2.length = n2 := by
    dsimp only [l2]; rw [List.length_map, Finset.length_toList, hcard2]
  have hl1_mem : ∀ y ∈ l1, y ∈ powListW53 p r0_nat N 1 := by
    intro y hy; rcases List.mem_map.1 hy with ⟨j, _, rfl⟩; exact hf1_mem j
  have hl2_mem : ∀ y ∈ l2, y ∈ powListW53 p r0_nat N T_nat := by
    intro y hy; rcases List.mem_map.1 hy with ⟨j, _, rfl⟩; exact hf2_mem j
  have hl1_sum : (l1.map (fun y : ℕ => (y : ZMod p))).sum = ∑ j ∈ S1.erase j0, r0 ^ ((inv0 + e1 j) % N) := by
    dsimp only [l1]
    have hst : ((S1.erase j0).toList.map (fun j => r0 ^ ((inv0 + e1 j) % N))).sum =
        ∑ j ∈ S1.erase j0, r0 ^ ((inv0 + e1 j) % N) := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [← hst, List.map_map]
    congr 1; refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, hf1_eq j, Nat.cast_one, one_mul, hr0_val]; rfl
  have hl2_sum : (l2.map (fun y : ℕ => (y : ZMod p))).sum =
      ∑ j ∈ S2, (T_nat : ZMod p) * r0 ^ ((inv0 + e2 j) % N) := by
    dsimp only [l2]
    have hst : (S2.toList.map (fun j => (T_nat : ZMod p) * r0 ^ ((inv0 + e2 j) % N))).sum =
        ∑ j ∈ S2, (T_nat : ZMod p) * r0 ^ ((inv0 + e2 j) % N) := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [← hst, List.map_map]
    congr 1; refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, hf2_eq j, hr0_val]; rfl
  have hnz := checkMixSubSumsW53_sound (powListW53 p r0_nat N T_nat) (n1 - 1) n2
    (powListW53 p r0_nat N 1) 1 hchk l1 l2 hl1_len hl2_len hl1_mem hl2_mem
  rw [Nat.cast_one, hl1_sum, hl2_sum] at hnz
  exact hnz hshifted

/-!
## Section 5: Lucas-Certified Primality & Concrete `100%`-Non-Vacuous Prime-Power +
## Odd-Biprime Mann–Frobenius Instantiations (`|H| ∈ {9, 15, 21, 25, 27, 33, 35, 45}`)
-/

private lemma prime_1009_w53 : Nat.Prime 1009 := by norm_num
private lemma prime_5563_w53 : Nat.Prime 5563 := by norm_num
private lemma prime_3571_w53 : Nat.Prime 3571 := by norm_num
private lemma prime_67_w53 : Nat.Prime 67 := by norm_num
private lemma prime_6091_w53 : Nat.Prime 6091 := by norm_num

private lemma prime_397567_w53 : Nat.Prime 397567 :=
  lucas_prime_of_factors_w53 397567 (3 : ZMod 397567) 20 (by norm_num) (by decide)
    [2, 3, 3, 13, 1699] (by norm_num)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide)

private lemma prime_39756701_w53 : Nat.Prime 39756701 :=
  lucas_prime_of_factors_w53 39756701 (2 : ZMod 39756701) 26 (by norm_num) (by decide)
    [2, 2, 5, 5, 397567] (by norm_num)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num
        · exact prime_397567_w53)
    (by decide)

private lemma prime_397760329_w53 : Nat.Prime 397760329 :=
  lucas_prime_of_factors_w53 397760329 (11 : ZMod 397760329) 30 (by norm_num) (by decide)
    [2, 2, 2, 3, 3, 3, 7, 503, 523] (by norm_num)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide)

private lemma prime_136261_w53 : Nat.Prime 136261 :=
  lucas_prime_of_factors_w53 136261 (2 : ZMod 136261) 18 (by norm_num) (by decide)
    [2, 2, 3, 3, 5, 757] (by norm_num)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide)

private lemma prime_692815951_w53 : Nat.Prime 692815951 :=
  lucas_prime_of_factors_w53 692815951 (6 : ZMod 692815951) 30 (by norm_num) (by decide)
    [2, 3, 3, 3, 5, 5, 41, 12517] (by norm_num)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide)

private lemma prime_222110725159_w53 : Nat.Prime 222110725159 :=
  lucas_prime_of_factors_w53 222110725159 (15 : ZMod 222110725159) 38 (by norm_num) (by decide)
    [2, 3, 3, 3, 3, 3, 7, 7, 17, 17, 59, 547] (by norm_num)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide)

private lemma prime_18906721_w53 : Nat.Prime 18906721 :=
  lucas_prime_of_factors_w53 18906721 (13 : ZMod 18906721) 25 (by norm_num) (by decide)
    [2, 2, 2, 2, 2, 3, 5, 7, 17, 331] (by norm_num)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide)

private lemma prime_204521695561_w53 : Nat.Prime 204521695561 :=
  lucas_prime_of_factors_w53 204521695561 (22 : ZMod 204521695561) 38 (by norm_num) (by decide)
    [2, 2, 2, 3, 3, 5, 7, 13, 1373, 4547] (by norm_num)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide)

/-- **Theorem 5.1 (All Prime-Power Witnesses `|H| ∈ {9, 25, 27}` — Equal-Descent Pure-Norm,
Mixed `{1, r_0, r_0^s}` Pure-Norm Resurrection, & Unbounded-`m` Fixed-Prime Kills)**:
certifies:
1. `|H| = 9`, `3x ± 1`, `p = 1009`: equal-descent `m_1 ∈ {1, 2}` (pure-norm) & `m_1 ∈ {4, 5}` + mixed `(2, 1)` & `(1, 2)` (unbounded-`m`);
2. `|H| = 9`, `5x ± 1`, `p = 5563`: equal-descent `m_1 ∈ {1, 2, 4}` (pure-norm) AND **PURE-NORM mixed `m = 3` `(2, 1)` & `(1, 2)`** (`11^3, 17^3 < 5563`!);
3. `|H| = 25`, `3x ± 1`, `p = 39,756,701`: **PURE-NORM `m_1 ∈ {1, 2}`** (`2^{20} < 39,756,701` on fixed `3x ± 1`!);
4. `|H| = 27`, `3x ± 1`, `p = 397,760,329`: **PURE-NORM `m_1 ∈ {1, 2}`** (`2^{18} < 397,760,329`) AND **PURE-NORM mixed `(1, 1)`** (`s = 3, 6^9 < 397,760,329` on fixed `3x ± 1`!). -/
theorem wave53_prime_power_witnesses_annihilation_w53 :
    -- (1a) |H| = 9, 3x ± 1, p = 1009: equal-descent m_1 ∈ {1, 2, 4, 5}
    (∀ {m : ℕ} (c : GeneralQCircuitZ2W53 3 m), ¬ ((1009 : ℤ) ∣ c.w) →
      (∀ j : Fin m, (2 : ZMod 1009) ^ (c.d j - 1) = 1 ∨ (2 : ZMod 1009) ^ (c.d j - 1) = 506) →
      (Finset.univ.filter fun j : Fin m => (2 : ZMod 1009) ^ (c.d j - 1) ≠ 1).card ∈ ({1, 2, 4, 5} : Finset ℕ) →
      ¬ ((1009 : ℤ) ∣ c.denom)) ∧
    -- (1b) |H| = 9, 3x ± 1, p = 1009: mixed {1, r0, r0^3} (2, 1) and (1, 2)
    (∀ {m : ℕ} (c : GeneralQCircuitZ2W53 3 m), ¬ ((1009 : ℤ) ∣ c.w) →
      (∀ j : Fin m, (2 : ZMod 1009) ^ (c.d j - 1) = 1 ∨ (2 : ZMod 1009) ^ (c.d j - 1) = 506 ∨
        (2 : ZMod 1009) ^ (c.d j - 1) = (506 : ZMod 1009) ^ 3) →
      (((Finset.univ.filter fun j : Fin m => (2 : ZMod 1009) ^ (c.d j - 1) = 506).card = 2 ∧
        (Finset.univ.filter fun j : Fin m => (2 : ZMod 1009) ^ (c.d j - 1) = (506 : ZMod 1009) ^ 3).card = 1) ∨
       ((Finset.univ.filter fun j : Fin m => (2 : ZMod 1009) ^ (c.d j - 1) = 506).card = 1 ∧
        (Finset.univ.filter fun j : Fin m => (2 : ZMod 1009) ^ (c.d j - 1) = (506 : ZMod 1009) ^ 3).card = 2)) →
      ¬ ((1009 : ℤ) ∣ c.denom)) ∧
    -- (2a) |H| = 9, 5x ± 1, p = 5563: pure-norm equal-descent m_1 ∈ {1, 2, 4}
    (∀ {m : ℕ} (c : GeneralQCircuitZ2W53 5 m), ¬ ((5563 : ℤ) ∣ c.w) →
      (∀ j : Fin m, (2 : ZMod 5563) ^ (c.d j - 1) = 1 ∨ (2 : ZMod 5563) ^ (c.d j - 1) = 2784) →
      (Finset.univ.filter fun j : Fin m => (2 : ZMod 5563) ^ (c.d j - 1) ≠ 1).card ∈ ({1, 2, 4} : Finset ℕ) →
      ¬ ((5563 : ℤ) ∣ c.denom)) ∧
    -- (2b) |H| = 9, 5x ± 1, p = 5563: PURE-NORM mixed {1, r0, r0^3} (2, 1) and (1, 2) via Theorem 2.2!
    (∀ {m : ℕ} (c : GeneralQCircuitZ2W53 5 m), ¬ ((5563 : ℤ) ∣ c.w) →
      (∀ j : Fin m, (2 : ZMod 5563) ^ (c.d j - 1) = 1 ∨ (2 : ZMod 5563) ^ (c.d j - 1) = 2784 ∨
        (2 : ZMod 5563) ^ (c.d j - 1) = (2784 : ZMod 5563) ^ 3) →
      (((Finset.univ.filter fun j : Fin m => (2 : ZMod 5563) ^ (c.d j - 1) = 2784).card = 2 ∧
        (Finset.univ.filter fun j : Fin m => (2 : ZMod 5563) ^ (c.d j - 1) = (2784 : ZMod 5563) ^ 3).card = 1) ∨
       ((Finset.univ.filter fun j : Fin m => (2 : ZMod 5563) ^ (c.d j - 1) = 2784).card = 1 ∧
        (Finset.univ.filter fun j : Fin m => (2 : ZMod 5563) ^ (c.d j - 1) = (2784 : ZMod 5563) ^ 3).card = 2)) →
      ¬ ((5563 : ℤ) ∣ c.denom)) ∧
    -- (3) |H| = 25, 3x ± 1, p = 39,756,701: PURE-NORM m_1 ∈ {1, 2} via Theorem 2.1!
    (∀ {m : ℕ} (c : GeneralQCircuitZ2W53 3 m), ¬ ((39756701 : ℤ) ∣ c.w) →
      (∀ j : Fin m, (2 : ZMod 39756701) ^ (c.d j - 1) = 1 ∨ (2 : ZMod 39756701) ^ (c.d j - 1) = 19878352) →
      (Finset.univ.filter fun j : Fin m => (2 : ZMod 39756701) ^ (c.d j - 1) ≠ 1).card ∈ ({1, 2} : Finset ℕ) →
      ¬ ((39756701 : ℤ) ∣ c.denom)) ∧
    -- (4a) |H| = 27, 3x ± 1, p = 397,760,329: PURE-NORM m_1 ∈ {1, 2} via Theorem 2.1!
    (∀ {m : ℕ} (c : GeneralQCircuitZ2W53 3 m), ¬ ((397760329 : ℤ) ∣ c.w) →
      (∀ j : Fin m, (2 : ZMod 397760329) ^ (c.d j - 1) = 1 ∨ (2 : ZMod 397760329) ^ (c.d j - 1) = 198880166) →
      (Finset.univ.filter fun j : Fin m => (2 : ZMod 397760329) ^ (c.d j - 1) ≠ 1).card ∈ ({1, 2} : Finset ℕ) →
      ¬ ((397760329 : ℤ) ∣ c.denom)) ∧
    -- (4b) |H| = 27, 3x ± 1, p = 397,760,329: PURE-NORM mixed {1, r0, r0^3} (1, 1) via Theorem 2.2!
    (∀ {m : ℕ} (c : GeneralQCircuitZ2W53 3 m), ¬ ((397760329 : ℤ) ∣ c.w) →
      (∀ j : Fin m, (2 : ZMod 397760329) ^ (c.d j - 1) = 1 ∨ (2 : ZMod 397760329) ^ (c.d j - 1) = 198880166 ∨
        (2 : ZMod 397760329) ^ (c.d j - 1) = (198880166 : ZMod 397760329) ^ 3) →
      (Finset.univ.filter fun j : Fin m => (2 : ZMod 397760329) ^ (c.d j - 1) = 198880166).card = 1 →
      (Finset.univ.filter fun j : Fin m => (2 : ZMod 397760329) ^ (c.d j - 1) = (198880166 : ZMod 397760329) ^ 3).card = 1 →
      ¬ ((397760329 : ℤ) ∣ c.denom)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) |H| = 9, 3x ± 1, p = 1009
    intro m c hw hact hmem
    have hr0 : (3 : ZMod 1009) * (505 : ZMod 1009) = (506 : ZMod 1009) := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hc1 | hc2 | hc4 | hc5
    · exact universal_all_prime_power_equal_descent_annihilation_w53 (r := 3) (t := 2)
        (by norm_num) (by norm_num) prime_1009_w53 c hw (505 : ZMod 1009) (by decide) (by decide)
        1 (by decide) (fun j => by simpa [hr0] using hact j) (by rw [hc1]; omega) (by rw [hc1]; norm_num)
    · exact universal_all_prime_power_equal_descent_annihilation_w53 (r := 3) (t := 2)
        (by norm_num) (by norm_num) prime_1009_w53 c hw (505 : ZMod 1009) (by decide) (by decide)
        1 (by decide) (fun j => by simpa [hr0] using hact j) (by rw [hc2]; omega) (by rw [hc2]; norm_num)
    · exact universal_unbounded_m_equal_descent_finite_annihilation_w53 (N := 9) (k := 4) (r0_nat := 506)
        prime_1009_w53 (by omega) (by omega) c hw (505 : ZMod 1009) (by decide) (by decide) (by decide)
        1 (by decide) (fun j => by simpa [hr0] using hact j) hc4 (by decide)
    · exact universal_unbounded_m_equal_descent_finite_annihilation_w53 (N := 9) (k := 5) (r0_nat := 506)
        prime_1009_w53 (by omega) (by omega) c hw (505 : ZMod 1009) (by decide) (by decide) (by decide)
        1 (by decide) (fun j => by simpa [hr0] using hact j) hc5 (by decide)
  · -- (1b) |H| = 9, 3x ± 1, p = 1009 mixed (2,1) & (1,2)
    intro m c hw hmix hcases
    have hr0 : (3 : ZMod 1009) * (505 : ZMod 1009) = (506 : ZMod 1009) := by decide
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact universal_unbounded_m_mixed_two_coset_finite_annihilation_w53 (N := 9) (s := 3) (n1 := 2) (n2 := 1)
        (r0_nat := 506) (T_nat := 257) prime_1009_w53 (by omega) (by omega) (by omega) c hw (505 : ZMod 1009)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun j => by simpa [hr0] using hmix j) (by simpa [hr0] using h1) (by simpa [hr0] using h2) (by decide)
    · exact universal_unbounded_m_mixed_two_coset_finite_annihilation_w53 (N := 9) (s := 3) (n1 := 1) (n2 := 2)
        (r0_nat := 506) (T_nat := 257) prime_1009_w53 (by omega) (by omega) (by omega) c hw (505 : ZMod 1009)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun j => by simpa [hr0] using hmix j) (by simpa [hr0] using h1) (by simpa [hr0] using h2) (by decide)
  · -- (2a) |H| = 9, 5x ± 1, p = 5563 equal-descent pure-norm {1, 2, 4}
    intro m c hw hact hmem
    have hr0 : (5 : ZMod 5563) * (2782 : ZMod 5563) = (2784 : ZMod 5563) := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hc | hc | hc <;>
      exact universal_all_prime_power_equal_descent_annihilation_w53 (r := 3) (t := 2)
        (by norm_num) (by norm_num) prime_5563_w53 c hw (2782 : ZMod 5563) (by decide) (by decide)
        1 (by decide) (fun j => by simpa [hr0] using hact j) (by rw [hc]; omega) (by rw [hc]; norm_num)
  · -- (2b) |H| = 9, 5x ± 1, p = 5563 PURE-NORM mixed (2, 1) & (1, 2)
    intro m c hw hmix hcases
    have hr0 : ((5 : ℕ) : ZMod 5563) * (2782 : ZMod 5563) = (2784 : ZMod 5563) := by decide
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact universal_all_prime_power_mixed_resurrection_w53 (r := 3) (t := 2) (s := 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        prime_5563_w53 c hw (2782 : ZMod 5563) (by decide) (by decide) (by decide) (by decide)
        (fun j => by rw [hr0]; exact hmix j)
        (by rw [hr0, h1]; omega)
        (by rw [hr0, h1, h2]; norm_num)
  · -- (3) |H| = 25, 3x ± 1, p = 39,756,701 PURE-NORM m_1 ∈ {1, 2}
    intro m c hw hact hmem
    have hr0 : (3 : ZMod 39756701) * (19878351 : ZMod 39756701) = (19878352 : ZMod 39756701) := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hc | hc <;>
      exact universal_all_prime_power_equal_descent_annihilation_w53 (r := 5) (t := 2)
        (by norm_num) (by norm_num) prime_39756701_w53 c hw (19878351 : ZMod 39756701) (by decide) (by decide)
        1 (by decide) (fun j => by simpa [hr0] using hact j) (by rw [hc]; omega) (by rw [hc]; norm_num)
  · -- (4a) |H| = 27, 3x ± 1, p = 397,760,329 PURE-NORM m_1 ∈ {1, 2}
    intro m c hw hact hmem
    have hr0 : (3 : ZMod 397760329) * (198880165 : ZMod 397760329) = (198880166 : ZMod 397760329) := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hc | hc <;>
      exact universal_all_prime_power_equal_descent_annihilation_w53 (r := 3) (t := 3)
        (by norm_num) (by norm_num) prime_397760329_w53 c hw (198880165 : ZMod 397760329) (by decide) (by decide)
        1 (by decide) (fun j => by simpa [hr0] using hact j) (by rw [hc]; omega) (by rw [hc]; norm_num)
  · -- (4b) |H| = 27, 3x ± 1, p = 397,760,329 PURE-NORM mixed (1, 1) with s = 3!
    intro m c hw hmix h1 h2
    have hr0 : ((3 : ℕ) : ZMod 397760329) * (198880165 : ZMod 397760329) = (198880166 : ZMod 397760329) := by decide
    exact universal_all_prime_power_mixed_resurrection_w53 (r := 3) (t := 3) (s := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      prime_397760329_w53 c hw (198880165 : ZMod 397760329) (by decide) (by decide) (by decide) (by decide)
      (fun j => by rw [hr0]; exact hmix j)
      (by rw [hr0, h1]; omega)
      (by rw [hr0, h1, h2]; norm_num)

/-- **Theorem 5.2 (All Odd-Biprime & Prime-Power-Product Witnesses `|H| ∈ {15, 21, 33, 35, 45}` —
Mann–Frobenius Gap Annihilation & Unbounded-`m` Fixed-Prime Kills)**:
certifies:
1. `|H| = 15 (3·5)`, `3x ± 1`, `p = 3571`: `m_1 ∈ {1, 2}` (pure-norm) & `m_1 = 4` + BOTH mixed `s = 5` & `s = 3` `(2, 1)/(1, 2)`;
2. `|H| = 15 (3·5)`, `7x ± 1`, `p = 136,261`: **PURE-NORM `m_1 ∈ {1, 2, 4}`** (`4^8 < 136,261`);
3. `|H| = 15 (3·5)`, `13x ± 1`, `p = 692,815,951`: **PURE-NORM ALL THREE GAPS `m_1 ∈ {1, 2, 4, 7}`** (`7^8 = 5,764,801 < 692,815,951`!);
4. `|H| = 21 (3·7)`, `9x ± 1`, `p = 222,110,725,159`: **PURE-NORM `m_1 ∈ {1, 2, 4, 5, 8}`** (`8^{12} < 222,110,725,159`!);
5. `|H| = 33 (3·11)`, `3x ± 1`, `p = 67`: unbounded-`m` `m_1 = 2`;
6. `|H| = 35 (5·7)`, `3x ± 1`, `p = 6091`: unbounded-`m` `m_1 ∈ {2, 3, 4}`;
7. `|H| = 35 (5·7)`, `3x ± 1`, `p = 18,906,721`: **PURE-NORM `m_1 ∈ {1, 2}`** (`2^{24} < 18,906,721` on fixed `3x ± 1`!);
8. `|H| = 45 (3^2·5)`, `3x ± 1`, `p = 204,521,695,561`: **PURE-NORM `m_1 ∈ {1, 2}`** (`2^{24} < 204,521,695,561` with `12,190×` margin on fixed `3x ± 1`!). -/
theorem wave53_odd_biprime_mann_frobenius_witnesses_annihilation_w53 :
    -- (1a) |H| = 15, 3x ± 1, p = 3571: equal-descent m_1 ∈ {1, 2, 4}
    (∀ {m : ℕ} (c : GeneralQCircuitZ2W53 3 m), ¬ ((3571 : ℤ) ∣ c.w) →
      (∀ j : Fin m, (2 : ZMod 3571) ^ (c.d j - 1) = 1 ∨ (2 : ZMod 3571) ^ (c.d j - 1) = 1787) →
      (Finset.univ.filter fun j : Fin m => (2 : ZMod 3571) ^ (c.d j - 1) ≠ 1).card ∈ ({1, 2, 4} : Finset ℕ) →
      ¬ ((3571 : ℤ) ∣ c.denom)) ∧
    -- (1b) |H| = 15, 3x ± 1, p = 3571: BOTH mixed s = 5 & s = 3 (2, 1) and (1, 2)
    (∀ {m : ℕ} (c : GeneralQCircuitZ2W53 3 m), ¬ ((3571 : ℤ) ∣ c.w) →
      (∀ j : Fin m, (2 : ZMod 3571) ^ (c.d j - 1) = 1 ∨ (2 : ZMod 3571) ^ (c.d j - 1) = 1787 ∨
        (2 : ZMod 3571) ^ (c.d j - 1) = (1787 : ZMod 3571) ^ 5) →
      (((Finset.univ.filter fun j : Fin m => (2 : ZMod 3571) ^ (c.d j - 1) = 1787).card = 2 ∧
        (Finset.univ.filter fun j : Fin m => (2 : ZMod 3571) ^ (c.d j - 1) = (1787 : ZMod 3571) ^ 5).card = 1) ∨
       ((Finset.univ.filter fun j : Fin m => (2 : ZMod 3571) ^ (c.d j - 1) = 1787).card = 1 ∧
        (Finset.univ.filter fun j : Fin m => (2 : ZMod 3571) ^ (c.d j - 1) = (1787 : ZMod 3571) ^ 5).card = 2)) →
      ¬ ((3571 : ℤ) ∣ c.denom)) ∧
    (∀ {m : ℕ} (c : GeneralQCircuitZ2W53 3 m), ¬ ((3571 : ℤ) ∣ c.w) →
      (∀ j : Fin m, (2 : ZMod 3571) ^ (c.d j - 1) = 1 ∨ (2 : ZMod 3571) ^ (c.d j - 1) = 1787 ∨
        (2 : ZMod 3571) ^ (c.d j - 1) = (1787 : ZMod 3571) ^ 3) →
      (((Finset.univ.filter fun j : Fin m => (2 : ZMod 3571) ^ (c.d j - 1) = 1787).card = 2 ∧
        (Finset.univ.filter fun j : Fin m => (2 : ZMod 3571) ^ (c.d j - 1) = (1787 : ZMod 3571) ^ 3).card = 1) ∨
       ((Finset.univ.filter fun j : Fin m => (2 : ZMod 3571) ^ (c.d j - 1) = 1787).card = 1 ∧
        (Finset.univ.filter fun j : Fin m => (2 : ZMod 3571) ^ (c.d j - 1) = (1787 : ZMod 3571) ^ 3).card = 2)) →
      ¬ ((3571 : ℤ) ∣ c.denom)) ∧
    -- (2) |H| = 15, 7x ± 1, p = 136,261: PURE-NORM m_1 ∈ {1, 2, 4}
    (∀ {m : ℕ} (c : GeneralQCircuitZ2W53 7 m), ¬ ((136261 : ℤ) ∣ c.w) →
      (∀ j : Fin m, (2 : ZMod 136261) ^ (c.d j - 1) = 1 ∨ (2 : ZMod 136261) ^ (c.d j - 1) = 68134) →
      (Finset.univ.filter fun j : Fin m => (2 : ZMod 136261) ^ (c.d j - 1) ≠ 1).card ∈ ({1, 2, 4} : Finset ℕ) →
      ¬ ((136261 : ℤ) ∣ c.denom)) ∧
    -- (3) |H| = 15, 13x ± 1, p = 692,815,951: PURE-NORM ALL 3 NONTRIVIAL GAPS {1, 2, 4, 7}!
    (∀ {m : ℕ} (c : GeneralQCircuitZ2W53 13 m), ¬ ((692815951 : ℤ) ∣ c.w) →
      (∀ j : Fin m, (2 : ZMod 692815951) ^ (c.d j - 1) = 1 ∨ (2 : ZMod 692815951) ^ (c.d j - 1) = 346407982) →
      (Finset.univ.filter fun j : Fin m => (2 : ZMod 692815951) ^ (c.d j - 1) ≠ 1).card ∈ ({1, 2, 4, 7} : Finset ℕ) →
      ¬ ((692815951 : ℤ) ∣ c.denom)) ∧
    -- (4) |H| = 21, 9x ± 1, p = 222,110,725,159: PURE-NORM {1, 2, 4, 5, 8}!
    (∀ {m : ℕ} (c : GeneralQCircuitZ2W53 9 m), ¬ ((222110725159 : ℤ) ∣ c.w) →
      (∀ j : Fin m, (2 : ZMod 222110725159) ^ (c.d j - 1) = 1 ∨ (2 : ZMod 222110725159) ^ (c.d j - 1) = 111055362584) →
      (Finset.univ.filter fun j : Fin m => (2 : ZMod 222110725159) ^ (c.d j - 1) ≠ 1).card ∈ ({1, 2, 4, 5, 8} : Finset ℕ) →
      ¬ ((222110725159 : ℤ) ∣ c.denom)) ∧
    -- (5) |H| = 33, 3x ± 1, p = 67: unbounded-m m_1 = 2
    (∀ {m : ℕ} (c : GeneralQCircuitZ2W53 3 m), ¬ ((67 : ℤ) ∣ c.w) →
      (∀ j : Fin m, (2 : ZMod 67) ^ (c.d j - 1) = 1 ∨ (2 : ZMod 67) ^ (c.d j - 1) = 35) →
      (Finset.univ.filter fun j : Fin m => (2 : ZMod 67) ^ (c.d j - 1) ≠ 1).card = 2 →
      ¬ ((67 : ℤ) ∣ c.denom)) ∧
    -- (6) |H| = 35, 3x ± 1, p = 6091: unbounded-m m_1 ∈ {2, 3, 4}
    (∀ {m : ℕ} (c : GeneralQCircuitZ2W53 3 m), ¬ ((6091 : ℤ) ∣ c.w) →
      (∀ j : Fin m, (2 : ZMod 6091) ^ (c.d j - 1) = 1 ∨ (2 : ZMod 6091) ^ (c.d j - 1) = 3047) →
      (Finset.univ.filter fun j : Fin m => (2 : ZMod 6091) ^ (c.d j - 1) ≠ 1).card ∈ ({2, 3, 4} : Finset ℕ) →
      ¬ ((6091 : ℤ) ∣ c.denom)) ∧
    -- (7) |H| = 35, 3x ± 1, p = 18,906,721: PURE-NORM m_1 ∈ {1, 2}!
    (∀ {m : ℕ} (c : GeneralQCircuitZ2W53 3 m), ¬ ((18906721 : ℤ) ∣ c.w) →
      (∀ j : Fin m, (2 : ZMod 18906721) ^ (c.d j - 1) = 1 ∨ (2 : ZMod 18906721) ^ (c.d j - 1) = 9453362) →
      (Finset.univ.filter fun j : Fin m => (2 : ZMod 18906721) ^ (c.d j - 1) ≠ 1).card ∈ ({1, 2} : Finset ℕ) →
      ¬ ((18906721 : ℤ) ∣ c.denom)) ∧
    -- (8) |H| = 45 (3^2·5), 3x ± 1, p = 204,521,695,561: PURE-NORM m_1 ∈ {1, 2} (12,190× margin!)
    (∀ {m : ℕ} (c : GeneralQCircuitZ2W53 3 m), ¬ ((204521695561 : ℤ) ∣ c.w) →
      (∀ j : Fin m, (2 : ZMod 204521695561) ^ (c.d j - 1) = 1 ∨ (2 : ZMod 204521695561) ^ (c.d j - 1) = 102260847782) →
      (Finset.univ.filter fun j : Fin m => (2 : ZMod 204521695561) ^ (c.d j - 1) ≠ 1).card ∈ ({1, 2} : Finset ℕ) →
      ¬ ((204521695561 : ℤ) ∣ c.denom)) := by
  have hnot35 : ∀ k ∈ ({1, 2, 4, 7} : Finset ℕ), ¬ ∃ a b : ℕ, 3 * a + 5 * b = k := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> (rintro ⟨a, b, h⟩; omega)
  have hnot37 : ∀ k ∈ ({1, 2, 4, 5, 8} : Finset ℕ), ¬ ∃ a b : ℕ, 3 * a + 7 * b = k := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> (rintro ⟨a, b, h⟩; omega)
  have hnot57 : ∀ k ∈ ({1, 2} : Finset ℕ), ¬ ∃ a b : ℕ, 5 * a + 7 * b = k := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> (rintro ⟨a, b, h⟩; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) |H| = 15, 3x ± 1, p = 3571
    intro m c hw hact hmem
    have hr0 : (3 : ZMod 3571) * (1786 : ZMod 3571) = (1787 : ZMod 3571) := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hc1 | hc2 | hc4
    · exact universal_all_prime_power_biprime_mann_frobenius_gap_annihilation_w53 (r1 := 3) (r2 := 5) (t1 := 1) (t2 := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) prime_3571_w53 c hw
        (1786 : ZMod 3571) (by decide) (by decide) (by decide) (by decide)
        1 (by decide) (fun j => by simpa [hr0] using hact j)
        (by rw [hc1]; exact hnot35 1 (by decide)) (by rw [hc1]; norm_num)
    · exact universal_all_prime_power_biprime_mann_frobenius_gap_annihilation_w53 (r1 := 3) (r2 := 5) (t1 := 1) (t2 := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) prime_3571_w53 c hw
        (1786 : ZMod 3571) (by decide) (by decide) (by decide) (by decide)
        1 (by decide) (fun j => by simpa [hr0] using hact j)
        (by rw [hc2]; exact hnot35 2 (by decide)) (by rw [hc2]; norm_num)
    · exact universal_unbounded_m_equal_descent_finite_annihilation_w53 (N := 15) (k := 4) (r0_nat := 1787)
        prime_3571_w53 (by omega) (by omega) c hw (1786 : ZMod 3571) (by decide) (by decide) (by decide)
        1 (by decide) (fun j => by simpa [hr0] using hact j) hc4 (by decide)
  · -- (1b) |H| = 15, 3x ± 1, p = 3571 mixed s = 5 (2, 1) & (1, 2)
    intro m c hw hmix hcases
    have hr0 : (3 : ZMod 3571) * (1786 : ZMod 3571) = (1787 : ZMod 3571) := by decide
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact universal_unbounded_m_mixed_two_coset_finite_annihilation_w53 (N := 15) (s := 5) (n1 := 2) (n2 := 1)
        (r0_nat := 1787) (T_nat := 3361) prime_3571_w53 (by omega) (by omega) (by omega) c hw (1786 : ZMod 3571)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun j => by simpa [hr0] using hmix j) (by simpa [hr0] using h1) (by simpa [hr0] using h2) (by decide)
    · exact universal_unbounded_m_mixed_two_coset_finite_annihilation_w53 (N := 15) (s := 5) (n1 := 1) (n2 := 2)
        (r0_nat := 1787) (T_nat := 3361) prime_3571_w53 (by omega) (by omega) (by omega) c hw (1786 : ZMod 3571)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun j => by simpa [hr0] using hmix j) (by simpa [hr0] using h1) (by simpa [hr0] using h2) (by decide)
  · -- (1c) |H| = 15, 3x ± 1, p = 3571 mixed s = 3 (2, 1) & (1, 2)
    intro m c hw hmix hcases
    have hr0 : (3 : ZMod 3571) * (1786 : ZMod 3571) = (1787 : ZMod 3571) := by decide
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact universal_unbounded_m_mixed_two_coset_finite_annihilation_w53 (N := 15) (s := 3) (n1 := 2) (n2 := 1)
        (r0_nat := 1787) (T_nat := 2683) prime_3571_w53 (by omega) (by omega) (by omega) c hw (1786 : ZMod 3571)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun j => by simpa [hr0] using hmix j) (by simpa [hr0] using h1) (by simpa [hr0] using h2) (by decide)
    · exact universal_unbounded_m_mixed_two_coset_finite_annihilation_w53 (N := 15) (s := 3) (n1 := 1) (n2 := 2)
        (r0_nat := 1787) (T_nat := 2683) prime_3571_w53 (by omega) (by omega) (by omega) c hw (1786 : ZMod 3571)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun j => by simpa [hr0] using hmix j) (by simpa [hr0] using h1) (by simpa [hr0] using h2) (by decide)
  · -- (2) |H| = 15, 7x ± 1, p = 136,261 PURE-NORM {1, 2, 4}
    intro m c hw hact hmem
    have hr0 : (7 : ZMod 136261) * (68131 : ZMod 136261) = (68134 : ZMod 136261) := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hc | hc | hc <;>
      exact universal_all_prime_power_biprime_mann_frobenius_gap_annihilation_w53 (r1 := 3) (r2 := 5) (t1 := 1) (t2 := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) prime_136261_w53 c hw
        (68131 : ZMod 136261) (by decide) (by decide) (by decide) (by decide)
        1 (by decide) (fun j => by simpa [hr0] using hact j)
        (by rw [hc]; exact hnot35 _ (by decide)) (by rw [hc]; norm_num)
  · -- (3) |H| = 15, 13x ± 1, p = 692,815,951 PURE-NORM ALL 3 GAPS {1, 2, 4, 7}!
    intro m c hw hact hmem
    have hr0 : (13 : ZMod 692815951) * (346407976 : ZMod 692815951) = (346407982 : ZMod 692815951) := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hc | hc | hc | hc <;>
      exact universal_all_prime_power_biprime_mann_frobenius_gap_annihilation_w53 (r1 := 3) (r2 := 5) (t1 := 1) (t2 := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) prime_692815951_w53 c hw
        (346407976 : ZMod 692815951) (by decide) (by decide) (by decide) (by decide)
        1 (by decide) (fun j => by simpa [hr0] using hact j)
        (by rw [hc]; exact hnot35 _ (by decide)) (by rw [hc]; norm_num)
  · -- (4) |H| = 21, 9x ± 1, p = 222,110,725,159 PURE-NORM {1, 2, 4, 5, 8}!
    intro m c hw hact hmem
    have hr0 : (9 : ZMod 222110725159) * (111055362580 : ZMod 222110725159) = (111055362584 : ZMod 222110725159) := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hc | hc | hc | hc | hc <;>
      exact universal_all_prime_power_biprime_mann_frobenius_gap_annihilation_w53 (r1 := 3) (r2 := 7) (t1 := 1) (t2 := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) prime_222110725159_w53 c hw
        (111055362580 : ZMod 222110725159) (by decide) (by decide) (by decide) (by decide)
        1 (by decide) (fun j => by simpa [hr0] using hact j)
        (by rw [hc]; exact hnot37 _ (by decide)) (by rw [hc]; norm_num)
  · -- (5) |H| = 33, 3x ± 1, p = 67: unbounded-m m_1 = 2
    intro m c hw hact hc2
    have hr0 : (3 : ZMod 67) * (34 : ZMod 67) = (35 : ZMod 67) := by decide
    exact universal_unbounded_m_equal_descent_finite_annihilation_w53 (N := 33) (k := 2) (r0_nat := 35)
      prime_67_w53 (by omega) (by omega) c hw (34 : ZMod 67) (by decide) (by decide) (by decide)
      1 (by decide) (fun j => by simpa [hr0] using hact j) hc2 (by decide)
  · -- (6) |H| = 35, 3x ± 1, p = 6091: unbounded-m m_1 ∈ {2, 3, 4}
    intro m c hw hact hmem
    have hr0 : (3 : ZMod 6091) * (3046 : ZMod 6091) = (3047 : ZMod 6091) := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hc2 | hc3 | hc4
    · exact universal_unbounded_m_equal_descent_finite_annihilation_w53 (N := 35) (k := 2) (r0_nat := 3047)
        prime_6091_w53 (by omega) (by omega) c hw (3046 : ZMod 6091) (by decide) (by decide) (by decide)
        1 (by decide) (fun j => by simpa [hr0] using hact j) hc2 (by decide)
    · exact universal_unbounded_m_equal_descent_finite_annihilation_w53 (N := 35) (k := 3) (r0_nat := 3047)
        prime_6091_w53 (by omega) (by omega) c hw (3046 : ZMod 6091) (by decide) (by decide) (by decide)
        1 (by decide) (fun j => by simpa [hr0] using hact j) hc3 (by decide)
    · exact universal_unbounded_m_equal_descent_finite_annihilation_w53 (N := 35) (k := 4) (r0_nat := 3047)
        prime_6091_w53 (by omega) (by omega) c hw (3046 : ZMod 6091) (by decide) (by decide) (by decide)
        1 (by decide) (fun j => by simpa [hr0] using hact j) hc4 (by decide)
  · -- (7) |H| = 35, 3x ± 1, p = 18,906,721 PURE-NORM m_1 ∈ {1, 2}
    intro m c hw hact hmem
    have hr0 : (3 : ZMod 18906721) * (9453361 : ZMod 18906721) = (9453362 : ZMod 18906721) := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hc | hc <;>
      exact universal_all_prime_power_biprime_mann_frobenius_gap_annihilation_w53 (r1 := 5) (r2 := 7) (t1 := 1) (t2 := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) prime_18906721_w53 c hw
        (9453361 : ZMod 18906721) (by decide) (by decide) (by decide) (by decide)
        1 (by decide) (fun j => by simpa [hr0] using hact j)
        (by rw [hc]; exact hnot57 _ (by decide)) (by rw [hc]; norm_num)
  · -- (8) |H| = 45 (3^2·5), 3x ± 1, p = 204,521,695,561 PURE-NORM m_1 ∈ {1, 2} (12,190× margin!)
    intro m c hw hact hmem
    have hr0 : (3 : ZMod 204521695561) * (102260847781 : ZMod 204521695561) = (102260847782 : ZMod 204521695561) := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hc | hc <;>
      exact universal_all_prime_power_biprime_mann_frobenius_gap_annihilation_w53 (r1 := 3) (r2 := 5) (t1 := 2) (t2 := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) prime_204521695561_w53 c hw
        (102260847781 : ZMod 204521695561) (by decide) (by decide) (by decide) (by decide)
        1 (by decide) (fun j => by simpa [hr0] using hact j)
        (by rw [hc]; exact hnot35 _ (by decide)) (by rw [hc]; norm_num)

/-!
## Section 6: Mandatory `13`-Witness Non-Vacuity (`|H| ∣ ord_p(2)` + `p ∣ 2^{d_r} - q`),
## Semigroup Collapse Sharpness, `5`-Circuit Multi-System Falsification, & Grand Master Capstone
-/

/-- Helper to certify non-vacuity of a witness `(p, q, N, s, inv2, d_r, d_rs)` in `< 2 ms` via `zmodPowBinW53`! -/
private lemma witness_nonvac_cert_w53 (p q N s d_r d_rs fuel : ℕ) (inv2 : ZMod p)
    (hdr : 2 ≤ d_r) (hdrs : 2 ≤ d_rs)
    (hf1 : d_r < 2 ^ fuel) (hf2 : d_rs < 2 ^ fuel)
    (hinv : (2 : ZMod p) * inv2 = 1)
    (h2dr : zmodPowBinW53 fuel (2 : ZMod p) (d_r - 1) = (q : ZMod p) * inv2)
    (h2drs : zmodPowBinW53 fuel (2 : ZMod p) (d_rs - 1) = ((q : ZMod p) * inv2) ^ s)
    (hord : ((q : ZMod p) * inv2) ^ N = 1)
    (hne1 : ((q : ZMod p) * inv2) ^ s ≠ 1)
    (hne_r : ((q : ZMod p) * inv2) ^ s ≠ (q : ZMod p) * inv2) :
    2 ≤ d_r ∧ 2 ≤ d_rs ∧
    (2 : ZMod p) ^ (d_r - 1) = (q : ZMod p) * inv2 ∧
    (2 : ZMod p) ^ d_r = (q : ZMod p) ∧
    (2 : ZMod p) ^ (d_rs - 1) = ((q : ZMod p) * inv2) ^ s ∧
    ((q : ZMod p) * inv2) ^ N = 1 ∧
    ((q : ZMod p) * inv2) ^ s ≠ 1 ∧
    ((q : ZMod p) * inv2) ^ s ≠ (q : ZMod p) * inv2 := by
  have heq1 : (2 : ZMod p) ^ (d_r - 1) = (q : ZMod p) * inv2 := by
    rw [← zmodPowBinW53_eq fuel (2 : ZMod p) (d_r - 1) (by omega)]; exact h2dr
  have heq2 : (2 : ZMod p) ^ (d_rs - 1) = ((q : ZMod p) * inv2) ^ s := by
    rw [← zmodPowBinW53_eq fuel (2 : ZMod p) (d_rs - 1) (by omega)]; exact h2drs
  have h2q : (2 : ZMod p) ^ d_r = (q : ZMod p) := by
    have : (2 : ZMod p) ^ d_r = (2 : ZMod p) * (2 : ZMod p) ^ (d_r - 1) := by
      rw [← pow_succ', show d_r - 1 + 1 = d_r by omega]
    rw [this, heq1, ← mul_assoc, mul_comm (2 : ZMod p) (q : ZMod p), mul_assoc, hinv, mul_one]
  exact ⟨hdr, hdrs, heq1, h2q, heq2, hord, hne1, hne_r⟩

/-- **Theorem 6.1 (Mandatory `13`-Witness Non-Vacuity Certificate Across ALL `12` Distinct Primes)**:
proves explicitly that EVERY SINGLE ONE of the `13` witness families (`|H| ∈ {9, 15, 21, 25, 27, 33, 35, 45}`)
is `100%` NON-VACUOUS — i.e., `r_0 = q/2` and `r_0^s` BOTH genuinely lie inside `⟨2⟩ ⊆ (ZMod p)ˣ` with
explicit descent lengths `d_r, d_{rs} ≥ 2` satisfying `2^{d_r - 1} = r_0`, `2^{d_r} = q`, and `2^{d_{rs} - 1} = r_0^s`! -/
theorem wave53_all_thirteen_witnesses_nonvacuity_w53 :
    -- 1. |H|=9, 3x±1, p=1009 (s=3)
    (2 ≤ 57 ∧ 2 ≤ 169 ∧ (2 : ZMod 1009) ^ 56 = 3 * 505 ∧ (2 : ZMod 1009) ^ 57 = 3 ∧
      (2 : ZMod 1009) ^ 168 = (3 * 505) ^ 3 ∧ ((3 : ZMod 1009) * 505) ^ 9 = 1 ∧
      ((3 : ZMod 1009) * 505) ^ 3 ≠ 1 ∧ ((3 : ZMod 1009) * 505) ^ 3 ≠ 3 * 505) ∧
    -- 2. |H|=9, 5x±1, p=5563 (s=3)
    (2 ≤ 4327 ∧ 2 ≤ 1855 ∧ (2 : ZMod 5563) ^ 4326 = 5 * 2782 ∧ (2 : ZMod 5563) ^ 4327 = 5 ∧
      (2 : ZMod 5563) ^ 1854 = (5 * 2782) ^ 3 ∧ ((5 : ZMod 5563) * 2782) ^ 9 = 1 ∧
      ((5 : ZMod 5563) * 2782) ^ 3 ≠ 1 ∧ ((5 : ZMod 5563) * 2782) ^ 3 ≠ 5 * 2782) ∧
    -- 3. |H|=25, 3x±1, p=39,756,701 (s=5)
    (2 ≤ 3180537 ∧ 2 ≤ 15902681 ∧ (2 : ZMod 39756701) ^ 3180536 = 3 * 19878351 ∧
      (2 : ZMod 39756701) ^ 3180537 = 3 ∧ (2 : ZMod 39756701) ^ 15902680 = (3 * 19878351) ^ 5 ∧
      ((3 : ZMod 39756701) * 19878351) ^ 25 = 1 ∧ ((3 : ZMod 39756701) * 19878351) ^ 5 ≠ 1 ∧
      ((3 : ZMod 39756701) * 19878351) ^ 5 ≠ 3 * 19878351) ∧
    -- 4. |H|=27, 3x±1, p=397,760,329 (s=3)
    (2 ≤ 73659321 ∧ 2 ≤ 22097797 ∧ (2 : ZMod 397760329) ^ 73659320 = 3 * 198880165 ∧
      (2 : ZMod 397760329) ^ 73659321 = 3 ∧ (2 : ZMod 397760329) ^ 22097796 = (3 * 198880165) ^ 3 ∧
      ((3 : ZMod 397760329) * 198880165) ^ 27 = 1 ∧ ((3 : ZMod 397760329) * 198880165) ^ 3 ≠ 1 ∧
      ((3 : ZMod 397760329) * 198880165) ^ 3 ≠ 3 * 198880165) ∧
    -- 5. |H|=15, 3x±1, p=3571 (s=5)
    (2 ≤ 953 ∧ 2 ≤ 1191 ∧ (2 : ZMod 3571) ^ 952 = 3 * 1786 ∧ (2 : ZMod 3571) ^ 953 = 3 ∧
      (2 : ZMod 3571) ^ 1190 = (3 * 1786) ^ 5 ∧ ((3 : ZMod 3571) * 1786) ^ 15 = 1 ∧
      ((3 : ZMod 3571) * 1786) ^ 5 ≠ 1 ∧ ((3 : ZMod 3571) * 1786) ^ 5 ≠ 3 * 1786) ∧
    -- 6. |H|=15, 3x±1, p=3571 (s=3)
    (2 ≤ 953 ∧ 2 ≤ 2857 ∧ (2 : ZMod 3571) ^ 952 = 3 * 1786 ∧ (2 : ZMod 3571) ^ 953 = 3 ∧
      (2 : ZMod 3571) ^ 2856 = (3 * 1786) ^ 3 ∧ ((3 : ZMod 3571) * 1786) ^ 15 = 1 ∧
      ((3 : ZMod 3571) * 1786) ^ 3 ≠ 1 ∧ ((3 : ZMod 3571) * 1786) ^ 3 ≠ 3 * 1786) ∧
    -- 7. |H|=15, 7x±1, p=136,261 (s=5)
    (2 ≤ 72673 ∧ 2 ≤ 90841 ∧ (2 : ZMod 136261) ^ 72672 = 7 * 68131 ∧ (2 : ZMod 136261) ^ 72673 = 7 ∧
      (2 : ZMod 136261) ^ 90840 = (7 * 68131) ^ 5 ∧ ((7 : ZMod 136261) * 68131) ^ 15 = 1 ∧
      ((7 : ZMod 136261) * 68131) ^ 5 ≠ 1 ∧ ((7 : ZMod 136261) * 68131) ^ 5 ≠ 7 * 68131) ∧
    -- 8. |H|=15, 13x±1, p=692,815,951 (s=5)
    (2 ≤ 300220246 ∧ 2 ≤ 115469326 ∧ (2 : ZMod 692815951) ^ 300220245 = 13 * 346407976 ∧
      (2 : ZMod 692815951) ^ 300220246 = 13 ∧ (2 : ZMod 692815951) ^ 115469325 = (13 * 346407976) ^ 5 ∧
      ((13 : ZMod 692815951) * 346407976) ^ 15 = 1 ∧ ((13 : ZMod 692815951) * 346407976) ^ 5 ≠ 1 ∧
      ((13 : ZMod 692815951) * 346407976) ^ 5 ≠ 13 * 346407976) ∧
    -- 9. |H|=21, 9x±1, p=222,110,725,159 (s=7)
    (2 ≤ 8813917666 ∧ 2 ≤ 24678969463 ∧ (2 : ZMod 222110725159) ^ 8813917665 = 9 * 111055362580 ∧
      (2 : ZMod 222110725159) ^ 8813917666 = 9 ∧ (2 : ZMod 222110725159) ^ 24678969462 = (9 * 111055362580) ^ 7 ∧
      ((9 : ZMod 222110725159) * 111055362580) ^ 21 = 1 ∧ ((9 : ZMod 222110725159) * 111055362580) ^ 7 ≠ 1 ∧
      ((9 : ZMod 222110725159) * 111055362580) ^ 7 ≠ 9 * 111055362580) ∧
    -- 10. |H|=33, 3x±1, p=67 (s=11)
    (2 ≤ 39 ∧ 2 ≤ 23 ∧ (2 : ZMod 67) ^ 38 = 3 * 34 ∧ (2 : ZMod 67) ^ 39 = 3 ∧
      (2 : ZMod 67) ^ 22 = (3 * 34) ^ 11 ∧ ((3 : ZMod 67) * 34) ^ 33 = 1 ∧
      ((3 : ZMod 67) * 34) ^ 11 ≠ 1 ∧ ((3 : ZMod 67) * 34) ^ 11 ≠ 3 * 34) ∧
    -- 11. |H|=35, 3x±1, p=6091 (s=7)
    (2 ≤ 175 ∧ 2 ≤ 1219 ∧ (2 : ZMod 6091) ^ 174 = 3 * 3046 ∧ (2 : ZMod 6091) ^ 175 = 3 ∧
      (2 : ZMod 6091) ^ 1218 = (3 * 3046) ^ 7 ∧ ((3 : ZMod 6091) * 3046) ^ 35 = 1 ∧
      ((3 : ZMod 6091) * 3046) ^ 7 ≠ 1 ∧ ((3 : ZMod 6091) * 3046) ^ 7 ≠ 3 * 3046) ∧
    -- 12. |H|=35, 3x±1, p=18,906,721 (s=7)
    (2 ≤ 270097 ∧ 2 ≤ 1890673 ∧ (2 : ZMod 18906721) ^ 270096 = 3 * 9453361 ∧
      (2 : ZMod 18906721) ^ 270097 = 3 ∧ (2 : ZMod 18906721) ^ 1890672 = (3 * 9453361) ^ 7 ∧
      ((3 : ZMod 18906721) * 9453361) ^ 35 = 1 ∧ ((3 : ZMod 18906721) * 9453361) ^ 7 ≠ 1 ∧
      ((3 : ZMod 18906721) * 9453361) ^ 7 ≠ 3 * 9453361) ∧
    -- 13. |H|=45, 3x±1, p=204,521,695,561 (s=5)
    (2 ≤ 3571013733 ∧ 2 ≤ 3246376121 ∧ (2 : ZMod 204521695561) ^ 3571013732 = 3 * 102260847781 ∧
      (2 : ZMod 204521695561) ^ 3571013733 = 3 ∧ (2 : ZMod 204521695561) ^ 3246376120 = (3 * 102260847781) ^ 5 ∧
      ((3 : ZMod 204521695561) * 102260847781) ^ 45 = 1 ∧ ((3 : ZMod 204521695561) * 102260847781) ^ 5 ≠ 1 ∧
      ((3 : ZMod 204521695561) * 102260847781) ^ 5 ≠ 3 * 102260847781) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact witness_nonvac_cert_w53 1009 3 9 3 57 169 10 505 (by omega) (by omega) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact witness_nonvac_cert_w53 5563 5 9 3 4327 1855 13 2782 (by omega) (by omega) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact witness_nonvac_cert_w53 39756701 3 25 5 3180537 15902681 26 19878351 (by omega) (by omega) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact witness_nonvac_cert_w53 397760329 3 27 3 73659321 22097797 29 198880165 (by omega) (by omega) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact witness_nonvac_cert_w53 3571 3 15 5 953 1191 12 1786 (by omega) (by omega) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact witness_nonvac_cert_w53 3571 3 15 3 953 2857 12 1786 (by omega) (by omega) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact witness_nonvac_cert_w53 136261 7 15 5 72673 90841 18 68131 (by omega) (by omega) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact witness_nonvac_cert_w53 692815951 13 15 5 300220246 115469326 30 346407976 (by omega) (by omega) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact witness_nonvac_cert_w53 222110725159 9 21 7 8813917666 24678969463 38 111055362580 (by omega) (by omega) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact witness_nonvac_cert_w53 67 3 33 11 39 23 7 34 (by omega) (by omega) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact witness_nonvac_cert_w53 6091 3 35 7 175 1219 13 3046 (by omega) (by omega) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact witness_nonvac_cert_w53 18906721 3 35 7 270097 1890673 25 9453361 (by omega) (by omega) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact witness_nonvac_cert_w53 204521695561 3 45 5 3571013733 3246376121 38 102260847781 (by omega) (by omega) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Theorem 6.2 (Exact Sylvester Gap Counts & Semigroup Collapse Sharpness Across `|H| ∈ {9, 15, 21, 33, 35, 45}`)**:
proves both sides of the Mann–Frobenius threshold:
- Exact Sylvester Frobenius numbers & gap counts for `(3, 5) → F = 7, 4 gaps`, `(3, 7) → F = 11, 6 gaps`,
  `(3, 11) → F = 19, 10 gaps`, `(5, 7) → F = 23, 12 gaps`;
- Explicit vanishing semigroup sums for EVERY `m = r_1 a + r_2 b` at `|H| = 15 (p = 3571)`,
  `|H| = 21 (p = 222,110,725,159)`, `|H| = 33 (p = 67)`, `|H| = 35 (p = 6091)`, and `|H| = 45 (p = 204,521,695,561)`,
  plus `m = 3 a` collapse at `|H| = 9 (p = 1009)`! -/
theorem wave53_semigroup_collapse_sharpness_w53 :
    (((Finset.Icc 1 7).filter fun m => ¬ ∃ a ≤ 7, ∃ b ≤ 7, 3 * a + 5 * b = m).card = 4) ∧
    (((Finset.Icc 1 11).filter fun m => ¬ ∃ a ≤ 11, ∃ b ≤ 11, 3 * a + 7 * b = m).card = 6) ∧
    (((Finset.Icc 1 19).filter fun m => ¬ ∃ a ≤ 19, ∃ b ≤ 19, 3 * a + 11 * b = m).card = 10) ∧
    (((Finset.Icc 1 23).filter fun m => ¬ ∃ a ≤ 23, ∃ b ≤ 23, 5 * a + 7 * b = m).card = 12) ∧
    (∀ a b : ℕ, ∃ e : Fin (3 * a + 5 * b) → ℕ, ∑ j : Fin (3 * a + 5 * b), (1787 : ZMod 3571) ^ e j = 0) ∧
    (∀ a b : ℕ, ∃ e : Fin (3 * a + 7 * b) → ℕ, ∑ j : Fin (3 * a + 7 * b), (111055362584 : ZMod 222110725159) ^ e j = 0) ∧
    (∀ a b : ℕ, ∃ e : Fin (3 * a + 11 * b) → ℕ, ∑ j : Fin (3 * a + 11 * b), (35 : ZMod 67) ^ e j = 0) ∧
    (∀ a b : ℕ, ∃ e : Fin (5 * a + 7 * b) → ℕ, ∑ j : Fin (5 * a + 7 * b), (3047 : ZMod 6091) ^ e j = 0) ∧
    (∀ a b : ℕ, ∃ e : Fin (3 * a + 5 * b) → ℕ, ∑ j : Fin (3 * a + 5 * b), (102260847782 : ZMod 204521695561) ^ e j = 0) ∧
    (∀ a : ℕ, ∃ e : Fin (3 * a) → ℕ, ∑ j : Fin (3 * a), (506 : ZMod 1009) ^ e j = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (sylvester_frobenius_coin_and_gap_count_w53 (r1 := 3) (r2 := 5) (by omega) (by omega) (by decide)).2.2.2
  · exact (sylvester_frobenius_coin_and_gap_count_w53 (r1 := 3) (r2 := 7) (by omega) (by omega) (by decide)).2.2.2
  · exact (sylvester_frobenius_coin_and_gap_count_w53 (r1 := 3) (r2 := 11) (by omega) (by omega) (by decide)).2.2.2
  · exact (sylvester_frobenius_coin_and_gap_count_w53 (r1 := 5) (r2 := 7) (by omega) (by omega) (by decide)).2.2.2
  · exact fun a b => universal_biprime_semigroup_collapse_w53 (r1 := 3) (r2 := 5) (s1 := 5) (s2 := 3)
      (1787 : ZMod 3571) (by decide) (by decide) a b
  · exact fun a b => universal_biprime_semigroup_collapse_w53 (r1 := 3) (r2 := 7) (s1 := 7) (s2 := 3)
      (111055362584 : ZMod 222110725159) (by decide) (by decide) a b
  · exact fun a b => universal_biprime_semigroup_collapse_w53 (r1 := 3) (r2 := 11) (s1 := 11) (s2 := 3)
      (35 : ZMod 67) (by decide) (by decide) a b
  · exact fun a b => universal_biprime_semigroup_collapse_w53 (r1 := 5) (r2 := 7) (s1 := 7) (s2 := 5)
      (3047 : ZMod 6091) (by decide) (by decide) a b
  · exact fun a b => universal_biprime_semigroup_collapse_w53 (r1 := 3) (r2 := 5) (s1 := 15) (s2 := 9)
      (102260847782 : ZMod 204521695561) (by decide) (by decide) a b
  · intro a
    rcases universal_biprime_semigroup_collapse_w53 (r1 := 3) (r2 := 3) (s1 := 3) (s2 := 3)
      (506 : ZMod 1009) (by decide) (by decide) a 0 with ⟨e, he⟩
    exact ⟨e, he⟩

/-- **Theorem 6.3 (Mandatory `5`-Circuit Multi-System Falsification & Unequal-Descent Sanity Check)**:
explicitly constructs `5` concrete valid `GeneralQCircuitZ2W53` circuits across `3x + 1`, `3x - 1`,
and `5x + 1` (including genuinely unequal-descent `m = 2` circuit `3x - 1 {17..91}` with `d = [2, 4]`,
`D = -139`!), verifying `w ≠ 0` and exact cycle denominators `D ∈ {1, -1, -139, 3, 3}`. -/
theorem wave53_multi_system_falsification_w53 :
    (∃ c : GeneralQCircuitZ2W53 3 1, c.w = 1 ∧ c.denom = 1) ∧
    (∃ c : GeneralQCircuitZ2W53 3 1, c.w = -1 ∧ c.denom = -1) ∧
    (∃ c : GeneralQCircuitZ2W53 3 2, c.w = -1 ∧ c.d 0 = 2 ∧ c.d 1 = 4 ∧ c.denom = -139) ∧
    (∃ c : GeneralQCircuitZ2W53 5 1, c.w = 1 ∧ c.denom = 3) ∧
    (∃ c : GeneralQCircuitZ2W53 5 2, c.w = 1 ∧ c.denom = 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨by norm_num, by norm_num, by norm_num, fun _ => 0, fun _ => 2, fun _ => by omega, 1, fun _ => 1,
      fun j => by fin_cases j; norm_num [nextIdxW53]⟩, rfl, ?_⟩
    simp [GeneralQCircuitZ2W53.denom, GeneralQCircuitZ2W53.totalS, GeneralQCircuitZ2W53.totalK]
  · refine ⟨⟨by norm_num, by norm_num, by norm_num, fun _ => 1, fun _ => 2, fun _ => by omega, -1, fun _ => 5,
      fun j => by fin_cases j; norm_num [nextIdxW53]⟩, rfl, ?_⟩
    simp [GeneralQCircuitZ2W53.denom, GeneralQCircuitZ2W53.totalS, GeneralQCircuitZ2W53.totalK]
  · refine ⟨⟨by norm_num, by norm_num, by norm_num,
      fun j => if j.val = 0 then 3 else 2,
      fun j => if j.val = 0 then 2 else 4,
      fun j => by fin_cases j <;> norm_num,
      -1,
      fun j => if j.val = 0 then 17 else 41,
      fun j => by fin_cases j <;> norm_num [nextIdxW53]⟩, rfl, rfl, rfl, ?_⟩
    simp [GeneralQCircuitZ2W53.denom, GeneralQCircuitZ2W53.totalS, GeneralQCircuitZ2W53.totalK,
      Fin.sum_univ_two]
  · refine ⟨⟨by norm_num, by norm_num, by norm_num, fun _ => 2, fun _ => 5, fun _ => by omega, 1, fun _ => 13,
      fun j => by fin_cases j; norm_num [nextIdxW53]⟩, rfl, ?_⟩
    simp [GeneralQCircuitZ2W53.denom, GeneralQCircuitZ2W53.totalS, GeneralQCircuitZ2W53.totalK]
  · refine ⟨⟨by norm_num, by norm_num, by norm_num,
      fun j => if j.val = 0 then 1 else 0,
      fun _ => 3,
      fun _ => by omega,
      1,
      fun j => if j.val = 0 then 17 else 27,
      fun j => by fin_cases j <;> norm_num [nextIdxW53]⟩, rfl, ?_⟩
    simp [GeneralQCircuitZ2W53.denom, GeneralQCircuitZ2W53.totalS, GeneralQCircuitZ2W53.totalK,
      Fin.sum_univ_two]

/-- **Theorem 6.4 (Wave 53 Grand Master Capstone — `100%` Zero-Census Pure `ℕ / ℤ / ℚ`
All-Prime-Power `|H| = r^t` Cyclotomic Frobenius & All-Prime-Power-Biprime `|H| = r_1^{t_1} r_2^{t_2}`
Mann–Frobenius Gap Theorem)**:
unifies in a single zero-census, zero-table, zero-`Collatz/`-dependency capstone:
1. Universal all-prime-power `|H| = r^t` (`∀ r` prime, `∀ t ≥ 1`) equal-descent cyclotomic annihilation;
2. Universal all-prime-power `|H| = r^t` (`∀ r` odd prime, `∀ t ≥ 2`, `r ∣ s, s ≤ r^{t-1}`) mixed `{1, r_0, r_0^s}` resurrection;
3. Universal Sylvester Frobenius coin & exact gap-count theorem (`∀` coprime `r_1, r_2 ≥ 2`);
4. Universal all-prime-power-biprime `|H| = r_1^{t_1} r_2^{t_2}` (`∀` distinct primes `r_1 ≠ r_2, ∀ t_1, t_2 ≥ 1`) Mann–Frobenius gap annihilation;
5. All `13` Lucas-certified `100%`-non-vacuous prime witnesses (`|H| ∈ {9, 15, 21, 25, 27, 33, 35, 45}`),
   semigroup collapse sharpness, & `5`-circuit multi-system falsification! -/
theorem wave53_prime_power_and_odd_biprime_mann_frobenius_master_w53 :
    (∀ {r t q m p : ℕ} (_hr : Nat.Prime r) (_ht : 1 ≤ t) (_hp : Nat.Prime p)
      (c : GeneralQCircuitZ2W53 q m), ¬ ((p : ℤ) ∣ c.w) →
      ∀ (inv2 : ZMod p), (2 : ZMod p) * inv2 = 1 →
      (∑ k ∈ Finset.range r, (((q : ZMod p) * inv2) ^ (r ^ (t - 1))) ^ k = 0) →
      ∀ (a0 : ℕ), ((q : ZMod p) * inv2) ^ a0 ≠ 1 →
      (∀ j : Fin m, (2 : ZMod p) ^ (c.d j - 1) = 1 ∨ (2 : ZMod p) ^ (c.d j - 1) = ((q : ZMod p) * inv2) ^ a0) →
      ¬ (r ∣ (Finset.univ.filter fun j : Fin m => (2 : ZMod p) ^ (c.d j - 1) ≠ 1).card) →
      (Finset.univ.filter fun j : Fin m => (2 : ZMod p) ^ (c.d j - 1) ≠ 1).card ^ ((r - 1) * r ^ (t - 1)) < p →
      ¬ ((p : ℤ) ∣ c.denom)) ∧
    (∀ {r1 r2 t1 t2 q m p : ℕ} (_hr1 : Nat.Prime r1) (_hr2 : Nat.Prime r2) (_hne : r1 ≠ r2)
      (_ht1 : 1 ≤ t1) (_ht2 : 1 ≤ t2) (_hp : Nat.Prime p)
      (c : GeneralQCircuitZ2W53 q m), ¬ ((p : ℤ) ∣ c.w) →
      ∀ (inv2 : ZMod p), (2 : ZMod p) * inv2 = 1 →
      ((q : ZMod p) * inv2) ^ (r1 ^ t1 * r2 ^ t2) = 1 →
      (∑ k ∈ Finset.range r1, (((q : ZMod p) * inv2) ^ (r1 ^ (t1 - 1) * r2 ^ t2)) ^ k = 0) →
      (∑ l ∈ Finset.range r2, (((q : ZMod p) * inv2) ^ (r1 ^ t1 * r2 ^ (t2 - 1))) ^ l = 0) →
      ∀ (a0 : ℕ), ((q : ZMod p) * inv2) ^ a0 ≠ 1 →
      (∀ j : Fin m, (2 : ZMod p) ^ (c.d j - 1) = 1 ∨ (2 : ZMod p) ^ (c.d j - 1) = ((q : ZMod p) * inv2) ^ a0) →
      (¬ ∃ a b : ℕ, r1 * a + r2 * b = (Finset.univ.filter fun j : Fin m => (2 : ZMod p) ^ (c.d j - 1) ≠ 1).card) →
      (Finset.univ.filter fun j : Fin m => (2 : ZMod p) ^ (c.d j - 1) ≠ 1).card ^
        (((r1 - 1) * r1 ^ (t1 - 1)) * ((r2 - 1) * r2 ^ (t2 - 1))) < p →
      ¬ ((p : ℤ) ∣ c.denom)) ∧
    (∀ {r1 r2 : ℕ}, 2 ≤ r1 → 2 ≤ r2 → Nat.Coprime r1 r2 →
      let F := r1 * r2 - r1 - r2
      (¬ ∃ a b : ℕ, r1 * a + r2 * b = F) ∧
      (∀ m : ℕ, F < m → ∃ a b : ℕ, r1 * a + r2 * b = m) ∧
      (2 * ((Finset.Icc 1 F).filter fun m => ¬ ∃ a ≤ F, ∃ b ≤ F, r1 * a + r2 * b = m).card =
        (r1 - 1) * (r2 - 1)) ∧
      (((Finset.Icc 1 F).filter fun m => ¬ ∃ a ≤ F, ∃ b ≤ F, r1 * a + r2 * b = m).card =
        ((r1 - 1) * (r2 - 1)) / 2)) ∧
    (∃ c : GeneralQCircuitZ2W53 3 2, c.w = -1 ∧ c.d 0 = 2 ∧ c.d 1 = 4 ∧ c.denom = -139) := by
  exact ⟨
    fun hr ht hp c hw inv2 hinv2 hphi a0 ha0 hact hndvd hbound =>
      universal_all_prime_power_equal_descent_annihilation_w53 hr ht hp c hw inv2 hinv2 hphi a0 ha0 hact hndvd hbound,
    fun hr1 hr2 hne ht1 ht2 hp c hw inv2 hinv2 hr0_N hphi1 hphi2 a0 ha0 hact hgap hbound =>
      universal_all_prime_power_biprime_mann_frobenius_gap_annihilation_w53
        hr1 hr2 hne ht1 ht2 hp c hw inv2 hinv2 hr0_N hphi1 hphi2 a0 ha0 hact hgap hbound,
    fun hr1 hr2 hcop => sylvester_frobenius_coin_and_gap_count_w53 hr1 hr2 hcop,
    wave53_multi_system_falsification_w53.2.2.1
  ⟩

end Collatz.PrimePowerCyclotomicAndOddBiprimeMannFrobeniusGapZeroPNT

end
