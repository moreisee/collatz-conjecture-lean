module

public import Collatz.LogDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collatz Dynamics Across the Three Canonical Euclidean Imaginary Quadratic Rings (`ℤ[ω]`, `ℤ[i]`, & `ℤ[√-2]`)

This module formalizes an unconditional algebraic-number-theoretic trichotomy for Collatz-type
maps across the three smallest Euclidean imaginary quadratic rings (all represented cleanly as
lightweight `ℤ × ℤ` structures with exact multiplication and quadratic norm, with zero heavy
`NumberField` imports):

1. **§1 Eisenstein Integers `ℤ[ω]` (`ω² + ω + 1 = 0`, `N(a, b) = a² - ab + b²`) — Complete Global Convergence**:
   - Multiplier `1 - ω` (`N = 3`) and divisor `2` (`N = 4`), with unique unit shift
     `eisenShift z ∈ {1, ω, 1 + ω}` (`N = 1`).
   - Exact norm contraction `eisenCollatzStep_norm_lt` for all `N(z) ≥ 16`, exponential decay
     `16 * N(T z) ≤ 15 * N(z)` for all `N(z) ≥ 24`, and pure-kernel verification that all `55`
     elements with `N ≤ 15` reach the exact four fixed points `{(0, 0), (1, 0), (0, -1), (1, 1)}`
     (norm `≤ 1`) within `9` steps.
   - Proves `eisenCollatz_eventually_le_three` (and convergence to the four norm-`≤ 1` fixed points
     in `O(log(N(z) + 1))` steps, zero divergent orbits, and complete cycle classification).
2. **§2 Gaussian Integers `ℤ[i]` (`i² = -1`, `N(a, b) = a² + b²`) — Norm-`3` Obstruction, Contractive `(1 + i)/2`, & Expansive `(1 + 2i)/(1 + i)` Escape**:
   - Exact norm-`3` obstruction `no_gaussInt_norm_three` (`∀ z, gaussNorm z ≠ 3`).
   - Globally contractive `(1 + i)/2` map: reaches `{(0, 0), (0, 1)}` (`⊆ {N ≤ 2}`) in
     `O(log(N(z) + 1))` steps with zero divergent orbits (`gaussContractive_eventually_le_two`).
   - Canonical expansive `(1 + 2i)/(1 + i)` map (`gaussExpStep`, norm drift `√5 / 2 > 1`):
     exact `(1 + i)`-adic parity-word bijection `gaussExpWord_bijective : Fin (2^k) ≃ (Fin k → Bool)`
     and power-saving expansive escape density `1` on `[-R, R]²` (`gaussExp_growth_power_saving`).
3. **§3 Quadratic Collatz Twin `ℤ[√-2]` (`θ² = -2`, `N(a, b) = a² + 2b²`) — Exact `√3 / 2` Contraction & Power-Saving Terras Density `1`**:
   - Multiplier `α = 1 + √-2` (`N = 3`), divisor `π = √-2` (`N = 2`), exact cycles `0`, `-1`, and
     the `5`-cycle `(1, 0) → (1, -1) → (0, -2) → (-2, 0) → (0, 1) → (1, 0)`.
   - Exact `(√-2)`-adic parity-word bijection `sn2CollatzWord_bijective : Fin (2^k) ≃ (Fin k → Bool)`.
   - Unconditional power-saving Terras stopping-time density `1` on `[-R, R]²`
     (`sn2Collatz_stoppingTime_power_saving`).
4. **§4 Master Trichotomy Summary (`quadratic_integer_collatz_trichotomy`)**.
-/

@[expose] public section

open scoped BigOperators Classical

/-!
## §1. Eisenstein Integers `ℤ[ω]` (`ω² + ω + 1 = 0`): Complete Global Convergence & Cycle Classification
-/

section EisensteinCollatz

/-- Eisenstein integer `a + b · ω` where `ω² + ω + 1 = 0`. -/
@[ext]
structure EisenInt where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

def eisenZero : EisenInt := ⟨0, 0⟩
def eisenOne : EisenInt := ⟨1, 0⟩
def eisenOmega : EisenInt := ⟨0, 1⟩
def eisenAdd (z w : EisenInt) : EisenInt := ⟨z.a + w.a, z.b + w.b⟩
def eisenSub (z w : EisenInt) : EisenInt := ⟨z.a - w.a, z.b - w.b⟩
def eisenNeg (z : EisenInt) : EisenInt := ⟨-z.a, -z.b⟩
def eisenMul (z w : EisenInt) : EisenInt :=
  ⟨z.a * w.a - z.b * w.b, z.a * w.b + z.b * w.a - z.b * w.b⟩

/-- Quadratic norm `N(a + b ω) = a² - a b + b²` on `ℤ[ω]`. -/
def eisenNorm (z : EisenInt) : ℕ :=
  (z.a ^ 2 - z.a * z.b + z.b ^ 2).natAbs

theorem eisenNorm_int_nonneg (z : EisenInt) :
    0 ≤ z.a ^ 2 - z.a * z.b + z.b ^ 2 := by
  nlinarith [sq_nonneg (2 * z.a - z.b), sq_nonneg z.b]

theorem eisenNorm_cast (z : EisenInt) :
    (eisenNorm z : ℤ) = z.a ^ 2 - z.a * z.b + z.b ^ 2 := by
  unfold eisenNorm
  exact Int.natAbs_of_nonneg (eisenNorm_int_nonneg z)

theorem eisenNorm_zero : eisenNorm eisenZero = 0 := rfl
theorem eisenNorm_one : eisenNorm eisenOne = 1 := rfl
theorem eisenNorm_omega : eisenNorm eisenOmega = 1 := rfl
theorem eisenNorm_one_sub_omega : eisenNorm ⟨1, -1⟩ = 3 := rfl
theorem eisenNorm_two : eisenNorm ⟨2, 0⟩ = 4 := rfl

theorem eisenNorm_eq_zero_iff (z : EisenInt) : eisenNorm z = 0 ↔ z = eisenZero := by
  constructor
  · intro h
    have hZ : z.a ^ 2 - z.a * z.b + z.b ^ 2 = 0 := by
      have hc := eisenNorm_cast z
      rw [h] at hc; omega
    have h4 : (2 * z.a - z.b) ^ 2 + 3 * z.b ^ 2 = 0 := by linarith only [hZ]
    have hb0 : z.b = 0 := by nlinarith [sq_nonneg (2 * z.a - z.b), sq_nonneg z.b]
    have ha0 : z.a = 0 := by nlinarith [sq_nonneg (2 * z.a - z.b)]
    exact EisenInt.ext ha0 hb0
  · rintro rfl; rfl

/-- Exact multiplicativity of the Eisenstein norm: `N(z · w) = N(z) · N(w)`. -/
theorem eisenNorm_mul (z w : EisenInt) :
    eisenNorm (eisenMul z w) = eisenNorm z * eisenNorm w := by
  zify
  rw [eisenNorm_cast, eisenNorm_cast, eisenNorm_cast]
  unfold eisenMul
  dsimp only
  ring

/-- Unique unit shift `eisenShift z ∈ {1, ω, 1 + ω}` (each of norm `1`, `0` if `2 ∣ z`)
making `(1 - ω) * z + eisenShift z` divisible by `2`. -/
def eisenShift (z : EisenInt) : EisenInt :=
  if z.a % 2 = 0 ∧ z.b % 2 = 0 then ⟨0, 0⟩
  else if z.a % 2 = 0 then ⟨1, 0⟩
  else if z.b % 2 = 0 then ⟨1, 1⟩
  else ⟨0, 1⟩

theorem eisenNorm_eisenShift_le_one (z : EisenInt) : eisenNorm (eisenShift z) ≤ 1 := by
  unfold eisenShift
  split_ifs <;> decide

theorem eisenNorm_eisenShift_eq_one {z : EisenInt} (h : ¬ (z.a % 2 = 0 ∧ z.b % 2 = 0)) :
    eisenNorm (eisenShift z) = 1 := by
  unfold eisenShift
  simp only [h, ↓reduceIte]
  split_ifs <;> decide

/-- Canonical Eisenstein Collatz map: `z / 2` if `2 ∣ z`, else `((1 - ω) · z + eisenShift z) / 2`. -/
def eisenCollatzStep (z : EisenInt) : EisenInt :=
  if z.a % 2 = 0 ∧ z.b % 2 = 0 then
    ⟨z.a / 2, z.b / 2⟩
  else
    let w := eisenAdd (eisenMul ⟨1, -1⟩ z) (eisenShift z)
    ⟨w.a / 2, w.b / 2⟩

/-- `k`-th iterate of `eisenCollatzStep`. -/
def eisenCollatzIter (k : ℕ) (z : EisenInt) : EisenInt :=
  (eisenCollatzStep^[k]) z

theorem eisenCollatzIter_zero (z : EisenInt) : eisenCollatzIter 0 z = z := rfl

theorem eisenCollatzIter_succ (k : ℕ) (z : EisenInt) :
    eisenCollatzIter (k + 1) z = eisenCollatzIter k (eisenCollatzStep z) :=
  Function.iterate_succ_apply eisenCollatzStep k z

theorem eisenCollatzIter_add (j k : ℕ) (z : EisenInt) :
    eisenCollatzIter (j + k) z = eisenCollatzIter j (eisenCollatzIter k z) :=
  Function.iterate_add_apply eisenCollatzStep j k z

/-- Exact divisibility identity: `2 · eisenCollatzStep z = z` when `2 ∣ z`, and
`2 · eisenCollatzStep z = (1 - ω) · z + eisenShift z` otherwise. -/
theorem two_mul_eisenCollatzStep (z : EisenInt) :
    eisenMul ⟨2, 0⟩ (eisenCollatzStep z) =
      if z.a % 2 = 0 ∧ z.b % 2 = 0 then z
      else eisenAdd (eisenMul ⟨1, -1⟩ z) (eisenShift z) := by
  unfold eisenCollatzStep eisenShift eisenAdd eisenMul
  by_cases he : z.a % 2 = 0 ∧ z.b % 2 = 0
  · simp only [he.1, he.2, and_self, ↓reduceIte]
    ext <;> dsimp only <;> omega
  · simp only [he, ↓reduceIte]
    by_cases ha : z.a % 2 = 0
    · simp only [ha, ↓reduceIte]
      ext <;> dsimp only <;> omega
    · simp only [ha, ↓reduceIte]
      by_cases hb : z.b % 2 = 0
      · simp only [hb, ↓reduceIte]
        ext <;> dsimp only <;> omega
      · simp only [hb, ↓reduceIte]
        ext <;> dsimp only <;> omega

/-- Exact Cauchy–Schwarz quadratic norm inequality on `ℤ[ω]`:
for any `u, v : EisenInt`, `(N(u + v) - N(u) - N(v))² ≤ 4 · N(u) · N(v)` in `ℤ`. -/
private theorem eisenNorm_add_sq_le (u v : EisenInt) :
    ((eisenNorm (eisenAdd u v) : ℤ) - (eisenNorm u : ℤ) - (eisenNorm v : ℤ)) ^ 2 ≤
      4 * (eisenNorm u : ℤ) * (eisenNorm v : ℤ) := by
  rw [eisenNorm_cast, eisenNorm_cast, eisenNorm_cast]
  unfold eisenAdd
  dsimp only
  have hsq : 0 ≤ 3 * (u.a * v.b - u.b * v.a) ^ 2 := by positivity
  linarith only [hsq,
    show 4 * (u.a ^ 2 - u.a * u.b + u.b ^ 2) * (v.a ^ 2 - v.a * v.b + v.b ^ 2) -
        ((u.a + v.a) ^ 2 - (u.a + v.a) * (u.b + v.b) + (u.b + v.b) ^ 2 -
          (u.a ^ 2 - u.a * u.b + u.b ^ 2) - (v.a ^ 2 - v.a * v.b + v.b ^ 2)) ^ 2 =
        3 * (u.a * v.b - u.b * v.a) ^ 2 by ring]

/-- Fundamental one-step quadratic norm inequality for `eisenCollatzStep`:
for every `z`, either `4 · N(T z) = N(z)` (even case) or
`(4 · N(T z) - 3 · N(z) - 1)² ≤ 12 · N(z)` (odd case). -/
theorem eisenCollatzStep_norm_quad (z : EisenInt) :
    4 * eisenNorm (eisenCollatzStep z) = eisenNorm z ∨
    ((4 * (eisenNorm (eisenCollatzStep z) : ℤ) - 3 * (eisenNorm z : ℤ) - 1) ^ 2 ≤
      12 * (eisenNorm z : ℤ)) := by
  have hmul := congrArg eisenNorm (two_mul_eisenCollatzStep z)
  rw [eisenNorm_mul, eisenNorm_two] at hmul
  by_cases he : z.a % 2 = 0 ∧ z.b % 2 = 0
  · simp only [he] at hmul
    exact Or.inl hmul
  · simp only [he, ↓reduceIte] at hmul
    right
    have hcs := eisenNorm_add_sq_le (eisenMul ⟨1, -1⟩ z) (eisenShift z)
    rw [← hmul, eisenNorm_mul, eisenNorm_one_sub_omega, eisenNorm_eisenShift_eq_one he] at hcs
    push_cast at hcs
    linarith only [hcs]

/-- **Strict Norm Contraction (`N ≥ 16`)**:
for EVERY Eisenstein integer `z` with `16 ≤ eisenNorm z`, `eisenNorm (eisenCollatzStep z) < eisenNorm z`. -/
theorem eisenCollatzStep_norm_lt {z : EisenInt} (hz : 16 ≤ eisenNorm z) :
    eisenNorm (eisenCollatzStep z) < eisenNorm z := by
  rcases eisenCollatzStep_norm_quad z with heven | hodd
  · omega
  · by_contra hge
    have hgeZ : (eisenNorm z : ℤ) ≤ (eisenNorm (eisenCollatzStep z) : ℤ) := by omega
    have hzZ : (16 : ℤ) ≤ (eisenNorm z : ℤ) := by omega
    have hdiff : (eisenNorm z : ℤ) - 1 ≤
        4 * (eisenNorm (eisenCollatzStep z) : ℤ) - 3 * (eisenNorm z : ℤ) - 1 := by omega
    have hsq : ((eisenNorm z : ℤ) - 1) ^ 2 ≤
        (4 * (eisenNorm (eisenCollatzStep z) : ℤ) - 3 * (eisenNorm z : ℤ) - 1) ^ 2 := by
      nlinarith only [hdiff, hzZ]
    nlinarith only [hsq, hodd, hzZ]

/-- **Exponential Norm Contraction (`N ≥ 24`)**:
for EVERY Eisenstein integer `z` with `24 ≤ eisenNorm z`,
`16 * eisenNorm (eisenCollatzStep z) ≤ 15 * eisenNorm z`. -/
theorem eisenCollatzStep_norm_exp_le {z : EisenInt} (hz : 24 ≤ eisenNorm z) :
    16 * eisenNorm (eisenCollatzStep z) ≤ 15 * eisenNorm z := by
  rcases eisenCollatzStep_norm_quad z with heven | hodd
  · omega
  · by_contra hgt
    have hgtZ : 15 * (eisenNorm z : ℤ) + 1 ≤ 16 * (eisenNorm (eisenCollatzStep z) : ℤ) := by omega
    have hzZ : (24 : ℤ) ≤ (eisenNorm z : ℤ) := by omega
    have hdiff : 3 * (eisenNorm z : ℤ) - 3 ≤
        4 * (4 * (eisenNorm (eisenCollatzStep z) : ℤ) - 3 * (eisenNorm z : ℤ) - 1) := by omega
    have hsq : (3 * (eisenNorm z : ℤ) - 3) ^ 2 ≤
        16 * (4 * (eisenNorm (eisenCollatzStep z) : ℤ) - 3 * (eisenNorm z : ℤ) - 1) ^ 2 := by
      nlinarith only [hdiff, hzZ]
    nlinarith only [hsq, hodd, hzZ]

/-- The exact four fixed points of `eisenCollatzStep` in `ℤ[ω]`:
`0 = (0, 0)`, `1 = (1, 0)`, `-ω = (0, -1)`, and `1 + ω = (1, 1)` (all of norm `≤ 1`). -/
def IsEisenFixedPoint (z : EisenInt) : Prop :=
  z = ⟨0, 0⟩ ∨ z = ⟨1, 0⟩ ∨ z = ⟨0, -1⟩ ∨ z = ⟨1, 1⟩

theorem eisenCollatzStep_eq_self_of_fixed {z : EisenInt} (hf : IsEisenFixedPoint z) :
    eisenCollatzStep z = z := by
  rcases hf with rfl | rfl | rfl | rfl <;> rfl

theorem eisenCollatzIter_eq_self_of_fixed {z : EisenInt} (hf : IsEisenFixedPoint z) (k : ℕ) :
    eisenCollatzIter k z = z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [eisenCollatzIter_succ, eisenCollatzStep_eq_self_of_fixed hf, ih]

theorem eisenNorm_le_one_of_fixed {z : EisenInt} (hf : IsEisenFixedPoint z) :
    eisenNorm z ≤ 1 := by
  rcases hf with rfl | rfl | rfl | rfl <;> decide

/-- Boolean check that `eisenCollatzIter 9 ⟨a, b⟩` lies in `{(0, 0), (1, 0), (0, -1), (1, 1)}`. -/
private def checkEisenSmallBox : Bool :=
  (List.range 9).all fun i =>
    (List.range 9).all fun j =>
      let z : EisenInt := ⟨(i : ℤ) - 4, (j : ℤ) - 4⟩
      if eisenNorm z ≤ 15 then
        let w := eisenCollatzIter 9 z
        decide (w = ⟨0, 0⟩ ∨ w = ⟨1, 0⟩ ∨ w = ⟨0, -1⟩ ∨ w = ⟨1, 1⟩)
      else true

private theorem checkEisenSmallBox_ok : checkEisenSmallBox = true := rfl

/-- Pure-kernel certification: EVERY Eisenstein integer with `eisenNorm z ≤ 15` reaches one of
the four norm-`≤ 1` fixed points `{(0, 0), (1, 0), (0, -1), (1, 1)}` in at most `9` steps! -/
theorem eisenCollatz_small_reaches_fixed {z : EisenInt} (hz : eisenNorm z ≤ 15) :
    IsEisenFixedPoint (eisenCollatzIter 9 z) := by
  have hnormZ : z.a ^ 2 - z.a * z.b + z.b ^ 2 ≤ 15 := by
    have := eisenNorm_cast z; omega
  have ha_bd : -4 ≤ z.a ∧ z.a ≤ 4 := by
    have h4 : 3 * z.a ^ 2 + (2 * z.b - z.a) ^ 2 = 4 * (z.a ^ 2 - z.a * z.b + z.b ^ 2) := by ring
    have ha2 : z.a ^ 2 ≤ 20 := by nlinarith [sq_nonneg (2 * z.b - z.a)]
    constructor <;> nlinarith
  have hb_bd : -4 ≤ z.b ∧ z.b ≤ 4 := by
    have h4 : 3 * z.b ^ 2 + (2 * z.a - z.b) ^ 2 = 4 * (z.a ^ 2 - z.a * z.b + z.b ^ 2) := by ring
    have hb2 : z.b ^ 2 ≤ 20 := by nlinarith [sq_nonneg (2 * z.a - z.b)]
    constructor <;> nlinarith
  let i : ℕ := (z.a + 4).toNat
  let j : ℕ := (z.b + 4).toNat
  have hi : i < 9 := by dsimp only [i]; omega
  have hj : j < 9 := by dsimp only [j]; omega
  have hz_eq : (⟨(i : ℤ) - 4, (j : ℤ) - 4⟩ : EisenInt) = z := by
    ext <;> dsimp only [i, j] <;> omega
  have hall := List.all_eq_true.mp checkEisenSmallBox_ok i (List.mem_range.mpr hi)
  have hcell := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
  dsimp only at hcell
  rw [hz_eq] at hcell
  simp only [hz, ↓reduceIte, decide_eq_true_eq] at hcell
  exact hcell

/-- Helper: reaching `{eisenNorm ≤ 23}` in at most `16 * Nat.log 2 (eisenNorm z + 1)` steps. -/
private theorem eisenCollatz_reaches_le_23 (z : EisenInt) :
    ∃ k : ℕ, k ≤ 16 * Nat.log 2 (eisenNorm z + 1) ∧ eisenNorm (eisenCollatzIter k z) ≤ 23 := by
  have hstep16 : ∀ w : EisenInt, 24 ≤ eisenNorm w →
      (∃ m : ℕ, m ≤ 16 ∧ eisenNorm (eisenCollatzIter m w) ≤ 23) ∨
      2 * eisenNorm (eisenCollatzIter 16 w) ≤ eisenNorm w := by
    intro w _
    by_cases hhit : ∃ m : ℕ, m ≤ 16 ∧ eisenNorm (eisenCollatzIter m w) ≤ 23
    · exact Or.inl hhit
    · right
      have hall : ∀ m : ℕ, m ≤ 16 → 24 ≤ eisenNorm (eisenCollatzIter m w) := by
        intro m hm
        by_contra hlt
        exact hhit ⟨m, hm, by omega⟩
      have hmul : ∀ m : ℕ, m ≤ 16 →
          16 ^ m * eisenNorm (eisenCollatzIter m w) ≤ 15 ^ m * eisenNorm w := by
        intro m hm
        induction m with
        | zero => simp [eisenCollatzIter_zero]
        | succ m ih =>
          have hm16 : m ≤ 16 := by omega
          have hge := hall m hm16
          have h1 := eisenCollatzStep_norm_exp_le hge
          have h2 := ih hm16
          have hiter : eisenCollatzIter (m + 1) w = eisenCollatzStep (eisenCollatzIter m w) :=
            Function.iterate_succ_apply' eisenCollatzStep m w
          rw [hiter, pow_succ, pow_succ]
          calc 16 ^ m * 16 * eisenNorm (eisenCollatzStep (eisenCollatzIter m w))
              = 16 ^ m * (16 * eisenNorm (eisenCollatzStep (eisenCollatzIter m w))) := by ring
            _ ≤ 16 ^ m * (15 * eisenNorm (eisenCollatzIter m w)) := Nat.mul_le_mul_left _ h1
            _ = 15 * (16 ^ m * eisenNorm (eisenCollatzIter m w)) := by ring
            _ ≤ 15 * (15 ^ m * eisenNorm w) := Nat.mul_le_mul_left 15 h2
            _ = 15 ^ m * 15 * eisenNorm w := by ring
      have h16 := hmul 16 le_rfl
      have hpow : 2 * 15 ^ 16 ≤ 16 ^ 16 := by norm_num
      have h2 := Nat.mul_le_mul_right (eisenNorm w) hpow
      have h3 : 2 * (16 ^ 16 * eisenNorm (eisenCollatzIter 16 w)) ≤ 16 ^ 16 * eisenNorm w := by
        calc 2 * (16 ^ 16 * eisenNorm (eisenCollatzIter 16 w))
            ≤ 2 * (15 ^ 16 * eisenNorm w) := Nat.mul_le_mul_left 2 h16
          _ = 2 * 15 ^ 16 * eisenNorm w := by ring
          _ ≤ 16 ^ 16 * eisenNorm w := h2
      have hrew : 16 ^ 16 * (2 * eisenNorm (eisenCollatzIter 16 w)) ≤ 16 ^ 16 * eisenNorm w := by
        linarith only [h3]
      exact Nat.le_of_mul_le_mul_left hrew (by positivity)
  -- Strong induction on `n = eisenNorm z`:
  suffices h : ∀ n : ℕ, ∀ z : EisenInt, eisenNorm z = n →
      ∃ k : ℕ, k ≤ 16 * Nat.log 2 n ∧ eisenNorm (eisenCollatzIter k z) ≤ 23 by
    obtain ⟨k, hk, h23⟩ := h (eisenNorm z) z rfl
    have hmono : Nat.log 2 (eisenNorm z) ≤ Nat.log 2 (eisenNorm z + 1) :=
      Nat.log_mono_right (by omega)
    exact ⟨k, by omega, h23⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro z hnz
    by_cases hle : n ≤ 23
    · exact ⟨0, Nat.zero_le _, by rw [eisenCollatzIter_zero, hnz]; exact hle⟩
    · have h24 : 24 ≤ eisenNorm z := by omega
      rcases hstep16 z h24 with ⟨m, hm16, hm23⟩ | hhalf
      · have hlog1 : 1 ≤ Nat.log 2 n :=
          Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ n)
        exact ⟨m, by omega, hm23⟩
      · set w := eisenCollatzIter 16 z
        by_cases hw0 : eisenNorm w = 0
        · have hlog1 : 1 ≤ Nat.log 2 n :=
            Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ n)
          refine ⟨16, by omega, ?_⟩
          change eisenNorm w ≤ 23
          omega
        · have hnw_lt : eisenNorm w < n := by omega
          obtain ⟨k', hk', hkw⟩ := ih (eisenNorm w) hnw_lt w rfl
          have hlog_step : Nat.log 2 (eisenNorm w) + 1 ≤ Nat.log 2 n := by
            have hpow_le : 2 ^ (Nat.log 2 (eisenNorm w) + 1) ≤ n := by
              rw [pow_succ']
              have h1 := Nat.pow_log_le_self 2 hw0
              omega
            exact Nat.le_log_of_pow_le (by decide) hpow_le
          refine ⟨k' + 16, by omega, ?_⟩
          rw [eisenCollatzIter_add]
          exact hkw

/-- **Complete Global Convergence Theorem on Eisenstein Integers `ℤ[ω]`**:
EVERY Eisenstein integer `z ∈ ℤ[ω]` reaches one of the four norm-`≤ 1` fixed points
`{(0, 0), (1, 0), (0, -1), (1, 1)}` (hence enters `{eisenNorm w ≤ 3}`) in at most
`16 * Nat.log 2 (eisenNorm z + 1) + 17` steps! -/
theorem eisenCollatz_reaches_fixed_in_log_steps (z : EisenInt) :
    ∃ k : ℕ, k ≤ 16 * Nat.log 2 (eisenNorm z + 1) + 17 ∧
      IsEisenFixedPoint (eisenCollatzIter k z) := by
  obtain ⟨k₁, hk₁, h23⟩ := eisenCollatz_reaches_le_23 z
  -- From `N ≤ 23` to `N ≤ 15` takes at most `8` strict-contraction steps:
  have hdrop : ∀ d : ℕ, ∀ w : EisenInt, eisenNorm w ≤ 15 + d →
      ∃ j : ℕ, j ≤ d ∧ eisenNorm (eisenCollatzIter j w) ≤ 15 := by
    intro d
    induction d with
    | zero => intro w hw; exact ⟨0, le_rfl, hw⟩
    | succ d ih =>
      intro w hw
      by_cases h15 : eisenNorm w ≤ 15
      · exact ⟨0, Nat.zero_le _, h15⟩
      · have hlt := eisenCollatzStep_norm_lt (z := w) (by omega)
        obtain ⟨j, hj, hj15⟩ := ih (eisenCollatzStep w) (by omega)
        refine ⟨j + 1, by omega, ?_⟩
        rw [eisenCollatzIter_succ]
        exact hj15
  obtain ⟨k₂, hk₂, h15⟩ := hdrop 8 (eisenCollatzIter k₁ z) (by omega)
  refine ⟨9 + k₂ + k₁, by omega, ?_⟩
  rw [eisenCollatzIter_add, eisenCollatzIter_add]
  exact eisenCollatz_small_reaches_fixed h15

/-- Every Eisenstein integer `z ∈ ℤ[ω]` reaches `{w : eisenNorm w ≤ 3}` in `O(log(N(z) + 1))`
steps (with ZERO divergent orbits). -/
theorem eisenCollatz_eventually_le_three (z : EisenInt) :
    ∃ k : ℕ, k ≤ 16 * Nat.log 2 (eisenNorm z + 1) + 17 ∧
      eisenNorm (eisenCollatzIter k z) ≤ 3 := by
  obtain ⟨k, hk, hfix⟩ := eisenCollatz_reaches_fixed_in_log_steps z
  exact ⟨k, hk, le_trans (eisenNorm_le_one_of_fixed hfix) (by decide)⟩

/-- **Complete Cycle Classification on ALL of `ℤ[ω]`**:
the ONLY periodic points of `eisenCollatzStep` in the ENTIRE ring `ℤ[ω]` are the four fixed points
`{(0, 0), (1, 0), (0, -1), (1, 1)}` (all of norm `≤ 1`), and EVERY orbit is eventually fixed! -/
theorem eisenCollatz_cycle_classification :
    (∀ z : EisenInt, IsEisenFixedPoint z → eisenCollatzStep z = z) ∧
    (∀ z : EisenInt, ∀ p : ℕ, 0 < p → eisenCollatzIter p z = z → IsEisenFixedPoint z) := by
  refine ⟨fun _ hf => eisenCollatzStep_eq_self_of_fixed hf, fun z p hp hcyc => ?_⟩
  obtain ⟨k, _, hfix⟩ := eisenCollatz_reaches_fixed_in_log_steps z
  have hmul : ∀ m : ℕ, eisenCollatzIter (m * p) z = z := by
    intro m
    induction m with
    | zero => simp [eisenCollatzIter_zero]
    | succ m ih => rw [Nat.succ_mul, add_comm, eisenCollatzIter_add, ih, hcyc]
  have hkp : k ≤ k * p := Nat.le_mul_of_pos_right k hp
  have heq : eisenCollatzIter (k * p) z = eisenCollatzIter k z := by
    rw [show k * p = (k * p - k) + k by omega, eisenCollatzIter_add]
    exact eisenCollatzIter_eq_self_of_fixed hfix (k * p - k)
  rw [hmul k] at heq
  rwa [heq]

end EisensteinCollatz

/-!
## Shared Combinatorial Box-Covering & Word-Weight Helpers (Used in §2 and §3)
-/

section SharedBoxAndWordHelpers

/-- Hamming weight (number of `true` coordinates) of a Boolean word `w : Fin k → Bool`. -/
def boolWordTrueCount {k : ℕ} (w : Fin k → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => w i = true)).card

/-- Exact generating-function identity on Boolean words:
`∑ w : Fin k → Bool, t ^ (boolWordTrueCount w) = (1 + t) ^ k` for EVERY `t : ℝ` and `k : ℕ`. -/
theorem sum_pow_boolWordTrueCount (t : ℝ) (k : ℕ) :
    ∑ w : Fin k → Bool, t ^ boolWordTrueCount w = (1 + t) ^ k := by
  induction k with
  | zero =>
    have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext w
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim w Fin.elim0
    rw [huniq, Finset.sum_singleton, pow_zero]
    unfold boolWordTrueCount
    simp
  | succ k ih =>
    let e : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
      { toFun := fun w => (w 0, fun i => w i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun w => by
          funext j
          refine Fin.cases ?_ ?_ j <;> simp
        right_inv := fun ⟨b, v⟩ => by
          ext <;> simp }
    have hwt : ∀ p : Bool × (Fin k → Bool),
        boolWordTrueCount (e.symm p) = (if p.1 = true then 1 else 0) + boolWordTrueCount p.2 := by
      rintro ⟨b, v⟩
      unfold boolWordTrueCount
      let S := (Finset.univ : Finset (Fin (k + 1))).filter (fun i => e.symm (b, v) i = true)
      let T := (Finset.univ : Finset (Fin k)).filter (fun i => v i = true)
      have hT_img : (T.image Fin.succ).card = T.card :=
        Finset.card_image_of_injective T (Fin.succ_injective k)
      by_cases hb : b = true
      · subst hb
        have hS : S = insert 0 (T.image Fin.succ) := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [S, e]
          · intro j
            simp only [S, T, e, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_image, Fin.succ_ne_zero, false_or, Fin.succ_inj, exists_eq_right]
            rfl
        have h0_nmem : (0 : Fin (k + 1)) ∉ T.image Fin.succ := by
          simp [Fin.succ_ne_zero]
        change S.card = (if true = true then 1 else 0) + T.card
        rw [hS, Finset.card_insert_of_notMem h0_nmem, hT_img]
        simp [add_comm]
      · have hb_false : b = false := by cases b <;> simp_all
        subst hb_false
        have hS : S = T.image Fin.succ := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [S, e]
          · intro j
            simp only [S, T, e, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Fin.succ_inj, exists_eq_right]
            rfl
        change S.card = (if false = true then 1 else 0) + T.card
        rw [hS, hT_img]
        simp
    rw [← Equiv.sum_comp e.symm]
    calc ∑ p : Bool × (Fin k → Bool), t ^ boolWordTrueCount (e.symm p)
        = ∑ p : Bool × (Fin k → Bool),
            t ^ ((if p.1 = true then 1 else 0) + boolWordTrueCount p.2) :=
          Finset.sum_congr rfl fun p _ => by rw [hwt p]
      _ = ∑ b : Bool, ∑ v : Fin k → Bool,
            t ^ (if b = true then 1 else 0) * t ^ boolWordTrueCount v := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => pow_add _ _ _
      _ = (∑ b : Bool, t ^ (if b = true then 1 else 0)) *
            (∑ v : Fin k → Bool, t ^ boolWordTrueCount v) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
      _ = (1 + t) * (1 + t) ^ k := by
          rw [ih, Fintype.sum_bool]
          simp [add_comm]
      _ = (1 + t) ^ (k + 1) := by rw [pow_succ']

/-- Generic square-tiling covering bound on `[-R, R]² ⊂ ℤ × ℤ`:
if a predicate `Bad : ℤ × ℤ → Prop` depends only on `(a mod B, b mod B)` (periodic of period
`B ≥ 1` in both coordinates) and hits at most `M` points in `[0, B) × [0, B)`, then for ALL `R ≥ B`,
`#{p ∈ [-R, R]² | Bad p} ≤ 4 * (2 * R + 1)^2 * (M / B^2)` (in `ℕ`: `B^2 * #bad ≤ 4 * (2*R+1)^2 * M`,
or direct `card ≤ (2 * (R / B) + 2)^2 * M`). -/
private theorem square_box_periodic_bad_card_le {B M R : ℕ} (hB : 1 ≤ B)
    (Bad : ℤ × ℤ → Prop) [DecidablePred Bad]
    (hper : ∀ a b qa qb : ℤ, Bad (a + (B : ℤ) * qa, b + (B : ℤ) * qb) ↔ Bad (a, b))
    (hblock : ((Finset.range B ×ˢ Finset.range B).filter
      (fun u => Bad ((u.1 : ℤ), (u.2 : ℤ)))).card ≤ M) :
    (((Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter Bad).card) ≤
      (2 * (R / B) + 2) ^ 2 * M := by
  let Q := Finset.Icc (-((R / B : ℕ) : ℤ) - 1) ((R / B : ℕ) : ℤ)
  let U := (Finset.range B ×ˢ Finset.range B).filter (fun u => Bad ((u.1 : ℤ), (u.2 : ℤ)))
  let box := (Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter Bad
  let g : (ℤ × ℤ) → (ℤ × ℤ) × (ℕ × ℕ) := fun p =>
    ((p.1 / (B : ℤ), p.2 / (B : ℤ)), ((p.1 % (B : ℤ)).toNat, (p.2 % (B : ℤ)).toNat))
  have hB_pos : (0 : ℤ) < (B : ℤ) := by omega
  have hcard : box.card ≤ ((Q ×ˢ Q) ×ˢ U).card := by
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro p hp
      simp only [box, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hBad⟩
      simp only [g, Q, U, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter,
        Finset.mem_range]
      have hma_nn : 0 ≤ p.1 % (B : ℤ) := Int.emod_nonneg p.1 hB_pos.ne'
      have hma_lt : p.1 % (B : ℤ) < (B : ℤ) := Int.emod_lt_of_pos p.1 hB_pos
      have hmb_nn : 0 ≤ p.2 % (B : ℤ) := Int.emod_nonneg p.2 hB_pos.ne'
      have hmb_lt : p.2 % (B : ℤ) < (B : ℤ) := Int.emod_lt_of_pos p.2 hB_pos
      have hda_le : p.1 / (B : ℤ) ≤ ((R / B : ℕ) : ℤ) := by
        have h1 : p.1 / (B : ℤ) ≤ (R : ℤ) / (B : ℤ) := Int.ediv_le_ediv hB_pos ha2
        simpa only [Int.natCast_ediv] using h1
      have hdb_le : p.2 / (B : ℤ) ≤ ((R / B : ℕ) : ℤ) := by
        have h1 : p.2 / (B : ℤ) ≤ (R : ℤ) / (B : ℤ) := Int.ediv_le_ediv hB_pos hb2
        simpa only [Int.natCast_ediv] using h1
      have hda_ge : -((R / B : ℕ) : ℤ) - 1 ≤ p.1 / (B : ℤ) := by
        have hdm := Int.mul_ediv_add_emod p.1 (B : ℤ)
        have hR_lt : (R : ℤ) < (B : ℤ) * ((R / B : ℕ) : ℤ) + (B : ℤ) := by
          have := Nat.div_add_mod R B
          have := Nat.mod_lt R (by omega : 0 < B)
          omega
        nlinarith only [ha1, hdm, hma_lt, hR_lt, hB_pos]
      have hdb_ge : -((R / B : ℕ) : ℤ) - 1 ≤ p.2 / (B : ℤ) := by
        have hdm := Int.mul_ediv_add_emod p.2 (B : ℤ)
        have hR_lt : (R : ℤ) < (B : ℤ) * ((R / B : ℕ) : ℤ) + (B : ℤ) := by
          have := Nat.div_add_mod R B
          have := Nat.mod_lt R (by omega : 0 < B)
          omega
        nlinarith only [hb1, hdm, hmb_lt, hR_lt, hB_pos]
      have hBad_u : Bad (((p.1 % (B : ℤ)).toNat : ℤ), ((p.2 % (B : ℤ)).toNat : ℤ)) := by
        have h1 : ((p.1 % (B : ℤ)).toNat : ℤ) + (B : ℤ) * (p.1 / (B : ℤ)) = p.1 := by
          have := Int.mul_ediv_add_emod p.1 (B : ℤ)
          omega
        have h2 : ((p.2 % (B : ℤ)).toNat : ℤ) + (B : ℤ) * (p.2 / (B : ℤ)) = p.2 := by
          have := Int.mul_ediv_add_emod p.2 (B : ℤ)
          omega
        have hper' := hper ((p.1 % (B : ℤ)).toNat : ℤ) ((p.2 % (B : ℤ)).toNat : ℤ)
          (p.1 / (B : ℤ)) (p.2 / (B : ℤ))
        rw [h1, h2] at hper'
        exact hper'.mp hBad
      exact ⟨⟨⟨hda_ge, hda_le⟩, ⟨hdb_ge, hdb_le⟩⟩, ⟨⟨by omega, by omega⟩, hBad_u⟩⟩
    · intro p₁ _ p₂ _ hg
      have hq1 : p₁.1 / (B : ℤ) = p₂.1 / (B : ℤ) := congrArg (fun x => x.1.1) hg
      have hq2 : p₁.2 / (B : ℤ) = p₂.2 / (B : ℤ) := congrArg (fun x => x.1.2) hg
      have hr1 : (p₁.1 % (B : ℤ)).toNat = (p₂.1 % (B : ℤ)).toNat := congrArg (fun x => x.2.1) hg
      have hr2 : (p₁.2 % (B : ℤ)).toNat = (p₂.2 % (B : ℤ)).toNat := congrArg (fun x => x.2.2) hg
      have hm1 : p₁.1 % (B : ℤ) = p₂.1 % (B : ℤ) := by
        have hnn1 := Int.emod_nonneg p₁.1 hB_pos.ne'
        have hnn2 := Int.emod_nonneg p₂.1 hB_pos.ne'
        omega
      have hm2 : p₁.2 % (B : ℤ) = p₂.2 % (B : ℤ) := by
        have hnn1 := Int.emod_nonneg p₁.2 hB_pos.ne'
        have hnn2 := Int.emod_nonneg p₂.2 hB_pos.ne'
        omega
      have he1 := Int.mul_ediv_add_emod p₁.1 (B : ℤ)
      have he2 := Int.mul_ediv_add_emod p₂.1 (B : ℤ)
      have hf1 := Int.mul_ediv_add_emod p₁.2 (B : ℤ)
      have hf2 := Int.mul_ediv_add_emod p₂.2 (B : ℤ)
      exact Prod.ext (by rw [← he1, ← he2, hq1, hm1]) (by rw [← hf1, ← hf2, hq2, hm2])
  have hQ_card : Q.card = 2 * (R / B) + 2 := by
    dsimp only [Q]
    rw [Int.card_Icc]
    omega
  rw [Finset.card_product, Finset.card_product, hQ_card, ← sq] at hcard
  exact le_trans hcard (Nat.mul_le_mul_left _ hblock)

/-- Small-norm square count bound: at most `(2 * Nat.sqrt R + 1)^2` points in `[-R, R]²` satisfy
`a^2 + b^2 < R`. -/
private theorem square_box_small_norm_card_le (R : ℕ) :
    ((Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
      (fun p => (p.1 ^ 2 + p.2 ^ 2).natAbs < R)).card ≤ (2 * Nat.sqrt R + 1) ^ 2 := by
  let s := Nat.sqrt R
  let small := Finset.Icc (-(s : ℤ)) (s : ℤ) ×ˢ Finset.Icc (-(s : ℤ)) (s : ℤ)
  have hsub :
      (Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).filter
        (fun p => (p.1 ^ 2 + p.2 ^ 2).natAbs < R) ⊆ small := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, small] at hp ⊢
    have hnn : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
    have hltZ : p.1 ^ 2 + p.2 ^ 2 < (R : ℤ) := by
      have := Int.natAbs_of_nonneg hnn; omega
    have hs1 : R < (s + 1) * (s + 1) := Nat.lt_succ_sqrt R
    have hs1Z : (R : ℤ) < ((s : ℤ) + 1) * ((s : ℤ) + 1) := by exact_mod_cast hs1
    have ha_lt : p.1 ^ 2 < ((s : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg p.2]
    have hb_lt : p.2 ^ 2 < ((s : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg p.1]
    exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hsmall_card : small.card = (2 * s + 1) ^ 2 := by
    dsimp only [small]
    rw [Finset.card_product, Int.card_Icc, ← sq]
    congr 1; omega
  exact (Finset.card_le_card hsub).trans_eq hsmall_card

end SharedBoxAndWordHelpers

/-!
## §2. Gaussian Integers `ℤ[i]` (`i² = -1`): Norm-`3` Obstruction, Contractive `(1+i)/2`, & Expansive `(1+2i)/(1+i)` Escape
-/

section GaussianCollatz

/-- Gaussian integer `a + b · i` where `i² = -1`. -/
@[ext]
structure GaussInt where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

def gaussZero : GaussInt := ⟨0, 0⟩
def gaussOne : GaussInt := ⟨1, 0⟩
def gaussI : GaussInt := ⟨0, 1⟩
def gaussPi : GaussInt := ⟨1, 1⟩
def gaussAlpha : GaussInt := ⟨1, 2⟩
def gaussAdd (z w : GaussInt) : GaussInt := ⟨z.a + w.a, z.b + w.b⟩
def gaussSub (z w : GaussInt) : GaussInt := ⟨z.a - w.a, z.b - w.b⟩
def gaussNeg (z : GaussInt) : GaussInt := ⟨-z.a, -z.b⟩
def gaussMul (z w : GaussInt) : GaussInt := ⟨z.a * w.a - z.b * w.b, z.a * w.b + z.b * w.a⟩

def gaussPow (z : GaussInt) : ℕ → GaussInt
  | 0 => gaussOne
  | k + 1 => gaussMul (gaussPow z k) z

/-- Quadratic norm `N(a + b i) = a² + b²` on `ℤ[i]`. -/
def gaussNorm (z : GaussInt) : ℕ :=
  (z.a ^ 2 + z.b ^ 2).natAbs

theorem gaussNorm_cast (z : GaussInt) : (gaussNorm z : ℤ) = z.a ^ 2 + z.b ^ 2 := by
  unfold gaussNorm
  exact Int.natAbs_of_nonneg (by positivity)

theorem gaussNorm_zero : gaussNorm gaussZero = 0 := rfl
theorem gaussNorm_one : gaussNorm gaussOne = 1 := rfl
theorem gaussNorm_i : gaussNorm gaussI = 1 := rfl
theorem gaussNorm_pi : gaussNorm gaussPi = 2 := rfl
theorem gaussNorm_alpha : gaussNorm gaussAlpha = 5 := rfl

theorem gaussNorm_eq_zero_iff (z : GaussInt) : gaussNorm z = 0 ↔ z = gaussZero := by
  constructor
  · intro h
    have hZ : z.a ^ 2 + z.b ^ 2 = 0 := by have := gaussNorm_cast z; rw [h] at this; omega
    exact GaussInt.ext
      (show z.a = 0 by nlinarith [sq_nonneg z.b])
      (show z.b = 0 by nlinarith [sq_nonneg z.a])
  · rintro rfl; rfl

theorem gaussNorm_mul (z w : GaussInt) :
    gaussNorm (gaussMul z w) = gaussNorm z * gaussNorm w := by
  zify
  rw [gaussNorm_cast, gaussNorm_cast, gaussNorm_cast]
  unfold gaussMul
  dsimp only
  ring

theorem gaussNorm_pow (z : GaussInt) (k : ℕ) :
    gaussNorm (gaussPow z k) = (gaussNorm z) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gaussPow, gaussNorm_mul, ih, pow_succ]

theorem gaussNorm_neg (z : GaussInt) : gaussNorm (gaussNeg z) = gaussNorm z := by
  zify; rw [gaussNorm_cast, gaussNorm_cast]; unfold gaussNeg; dsimp only; ring

theorem gaussMul_comm (z w : GaussInt) : gaussMul z w = gaussMul w z := by
  ext <;> unfold gaussMul <;> dsimp only <;> ring

theorem gaussMul_assoc (x y z : GaussInt) :
    gaussMul (gaussMul x y) z = gaussMul x (gaussMul y z) := by
  ext <;> unfold gaussMul <;> dsimp only <;> ring

theorem gaussMul_one (z : GaussInt) : gaussMul z gaussOne = z := by
  ext <;> unfold gaussMul gaussOne <;> dsimp only <;> ring

theorem gaussOne_mul (z : GaussInt) : gaussMul gaussOne z = z := by
  ext <;> unfold gaussMul gaussOne <;> dsimp only <;> ring

theorem gaussMul_add (x y z : GaussInt) :
    gaussMul x (gaussAdd y z) = gaussAdd (gaussMul x y) (gaussMul x z) := by
  ext <;> unfold gaussMul gaussAdd <;> dsimp only <;> ring

theorem gaussMul_sub (x y z : GaussInt) :
    gaussMul x (gaussSub y z) = gaussSub (gaussMul x y) (gaussMul x z) := by
  ext <;> unfold gaussMul gaussSub <;> dsimp only <;> ring

theorem gaussAdd_zero (z : GaussInt) : gaussAdd z gaussZero = z := by
  ext <;> unfold gaussAdd gaussZero <;> dsimp only <;> ring

theorem gaussMul_left_cancel {x y z : GaussInt} (hx : x ≠ gaussZero)
    (h : gaussMul x y = gaussMul x z) : y = z := by
  have hsub : gaussMul x (gaussSub y z) = gaussZero := by
    rw [gaussMul_sub, h]
    ext <;> unfold gaussSub gaussZero <;> dsimp only <;> ring
  have hn := congrArg gaussNorm hsub
  rw [gaussNorm_mul, gaussNorm_zero] at hn
  have hxn : gaussNorm x ≠ 0 := fun h0 => hx ((gaussNorm_eq_zero_iff x).mp h0)
  have hyn : gaussNorm (gaussSub y z) = 0 := (mul_eq_zero.mp hn).resolve_left hxn
  have hyz := (gaussNorm_eq_zero_iff _).mp hyn
  ext
  · have := congrArg GaussInt.a hyz; unfold gaussSub gaussZero at this; dsimp only at this; omega
  · have := congrArg GaussInt.b hyz; unfold gaussSub gaussZero at this; dsimp only at this; omega

theorem gaussNorm_sqrt_add_le (u v : GaussInt) :
    Real.sqrt (gaussNorm (gaussAdd u v) : ℝ) ≤
      Real.sqrt (gaussNorm u : ℝ) + Real.sqrt (gaussNorm v : ℝ) := by
  have h1 : (gaussNorm (gaussAdd u v) : ℝ) ≤
      (Real.sqrt (gaussNorm u : ℝ) + Real.sqrt (gaussNorm v : ℝ)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    have hZ : (gaussNorm (gaussAdd u v) : ℤ) - (gaussNorm u : ℤ) - (gaussNorm v : ℤ) =
        2 * (u.a * v.a + u.b * v.b) := by
      rw [gaussNorm_cast, gaussNorm_cast, gaussNorm_cast]
      unfold gaussAdd; dsimp only; ring
    have hcsZ : (u.a * v.a + u.b * v.b) ^ 2 ≤ (gaussNorm u : ℤ) * (gaussNorm v : ℤ) := by
      rw [gaussNorm_cast, gaussNorm_cast]
      nlinarith [sq_nonneg (u.a * v.b - u.b * v.a)]
    have hcsR : ((u.a * v.a + u.b * v.b : ℤ) : ℝ) ^ 2 ≤
        (Real.sqrt (gaussNorm u : ℝ) * Real.sqrt (gaussNorm v : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      exact_mod_cast hcsZ
    have hlin : ((u.a * v.a + u.b * v.b : ℤ) : ℝ) ≤
        Real.sqrt (gaussNorm u : ℝ) * Real.sqrt (gaussNorm v : ℝ) := by
      have hnn : 0 ≤ Real.sqrt (gaussNorm u : ℝ) * Real.sqrt (gaussNorm v : ℝ) := by positivity
      nlinarith [hcsR, hnn]
    have hZR : (gaussNorm (gaussAdd u v) : ℝ) - (gaussNorm u : ℝ) - (gaussNorm v : ℝ) =
        2 * ((u.a * v.a + u.b * v.b : ℤ) : ℝ) := by exact_mod_cast hZ
    linarith only [hZR, hlin]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩

theorem gaussNorm_sqrt_sub_ge (u v : GaussInt) :
    Real.sqrt (gaussNorm u : ℝ) - Real.sqrt (gaussNorm v : ℝ) ≤
      Real.sqrt (gaussNorm (gaussAdd u v) : ℝ) := by
  have heq : gaussAdd (gaussAdd u v) (gaussNeg v) = u := by
    ext <;> unfold gaussAdd gaussNeg <;> dsimp only <;> ring
  have h := gaussNorm_sqrt_add_le (gaussAdd u v) (gaussNeg v)
  rw [heq, gaussNorm_neg] at h
  linarith only [h]

/-! ### §2.1 Exact Norm-`3` Obstruction on Gaussian Integers `ℤ[i]` -/

/-- **Exact Norm-`3` Obstruction on `ℤ[i]`**:
NO Gaussian integer has norm `3` (`a² + b² ≡ 0, 1, 2 (mod 4)`), proving that NO Gaussian
Collatz map dividing by `1 + i` (`N = 2`) can match the `3 / 2` norm ratio of `3n + 1`! -/
theorem no_gaussInt_norm_three (z : GaussInt) : gaussNorm z ≠ 3 := by
  intro h
  have hZ : z.a ^ 2 + z.b ^ 2 = 3 := by have := gaussNorm_cast z; rw [h] at this; omega
  rcases Int.emod_two_eq_zero_or_one z.a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one z.b with hb | hb
  · have hka : z.a = 2 * (z.a / 2) := by omega
    have hkb : z.b = 2 * (z.b / 2) := by omega
    rw [hka, hkb] at hZ
    have h4 : (2 * (z.a / 2)) ^ 2 + (2 * (z.b / 2)) ^ 2 =
        4 * ((z.a / 2) ^ 2 + (z.b / 2) ^ 2) := by ring
    omega
  · have hka : z.a = 2 * (z.a / 2) := by omega
    have hkb : z.b = 2 * (z.b / 2) + 1 := by omega
    rw [hka, hkb] at hZ
    have h4 : (2 * (z.a / 2)) ^ 2 + (2 * (z.b / 2) + 1) ^ 2 =
        4 * ((z.a / 2) ^ 2 + (z.b / 2) ^ 2 + (z.b / 2)) + 1 := by ring
    omega
  · have hka : z.a = 2 * (z.a / 2) + 1 := by omega
    have hkb : z.b = 2 * (z.b / 2) := by omega
    rw [hka, hkb] at hZ
    have h4 : (2 * (z.a / 2) + 1) ^ 2 + (2 * (z.b / 2)) ^ 2 =
        4 * ((z.a / 2) ^ 2 + (z.a / 2) + (z.b / 2) ^ 2) + 1 := by ring
    omega
  · have hka : z.a = 2 * (z.a / 2) + 1 := by omega
    have hkb : z.b = 2 * (z.b / 2) + 1 := by omega
    rw [hka, hkb] at hZ
    have h4 : (2 * (z.a / 2) + 1) ^ 2 + (2 * (z.b / 2) + 1) ^ 2 =
        4 * ((z.a / 2) ^ 2 + (z.a / 2) + (z.b / 2) ^ 2 + (z.b / 2)) + 2 := by ring
    omega

/-! ### §2.2 Globally Contractive Gaussian `(1 + i) / 2` Map -/

/-- Globally contractive Gaussian `(1 + i) / 2` map:
`z / 2` if `2 ∣ z`; `((1 + i) · z) / 2` if `2 ∣ (a + b)` with `a, b` odd;
`((1 + i) · z + (1 + i)) / 2` if `a + b` is odd. -/
def gaussContractiveStep (z : GaussInt) : GaussInt :=
  if z.a % 2 = 0 ∧ z.b % 2 = 0 then
    ⟨z.a / 2, z.b / 2⟩
  else if (z.a + z.b) % 2 = 0 then
    ⟨(z.a - z.b) / 2, (z.a + z.b) / 2⟩
  else
    ⟨(z.a - z.b + 1) / 2, (z.a + z.b + 1) / 2⟩

def gaussContractiveIter (k : ℕ) (z : GaussInt) : GaussInt :=
  (gaussContractiveStep^[k]) z

theorem gaussContractiveIter_zero (z : GaussInt) : gaussContractiveIter 0 z = z := rfl

theorem gaussContractiveIter_succ (k : ℕ) (z : GaussInt) :
    gaussContractiveIter (k + 1) z = gaussContractiveIter k (gaussContractiveStep z) :=
  Function.iterate_succ_apply gaussContractiveStep k z

theorem gaussContractiveIter_add (j k : ℕ) (z : GaussInt) :
    gaussContractiveIter (j + k) z = gaussContractiveIter j (gaussContractiveIter k z) :=
  Function.iterate_add_apply gaussContractiveStep j k z

theorem gaussContractiveStep_norm_cases (z : GaussInt) :
    4 * gaussNorm (gaussContractiveStep z) = gaussNorm z ∨
    2 * gaussNorm (gaussContractiveStep z) = gaussNorm z ∨
    2 * (gaussNorm (gaussContractiveStep z) : ℤ) = (gaussNorm z : ℤ) + 2 * z.a + 1 := by
  unfold gaussContractiveStep
  by_cases h1 : z.a % 2 = 0 ∧ z.b % 2 = 0
  · left
    simp only [h1.1, h1.2, and_self, ↓reduceIte]
    zify
    rw [gaussNorm_cast, gaussNorm_cast]; dsimp only
    have ha : 2 * (z.a / 2) = z.a := by omega
    have hb : 2 * (z.b / 2) = z.b := by omega
    calc 4 * ((z.a / 2) ^ 2 + (z.b / 2) ^ 2) = (2 * (z.a / 2)) ^ 2 + (2 * (z.b / 2)) ^ 2 := by ring
      _ = z.a ^ 2 + z.b ^ 2 := by rw [ha, hb]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (z.a + z.b) % 2 = 0
    · right; left
      simp only [h2, ↓reduceIte]
      zify
      rw [gaussNorm_cast, gaussNorm_cast]; dsimp only
      have ha : 2 * ((z.a - z.b) / 2) = z.a - z.b := by omega
      have hb : 2 * ((z.a + z.b) / 2) = z.a + z.b := by omega
      have h4 : 4 * (((z.a - z.b) / 2) ^ 2 + ((z.a + z.b) / 2) ^ 2) = 2 * (z.a ^ 2 + z.b ^ 2) := by
        calc 4 * (((z.a - z.b) / 2) ^ 2 + ((z.a + z.b) / 2) ^ 2)
            = (2 * ((z.a - z.b) / 2)) ^ 2 + (2 * ((z.a + z.b) / 2)) ^ 2 := by ring
          _ = (z.a - z.b) ^ 2 + (z.a + z.b) ^ 2 := by rw [ha, hb]
          _ = 2 * (z.a ^ 2 + z.b ^ 2) := by ring
      linarith only [h4]
    · right; right
      simp only [h2, ↓reduceIte]
      rw [gaussNorm_cast, gaussNorm_cast]; dsimp only
      have ha : 2 * ((z.a - z.b + 1) / 2) = z.a - z.b + 1 := by omega
      have hb : 2 * ((z.a + z.b + 1) / 2) = z.a + z.b + 1 := by omega
      have h4 : 4 * (((z.a - z.b + 1) / 2) ^ 2 + ((z.a + z.b + 1) / 2) ^ 2) =
          2 * (z.a ^ 2 + z.b ^ 2 + 2 * z.a + 1) := by
        calc 4 * (((z.a - z.b + 1) / 2) ^ 2 + ((z.a + z.b + 1) / 2) ^ 2)
            = (2 * ((z.a - z.b + 1) / 2)) ^ 2 + (2 * ((z.a + z.b + 1) / 2)) ^ 2 := by ring
          _ = (z.a - z.b + 1) ^ 2 + (z.a + z.b + 1) ^ 2 := by rw [ha, hb]
          _ = 2 * (z.a ^ 2 + z.b ^ 2 + 2 * z.a + 1) := by ring
      linarith only [h4]

theorem gaussContractiveStep_norm_lt {z : GaussInt} (hz : 6 ≤ gaussNorm z) :
    gaussNorm (gaussContractiveStep z) < gaussNorm z := by
  rcases gaussContractiveStep_norm_cases z with h | h | h
  · omega
  · omega
  · have hZ : (gaussNorm z : ℤ) = z.a ^ 2 + z.b ^ 2 := gaussNorm_cast z
    have hlt : 2 * z.a + 1 < (gaussNorm z : ℤ) := by
      have hz6 : (6 : ℤ) ≤ z.a ^ 2 + z.b ^ 2 := by omega
      nlinarith [sq_nonneg (z.a - 1), sq_nonneg z.b]
    omega

theorem gaussContractiveStep_norm_exp_le {z : GaussInt} (hz : 20 ≤ gaussNorm z) :
    4 * gaussNorm (gaussContractiveStep z) ≤ 3 * gaussNorm z := by
  rcases gaussContractiveStep_norm_cases z with h | h | h
  · omega
  · omega
  · have hZ : (gaussNorm z : ℤ) = z.a ^ 2 + z.b ^ 2 := gaussNorm_cast z
    have hz20 : (20 : ℤ) ≤ z.a ^ 2 + z.b ^ 2 := by omega
    have h4a : 4 * z.a + 2 ≤ z.a ^ 2 + z.b ^ 2 := by
      have hsq : z.a ^ 2 ≤ z.a ^ 2 + z.b ^ 2 := by nlinarith [sq_nonneg z.b]
      nlinarith [sq_nonneg (z.a - 2), sq_nonneg z.b]
    omega

private def checkGaussContractiveSmall : Bool :=
  (List.range 5).all fun i =>
    (List.range 5).all fun j =>
      let z : GaussInt := ⟨(i : ℤ) - 2, (j : ℤ) - 2⟩
      if gaussNorm z ≤ 5 then
        let w := gaussContractiveIter 4 z
        decide (w = ⟨0, 0⟩ ∨ w = ⟨0, 1⟩)
      else true

private theorem checkGaussContractiveSmall_ok : checkGaussContractiveSmall = true := rfl

theorem gaussContractive_small_reaches_fixed {z : GaussInt} (hz : gaussNorm z ≤ 5) :
    gaussContractiveIter 4 z = ⟨0, 0⟩ ∨ gaussContractiveIter 4 z = ⟨0, 1⟩ := by
  have hZ : z.a ^ 2 + z.b ^ 2 ≤ 5 := by have := gaussNorm_cast z; omega
  have ha : -2 ≤ z.a ∧ z.a ≤ 2 := ⟨by nlinarith [sq_nonneg z.b], by nlinarith [sq_nonneg z.b]⟩
  have hb : -2 ≤ z.b ∧ z.b ≤ 2 := ⟨by nlinarith [sq_nonneg z.a], by nlinarith [sq_nonneg z.a]⟩
  let i : ℕ := (z.a + 2).toNat
  let j : ℕ := (z.b + 2).toNat
  have hi : i < 5 := by dsimp only [i]; omega
  have hj : j < 5 := by dsimp only [j]; omega
  have hz_eq : (⟨(i : ℤ) - 2, (j : ℤ) - 2⟩ : GaussInt) = z := by
    ext <;> dsimp only [i, j] <;> omega
  have hall := List.all_eq_true.mp checkGaussContractiveSmall_ok i (List.mem_range.mpr hi)
  have hcell := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
  dsimp only at hcell
  rw [hz_eq] at hcell
  simp only [hz, ↓reduceIte, decide_eq_true_eq] at hcell
  exact hcell

/-- **Complete Global Convergence of the Contractive Gaussian `(1 + i) / 2` Map**:
EVERY Gaussian integer `z ∈ ℤ[i]` reaches `{(0, 0), (0, 1)}` (hence `{gaussNorm w ≤ 2}`) in at
most `3 * Nat.log 2 (gaussNorm z + 1) + 18` steps, with ZERO divergent orbits! -/
theorem gaussContractive_eventually_le_two (z : GaussInt) :
    ∃ k : ℕ, k ≤ 3 * Nat.log 2 (gaussNorm z + 1) + 18 ∧
      (gaussContractiveIter k z = ⟨0, 0⟩ ∨ gaussContractiveIter k z = ⟨0, 1⟩) ∧
      gaussNorm (gaussContractiveIter k z) ≤ 2 := by
  have hreaches19 : ∃ k₁ : ℕ, k₁ ≤ 3 * Nat.log 2 (gaussNorm z + 1) ∧
      gaussNorm (gaussContractiveIter k₁ z) ≤ 19 := by
    have hstep3 : ∀ w : GaussInt, 20 ≤ gaussNorm w →
        (∃ m : ℕ, m ≤ 3 ∧ gaussNorm (gaussContractiveIter m w) ≤ 19) ∨
        2 * gaussNorm (gaussContractiveIter 3 w) ≤ gaussNorm w := by
      intro w _
      by_cases hhit : ∃ m : ℕ, m ≤ 3 ∧ gaussNorm (gaussContractiveIter m w) ≤ 19
      · exact Or.inl hhit
      · right
        have hall : ∀ m : ℕ, m ≤ 3 → 20 ≤ gaussNorm (gaussContractiveIter m w) := by
          intro m hm; by_contra hlt; exact hhit ⟨m, hm, by omega⟩
        have h0 := gaussContractiveStep_norm_exp_le (hall 0 (by decide))
        have h1 := gaussContractiveStep_norm_exp_le (hall 1 (by decide))
        have h2 := gaussContractiveStep_norm_exp_le (hall 2 (by decide))
        change 4 * gaussNorm (gaussContractiveIter 1 w) ≤ 3 * gaussNorm w at h0
        change 4 * gaussNorm (gaussContractiveIter 2 w) ≤ 3 * gaussNorm (gaussContractiveIter 1 w) at h1
        change 4 * gaussNorm (gaussContractiveIter 3 w) ≤ 3 * gaussNorm (gaussContractiveIter 2 w) at h2
        omega
    suffices h : ∀ n : ℕ, ∀ w : GaussInt, gaussNorm w = n →
        ∃ k : ℕ, k ≤ 3 * Nat.log 2 n ∧ gaussNorm (gaussContractiveIter k w) ≤ 19 by
      obtain ⟨k, hk, h19⟩ := h (gaussNorm z) z rfl
      have hmono : Nat.log 2 (gaussNorm z) ≤ Nat.log 2 (gaussNorm z + 1) :=
        Nat.log_mono_right (by omega)
      exact ⟨k, by omega, h19⟩
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hnw
      by_cases hle : n ≤ 19
      · exact ⟨0, Nat.zero_le _, by rw [gaussContractiveIter_zero, hnw]; exact hle⟩
      · have h20 : 20 ≤ gaussNorm w := by omega
        rcases hstep3 w h20 with ⟨m, hm3, hm19⟩ | hhalf
        · have hlog1 : 1 ≤ Nat.log 2 n :=
            Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ n)
          exact ⟨m, by omega, hm19⟩
        · set u := gaussContractiveIter 3 w
          by_cases hu0 : gaussNorm u = 0
          · have hlog1 : 1 ≤ Nat.log 2 n :=
              Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ n)
            refine ⟨3, by omega, ?_⟩
            change gaussNorm u ≤ 19; omega
          · have hnu_lt : gaussNorm u < n := by omega
            obtain ⟨k', hk', hku⟩ := ih (gaussNorm u) hnu_lt u rfl
            have hlog_step : Nat.log 2 (gaussNorm u) + 1 ≤ Nat.log 2 n := by
              have hpow_le : 2 ^ (Nat.log 2 (gaussNorm u) + 1) ≤ n := by
                rw [pow_succ']
                have h1 := Nat.pow_log_le_self 2 hu0
                omega
              exact Nat.le_log_of_pow_le (by decide) hpow_le
            refine ⟨k' + 3, by omega, ?_⟩
            rw [gaussContractiveIter_add]
            exact hku
  obtain ⟨k₁, hk₁, h19⟩ := hreaches19
  have hdrop : ∀ d : ℕ, ∀ w : GaussInt, gaussNorm w ≤ 5 + d →
      ∃ j : ℕ, j ≤ d ∧ gaussNorm (gaussContractiveIter j w) ≤ 5 := by
    intro d
    induction d with
    | zero => intro w hw; exact ⟨0, le_rfl, hw⟩
    | succ d ih =>
      intro w hw
      by_cases h5 : gaussNorm w ≤ 5
      · exact ⟨0, Nat.zero_le _, h5⟩
      · have hlt := gaussContractiveStep_norm_lt (z := w) (by omega)
        obtain ⟨j, hj, hj5⟩ := ih (gaussContractiveStep w) (by omega)
        refine ⟨j + 1, by omega, ?_⟩
        rw [gaussContractiveIter_succ]
        exact hj5
  obtain ⟨k₂, hk₂, h5⟩ := hdrop 14 (gaussContractiveIter k₁ z) (by omega)
  have hfix := gaussContractive_small_reaches_fixed h5
  refine ⟨4 + k₂ + k₁, by omega, ?_, ?_⟩
  · rw [gaussContractiveIter_add, gaussContractiveIter_add]; exact hfix
  · rw [gaussContractiveIter_add, gaussContractiveIter_add]
    rcases hfix with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide

/-! ### §2.3 Canonical Expansive Gaussian `(1 + 2i) / (1 + i)` Map: Bijection & Power-Saving Escape -/

/-- Parity bit `(a + b) % 2 ≠ 0` determining whether `1 + i ∤ z` in `ℤ[i]`. -/
def gaussExpOdd (z : GaussInt) : Bool :=
  decide ((z.a + z.b) % 2 ≠ 0)

/-- Canonical expansive Gaussian Collatz map:
`z / (1 + i)` if `2 ∣ (a + b)`, else `((1 + 2i) · z + 1) / (1 + i)` (norm drift `√5 / 2 > 1`). -/
def gaussExpStep (z : GaussInt) : GaussInt :=
  if (z.a + z.b) % 2 = 0 then
    ⟨(z.a + z.b) / 2, (z.b - z.a) / 2⟩
  else
    ⟨(3 * z.a - z.b + 1) / 2, (z.a + 3 * z.b - 1) / 2⟩

def gaussExpIter (k : ℕ) (z : GaussInt) : GaussInt :=
  (gaussExpStep^[k]) z

def gaussExpWord (k : ℕ) (z : GaussInt) : Fin k → Bool :=
  fun j => gaussExpOdd (gaussExpIter j.1 z)

def gaussExpOddCount : ℕ → GaussInt → ℕ
  | 0, _ => 0
  | k + 1, z => (if gaussExpOdd z = true then 1 else 0) + gaussExpOddCount k (gaussExpStep z)

def gaussExpAffConst : ℕ → GaussInt → GaussInt
  | 0, _ => gaussZero
  | k + 1, z =>
    if gaussExpOdd z = true then
      gaussAdd (gaussPow gaussAlpha (gaussExpOddCount k (gaussExpStep z)))
        (gaussMul gaussPi (gaussExpAffConst k (gaussExpStep z)))
    else
      gaussMul gaussPi (gaussExpAffConst k (gaussExpStep z))

theorem gaussExpIter_zero (z : GaussInt) : gaussExpIter 0 z = z := rfl

theorem gaussExpIter_succ (k : ℕ) (z : GaussInt) :
    gaussExpIter (k + 1) z = gaussExpIter k (gaussExpStep z) :=
  Function.iterate_succ_apply gaussExpStep k z

/-- Exact one-step `(1 + i)`-linear identity for `gaussExpStep`. -/
theorem gaussPi_mul_gaussExpStep (z : GaussInt) :
    gaussMul gaussPi (gaussExpStep z) =
      if (z.a + z.b) % 2 = 0 then z else gaussAdd (gaussMul gaussAlpha z) gaussOne := by
  unfold gaussExpStep gaussMul gaussPi gaussAlpha gaussAdd gaussOne
  by_cases h : (z.a + z.b) % 2 = 0
  · simp only [h, ↓reduceIte]
    ext <;> dsimp only <;> omega
  · simp only [h, ↓reduceIte]
    ext <;> dsimp only <;> omega

theorem gaussExpOddCount_eq_word_count (k : ℕ) (z : GaussInt) :
    gaussExpOddCount k z = boolWordTrueCount (gaussExpWord k z) := by
  induction k generalizing z with
  | zero =>
    unfold gaussExpOddCount boolWordTrueCount
    simp
  | succ k ih =>
    unfold gaussExpOddCount
    rw [ih (gaussExpStep z)]
    unfold boolWordTrueCount
    let S := (Finset.univ : Finset (Fin (k + 1))).filter (fun i => gaussExpWord (k + 1) z i = true)
    let T := (Finset.univ : Finset (Fin k)).filter (fun i => gaussExpWord k (gaussExpStep z) i = true)
    have hT_img : (T.image Fin.succ).card = T.card :=
      Finset.card_image_of_injective T (Fin.succ_injective k)
    have hsucc : ∀ j : Fin k, gaussExpWord (k + 1) z j.succ = gaussExpWord k (gaussExpStep z) j := by
      intro j; unfold gaussExpWord; rw [Fin.val_succ, gaussExpIter_succ]
    by_cases h0 : gaussExpOdd z = true
    · have hS : S = insert 0 (T.image Fin.succ) := by
        ext i
        refine Fin.cases ?_ ?_ i
        · dsimp only [S]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            true_or, iff_true]
          unfold gaussExpWord
          simpa only [Fin.val_zero, gaussExpIter_zero] using h0
        · intro j
          dsimp only [S, T]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image, Fin.succ_ne_zero, false_or, Fin.succ_inj, exists_eq_right, hsucc]
      have h0_nmem : (0 : Fin (k + 1)) ∉ T.image Fin.succ := by simp [Fin.succ_ne_zero]
      change (if gaussExpOdd z = true then 1 else 0) + T.card = S.card
      rw [hS, Finset.card_insert_of_notMem h0_nmem, hT_img, ite_eq_left h0]
      omega
    · have hS : S = T.image Fin.succ := by
        ext i
        refine Fin.cases ?_ ?_ i
        · dsimp only [S]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Fin.succ_ne_zero, and_false, exists_false, iff_false]
          unfold gaussExpWord
          simpa only [Fin.val_zero, gaussExpIter_zero] using h0
        · intro j
          dsimp only [S, T]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Fin.succ_inj, exists_eq_right, hsucc]
      change (if gaussExpOdd z = true then 1 else 0) + T.card = S.card
      rw [hS, hT_img, ite_eq_right h0, zero_add]

theorem gaussExpOddCount_le (k : ℕ) (z : GaussInt) : gaussExpOddCount k z ≤ k := by
  induction k generalizing z with
  | zero => exact le_rfl
  | succ k ih =>
    unfold gaussExpOddCount
    have := ih (gaussExpStep z)
    split_ifs <;> omega

/-- Exact `k`-step affine formula:
`(1 + i)^k · T^[k] z = (1 + 2i)^{oddCount k z} · z + gaussExpAffConst k z`. -/
theorem gaussExp_affine (k : ℕ) (z : GaussInt) :
    gaussMul (gaussPow gaussPi k) (gaussExpIter k z) =
      gaussAdd (gaussMul (gaussPow gaussAlpha (gaussExpOddCount k z)) z)
        (gaussExpAffConst k z) := by
  induction k generalizing z with
  | zero =>
    simp only [gaussPow, gaussExpIter_zero, gaussExpOddCount, gaussExpAffConst,
      gaussOne_mul, gaussAdd_zero]
  | succ k ih =>
    have hstep := ih (gaussExpStep z)
    rw [gaussExpIter_succ]
    have hmul : gaussMul (gaussPow gaussPi (k + 1)) (gaussExpIter k (gaussExpStep z)) =
        gaussMul gaussPi (gaussMul (gaussPow gaussPi k) (gaussExpIter k (gaussExpStep z))) := by
      rw [gaussPow, gaussMul_comm (gaussPow gaussPi k) gaussPi, gaussMul_assoc]
    rw [hmul, hstep, gaussMul_add, ← gaussMul_assoc,
      gaussMul_comm gaussPi (gaussPow gaussAlpha _), gaussMul_assoc, gaussPi_mul_gaussExpStep]
    have hcnt_succ : gaussExpOddCount (k + 1) z =
        (if gaussExpOdd z = true then 1 else 0) + gaussExpOddCount k (gaussExpStep z) := rfl
    have haff_succ : gaussExpAffConst (k + 1) z =
        if gaussExpOdd z = true then
          gaussAdd (gaussPow gaussAlpha (gaussExpOddCount k (gaussExpStep z)))
            (gaussMul gaussPi (gaussExpAffConst k (gaussExpStep z)))
        else
          gaussMul gaussPi (gaussExpAffConst k (gaussExpStep z)) := rfl
    rw [hcnt_succ, haff_succ]
    by_cases he : (z.a + z.b) % 2 = 0
    · have hodd : gaussExpOdd z = false := by unfold gaussExpOdd; simp [he]
      simp only [he, hodd, Bool.false_eq_true, ↓reduceIte, zero_add]
    · have hodd : gaussExpOdd z = true := by unfold gaussExpOdd; simp [he]
      simp only [he, hodd, ↓reduceIte]
      rw [gaussMul_add, gaussMul_one, ← gaussMul_assoc,
        show gaussMul (gaussPow gaussAlpha (gaussExpOddCount k (gaussExpStep z))) gaussAlpha =
          gaussPow gaussAlpha (1 + gaussExpOddCount k (gaussExpStep z)) by
          rw [add_comm, gaussPow]]
      ext <;> unfold gaussAdd <;> dsimp only <;> ring

/-- Exact geometric norm bound on the additive affine constant:
`√N(gaussExpAffConst k z) ≤ 2 · (√5)^k`. -/
theorem gaussNorm_sqrt_expAffConst_le (k : ℕ) (z : GaussInt) :
    Real.sqrt (gaussNorm (gaussExpAffConst k z) : ℝ) ≤ 2 * (Real.sqrt 5) ^ k := by
  induction k generalizing z with
  | zero =>
    unfold gaussExpAffConst
    rw [gaussNorm_zero]
    simp
  | succ k ih =>
    have hih := ih (gaussExpStep z)
    have hstep_ineq : 2 * Real.sqrt 2 + 1 ≤ 2 * Real.sqrt 5 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have h2lt : Real.sqrt 2 < (3 : ℝ) / 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 5]
    unfold gaussExpAffConst
    split_ifs
    · have htri := gaussNorm_sqrt_add_le
        (gaussPow gaussAlpha (gaussExpOddCount k (gaussExpStep z)))
        (gaussMul gaussPi (gaussExpAffConst k (gaussExpStep z)))
      have hpow_le : Real.sqrt (gaussNorm (gaussPow gaussAlpha (gaussExpOddCount k (gaussExpStep z))) : ℝ) ≤
          (Real.sqrt 5) ^ k := by
        rw [gaussNorm_pow, gaussNorm_alpha, Nat.cast_pow, Nat.cast_ofNat]
        have hsqrt_pow : ∀ n : ℕ, Real.sqrt ((5 : ℝ) ^ n) = (Real.sqrt 5) ^ n := by
          intro n; induction n with
          | zero => simp
          | succ n ihn => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ihn]
        rw [hsqrt_pow]
        have h5ge1 : (1 : ℝ) ≤ Real.sqrt 5 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        exact pow_le_pow_right₀ h5ge1 (gaussExpOddCount_le k (gaussExpStep z))
      have hpi : Real.sqrt (gaussNorm (gaussMul gaussPi (gaussExpAffConst k (gaussExpStep z))) : ℝ) ≤
          Real.sqrt 2 * (2 * (Real.sqrt 5) ^ k) := by
        rw [gaussNorm_mul, gaussNorm_pi, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
        exact mul_le_mul_of_nonneg_left hih (Real.sqrt_nonneg 2)
      calc Real.sqrt (gaussNorm _ : ℝ)
          ≤ (Real.sqrt 5) ^ k + Real.sqrt 2 * (2 * (Real.sqrt 5) ^ k) := by
              linarith only [htri, hpow_le, hpi]
        _ = (2 * Real.sqrt 2 + 1) * (Real.sqrt 5) ^ k := by ring
        _ ≤ (2 * Real.sqrt 5) * (Real.sqrt 5) ^ k :=
            mul_le_mul_of_nonneg_right hstep_ineq (by positivity)
        _ = 2 * (Real.sqrt 5) ^ (k + 1) := by rw [pow_succ']; ring
    · rw [gaussNorm_mul, gaussNorm_pi, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
      have h25 : Real.sqrt 2 ≤ Real.sqrt 5 := Real.sqrt_le_sqrt (by norm_num)
      calc Real.sqrt 2 * Real.sqrt (gaussNorm (gaussExpAffConst k (gaussExpStep z)) : ℝ)
          ≤ Real.sqrt 5 * (2 * (Real.sqrt 5) ^ k) :=
            mul_le_mul h25 hih (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 2 * (Real.sqrt 5) ^ (k + 1) := by rw [pow_succ']; ring

/-! ### Exact `(1 + i)`-Adic Residue System & Parity-Word Bijection `Fin (2^k) ≃ (Fin k → Bool)` -/

/-- `gaussPi ^ k ∣ z` in `ℤ[i]`. -/
def GaussPiPowDvd (k : ℕ) (z : GaussInt) : Prop :=
  ∃ q : GaussInt, z = gaussMul (gaussPow gaussPi k) q

theorem gaussPi_dvd_iff (z : GaussInt) :
    (∃ q : GaussInt, z = gaussMul gaussPi q) ↔ (z.a + z.b) % 2 = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    unfold gaussMul gaussPi; dsimp only; omega
  · intro h
    refine ⟨⟨(z.a + z.b) / 2, (z.b - z.a) / 2⟩, ?_⟩
    ext <;> unfold gaussMul gaussPi <;> dsimp only <;> omega

theorem gaussPi_dvd_mul_alpha_iff (z : GaussInt) :
    (∃ q : GaussInt, gaussMul gaussAlpha z = gaussMul gaussPi q) ↔
      (∃ q : GaussInt, z = gaussMul gaussPi q) := by
  rw [gaussPi_dvd_iff, gaussPi_dvd_iff]
  unfold gaussMul gaussAlpha; dsimp only; omega

private theorem gaussPi_pow_dvd_of_mul_alpha {k : ℕ} {z : GaussInt}
    (h : GaussPiPowDvd k (gaussMul gaussAlpha z)) : GaussPiPowDvd k z := by
  induction k generalizing z with
  | zero => exact ⟨z, (gaussOne_mul z).symm⟩
  | succ k ih =>
    rcases h with ⟨q, hq⟩
    have h1 : ∃ q₁, gaussMul gaussAlpha z = gaussMul gaussPi q₁ := by
      refine ⟨gaussMul (gaussPow gaussPi k) q, ?_⟩
      rw [hq, gaussPow, gaussMul_comm (gaussPow gaussPi k) gaussPi, gaussMul_assoc]
    rcases (gaussPi_dvd_mul_alpha_iff z).mp h1 with ⟨z', rfl⟩
    have hcancel : gaussMul gaussAlpha z' = gaussMul (gaussPow gaussPi k) q := by
      apply gaussMul_left_cancel (x := gaussPi) (by decide)
      calc gaussMul gaussPi (gaussMul gaussAlpha z')
          = gaussMul gaussAlpha (gaussMul gaussPi z') := by
              rw [← gaussMul_assoc, gaussMul_comm gaussPi gaussAlpha, gaussMul_assoc]
        _ = gaussMul (gaussPow gaussPi (k + 1)) q := hq
        _ = gaussMul gaussPi (gaussMul (gaussPow gaussPi k) q) := by
              rw [gaussPow, gaussMul_comm (gaussPow gaussPi k) gaussPi, gaussMul_assoc]
    rcases ih ⟨q, hcancel⟩ with ⟨q', hq'⟩
    refine ⟨q', ?_⟩
    rw [hq', gaussPow, gaussMul_comm (gaussPow gaussPi k) gaussPi, gaussMul_assoc]

private theorem gaussPi_pow_dvd_of_mul_alpha_pow {k m : ℕ} {z : GaussInt}
    (h : GaussPiPowDvd k (gaussMul (gaussPow gaussAlpha m) z)) : GaussPiPowDvd k z := by
  induction m generalizing z with
  | zero => simpa only [gaussPow, gaussOne_mul] using h
  | succ m ih =>
    rw [gaussPow, gaussMul_assoc] at h
    exact gaussPi_pow_dvd_of_mul_alpha (ih h)

private theorem gaussExpAffConst_congr_of_word {k : ℕ} {z₁ z₂ : GaussInt}
    (hw : gaussExpWord k z₁ = gaussExpWord k z₂) :
    gaussExpOddCount k z₁ = gaussExpOddCount k z₂ ∧
    gaussExpAffConst k z₁ = gaussExpAffConst k z₂ := by
  induction k generalizing z₁ z₂ with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have h0 : gaussExpOdd z₁ = gaussExpOdd z₂ := by
      have := congrFun hw 0
      simpa only [gaussExpWord, Fin.val_zero, gaussExpIter_zero] using this
    have htail : gaussExpWord k (gaussExpStep z₁) = gaussExpWord k (gaussExpStep z₂) := by
      funext j
      have := congrFun hw j.succ
      simpa only [gaussExpWord, Fin.val_succ, gaussExpIter_succ] using this
    obtain ⟨hc, ha⟩ := ih htail
    constructor
    · unfold gaussExpOddCount; rw [h0, hc]
    · unfold gaussExpAffConst; rw [h0, hc, ha]

/-- **Exact `(1 + i)`-Adic Congruence Characterization of Parity Words**:
`gaussExpWord k z₁ = gaussExpWord k z₂ ↔ (1 + i)^k ∣ (z₁ - z₂)`. -/
theorem gaussExpWord_eq_iff_gaussPi_pow_dvd (k : ℕ) (z₁ z₂ : GaussInt) :
    gaussExpWord k z₁ = gaussExpWord k z₂ ↔ GaussPiPowDvd k (gaussSub z₁ z₂) := by
  constructor
  · intro hw
    obtain ⟨hc, ha⟩ := gaussExpAffConst_congr_of_word hw
    have h1 := gaussExp_affine k z₁
    have h2 := gaussExp_affine k z₂
    have hsub : gaussMul (gaussPow gaussPi k) (gaussSub (gaussExpIter k z₁) (gaussExpIter k z₂)) =
        gaussMul (gaussPow gaussAlpha (gaussExpOddCount k z₁)) (gaussSub z₁ z₂) := by
      rw [gaussMul_sub, h1, h2, hc, ha]
      ext <;> unfold gaussSub gaussAdd gaussMul <;> dsimp only <;> ring
    exact gaussPi_pow_dvd_of_mul_alpha_pow ⟨gaussSub (gaussExpIter k z₁) (gaussExpIter k z₂), hsub.symm⟩
  · intro hdvd
    induction k generalizing z₁ z₂ with
    | zero => funext j; exact Fin.elim0 j
    | succ k ih =>
      rcases hdvd with ⟨q, hq⟩
      have h1 : ∃ q₁, gaussSub z₁ z₂ = gaussMul gaussPi q₁ := by
        refine ⟨gaussMul (gaussPow gaussPi k) q, ?_⟩
        rw [hq, gaussPow, gaussMul_comm (gaussPow gaussPi k) gaussPi, gaussMul_assoc]
      have hpar : (z₁.a + z₁.b) % 2 = (z₂.a + z₂.b) % 2 := by
        have hm := (gaussPi_dvd_iff _).mp h1
        unfold gaussSub at hm; dsimp only at hm; omega
      have hodd : gaussExpOdd z₁ = gaussExpOdd z₂ := by
        unfold gaussExpOdd; simp only [hpar]
      have hstep_sub : GaussPiPowDvd k (gaussSub (gaussExpStep z₁) (gaussExpStep z₂)) := by
        have hmul : gaussMul gaussPi (gaussSub (gaussExpStep z₁) (gaussExpStep z₂)) =
            gaussMul gaussPi (gaussMul (gaussPow gaussPi k)
              (if (z₁.a + z₁.b) % 2 = 0 then q else gaussMul gaussAlpha q)) := by
          rw [gaussMul_sub, gaussPi_mul_gaussExpStep, gaussPi_mul_gaussExpStep]
          by_cases he : (z₁.a + z₁.b) % 2 = 0
          · have he2 : (z₂.a + z₂.b) % 2 = 0 := by omega
            simp only [he, he2, ↓reduceIte]
            rw [hq, gaussPow, gaussMul_comm (gaussPow gaussPi k) gaussPi, gaussMul_assoc]
          · have he2 : ¬ (z₂.a + z₂.b) % 2 = 0 := by omega
            simp only [he, he2, ↓reduceIte]
            have hcancel1 : gaussSub (gaussAdd (gaussMul gaussAlpha z₁) gaussOne)
                (gaussAdd (gaussMul gaussAlpha z₂) gaussOne) =
                gaussMul gaussAlpha (gaussSub z₁ z₂) := by
              ext <;> unfold gaussSub gaussAdd gaussMul gaussOne <;> dsimp only <;> ring
            rw [hcancel1, hq, gaussPow, gaussMul_comm (gaussPow gaussPi k) gaussPi,
              gaussMul_assoc, ← gaussMul_assoc gaussAlpha gaussPi _,
              gaussMul_comm gaussAlpha gaussPi, gaussMul_assoc,
              ← gaussMul_assoc gaussAlpha (gaussPow gaussPi k) q,
              gaussMul_comm gaussAlpha (gaussPow gaussPi k), gaussMul_assoc]
        exact ⟨if (z₁.a + z₁.b) % 2 = 0 then q else gaussMul gaussAlpha q,
          gaussMul_left_cancel (by decide) hmul⟩
      have htail := ih (gaussExpStep z₁) (gaussExpStep z₂) hstep_sub
      funext j
      refine Fin.cases ?_ ?_ j
      · simpa only [gaussExpWord, Fin.val_zero, gaussExpIter_zero] using hodd
      · intro i
        have := congrFun htail i
        simpa only [gaussExpWord, Fin.val_succ, gaussExpIter_succ] using this

/-- Exact coordinate criterion for `(1 + i)^(2r) ∣ z`: `(2^r : ℤ) ∣ z.a ∧ (2^r : ℤ) ∣ z.b`. -/
theorem gaussPi_pow_two_mul_dvd_iff (r : ℕ) (z : GaussInt) :
    GaussPiPowDvd (2 * r) z ↔ ((2 ^ r : ℕ) : ℤ) ∣ z.a ∧ ((2 ^ r : ℕ) : ℤ) ∣ z.b := by
  have hpi2 : gaussPow gaussPi 2 = ⟨0, 2⟩ := rfl
  have hmul_i : ∀ q : GaussInt, ∃ q' : GaussInt, gaussMul ⟨0, 2⟩ q = ⟨2 * q'.a, 2 * q'.b⟩ :=
    fun q => ⟨⟨-q.b, q.a⟩, by ext <;> unfold gaussMul <;> dsimp only <;> ring⟩
  have hmul_i' : ∀ q' : GaussInt, ∃ q : GaussInt, ⟨2 * q'.a, 2 * q'.b⟩ = gaussMul ⟨0, 2⟩ q :=
    fun q' => ⟨⟨q'.b, -q'.a⟩, by ext <;> unfold gaussMul <;> dsimp only <;> ring⟩
  induction r generalizing z with
  | zero =>
    constructor
    · intro _; exact ⟨one_dvd _, one_dvd _⟩
    · intro _; exact ⟨z, (gaussOne_mul z).symm⟩
  | succ r ih =>
    have hpow2 : gaussPow gaussPi (2 * (r + 1)) = gaussMul (gaussPow gaussPi (2 * r)) ⟨0, 2⟩ := by
      have hrew : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
      rw [hrew, gaussPow, gaussPow, gaussMul_assoc]; rfl
    constructor
    · rintro ⟨q, rfl⟩
      rw [hpow2, gaussMul_assoc]
      rcases hmul_i q with ⟨q', hq'⟩
      have htwo : gaussMul (gaussPow gaussPi (2 * r)) ⟨2 * q'.a, 2 * q'.b⟩ =
          ⟨2 * (gaussMul (gaussPow gaussPi (2 * r)) q').a,
           2 * (gaussMul (gaussPow gaussPi (2 * r)) q').b⟩ := by
        ext <;> unfold gaussMul <;> dsimp only <;> ring
      rw [hq', htwo]
      obtain ⟨ha, hb⟩ := (ih (gaussMul (gaussPow gaussPi (2 * r)) q')).mp ⟨q', rfl⟩
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
      exact ⟨mul_dvd_mul_left 2 ha, mul_dvd_mul_left 2 hb⟩
    · rintro ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat] at hka hkb
      have hhalf : ((2 ^ r : ℕ) : ℤ) ∣ (z.a / 2) ∧ ((2 ^ r : ℕ) : ℤ) ∣ (z.b / 2) := by
        refine ⟨⟨ka, ?_⟩, ⟨kb, ?_⟩⟩
        · rw [hka, mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
        · rw [hkb, mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
      rcases (ih ⟨z.a / 2, z.b / 2⟩).mpr hhalf with ⟨q', hq'⟩
      rcases hmul_i' q' with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [hpow2, gaussMul_assoc, ← hq]
      have htwo : gaussMul (gaussPow gaussPi (2 * r)) ⟨2 * q'.a, 2 * q'.b⟩ =
          ⟨2 * (gaussMul (gaussPow gaussPi (2 * r)) q').a,
           2 * (gaussMul (gaussPow gaussPi (2 * r)) q').b⟩ := by
        ext <;> unfold gaussMul <;> dsimp only <;> ring
      rw [htwo, ← hq']
      ext <;> dsimp only
      · rw [hka, mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
      · rw [hkb, mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]

/-- Canonical `2^k`-element complete residue system modulo `(1 + i)^k` in `ℤ[i]`:
`a ∈ [0, 2^((k+1)/2))`, `b ∈ [0, 2^(k/2))`. -/
def gaussRes (k : ℕ) (idx : Fin (2 ^ k)) : GaussInt :=
  ⟨((idx.1 % 2 ^ ((k + 1) / 2)) : ℤ), ((idx.1 / 2 ^ ((k + 1) / 2)) : ℤ)⟩

private theorem int_eq_zero_of_mul_eq_sub_lt {M a b k : ℤ} (hM : 0 < M)
    (ha0 : 0 ≤ a) (ha : a < M) (hb0 : 0 ≤ b) (hb : b < M) (h : a - b = M * k) : k = 0 := by
  by_contra hk
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have : k ≤ -1 := by omega
    nlinarith only [this, hM, ha0, hb, h]
  · have : 1 ≤ k := by omega
    nlinarith only [this, hM, hb0, ha, h]

/-- **Exact `(1 + i)`-Adic Parity-Word Bijection (`Fin (2^k) ≃ (Fin k → Bool)`)**:
every `k`-bit parity word occurs for a UNIQUE residue class modulo `(1 + i)^k`! -/
theorem gaussExpWord_bijective (k : ℕ) :
    Function.Bijective (fun idx : Fin (2 ^ k) => gaussExpWord k (gaussRes k idx)) := by
  have hcard : Fintype.card (Fin (2 ^ k)) = Fintype.card (Fin k → Bool) := by
    simp
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
  intro i₁ i₂ heq
  have hdvd : GaussPiPowDvd k (gaussSub (gaussRes k i₁) (gaussRes k i₂)) :=
    (gaussExpWord_eq_iff_gaussPi_pow_dvd k _ _).mp heq
  set z₁ := gaussRes k i₁
  set z₂ := gaussRes k i₂
  set ca := (k + 1) / 2
  set cb := k / 2
  have hcab : ca + cb = k := by dsimp only [ca, cb]; omega
  have hpow_mul : 2 ^ ca * 2 ^ cb = 2 ^ k := by rw [← pow_add, hcab]
  have ha1 : i₁.1 % 2 ^ ca < 2 ^ ca := Nat.mod_lt _ (Nat.two_pow_pos ca)
  have ha2 : i₂.1 % 2 ^ ca < 2 ^ ca := Nat.mod_lt _ (Nat.two_pow_pos ca)
  have hb1 : i₁.1 / 2 ^ ca < 2 ^ cb := Nat.div_lt_of_lt_mul (hpow_mul.symm ▸ i₁.isLt)
  have hb2 : i₂.1 / 2 ^ ca < 2 ^ cb := Nat.div_lt_of_lt_mul (hpow_mul.symm ▸ i₂.isLt)
  have hz1a : z₁.a = ((i₁.1 % 2 ^ ca : ℕ) : ℤ) := rfl
  have hz2a : z₂.a = ((i₂.1 % 2 ^ ca : ℕ) : ℤ) := rfl
  have hz1b : z₁.b = ((i₁.1 / 2 ^ ca : ℕ) : ℤ) := rfl
  have hz2b : z₂.b = ((i₂.1 / 2 ^ ca : ℕ) : ℤ) := rfl
  have h2cb_posZ : (0 : ℤ) < ((2 ^ cb : ℕ) : ℤ) := by exact_mod_cast Nat.two_pow_pos cb
  have hcoords : i₁.1 % 2 ^ ca = i₂.1 % 2 ^ ca ∧ i₁.1 / 2 ^ ca = i₂.1 / 2 ^ ca := by
    by_cases hke : k % 2 = 0
    · have hk2 : k = 2 * cb := by dsimp only [cb]; omega
      have hca_eq : ca = cb := by dsimp only [ca, cb]; omega
      have hdvd2 : GaussPiPowDvd (2 * cb) (gaussSub z₁ z₂) := hk2 ▸ hdvd
      obtain ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩ := (gaussPi_pow_two_mul_dvd_iff cb _).mp hdvd2
      unfold gaussSub at hka hkb; dsimp only at hka hkb
      rw [hz1a, hz2a] at hka; rw [hz1b, hz2b] at hkb
      rw [hca_eq] at ha1 ha2
      have ha1Z : ((i₁.1 % 2 ^ ca : ℕ) : ℤ) < ((2 ^ cb : ℕ) : ℤ) := by
        rw [hca_eq]; exact_mod_cast ha1
      have ha2Z : ((i₂.1 % 2 ^ ca : ℕ) : ℤ) < ((2 ^ cb : ℕ) : ℤ) := by
        rw [hca_eq]; exact_mod_cast ha2
      have hb1Z : ((i₁.1 / 2 ^ ca : ℕ) : ℤ) < ((2 ^ cb : ℕ) : ℤ) := by exact_mod_cast hb1
      have hb2Z : ((i₂.1 / 2 ^ ca : ℕ) : ℤ) < ((2 ^ cb : ℕ) : ℤ) := by exact_mod_cast hb2
      have hka0 : ka = 0 := int_eq_zero_of_mul_eq_sub_lt h2cb_posZ
        (Int.natCast_nonneg _) ha1Z (Int.natCast_nonneg _) ha2Z hka
      have hkb0 : kb = 0 := int_eq_zero_of_mul_eq_sub_lt h2cb_posZ
        (Int.natCast_nonneg _) hb1Z (Int.natCast_nonneg _) hb2Z hkb
      rw [hka0, mul_zero] at hka; rw [hkb0, mul_zero] at hkb
      exact ⟨by omega, by omega⟩
    · have hk2 : k = 2 * cb + 1 := by dsimp only [cb]; omega
      have hca_eq : ca = cb + 1 := by dsimp only [ca, cb]; omega
      rcases hdvd with ⟨q, hq⟩
      have hdvd_even : GaussPiPowDvd (2 * cb) (gaussSub z₁ z₂) := by
        refine ⟨gaussMul gaussPi q, ?_⟩
        rw [hq, hk2, gaussPow, gaussMul_assoc]
      obtain ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩ := (gaussPi_pow_two_mul_dvd_iff cb _).mp hdvd_even
      unfold gaussSub at hka hkb; dsimp only at hka hkb
      rw [hz1a, hz2a] at hka; rw [hz1b, hz2b] at hkb
      have hb1Z : ((i₁.1 / 2 ^ ca : ℕ) : ℤ) < ((2 ^ cb : ℕ) : ℤ) := by exact_mod_cast hb1
      have hb2Z : ((i₂.1 / 2 ^ ca : ℕ) : ℤ) < ((2 ^ cb : ℕ) : ℤ) := by exact_mod_cast hb2
      have hkb0 : kb = 0 := int_eq_zero_of_mul_eq_sub_lt h2cb_posZ
        (Int.natCast_nonneg _) hb1Z (Int.natCast_nonneg _) hb2Z hkb
      rw [hkb0, mul_zero] at hkb
      have hb_eq : i₁.1 / 2 ^ ca = i₂.1 / 2 ^ ca := by omega
      have hka_even : ka % 2 = 0 := by
        have hsub_eq : gaussSub z₁ z₂ = ⟨((2 ^ cb : ℕ) : ℤ) * ka, 0⟩ := by
          ext <;> unfold gaussSub <;> dsimp only
          · rw [hz1a, hz2a, hka]
          · rw [hz1b, hz2b, hkb]
        have hnorm := congrArg gaussNorm hq
        rw [hsub_eq, gaussNorm_mul, gaussNorm_pow, gaussNorm_pi, hk2] at hnorm
        have hnorm_lhs : gaussNorm ⟨((2 ^ cb : ℕ) : ℤ) * ka, 0⟩ = 2 ^ (2 * cb) * ka.natAbs ^ 2 := by
          zify; rw [gaussNorm_cast]; dsimp only
          rw [zero_pow (by decide), add_zero, mul_pow, sq_abs]
          rw [← pow_mul, mul_comm cb 2]
        rw [hnorm_lhs, pow_succ 2 (2 * cb)] at hnorm
        have h2_dvd : 2 ∣ ka.natAbs ^ 2 := by
          have : 2 ^ (2 * cb) * (2 * gaussNorm q) = 2 ^ (2 * cb) * ka.natAbs ^ 2 := by
            linarith only [hnorm]
          have heq' := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (2 * cb)) this
          exact ⟨gaussNorm q, heq'.symm⟩
        have h2_ka : 2 ∣ ka.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2_dvd
        omega
      have h2cb1 : 2 ^ ca = 2 * 2 ^ cb := by rw [hca_eq, pow_succ']
      have hka0 : ka = 0 := by
        have hka2 : ka = 2 * (ka / 2) := by omega
        have hka_rew : ((i₁.1 % 2 ^ ca : ℕ) : ℤ) - ((i₂.1 % 2 ^ ca : ℕ) : ℤ) =
            (2 * ((2 ^ cb : ℕ) : ℤ)) * (ka / 2) := by
          have h1 : ((2 ^ cb : ℕ) : ℤ) * ka = (2 * ((2 ^ cb : ℕ) : ℤ)) * (ka / 2) := by
            nlinarith only [hka2]
          exact hka.trans h1
        have hlt1 : ((i₁.1 % 2 ^ ca : ℕ) : ℤ) < 2 * ((2 ^ cb : ℕ) : ℤ) := by
          have h1 : i₁.1 % 2 ^ ca < 2 * 2 ^ cb := h2cb1 ▸ ha1
          exact_mod_cast h1
        have hlt2 : ((i₂.1 % 2 ^ ca : ℕ) : ℤ) < 2 * ((2 ^ cb : ℕ) : ℤ) := by
          have h2 : i₂.1 % 2 ^ ca < 2 * 2 ^ cb := h2cb1 ▸ ha2
          exact_mod_cast h2
        have hm0 : ka / 2 = 0 := int_eq_zero_of_mul_eq_sub_lt (by omega)
          (Int.natCast_nonneg _) hlt1 (Int.natCast_nonneg _) hlt2 hka_rew
        omega
      rw [hka0, mul_zero] at hka
      exact ⟨by omega, hb_eq⟩
  exact Fin.ext (by rw [← Nat.div_add_mod i₁.1 (2 ^ ca), ← Nat.div_add_mod i₂.1 (2 ^ ca),
    hcoords.1, hcoords.2])

/-- Canonical bijection `Fin (2 ^ k) ≃ (Fin k → Bool)` induced by `gaussExpWord`. -/
noncomputable def gaussExpWordEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective _ (gaussExpWord_bijective k)

/-- Exponentially rare low-odd-count words on `(Fin k → Bool)`:
`#{w : Fin k → Bool | 9 * boolWordTrueCount w ≤ 4 * k} / 2^k ≤ ((9/10)^9 / (4/5)^4)^(k/9)`
(with `(9/10)^9 / (4/5)^4 < 19/20 < 1`). -/
theorem card_low_odd_words_le (k : ℕ) :
    (((Finset.univ : Finset (Fin k → Bool)).filter
      (fun w => 9 * boolWordTrueCount w ≤ 4 * k)).card : ℝ) ≤
      (2 : ℝ) ^ k * (((9 : ℝ) / 10) / ((4 : ℝ) / 5) ^ ((4 : ℝ) / 9)) ^ k := by
  set t : ℝ := (4 : ℝ) / 5
  have ht0 : 0 < t := by dsimp only [t]; norm_num
  have ht1 : t ≤ 1 := by dsimp only [t]; norm_num
  have hsum := sum_pow_boolWordTrueCount t k
  have h1t : (1 + t) ^ k = (2 : ℝ) ^ k * ((9 : ℝ) / 10) ^ k := by
    dsimp only [t]; rw [← mul_pow]; norm_num
  rw [h1t] at hsum
  let Bad := (Finset.univ : Finset (Fin k → Bool)).filter
    (fun w => 9 * boolWordTrueCount w ≤ 4 * k)
  have hmarkov : (Bad.card : ℝ) * t ^ ((4 : ℝ) / 9 * (k : ℝ)) ≤ (2 : ℝ) ^ k * ((9 : ℝ) / 10) ^ k := by
    calc (Bad.card : ℝ) * t ^ ((4 : ℝ) / 9 * (k : ℝ))
        = ∑ _w ∈ Bad, t ^ ((4 : ℝ) / 9 * (k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ Bad, t ^ boolWordTrueCount w := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hle_nat : 9 * boolWordTrueCount w ≤ 4 * k := (Finset.mem_filter.mp hw).2
          have hleR : (boolWordTrueCount w : ℝ) ≤ (4 : ℝ) / 9 * (k : ℝ) := by
            have : (9 : ℝ) * (boolWordTrueCount w : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hle_nat
            linarith only [this]
          rw [← Real.rpow_natCast t (boolWordTrueCount w)]
          exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hleR
      _ ≤ ∑ w : Fin k → Bool, t ^ boolWordTrueCount w :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => pow_nonneg ht0.le _
      _ = (2 : ℝ) ^ k * ((9 : ℝ) / 10) ^ k := hsum
  have hpow_pos : 0 < t ^ ((4 : ℝ) / 9 * (k : ℝ)) := Real.rpow_pos_of_pos ht0 _
  have hdiv : (Bad.card : ℝ) ≤ (2 : ℝ) ^ k * ((9 : ℝ) / 10) ^ k / t ^ ((4 : ℝ) / 9 * (k : ℝ)) :=
    (le_div_iff₀ hpow_pos).mpr hmarkov
  have hrew : (2 : ℝ) ^ k * ((9 : ℝ) / 10) ^ k / t ^ ((4 : ℝ) / 9 * (k : ℝ)) =
      (2 : ℝ) ^ k * (((9 : ℝ) / 10) / t ^ ((4 : ℝ) / 9)) ^ k := by
    rw [mul_div_assoc]
    congr 1
    rw [div_pow ((9 : ℝ) / 10) (t ^ ((4 : ℝ) / 9)) k,
      ← Real.rpow_natCast (t ^ ((4 : ℝ) / 9)) k, ← Real.rpow_mul ht0.le]
  rwa [hrew] at hdiv

/-- Explicit Gaussian box `[-R, R]² ⊂ ℤ[i]` of exact cardinality `(2 * R + 1)²`. -/
def gaussBox (R : ℕ) : Finset GaussInt :=
  (Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).image (fun p => ⟨p.1, p.2⟩)

theorem card_gaussBox (R : ℕ) : (gaussBox R).card = (2 * R + 1) ^ 2 := by
  unfold gaussBox
  rw [Finset.card_image_of_injective _ fun p₁ p₂ h => by
    exact Prod.ext (congrArg GaussInt.a h) (congrArg GaussInt.b h),
    Finset.card_product, Int.card_Icc, ← sq]
  congr 1; omega

/-- Elementary real bound `Real.log 2 < 1` (without extra imports). -/
private theorem log_two_lt_one_quad : Real.log 2 < 1 := by
  have h1 : Real.log ((3 : ℝ) / 2) ≤ (3 : ℝ) / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h2 : Real.log ((4 : ℝ) / 3) ≤ (4 : ℝ) / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hmul : Real.log 2 = Real.log ((3 : ℝ) / 2) + Real.log ((4 : ℝ) / 3) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith only [h1, h2, hmul]

/-- Helper for §2.3: every good Gaussian point `z ∈ gaussBox R` (`R ≥ R₀`, `gaussNorm z ≥ R`,
`4 * k < 9 * gaussExpOddCount k z`) achieves `(gaussNorm z)^(1 + η) ≤ gaussNorm (gaussExpIter k z)`. -/
private theorem gaussExp_good_point_grows {R r : ℕ} (hR32 : 2 ^ 32 ≤ R)
    (h2r_le : (2 : ℝ) ^ r ≤ (R : ℝ) ^ ((1 : ℝ) / 16))
    (hk_gt : (1 / 8 : ℝ) * (Real.log (R : ℝ) / Real.log 2) - 2 < ((2 * r : ℕ) : ℝ))
    {η θ : ℝ} (hη : η = 1 / 10000)
    (hθ : θ = Real.log (625 / 512 : ℝ) / (72 * Real.log 2) - 2 * η)
    (hθ_pos : 0 < θ)
    (hR_exp : Real.exp ((Real.log (4 * (2 : ℝ) ^ η * (625 / 512 : ℝ) ^ ((2 : ℝ) / 9)) + 1) / θ) < (R : ℝ))
    {z : GaussInt} (hz : z ∈ gaussBox R) (hNz_ge : R ≤ gaussNorm z)
    (hm_gt : 4 * (2 * r) < 9 * gaussExpOddCount (2 * r) z) :
    (gaussNorm z : ℝ) ^ (1 + η) ≤ (gaussNorm (gaussExpIter (2 * r) z) : ℝ) := by
  set k := 2 * r
  have hR1 : 1 ≤ R := by omega
  have hX_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
  have hNz_pos : (0 : ℝ) < (gaussNorm z : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNz_le : (gaussNorm z : ℝ) ≤ 2 * (R : ℝ) ^ 2 := by
    rcases Finset.mem_image.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
    simp only [Finset.mem_product, Finset.mem_Icc] at hab
    have hZ : (gaussNorm ⟨a, b⟩ : ℤ) = a ^ 2 + b ^ 2 := gaussNorm_cast ⟨a, b⟩
    have ha2 : a ^ 2 ≤ (R : ℤ) ^ 2 := by nlinarith [hab.1.1, hab.1.2]
    have hb2 : b ^ 2 ≤ (R : ℤ) ^ 2 := by nlinarith [hab.2.1, hab.2.2]
    have hsum : (gaussNorm ⟨a, b⟩ : ℤ) ≤ 2 * (R : ℤ) ^ 2 := by linarith only [hZ, ha2, hb2]
    exact_mod_cast hsum
  have hsqrt_pow_nat : ∀ (x : ℝ), 0 ≤ x → ∀ n : ℕ, Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
    intro x hx n
    induction n with
    | zero => simp
    | succ n ihn => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx n), ihn]
  have haff := congrArg (fun w => Real.sqrt (gaussNorm w : ℝ)) (gaussExp_affine k z)
  have hrev := gaussNorm_sqrt_sub_ge
    (gaussMul (gaussPow gaussAlpha (gaussExpOddCount k z)) z) (gaussExpAffConst k z)
  rw [← haff] at hrev
  have hsqrt_lhs : Real.sqrt (gaussNorm (gaussMul (gaussPow gaussPi k) (gaussExpIter k z)) : ℝ) =
      (Real.sqrt 2) ^ k * Real.sqrt (gaussNorm (gaussExpIter k z) : ℝ) := by
    rw [gaussNorm_mul, gaussNorm_pow, gaussNorm_pi, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.sqrt_mul (by positivity), hsqrt_pow_nat 2 (by norm_num) k]
  have hsqrt_rhs1 : Real.sqrt (gaussNorm (gaussMul (gaussPow gaussAlpha (gaussExpOddCount k z)) z) : ℝ) =
      (Real.sqrt 5) ^ gaussExpOddCount k z * Real.sqrt (gaussNorm z : ℝ) := by
    rw [gaussNorm_mul, gaussNorm_pow, gaussNorm_alpha, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.sqrt_mul (by positivity), hsqrt_pow_nat 5 (by norm_num) (gaussExpOddCount k z)]
  have haff_bd := gaussNorm_sqrt_expAffConst_le k z
  have h5k_small : 2 * (Real.sqrt 5) ^ k ≤ (1 / 2 : ℝ) * Real.sqrt (gaussNorm z : ℝ) := by
    have h5k_le : (Real.sqrt 5) ^ k ≤ (R : ℝ) ^ ((3 : ℝ) / 16) := by
      have hsqrt5 : (Real.sqrt 5) ^ k = (5 : ℝ) ^ r := by
        dsimp only [k]; rw [pow_mul, Real.sq_sqrt (by norm_num)]
      rw [hsqrt5]
      calc (5 : ℝ) ^ r ≤ (8 : ℝ) ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
        _ = ((2 : ℝ) ^ r) ^ (3 : ℕ) := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← pow_mul, mul_comm 3 r, pow_mul]
        _ ≤ ((R : ℝ) ^ ((1 : ℝ) / 16)) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) h2r_le 3
        _ = (R : ℝ) ^ ((3 : ℝ) / 16) := by
            rw [← Real.rpow_natCast ((R : ℝ) ^ ((1 : ℝ) / 16)) 3, ← Real.rpow_mul hX_pos.le]
            norm_num
    have hR_half : (R : ℝ) ^ ((1 : ℝ) / 2) ≤ Real.sqrt (gaussNorm z : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow hX_pos.le (by exact_mod_cast hNz_ge) (by norm_num)
    have hR_gap : (4 : ℝ) * (R : ℝ) ^ ((3 : ℝ) / 16) ≤ (R : ℝ) ^ ((1 : ℝ) / 2) := by
      have hR32R : (2 : ℝ) ^ (32 : ℕ) ≤ (R : ℝ) := by exact_mod_cast hR32
      have h4_le : (4 : ℝ) ≤ (R : ℝ) ^ ((5 : ℝ) / 16) := by
        have h1 : ((2 : ℝ) ^ (32 : ℕ)) ^ ((5 : ℝ) / 16) ≤ (R : ℝ) ^ ((5 : ℝ) / 16) :=
          Real.rpow_le_rpow (by positivity) hR32R (by norm_num)
        have h2 : ((2 : ℝ) ^ (32 : ℕ)) ^ ((5 : ℝ) / 16) = (2 : ℝ) ^ (10 : ℕ) := by
          rw [← Real.rpow_natCast (2 : ℝ) 32, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (2 : ℝ) 10]
          congr 1; norm_num
        rw [h2] at h1; norm_num at h1; linarith only [h1]
      calc (4 : ℝ) * (R : ℝ) ^ ((3 : ℝ) / 16)
          ≤ (R : ℝ) ^ ((5 : ℝ) / 16) * (R : ℝ) ^ ((3 : ℝ) / 16) :=
            mul_le_mul_of_nonneg_right h4_le (by positivity)
        _ = (R : ℝ) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hX_pos]; norm_num
    linarith only [h5k_le, hR_half, hR_gap]
  have h5m_ge1 : (1 : ℝ) ≤ (Real.sqrt 5) ^ gaussExpOddCount k z :=
    one_le_pow₀ (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
  have hhalf_ge : (1 / 2 : ℝ) * (Real.sqrt 5) ^ gaussExpOddCount k z * Real.sqrt (gaussNorm z : ℝ) ≤
      (Real.sqrt 2) ^ k * Real.sqrt (gaussNorm (gaussExpIter k z) : ℝ) := by
    rw [hsqrt_lhs, hsqrt_rhs1] at hrev
    have hstep : 2 * (Real.sqrt 5) ^ k ≤
        (1 / 2 : ℝ) * (Real.sqrt 5) ^ gaussExpOddCount k z * Real.sqrt (gaussNorm z : ℝ) := by
      have := mul_le_mul_of_nonneg_right h5m_ge1 (Real.sqrt_nonneg (gaussNorm z : ℝ))
      linarith only [h5k_small, this]
    linarith only [hrev, haff_bd, hstep]
  have hsq_ge : (1 / 4 : ℝ) * ((5 : ℝ) ^ gaussExpOddCount k z / (2 : ℝ) ^ k) * (gaussNorm z : ℝ) ≤
      (gaussNorm (gaussExpIter k z) : ℝ) := by
    have hsq := pow_le_pow_left₀ (by positivity) hhalf_ge 2
    have hl : ((1 / 2 : ℝ) * (Real.sqrt 5) ^ gaussExpOddCount k z * Real.sqrt (gaussNorm z : ℝ)) ^ 2 =
        (1 / 4 : ℝ) * (5 : ℝ) ^ gaussExpOddCount k z * (gaussNorm z : ℝ) := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm (gaussExpOddCount k z) 2, pow_mul,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    have hr : ((Real.sqrt 2) ^ k * Real.sqrt (gaussNorm (gaussExpIter k z) : ℝ)) ^ 2 =
        (2 : ℝ) ^ k * (gaussNorm (gaussExpIter k z) : ℝ) := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hl, hr] at hsq
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [show (1 / 4 : ℝ) * ((5 : ℝ) ^ gaussExpOddCount k z / (2 : ℝ) ^ k) * (gaussNorm z : ℝ) =
        ((1 / 4 : ℝ) * (5 : ℝ) ^ gaussExpOddCount k z * (gaussNorm z : ℝ)) / (2 : ℝ) ^ k by ring,
      div_le_iff₀ h2k_pos]
    linarith only [hsq]
  have h5m_div : ((625 : ℝ) / 512) ^ ((k : ℝ) / 9) ≤ (5 : ℝ) ^ gaussExpOddCount k z / (2 : ℝ) ^ k := by
    have h9 : (((625 : ℝ) / 512) ^ ((k : ℝ) / 9)) ^ (9 : ℕ) ≤
        ((5 : ℝ) ^ gaussExpOddCount k z / (2 : ℝ) ^ k) ^ (9 : ℕ) := by
      rw [← Real.rpow_natCast (((625 : ℝ) / 512) ^ ((k : ℝ) / 9)) 9,
        ← Real.rpow_mul (by norm_num),
        show (k : ℝ) / 9 * ((9 : ℕ) : ℝ) = (k : ℝ) by norm_num, Real.rpow_natCast,
        div_pow ((5 : ℝ) ^ gaussExpOddCount k z) ((2 : ℝ) ^ k) 9,
        ← pow_mul (5 : ℝ), ← pow_mul (2 : ℝ)]
      have h625 : ((625 : ℝ) / 512) ^ k = (5 : ℝ) ^ (4 * k) / (2 : ℝ) ^ (9 * k) := by
        rw [div_pow, show (625 : ℝ) = (5 : ℝ) ^ (4 : ℕ) by norm_num,
          show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num, ← pow_mul, ← pow_mul]
      rw [h625, mul_comm (gaussExpOddCount k z) 9, mul_comm k 9]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt (by positivity) (by decide : 9 ≠ 0)
    linarith only [this, h9]
  have hfactor_ge : (gaussNorm z : ℝ) ^ η ≤ (1 / 4 : ℝ) * ((625 : ℝ) / 512) ^ ((k : ℝ) / 9) := by
    have hη_nn : 0 ≤ η := by rw [hη]; norm_num
    have hNz_η : (gaussNorm z : ℝ) ^ η ≤ (2 : ℝ) ^ η * (R : ℝ) ^ (2 * η) := by
      calc (gaussNorm z : ℝ) ^ η
          ≤ (2 * (R : ℝ) ^ 2) ^ η := Real.rpow_le_rpow hNz_pos.le hNz_le hη_nn
        _ = (2 : ℝ) ^ η * ((R : ℝ) ^ 2) ^ η := Real.mul_rpow (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ η * (R : ℝ) ^ (2 * η) := by
            rw [← Real.rpow_natCast (R : ℝ) 2, ← Real.rpow_mul hX_pos.le]; norm_num
    have hlogR_gt : (Real.log (4 * (2 : ℝ) ^ η * (625 / 512 : ℝ) ^ ((2 : ℝ) / 9)) + 1) / θ <
        Real.log (R : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos _) hR_exp
      rwa [Real.log_exp] at h
    have hθ_mul : Real.log (4 * (2 : ℝ) ^ η * (625 / 512 : ℝ) ^ ((2 : ℝ) / 9)) < θ * Real.log (R : ℝ) := by
      have := (div_lt_iff₀ hθ_pos).mp hlogR_gt
      linarith only [this]
    have hexp_ge : 4 * (2 : ℝ) ^ η * (625 / 512 : ℝ) ^ ((2 : ℝ) / 9) ≤ (R : ℝ) ^ θ := by
      rw [Real.rpow_def_of_pos hX_pos, mul_comm (Real.log (R : ℝ)) θ]
      have h := Real.exp_lt_exp.mpr hθ_mul
      rw [Real.exp_log (by positivity)] at h
      exact h.le
    have h625_lb : (R : ℝ) ^ (Real.log (625 / 512 : ℝ) / (72 * Real.log 2)) /
        ((625 : ℝ) / 512) ^ ((2 : ℝ) / 9) ≤ ((625 : ℝ) / 512) ^ ((k : ℝ) / 9) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 625 / 512),
        Real.rpow_def_of_pos hX_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 625 / 512)]
      refine Real.exp_le_exp.mpr ?_
      have hlog625 : 0 < Real.log (625 / 512 : ℝ) := Real.log_pos (by norm_num)
      have hrew : Real.log (R : ℝ) * (Real.log (625 / 512 : ℝ) / (72 * Real.log 2)) =
          Real.log (625 / 512 : ℝ) * ((1 / 8 : ℝ) * (Real.log (R : ℝ) / Real.log 2) / 9) := by ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ hlog625.le
      linarith only [hk_gt]
    have hstep : 4 * (2 : ℝ) ^ η * (R : ℝ) ^ (2 * η) ≤
        (R : ℝ) ^ (Real.log (625 / 512 : ℝ) / (72 * Real.log 2)) / ((625 : ℝ) / 512) ^ ((2 : ℝ) / 9) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
      calc 4 * (2 : ℝ) ^ η * (R : ℝ) ^ (2 * η) * ((625 : ℝ) / 512) ^ ((2 : ℝ) / 9)
          = (4 * (2 : ℝ) ^ η * (625 / 512 : ℝ) ^ ((2 : ℝ) / 9)) * (R : ℝ) ^ (2 * η) := by ring
        _ ≤ (R : ℝ) ^ θ * (R : ℝ) ^ (2 * η) :=
            mul_le_mul_of_nonneg_right hexp_ge (by positivity)
        _ = (R : ℝ) ^ (Real.log (625 / 512 : ℝ) / (72 * Real.log 2)) := by
            rw [← Real.rpow_add hX_pos, hθ]; congr 1; ring
    have h4 : 4 * (gaussNorm z : ℝ) ^ η ≤ ((625 : ℝ) / 512) ^ ((k : ℝ) / 9) := by
      have h4a : 4 * (gaussNorm z : ℝ) ^ η ≤ 4 * (2 : ℝ) ^ η * (R : ℝ) ^ (2 * η) := by
        linarith only [hNz_η]
      linarith only [h4a, hstep, h625_lb]
    linarith only [h4]
  calc (gaussNorm z : ℝ) ^ (1 + η)
      = (gaussNorm z : ℝ) ^ η * (gaussNorm z : ℝ) := by
          rw [Real.rpow_add hNz_pos, Real.rpow_one, mul_comm]
    _ ≤ ((1 / 4 : ℝ) * ((625 : ℝ) / 512) ^ ((k : ℝ) / 9)) * (gaussNorm z : ℝ) :=
        mul_le_mul_of_nonneg_right hfactor_ge hNz_pos.le
    _ ≤ (1 / 4 : ℝ) * ((5 : ℝ) ^ gaussExpOddCount k z / (2 : ℝ) ^ k) * (gaussNorm z : ℝ) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h5m_div hNz_pos.le) (by norm_num)
    _ ≤ (gaussNorm (gaussExpIter k z) : ℝ) := hsq_ge

/-- **Power-Saving Expansive Escape Density `1` on Gaussian `ℤ[i]` (`(1 + 2i) / (1 + i)`)**:
there exist explicit constants `c₀ > 0`, `η > 0`, `δ > 0`, `C > 0` such that for ALL `R ≥ 1`,
setting `k = 2 * ⌊(1 / 16) · log₂ R⌋₊ ≤ ⌊c₀ · log R⌋₊`, the fraction of `z ∈ [-R, R]² ⊂ ℤ[i]`
failing `gaussNorm (gaussExpIter k z) ≥ (gaussNorm z)^(1 + η)` is at most `C · R^(-δ)`! -/
theorem gaussExp_growth_power_saving :
    ∃ c₀ η δ C : ℝ, 0 < c₀ ∧ 0 < η ∧ 0 < δ ∧ 0 < C ∧
      ∀ R : ℕ, 1 ≤ R →
        let k : ℕ := 2 * Nat.floor ((1 / 16 : ℝ) * (Real.log (R : ℝ) / Real.log 2))
        (k : ℝ) ≤ c₀ * Real.log (R : ℝ) ∧
        ((((gaussBox R).filter (fun z =>
            ¬ ((gaussNorm z : ℝ) ^ (1 + η) ≤ (gaussNorm (gaussExpIter k z) : ℝ)))).card : ℝ) /
          ((gaussBox R).card : ℝ)) ≤ C * (R : ℝ) ^ (-δ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ρ : ℝ := ((9 : ℝ) / 10) / ((4 : ℝ) / 5) ^ ((4 : ℝ) / 9)
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]
    exact div_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hρ_lt1 : ρ < 1 := by
    dsimp only [ρ]
    rw [div_lt_one (Real.rpow_pos_of_pos (by norm_num) _)]
    have hpow9 : ((9 : ℝ) / 10) ^ (9 : ℕ) < ((4 : ℝ) / 5) ^ (4 : ℕ) := by norm_num
    have hrew : ((4 : ℝ) / 5) ^ (4 : ℕ) = (((4 : ℝ) / 5) ^ ((4 : ℝ) / 9)) ^ (9 : ℕ) := by
      rw [← Real.rpow_natCast (((4 : ℝ) / 5) ^ ((4 : ℝ) / 9)) 9, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hrew] at hpow9
    by_contra hge
    push Not at hge
    have := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hge 9
    linarith only [this, hpow9]
  set δ : ℝ := min (1 / 2) (-(Real.log ρ) / (8 * Real.log 2))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    refine lt_min (by norm_num) (div_pos ?_ (by positivity))
    have := Real.log_neg hρ_pos hρ_lt1
    linarith only [this]
  set c₀ : ℝ := 1 / (8 * Real.log 2)
  set η : ℝ := 1 / 10000
  have hexp_gap : 0 < Real.log (625 / 512 : ℝ) / (72 * Real.log 2) - 2 * η := by
    have hlog_lb : (1 / 6 : ℝ) < Real.log (625 / 512 : ℝ) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 625 / 512)
      norm_num at h1
      linarith only [h1]
    have hdiv_gt : (1 / 432 : ℝ) < Real.log (625 / 512 : ℝ) / (72 * Real.log 2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [hlog_lb, log_two_lt_one_quad]
    dsimp only [η]
    linarith only [hdiv_gt]
  set θ : ℝ := Real.log (625 / 512 : ℝ) / (72 * Real.log 2) - 2 * η
  obtain ⟨R₁, hR₁⟩ := exists_nat_gt
    (Real.exp ((Real.log (4 * (2 : ℝ) ^ η * (625 / 512 : ℝ) ^ ((2 : ℝ) / 9)) + 1) / θ))
  let R₀ : ℕ := max R₁ (2 ^ 32)
  set C : ℝ := max ((R₀ : ℝ) ^ δ) (4 / ρ ^ 2 + 3)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨c₀, η, δ, C, by dsimp only [c₀]; positivity, by dsimp only [η]; norm_num, hδ_pos, hC_pos,
    fun R hR1 => ?_⟩
  set r : ℕ := Nat.floor ((1 / 16 : ℝ) * (Real.log (R : ℝ) / Real.log 2))
  set k : ℕ := 2 * r
  have hX_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR1)
  have hr_le : (r : ℝ) ≤ (1 / 16 : ℝ) * (Real.log (R : ℝ) / Real.log 2) :=
    Nat.floor_le (by positivity)
  have hk_le : (k : ℝ) ≤ c₀ * Real.log (R : ℝ) := by
    dsimp only [k, c₀]; push_cast
    have hrew : (2 : ℝ) * ((1 / 16 : ℝ) * (Real.log (R : ℝ) / Real.log 2)) =
        (1 / (8 * Real.log 2)) * Real.log (R : ℝ) := by ring
    linarith only [hr_le, hrew]
  refine ⟨hk_le, ?_⟩
  by_cases hsmallR : R < R₀
  · have hfrac1 :
        (((gaussBox R).filter (fun z =>
            ¬ ((gaussNorm z : ℝ) ^ (1 + η) ≤ (gaussNorm (gaussExpIter k z) : ℝ)))).card : ℝ) /
          ((gaussBox R).card : ℝ) ≤ 1 := by
      have hpos : (0 : ℝ) < ((gaussBox R).card : ℝ) := by rw [card_gaussBox]; positivity
      rw [div_le_one hpos]
      exact_mod_cast Finset.card_filter_le _ _
    have h1_le : (1 : ℝ) ≤ C * (R : ℝ) ^ (-δ) := by
      have hR_le : (R : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hsmallR.le
      have hrpow : (R : ℝ) ^ δ ≤ (R₀ : ℝ) ^ δ := Real.rpow_le_rpow hX_pos.le hR_le hδ_pos.le
      have hC_ge : (R₀ : ℝ) ^ δ ≤ C := le_max_left _ _
      rw [Real.rpow_neg hX_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hX_pos δ)]
      exact le_trans hrpow hC_ge
    exact le_trans hfrac1 h1_le
  · push Not at hsmallR
    have hR32 : 2 ^ 32 ≤ R := le_trans (le_max_right _ _) hsmallR
    have hRR1 : R₁ ≤ R := le_trans (le_max_left _ _) hsmallR
    have h2r_le : (2 : ℝ) ^ r ≤ (R : ℝ) ^ ((1 : ℝ) / 16) := by
      have hmul : (r : ℝ) * Real.log 2 ≤ (1 / 16 : ℝ) * Real.log (R : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hr_le hlog2.le
        have hrew : (1 / 16 : ℝ) * (Real.log (R : ℝ) / Real.log 2) * Real.log 2 =
            (1 / 16 : ℝ) * Real.log (R : ℝ) := by field_simp [hlog2.ne']
        linarith only [h, hrew]
      calc (2 : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log 2) := by
              rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        _ ≤ Real.exp ((1 / 16 : ℝ) * Real.log (R : ℝ)) := Real.exp_le_exp.mpr hmul
        _ = (R : ℝ) ^ ((1 : ℝ) / 16) := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]
    have h2r_le_R : 2 ^ r ≤ R := by
      have hR16 : (R : ℝ) ^ ((1 : ℝ) / 16) ≤ (R : ℝ) := by
        calc (R : ℝ) ^ ((1 : ℝ) / 16)
            ≤ (R : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR1 : (1 : ℝ) ≤ (R : ℝ))
                (by norm_num)
          _ = (R : ℝ) := Real.rpow_one (R : ℝ)
      have hR_le : ((2 ^ r : ℕ) : ℝ) ≤ (R : ℝ) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using le_trans h2r_le hR16
      exact Nat.cast_le.mp hR_le
    have hr_gt : (1 / 16 : ℝ) * (Real.log (R : ℝ) / Real.log 2) - 1 < (r : ℝ) :=
      Nat.sub_one_lt_floor _
    have hk_gt : (1 / 8 : ℝ) * (Real.log (R : ℝ) / Real.log 2) - 2 < ((2 * r : ℕ) : ℝ) := by
      push_cast; linarith only [hr_gt]
    have hR_exp : Real.exp ((Real.log (4 * (2 : ℝ) ^ η * (625 / 512 : ℝ) ^ ((2 : ℝ) / 9)) + 1) / θ) <
        (R : ℝ) := lt_of_lt_of_le hR₁ (by exact_mod_cast hRR1)
    let boxP := Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)
    let BadWord : ℤ × ℤ → Prop := fun p => 9 * gaussExpOddCount k ⟨p.1, p.2⟩ ≤ 4 * k
    let SmallNorm : ℤ × ℤ → Prop := fun p => (p.1 ^ 2 + p.2 ^ 2).natAbs < R
    have hfail_le :
        ((gaussBox R).filter (fun z =>
            ¬ ((gaussNorm z : ℝ) ^ (1 + η) ≤ (gaussNorm (gaussExpIter k z) : ℝ)))).card ≤
          (boxP.filter BadWord).card + (boxP.filter SmallNorm).card := by
      have hinj :
          ((gaussBox R).filter (fun z =>
              ¬ ((gaussNorm z : ℝ) ^ (1 + η) ≤ (gaussNorm (gaussExpIter k z) : ℝ)))).card ≤
          (boxP.filter BadWord ∪ boxP.filter SmallNorm).card := by
        refine Finset.card_le_card_of_injOn (fun z => (z.a, z.b)) ?_ ?_
        · intro z hz
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_union] at hz ⊢
          have hp_mem : (z.a, z.b) ∈ boxP := by
            rcases Finset.mem_image.mp hz.1 with ⟨⟨a, b⟩, hab, heq⟩
            cases heq; exact hab
          by_cases hsn : gaussNorm z < R
          · exact Or.inr ⟨hp_mem, hsn⟩
          · left
            refine ⟨hp_mem, ?_⟩
            by_contra hle
            have hzm : 4 * (2 * r) < 9 * gaussExpOddCount (2 * r) z := by
              change ¬ (9 * gaussExpOddCount (2 * r) z ≤ 4 * (2 * r)) at hle; omega
            exact hz.2 (gaussExp_good_point_grows hR32 h2r_le hk_gt rfl rfl hexp_gap hR_exp
              hz.1 (by omega) hzm)
        · intro z₁ _ z₂ _ h
          exact GaussInt.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
      exact le_trans hinj (Finset.card_union_le _ _)
    set B := 2 ^ r
    have hper : ∀ a b qa qb : ℤ,
        BadWord (a + (B : ℤ) * qa, b + (B : ℤ) * qb) ↔ BadWord (a, b) := by
      intro a b qa qb
      have hdvd : GaussPiPowDvd k (gaussSub ⟨a + (B : ℤ) * qa, b + (B : ℤ) * qb⟩ ⟨a, b⟩) := by
        dsimp only [k]
        rw [gaussPi_pow_two_mul_dvd_iff r]
        unfold gaussSub; dsimp only [B]
        exact ⟨⟨qa, by ring⟩, ⟨qb, by ring⟩⟩
      have hw := (gaussExpWord_eq_iff_gaussPi_pow_dvd k _ _).mpr hdvd
      have hc := (gaussExpAffConst_congr_of_word hw).1
      dsimp only [BadWord]; rw [hc]
    let BadFin := (Finset.univ : Finset (Fin k → Bool)).filter
      (fun w => 9 * boolWordTrueCount w ≤ 4 * k)
    have hblock : ((Finset.range B ×ˢ Finset.range B).filter
        (fun u => BadWord ((u.1 : ℤ), (u.2 : ℤ)))).card ≤ BadFin.card := by
      refine Finset.card_le_card_of_injOn (fun u => gaussExpWord k ⟨(u.1 : ℤ), (u.2 : ℤ)⟩) ?_ ?_
      · intro u hu
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, BadFin, BadWord] at hu ⊢
        rw [← gaussExpOddCount_eq_word_count]
        exact hu.2
      · intro u₁ hu₁ u₂ hu₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hu₁ hu₂
        have hdvd := (gaussExpWord_eq_iff_gaussPi_pow_dvd k _ _).mp heq
        dsimp only [k] at hdvd
        obtain ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩ := (gaussPi_pow_two_mul_dvd_iff r _).mp hdvd
        unfold gaussSub at hka hkb; dsimp only at hka hkb
        have hu1a : (u₁.1 : ℤ) < ((2 ^ r : ℕ) : ℤ) := by exact_mod_cast hu₁.1.1
        have hu2a : (u₂.1 : ℤ) < ((2 ^ r : ℕ) : ℤ) := by exact_mod_cast hu₂.1.1
        have hu1b : (u₁.2 : ℤ) < ((2 ^ r : ℕ) : ℤ) := by exact_mod_cast hu₁.1.2
        have hu2b : (u₂.2 : ℤ) < ((2 ^ r : ℕ) : ℤ) := by exact_mod_cast hu₂.1.2
        have hka0 : ka = 0 := by nlinarith only [hka, hu1a, hu2a]
        have hkb0 : kb = 0 := by nlinarith only [hkb, hu1b, hu2b]
        rw [hka0, mul_zero] at hka; rw [hkb0, mul_zero] at hkb
        exact Prod.ext (by omega) (by omega)
    have hbad_box : (boxP.filter BadWord).card ≤ (2 * (R / B) + 2) ^ 2 * BadFin.card :=
      square_box_periodic_bad_card_le (B := B) (M := BadFin.card) (R := R)
        (Nat.two_pow_pos r) BadWord hper hblock
    have hsmall_box : (boxP.filter SmallNorm).card ≤ (2 * Nat.sqrt R + 1) ^ 2 :=
      square_box_small_norm_card_le R
    have hB_posR : (0 : ℝ) < (B : ℝ) := by positivity
    have hbox_posR : (0 : ℝ) < ((gaussBox R).card : ℝ) := by rw [card_gaussBox]; positivity
    have hbad_div : ((boxP.filter BadWord).card : ℝ) / ((gaussBox R).card : ℝ) ≤
        4 * ρ ^ k := by
      have hratio_sq : ((2 * (R / B) + 2 : ℕ) : ℝ) ^ 2 / ((2 * R + 1 : ℕ) : ℝ) ^ 2 ≤
          4 / (2 : ℝ) ^ k := by
        have h2R : ((2 * (R / B) + 2 : ℕ) : ℝ) ≤ 2 * ((2 * R + 1 : ℕ) : ℝ) / (B : ℝ) := by
          have hdiv : (R / B : ℕ) * B ≤ R := Nat.div_mul_le_self R B
          have hdivR : ((R / B : ℕ) : ℝ) * (B : ℝ) ≤ (R : ℝ) := by exact_mod_cast hdiv
          have hBR : (B : ℝ) ≤ (R : ℝ) := by exact_mod_cast h2r_le_R
          rw [le_div_iff₀ hB_posR]
          push_cast
          nlinarith only [hdivR, hBR]
        have hsq := pow_le_pow_left₀ (by positivity) h2R 2
        have hB2 : (B : ℝ) ^ 2 = (2 : ℝ) ^ k := by
          dsimp only [B, k]; rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm r 2]
        rw [div_pow, mul_pow, hB2] at hsq
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq' := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp hsq
        linarith only [hsq']
      have hbad_R : ((boxP.filter BadWord).card : ℝ) ≤
          ((2 * (R / B) + 2 : ℕ) : ℝ) ^ 2 * (BadFin.card : ℝ) := by exact_mod_cast hbad_box
      have hBadFin := card_low_odd_words_le k
      rw [card_gaussBox]
      calc ((boxP.filter BadWord).card : ℝ) / (((2 * R + 1) ^ 2 : ℕ) : ℝ)
          ≤ (((2 * (R / B) + 2 : ℕ) : ℝ) ^ 2 * (BadFin.card : ℝ)) / ((2 * R + 1 : ℕ) : ℝ) ^ 2 := by
            have hden : (((2 * R + 1) ^ 2 : ℕ) : ℝ) = ((2 * R + 1 : ℕ) : ℝ) ^ 2 := by push_cast; rfl
            rw [hden]
            exact div_le_div_of_nonneg_right hbad_R (by positivity)
        _ = (((2 * (R / B) + 2 : ℕ) : ℝ) ^ 2 / ((2 * R + 1 : ℕ) : ℝ) ^ 2) * (BadFin.card : ℝ) := by
            ring
        _ ≤ (4 / (2 : ℝ) ^ k) * ((2 : ℝ) ^ k * ρ ^ k) :=
            mul_le_mul hratio_sq hBadFin (Nat.cast_nonneg _) (by positivity)
        _ = 4 * ρ ^ k := by field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
    have hρk_le : ρ ^ k ≤ (1 / ρ ^ 2) * (R : ℝ) ^ (-δ) := by
      have hlogρ : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt1
      have hδ_le : δ ≤ -(Real.log ρ) / (8 * Real.log 2) := min_le_right _ _
      have hexp_le : (k : ℝ) * Real.log ρ ≤ -2 * Real.log ρ - δ * Real.log (R : ℝ) := by
        have h1 : (k : ℝ) * Real.log ρ ≤ ((1 / 8 : ℝ) * (Real.log (R : ℝ) / Real.log 2) - 2) * Real.log ρ :=
          mul_le_mul_of_nonpos_right hk_gt.le hlogρ.le
        have h2 : δ * Real.log (R : ℝ) ≤ (-(Real.log ρ) / (8 * Real.log 2)) * Real.log (R : ℝ) :=
          mul_le_mul_of_nonneg_right hδ_le hlogR_nn
        have hrew : ((1 / 8 : ℝ) * (Real.log (R : ℝ) / Real.log 2) - 2) * Real.log ρ =
            -2 * Real.log ρ - (-(Real.log ρ) / (8 * Real.log 2)) * Real.log (R : ℝ) := by ring
        linarith only [h1, h2, hrew]
      calc ρ ^ k = Real.exp ((k : ℝ) * Real.log ρ) := by
              rw [Real.exp_nat_mul, Real.exp_log hρ_pos]
        _ ≤ Real.exp (-2 * Real.log ρ - δ * Real.log (R : ℝ)) := Real.exp_le_exp.mpr hexp_le
        _ = Real.exp (-2 * Real.log ρ) * Real.exp ((-δ) * Real.log (R : ℝ)) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring_nf
        _ = (1 / ρ ^ 2) * (R : ℝ) ^ (-δ) := by
            rw [Real.rpow_def_of_pos hX_pos, mul_comm (-δ),
              show -2 * Real.log ρ = -((2 : ℕ) * Real.log ρ) by norm_num,
              Real.exp_neg, Real.exp_nat_mul, Real.exp_log hρ_pos, one_div]
    have hsmall_div : ((boxP.filter SmallNorm).card : ℝ) / ((gaussBox R).card : ℝ) ≤
        3 * (R : ℝ) ^ (-δ) := by
      have hs_le : ((2 * Nat.sqrt R + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * (R : ℝ) := by
        have hsq : (Nat.sqrt R) ^ 2 ≤ R := by simpa [sq] using Nat.sqrt_le R
        have hs1 : 1 ≤ Nat.sqrt R := Nat.le_sqrt.mpr (by omega)
        have hnat : (2 * Nat.sqrt R + 1) ^ 2 ≤ 9 * R := by nlinarith only [hsq, hs1]
        exact_mod_cast hnat
      have hden_ge : 4 * (R : ℝ) ^ 2 ≤ ((gaussBox R).card : ℝ) := by
        rw [card_gaussBox]; push_cast; nlinarith only [hX_pos]
      have hfrac : ((boxP.filter SmallNorm).card : ℝ) / ((gaussBox R).card : ℝ) ≤
          3 * (R : ℝ) ^ (-(1 : ℝ)) := by
        have hnum : ((boxP.filter SmallNorm).card : ℝ) ≤ 9 * (R : ℝ) :=
          le_trans (by exact_mod_cast hsmall_box) hs_le
        calc ((boxP.filter SmallNorm).card : ℝ) / ((gaussBox R).card : ℝ)
            ≤ (9 * (R : ℝ)) / (4 * (R : ℝ) ^ 2) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden_ge
          _ = (9 / 4 : ℝ) * (R : ℝ)⁻¹ := by field_simp [hX_pos.ne']
          _ ≤ 3 * (R : ℝ) ^ (-(1 : ℝ)) := by
              rw [Real.rpow_neg hX_pos.le, Real.rpow_one]; nlinarith only [inv_pos.mpr hX_pos]
      have hδ1 : -(1 : ℝ) ≤ -δ := by have : δ ≤ 1 / 2 := min_le_left _ _; linarith only [this]
      exact le_trans hfrac (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR1 : (1 : ℝ) ≤ (R : ℝ)) hδ1)
        (by norm_num))
    have hfail_R :
        (((gaussBox R).filter (fun z =>
            ¬ ((gaussNorm z : ℝ) ^ (1 + η) ≤ (gaussNorm (gaussExpIter k z) : ℝ)))).card : ℝ) ≤
          ((boxP.filter BadWord).card : ℝ) + ((boxP.filter SmallNorm).card : ℝ) := by
      exact_mod_cast hfail_le
    have htot_div :
        (((gaussBox R).filter (fun z =>
            ¬ ((gaussNorm z : ℝ) ^ (1 + η) ≤ (gaussNorm (gaussExpIter k z) : ℝ)))).card : ℝ) /
          ((gaussBox R).card : ℝ) ≤ (4 / ρ ^ 2 + 3) * (R : ℝ) ^ (-δ) := by
      calc _ ≤ (((boxP.filter BadWord).card : ℝ) + ((boxP.filter SmallNorm).card : ℝ)) /
                ((gaussBox R).card : ℝ) := div_le_div_of_nonneg_right hfail_R hbox_posR.le
        _ = ((boxP.filter BadWord).card : ℝ) / ((gaussBox R).card : ℝ) +
            ((boxP.filter SmallNorm).card : ℝ) / ((gaussBox R).card : ℝ) := add_div _ _ _
        _ ≤ 4 * ((1 / ρ ^ 2) * (R : ℝ) ^ (-δ)) + 3 * (R : ℝ) ^ (-δ) := by
            linarith only [hbad_div, hρk_le, hsmall_div]
        _ = (4 / ρ ^ 2 + 3) * (R : ℝ) ^ (-δ) := by ring
    exact le_trans htot_div (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end GaussianCollatz

/-!
## §3. The Exact `√3 / 2` Quadratic Collatz Twin on `ℤ[√-2]` (`θ² = -2`, `N(a, b) = a² + 2b²`)

In `ℤ[√-2]`, the prime `π = √-2` has norm `N(π) = 2` and the multiplier `α = 1 + √-2` has norm
`N(α) = 3` — giving the **exact** `(1/2, 3/2)` norm dynamics of rational `3n + 1` (geometric norm
drift `√(3/4) = √3 / 2 < 1`, and identical `L^(1/2)` spectral contraction factor
`ρ(1/2) = (1 + √3) / (2√2) < 1` from `Collatz.LogDensity.rhoHalf`)!

We formalize:
- Lightweight ring arithmetic `SqrtNeg2Int` and exact norm multiplicativity `sn2Norm_mul`.
- The quadratic Collatz map `sn2CollatzStep`: even `a` → `z / √-2`; odd `a` → `((1 + √-2) z + 1) / √-2`.
- Certified exact cycles: fixed points `(0, 0)` and `(-1, 0)`, plus the exact minimal `5`-cycle
  `(1, 0) → (1, -1) → (0, -2) → (-2, 0) → (0, 1) → (1, 0)`.
- Exact `(√-2)`-adic divisibility characterization `sn2Pi_pow_dvd_iff` and exact parity-word
  bijection `sn2CollatzWord_bijective : Fin (2^k) ≃ (Fin k → Bool)`.
- Unconditional power-saving Terras stopping-time density `1` on `[-R, R]² ⊂ ℤ[√-2]`
  (`sn2Collatz_stoppingTime_power_saving` and `sn2Collatz_finite_stoppingTime_power_saving`).
-/

section SqrtNeg2Collatz

/-- Quadratic integer `a + b√-2 ∈ ℤ[√-2]` (`θ² = -2`). -/
@[ext]
structure SqrtNeg2Int where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

def sn2Zero : SqrtNeg2Int := ⟨0, 0⟩
def sn2One : SqrtNeg2Int := ⟨1, 0⟩
/-- Prime divisor `π = √-2` of norm `2`. -/
def sn2Pi : SqrtNeg2Int := ⟨0, 1⟩
/-- Odd-step multiplier `α = 1 + √-2` of norm `3`. -/
def sn2Alpha : SqrtNeg2Int := ⟨1, 1⟩

def sn2Add (z w : SqrtNeg2Int) : SqrtNeg2Int := ⟨z.a + w.a, z.b + w.b⟩
def sn2Sub (z w : SqrtNeg2Int) : SqrtNeg2Int := ⟨z.a - w.a, z.b - w.b⟩
def sn2Neg (z : SqrtNeg2Int) : SqrtNeg2Int := ⟨-z.a, -z.b⟩
def sn2Mul (z w : SqrtNeg2Int) : SqrtNeg2Int :=
  ⟨z.a * w.a - 2 * z.b * w.b, z.a * w.b + z.b * w.a⟩

def sn2Pow (z : SqrtNeg2Int) : ℕ → SqrtNeg2Int
  | 0 => sn2One
  | k + 1 => sn2Mul z (sn2Pow z k)

/-- Field norm `N(a + b√-2) = a² + 2b²` in `ℕ`. -/
def sn2Norm (z : SqrtNeg2Int) : ℕ :=
  (z.a ^ 2 + 2 * z.b ^ 2).natAbs

theorem sn2Norm_cast (z : SqrtNeg2Int) : (sn2Norm z : ℤ) = z.a ^ 2 + 2 * z.b ^ 2 := by
  unfold sn2Norm
  exact Int.natAbs_of_nonneg (by positivity)

theorem sn2Norm_zero : sn2Norm sn2Zero = 0 := rfl
theorem sn2Norm_one : sn2Norm sn2One = 1 := rfl
theorem sn2Norm_pi : sn2Norm sn2Pi = 2 := rfl
theorem sn2Norm_alpha : sn2Norm sn2Alpha = 3 := rfl

theorem sn2Norm_eq_zero_iff (z : SqrtNeg2Int) : sn2Norm z = 0 ↔ z = sn2Zero := by
  constructor
  · intro h
    have hz : z.a ^ 2 + 2 * z.b ^ 2 = 0 := by rw [← sn2Norm_cast, h]; rfl
    have ha : z.a = 0 := by nlinarith only [hz, sq_nonneg z.a, sq_nonneg z.b]
    have hb : z.b = 0 := by nlinarith only [hz, sq_nonneg z.a, sq_nonneg z.b]
    exact SqrtNeg2Int.ext ha hb
  · rintro rfl; rfl

theorem sn2Norm_mul (z w : SqrtNeg2Int) : sn2Norm (sn2Mul z w) = sn2Norm z * sn2Norm w := by
  zify
  simp only [sn2Norm_cast, sn2Mul]
  ring

theorem sn2Norm_pow (z : SqrtNeg2Int) (k : ℕ) : sn2Norm (sn2Pow z k) = sn2Norm z ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sn2Pow, sn2Norm_mul, ih, pow_succ']

theorem sn2Mul_comm (z w : SqrtNeg2Int) : sn2Mul z w = sn2Mul w z := by
  ext <;> dsimp [sn2Mul] <;> ring

theorem sn2Mul_assoc (x y z : SqrtNeg2Int) : sn2Mul (sn2Mul x y) z = sn2Mul x (sn2Mul y z) := by
  ext <;> dsimp [sn2Mul] <;> ring

theorem sn2Mul_one (z : SqrtNeg2Int) : sn2Mul z sn2One = z := by
  ext <;> dsimp [sn2Mul, sn2One] <;> ring

theorem sn2One_mul (z : SqrtNeg2Int) : sn2Mul sn2One z = z := by
  ext <;> dsimp [sn2Mul, sn2One] <;> ring

theorem sn2Mul_add (x y z : SqrtNeg2Int) :
    sn2Mul x (sn2Add y z) = sn2Add (sn2Mul x y) (sn2Mul x z) := by
  ext <;> dsimp [sn2Mul, sn2Add] <;> ring

theorem sn2Mul_sub (x y z : SqrtNeg2Int) :
    sn2Mul x (sn2Sub y z) = sn2Sub (sn2Mul x y) (sn2Mul x z) := by
  ext <;> dsimp [sn2Mul, sn2Sub] <;> ring

theorem sn2Add_zero (z : SqrtNeg2Int) : sn2Add z sn2Zero = z := by
  ext <;> dsimp [sn2Add, sn2Zero] <;> ring

theorem sn2Mul_left_cancel {x y z : SqrtNeg2Int} (hx : x ≠ sn2Zero)
    (h : sn2Mul x y = sn2Mul x z) : y = z := by
  have hsub : sn2Mul x (sn2Sub y z) = sn2Zero := by
    rw [sn2Mul_sub, h]
    ext <;> dsimp [sn2Sub, sn2Zero] <;> ring
  have hnorm : sn2Norm x * sn2Norm (sn2Sub y z) = 0 := by
    rw [← sn2Norm_mul, hsub, sn2Norm_zero]
  have hx0 : sn2Norm x ≠ 0 := fun h0 => hx ((sn2Norm_eq_zero_iff x).mp h0)
  have hyz0 : sn2Norm (sn2Sub y z) = 0 := (mul_eq_zero.mp hnorm).resolve_left hx0
  have hyz : sn2Sub y z = sn2Zero := (sn2Norm_eq_zero_iff _).mp hyz0
  have ha : y.a - z.a = 0 := congrArg SqrtNeg2Int.a hyz
  have hb : y.b - z.b = 0 := congrArg SqrtNeg2Int.b hyz
  exact SqrtNeg2Int.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb)

theorem sn2Norm_add_le_two_mul_add (u v : SqrtNeg2Int) :
    sn2Norm (sn2Add u v) ≤ 2 * (sn2Norm u + sn2Norm v) := by
  zify
  simp only [sn2Norm_cast, sn2Add]
  nlinarith only [sq_nonneg (u.a - v.a), sq_nonneg (u.b - v.b)]

/-- Triangle inequality for the `ℤ[√-2]` Euclidean norm `√N(u + v) ≤ √N(u) + √N(v)`. -/
theorem sn2Norm_sqrt_add_le (u v : SqrtNeg2Int) :
    Real.sqrt (sn2Norm (sn2Add u v) : ℝ) ≤
      Real.sqrt (sn2Norm u : ℝ) + Real.sqrt (sn2Norm v : ℝ) := by
  have hnu : (sn2Norm u : ℝ) = (u.a : ℝ) ^ 2 + 2 * (u.b : ℝ) ^ 2 := by
    exact_mod_cast sn2Norm_cast u
  have hnv : (sn2Norm v : ℝ) = (v.a : ℝ) ^ 2 + 2 * (v.b : ℝ) ^ 2 := by
    exact_mod_cast sn2Norm_cast v
  have hnuv : (sn2Norm (sn2Add u v) : ℝ) =
      ((u.a : ℝ) + (v.a : ℝ)) ^ 2 + 2 * ((u.b : ℝ) + (v.b : ℝ)) ^ 2 := by
    have := sn2Norm_cast (sn2Add u v)
    unfold sn2Add at this
    exact_mod_cast this
  have hcs : (u.a : ℝ) * (v.a : ℝ) + 2 * (u.b : ℝ) * (v.b : ℝ) ≤
      Real.sqrt (sn2Norm u : ℝ) * Real.sqrt (sn2Norm v : ℝ) := by
    have hsq : ((u.a : ℝ) * (v.a : ℝ) + 2 * (u.b : ℝ) * (v.b : ℝ)) ^ 2 ≤
        (Real.sqrt (sn2Norm u : ℝ) * Real.sqrt (sn2Norm v : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), hnu, hnv]
      nlinarith only [sq_nonneg ((u.a : ℝ) * (v.b : ℝ) - (u.b : ℝ) * (v.a : ℝ))]
    have hprod_nn : 0 ≤ Real.sqrt (sn2Norm u : ℝ) * Real.sqrt (sn2Norm v : ℝ) := by positivity
    nlinarith only [hsq, hprod_nn]
  have hsq_le : (sn2Norm (sn2Add u v) : ℝ) ≤
      (Real.sqrt (sn2Norm u : ℝ) + Real.sqrt (sn2Norm v : ℝ)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith only [hcs, hnu, hnv, hnuv]
  calc Real.sqrt (sn2Norm (sn2Add u v) : ℝ)
      ≤ Real.sqrt ((Real.sqrt (sn2Norm u : ℝ) + Real.sqrt (sn2Norm v : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (sn2Norm u : ℝ) + Real.sqrt (sn2Norm v : ℝ) :=
        Real.sqrt_sq (by positivity)

/-- Parity predicate for `ℤ[√-2]` modulo `π = √-2`: `true` iff `z.a` is odd (`π ∤ z`). -/
def sn2CollatzOdd (z : SqrtNeg2Int) : Bool :=
  decide (z.a % 2 ≠ 0)

/-- The canonical quadratic Collatz twin map on `ℤ[√-2]`:
- if `z.a` is even (`√-2 ∣ z`): `z / √-2 = ⟨z.b, -(z.a / 2)⟩` (`N(T z) = N(z) / 2`),
- if `z.a` is odd (`√-2 ∤ z`): `((1 + √-2) z + 1) / √-2 = ⟨z.a + z.b, -((z.a - 2 z.b + 1) / 2)⟩`. -/
def sn2CollatzStep (z : SqrtNeg2Int) : SqrtNeg2Int :=
  if z.a % 2 = 0 then
    ⟨z.b, -(z.a / 2)⟩
  else
    ⟨z.a + z.b, -((z.a - 2 * z.b + 1) / 2)⟩

def sn2CollatzIter (k : ℕ) (z : SqrtNeg2Int) : SqrtNeg2Int :=
  sn2CollatzStep^[k] z

def sn2CollatzWord (k : ℕ) (z : SqrtNeg2Int) : Fin k → Bool :=
  fun i => sn2CollatzOdd (sn2CollatzIter i.1 z)

def sn2CollatzOddCount : ℕ → SqrtNeg2Int → ℕ
  | 0, _ => 0
  | k + 1, z => (if sn2CollatzOdd z = true then 1 else 0) + sn2CollatzOddCount k (sn2CollatzStep z)

def sn2CollatzAffConst : ℕ → SqrtNeg2Int → SqrtNeg2Int
  | 0, _ => sn2Zero
  | k + 1, z =>
      if sn2CollatzOdd z = true then
        sn2Add (sn2Pow sn2Alpha (sn2CollatzOddCount k (sn2CollatzStep z)))
          (sn2Mul sn2Pi (sn2CollatzAffConst k (sn2CollatzStep z)))
      else
        sn2Mul sn2Pi (sn2CollatzAffConst k (sn2CollatzStep z))

theorem sn2CollatzIter_zero (z : SqrtNeg2Int) : sn2CollatzIter 0 z = z := rfl

theorem sn2CollatzIter_succ (k : ℕ) (z : SqrtNeg2Int) :
    sn2CollatzIter (k + 1) z = sn2CollatzIter k (sn2CollatzStep z) := by
  unfold sn2CollatzIter
  rw [Function.iterate_succ_apply]

/-- Exact one-step algebraic relation: `√-2 · T z = z` if `z.a` is even, and
`√-2 · T z = (1 + √-2) · z + 1` if `z.a` is odd. -/
theorem sn2Pi_mul_sn2CollatzStep (z : SqrtNeg2Int) :
    sn2Mul sn2Pi (sn2CollatzStep z) =
      if z.a % 2 = 0 then z else sn2Add (sn2Mul sn2Alpha z) sn2One := by
  unfold sn2CollatzStep sn2Mul sn2Pi sn2Alpha sn2Add sn2One
  by_cases h : z.a % 2 = 0
  · simp only [h, ↓reduceIte]
    ext <;> dsimp only <;> omega
  · simp only [h, ↓reduceIte]
    ext <;> dsimp only <;> omega

/-- Exact norm halving on even steps: `2 · N(T z) = N(z)` whenever `z.a` is even. -/
theorem sn2CollatzStep_norm_even {z : SqrtNeg2Int} (h : z.a % 2 = 0) :
    2 * sn2Norm (sn2CollatzStep z) = sn2Norm z := by
  have hm := sn2Pi_mul_sn2CollatzStep z
  simp only [h, ↓reduceIte] at hm
  have := congrArg sn2Norm hm
  rwa [sn2Norm_mul, sn2Norm_pi] at this

/-! ### §3.1 Certified Exact Cycles of `sn2CollatzStep` on `ℤ[√-2]` -/

theorem sn2Collatz_fixed_zero : sn2CollatzStep ⟨0, 0⟩ = ⟨0, 0⟩ := rfl

/-- Exact fixed point `-1 = ⟨-1, 0⟩` (exact analogue of `-1` in rational `3n + 1`). -/
theorem sn2Collatz_fixed_neg_one : sn2CollatzStep ⟨-1, 0⟩ = ⟨-1, 0⟩ := rfl

/-- Exact certified `5`-cycle through `1 = ⟨1, 0⟩`:
`(1, 0) → (1, -1) → (0, -2) → (-2, 0) → (0, 1) → (1, 0)` (with minimal period `5`). -/
theorem sn2Collatz_five_cycle_one :
    sn2CollatzStep ⟨1, 0⟩ = ⟨1, -1⟩ ∧
    sn2CollatzStep ⟨1, -1⟩ = ⟨0, -2⟩ ∧
    sn2CollatzStep ⟨0, -2⟩ = ⟨-2, 0⟩ ∧
    sn2CollatzStep ⟨-2, 0⟩ = ⟨0, 1⟩ ∧
    sn2CollatzStep ⟨0, 1⟩ = ⟨1, 0⟩ ∧
    sn2CollatzIter 5 ⟨1, 0⟩ = ⟨1, 0⟩ ∧
    ∀ j : ℕ, 0 < j → j < 5 → sn2CollatzIter j ⟨1, 0⟩ ≠ ⟨1, 0⟩ := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro j hj1 hj5
  rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl <;> decide

/-! ### §3.2 Exact `k`-Step Affine Formula, Norm Bound, and `(√-2)`-Adic Bijection -/

theorem sn2CollatzOddCount_eq_word_count (k : ℕ) (z : SqrtNeg2Int) :
    sn2CollatzOddCount k z = boolWordTrueCount (sn2CollatzWord k z) := by
  induction k generalizing z with
  | zero =>
    unfold sn2CollatzOddCount boolWordTrueCount
    simp
  | succ k ih =>
    unfold sn2CollatzOddCount
    rw [ih (sn2CollatzStep z)]
    unfold boolWordTrueCount
    let S := (Finset.univ : Finset (Fin (k + 1))).filter (fun i => sn2CollatzWord (k + 1) z i = true)
    let T := (Finset.univ : Finset (Fin k)).filter (fun i => sn2CollatzWord k (sn2CollatzStep z) i = true)
    have hT_img : (T.image Fin.succ).card = T.card :=
      Finset.card_image_of_injective T (Fin.succ_injective k)
    have hsucc : ∀ j : Fin k, sn2CollatzWord (k + 1) z j.succ = sn2CollatzWord k (sn2CollatzStep z) j := by
      intro j; unfold sn2CollatzWord; rw [Fin.val_succ, sn2CollatzIter_succ]
    by_cases h0 : sn2CollatzOdd z = true
    · have hS : S = insert 0 (T.image Fin.succ) := by
        ext i
        refine Fin.cases ?_ ?_ i
        · dsimp only [S]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            true_or, iff_true]
          unfold sn2CollatzWord
          simpa only [Fin.val_zero, sn2CollatzIter_zero] using h0
        · intro j
          dsimp only [S, T]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image, Fin.succ_ne_zero, false_or, Fin.succ_inj, exists_eq_right, hsucc]
      have h0_nmem : (0 : Fin (k + 1)) ∉ T.image Fin.succ := by simp [Fin.succ_ne_zero]
      change (if sn2CollatzOdd z = true then 1 else 0) + T.card = S.card
      rw [hS, Finset.card_insert_of_notMem h0_nmem, hT_img, ite_eq_left h0]
      omega
    · have hS : S = T.image Fin.succ := by
        ext i
        refine Fin.cases ?_ ?_ i
        · dsimp only [S]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Fin.succ_ne_zero, and_false, exists_false, iff_false]
          unfold sn2CollatzWord
          simpa only [Fin.val_zero, sn2CollatzIter_zero] using h0
        · intro j
          dsimp only [S, T]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Fin.succ_inj, exists_eq_right, hsucc]
      change (if sn2CollatzOdd z = true then 1 else 0) + T.card = S.card
      rw [hS, hT_img, ite_eq_right h0, zero_add]

theorem sn2CollatzOddCount_le (k : ℕ) (z : SqrtNeg2Int) : sn2CollatzOddCount k z ≤ k := by
  induction k generalizing z with
  | zero => exact le_rfl
  | succ k ih =>
    unfold sn2CollatzOddCount
    have := ih (sn2CollatzStep z)
    split_ifs <;> omega

/-- Exact `k`-step affine formula:
`(√-2)^k · T^[k] z = (1 + √-2)^{oddCount k z} · z + sn2CollatzAffConst k z`. -/
theorem sn2Collatz_affine (k : ℕ) (z : SqrtNeg2Int) :
    sn2Mul (sn2Pow sn2Pi k) (sn2CollatzIter k z) =
      sn2Add (sn2Mul (sn2Pow sn2Alpha (sn2CollatzOddCount k z)) z)
        (sn2CollatzAffConst k z) := by
  induction k generalizing z with
  | zero =>
    simp only [sn2Pow, sn2CollatzIter_zero, sn2CollatzOddCount, sn2CollatzAffConst,
      sn2One_mul, sn2Add_zero]
  | succ k ih =>
    have hstep := ih (sn2CollatzStep z)
    rw [sn2CollatzIter_succ, sn2Pow, sn2Mul_assoc, hstep, sn2Mul_add]
    have hmul : sn2Mul sn2Pi (sn2Mul (sn2Pow sn2Alpha (sn2CollatzOddCount k (sn2CollatzStep z)))
        (sn2CollatzStep z)) =
        sn2Mul (sn2Pow sn2Alpha (sn2CollatzOddCount k (sn2CollatzStep z)))
          (sn2Mul sn2Pi (sn2CollatzStep z)) := by
      rw [← sn2Mul_assoc, sn2Mul_comm sn2Pi _, sn2Mul_assoc]
    rw [hmul, sn2Pi_mul_sn2CollatzStep]
    by_cases he : z.a % 2 = 0
    · have hodd : sn2CollatzOdd z = false := by
        unfold sn2CollatzOdd; simp [he]
      simp only [he, ↓reduceIte, sn2CollatzOddCount, sn2CollatzAffConst, hodd, Bool.false_eq_true,
        zero_add]
    · have hodd : sn2CollatzOdd z = true := by
        unfold sn2CollatzOdd; simp [he]
      simp only [he, ↓reduceIte, sn2CollatzOddCount, sn2CollatzAffConst, hodd]
      rw [sn2Mul_add, sn2Mul_one, show 1 + sn2CollatzOddCount k (sn2CollatzStep z) =
        sn2CollatzOddCount k (sn2CollatzStep z) + 1 by omega]
      have hpow : sn2Mul (sn2Pow sn2Alpha (sn2CollatzOddCount k (sn2CollatzStep z)))
          (sn2Mul sn2Alpha z) =
          sn2Mul (sn2Pow sn2Alpha (sn2CollatzOddCount k (sn2CollatzStep z) + 1)) z := by
        rw [sn2Pow, ← sn2Mul_assoc, sn2Mul_comm (sn2Pow _ _) sn2Alpha, sn2Mul_assoc]
      rw [hpow]
      ext <;> dsimp [sn2Add] <;> ring

/-- Exact norm bound on the affine error term:
`√N(sn2CollatzAffConst k z) ≤ 4 · (√3)^k`, hence `N(sn2CollatzAffConst k z) ≤ 16 · 3^k`. -/
theorem sn2Norm_sqrt_affConst_le (k : ℕ) (z : SqrtNeg2Int) :
    Real.sqrt (sn2Norm (sn2CollatzAffConst k z) : ℝ) ≤ 4 * (Real.sqrt 3) ^ k := by
  have h142 : 1 + 4 * Real.sqrt 2 ≤ 4 * Real.sqrt 3 := by
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
      have hsq : (Real.sqrt 2) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [hsq, Real.sqrt_nonneg 2]
    have hsq : (1 + 4 * Real.sqrt 2) ^ 2 ≤ (4 * Real.sqrt 3) ^ 2 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith only [h2, h3, hsqrt2_lt]
    nlinarith only [hsq, Real.sqrt_nonneg 2, Real.sqrt_nonneg 3]
  have hsqrt_pow_nat : ∀ (x : ℝ), 0 ≤ x → ∀ n : ℕ, Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
    intro x hx n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Real.sqrt_mul hx, ih]
  induction k generalizing z with
  | zero =>
    simp [sn2CollatzAffConst, sn2Norm_zero]
  | succ k ih =>
    unfold sn2CollatzAffConst
    have hih := ih (sn2CollatzStep z)
    have hmul_pi : Real.sqrt (sn2Norm (sn2Mul sn2Pi (sn2CollatzAffConst k (sn2CollatzStep z))) : ℝ) =
        Real.sqrt 2 * Real.sqrt (sn2Norm (sn2CollatzAffConst k (sn2CollatzStep z)) : ℝ) := by
      rw [sn2Norm_mul, sn2Norm_pi, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
    by_cases hodd : sn2CollatzOdd z = true
    · simp only [hodd, ↓reduceIte]
      have htri := sn2Norm_sqrt_add_le
        (sn2Pow sn2Alpha (sn2CollatzOddCount k (sn2CollatzStep z)))
        (sn2Mul sn2Pi (sn2CollatzAffConst k (sn2CollatzStep z)))
      have halpha_norm : Real.sqrt (sn2Norm (sn2Pow sn2Alpha (sn2CollatzOddCount k (sn2CollatzStep z))) : ℝ) =
          (Real.sqrt 3) ^ (sn2CollatzOddCount k (sn2CollatzStep z)) := by
        rw [sn2Norm_pow, sn2Norm_alpha, Nat.cast_pow, Nat.cast_ofNat,
          hsqrt_pow_nat 3 (by norm_num)]
      have halpha_le : (Real.sqrt 3) ^ (sn2CollatzOddCount k (sn2CollatzStep z)) ≤ (Real.sqrt 3) ^ k :=
        pow_le_pow_right₀ (by
          have : (1 : ℝ) ≤ Real.sqrt 3 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          exact this) (sn2CollatzOddCount_le k (sn2CollatzStep z))
      have h2_le : Real.sqrt 2 * Real.sqrt (sn2Norm (sn2CollatzAffConst k (sn2CollatzStep z)) : ℝ) ≤
          Real.sqrt 2 * (4 * (Real.sqrt 3) ^ k) :=
        mul_le_mul_of_nonneg_left hih (Real.sqrt_nonneg _)
      calc Real.sqrt (sn2Norm _ : ℝ)
          ≤ (Real.sqrt 3) ^ k + Real.sqrt 2 * (4 * (Real.sqrt 3) ^ k) := by
              rw [halpha_norm, hmul_pi] at htri; linarith only [htri, halpha_le, h2_le]
        _ = (1 + 4 * Real.sqrt 2) * (Real.sqrt 3) ^ k := by ring
        _ ≤ (4 * Real.sqrt 3) * (Real.sqrt 3) ^ k :=
              mul_le_mul_of_nonneg_right h142 (by positivity)
        _ = 4 * (Real.sqrt 3) ^ (k + 1) := by rw [pow_succ']; ring
    · rw [ite_eq_right hodd, hmul_pi]
      have h23 : Real.sqrt 2 ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
      calc Real.sqrt 2 * Real.sqrt (sn2Norm (sn2CollatzAffConst k (sn2CollatzStep z)) : ℝ)
          ≤ Real.sqrt 2 * (4 * (Real.sqrt 3) ^ k) :=
            mul_le_mul_of_nonneg_left hih (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt 3 * (4 * (Real.sqrt 3) ^ k) :=
            mul_le_mul_of_nonneg_right h23 (by positivity)
        _ = 4 * (Real.sqrt 3) ^ (k + 1) := by rw [pow_succ']; ring

theorem sn2Norm_affConst_le (k : ℕ) (z : SqrtNeg2Int) :
    sn2Norm (sn2CollatzAffConst k z) ≤ 16 * 3 ^ k := by
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sn2Norm_sqrt_affConst_le k z) 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, ← pow_mul, mul_comm k 2, pow_mul,
    Real.sq_sqrt (by norm_num)] at h
  have hcast : ((sn2Norm (sn2CollatzAffConst k z) : ℕ) : ℝ) ≤ ((16 * 3 ^ k : ℕ) : ℝ) := by
    push_cast; linarith only [h]
  exact Nat.cast_le.mp hcast

/-- Divisibility by `(√-2)^k` in `ℤ[√-2]`. -/
def Sn2PiPowDvd (k : ℕ) (z : SqrtNeg2Int) : Prop :=
  ∃ q : SqrtNeg2Int, z = sn2Mul (sn2Pow sn2Pi k) q

theorem sn2Pi_dvd_iff (z : SqrtNeg2Int) :
    (∃ q : SqrtNeg2Int, z = sn2Mul sn2Pi q) ↔ z.a % 2 = 0 := by
  constructor
  · rintro ⟨q, hq⟩
    have ha : z.a = -2 * q.b := by
      have := congrArg SqrtNeg2Int.a hq; dsimp [sn2Mul, sn2Pi] at this; linarith only [this]
    omega
  · intro h
    refine ⟨⟨z.b, -(z.a / 2)⟩, ?_⟩
    ext <;> dsimp [sn2Mul, sn2Pi] <;> omega

theorem sn2Pi_dvd_mul_alpha_iff (z : SqrtNeg2Int) :
    (∃ q : SqrtNeg2Int, sn2Mul sn2Alpha z = sn2Mul sn2Pi q) ↔
      (∃ q : SqrtNeg2Int, z = sn2Mul sn2Pi q) := by
  rw [sn2Pi_dvd_iff, sn2Pi_dvd_iff]
  dsimp [sn2Mul, sn2Alpha]
  omega

private theorem sn2Pi_pow_dvd_mul_alpha_iff (k : ℕ) (z : SqrtNeg2Int) :
    Sn2PiPowDvd k (sn2Mul sn2Alpha z) ↔ Sn2PiPowDvd k z := by
  induction k generalizing z with
  | zero =>
    constructor <;> (intro _; exact ⟨_, by rw [sn2Pow, sn2One_mul]⟩)
  | succ k ih =>
    constructor
    · rintro ⟨q, hq⟩
      have h1 : ∃ q1, sn2Mul sn2Alpha z = sn2Mul sn2Pi q1 :=
        ⟨sn2Mul (sn2Pow sn2Pi k) q, by rw [hq, sn2Pow, sn2Mul_assoc]⟩
      obtain ⟨z', hz'⟩ := (sn2Pi_dvd_mul_alpha_iff z).mp h1
      have hcancel : sn2Mul sn2Alpha z' = sn2Mul (sn2Pow sn2Pi k) q := by
        apply sn2Mul_left_cancel (x := sn2Pi) (by decide)
        calc sn2Mul sn2Pi (sn2Mul sn2Alpha z')
            = sn2Mul sn2Alpha (sn2Mul sn2Pi z') := by
                rw [← sn2Mul_assoc, sn2Mul_comm sn2Pi sn2Alpha, sn2Mul_assoc]
          _ = sn2Mul sn2Alpha z := by rw [← hz']
          _ = sn2Mul (sn2Pow sn2Pi (k + 1)) q := hq
          _ = sn2Mul sn2Pi (sn2Mul (sn2Pow sn2Pi k) q) := by rw [sn2Pow, sn2Mul_assoc]
      obtain ⟨q', hq'⟩ := (ih z').mp ⟨q, hcancel⟩
      refine ⟨q', ?_⟩
      rw [hz', hq', sn2Pow, sn2Mul_assoc]
    · rintro ⟨q, hq⟩
      refine ⟨sn2Mul sn2Alpha q, ?_⟩
      rw [hq, ← sn2Mul_assoc, sn2Mul_comm sn2Alpha _, sn2Mul_assoc]

private theorem sn2Pi_pow_dvd_mul_pi_iff (k : ℕ) (z : SqrtNeg2Int) :
    Sn2PiPowDvd (k + 1) (sn2Mul sn2Pi z) ↔ Sn2PiPowDvd k z := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, sn2Mul_left_cancel (x := sn2Pi) (by decide) ?_⟩
    rw [hq, sn2Pow, sn2Mul_assoc]
  · rintro ⟨q, hq⟩
    exact ⟨q, by rw [hq, sn2Pow, sn2Mul_assoc]⟩

/-- Exact `(√-2)`-adic word congruence: two quadratic integers share the same `k`-step
parity word under `sn2CollatzStep` iff `(√-2)^k ∣ (z₁ - z₂)`! -/
theorem sn2CollatzWord_eq_iff_sn2Pi_pow_dvd (k : ℕ) (z₁ z₂ : SqrtNeg2Int) :
    sn2CollatzWord k z₁ = sn2CollatzWord k z₂ ↔ Sn2PiPowDvd k (sn2Sub z₁ z₂) := by
  induction k generalizing z₁ z₂ with
  | zero =>
    constructor
    · intro _; exact ⟨sn2Sub z₁ z₂, by rw [sn2Pow, sn2One_mul]⟩
    · intro _; funext i; exact Fin.elim0 i
  | succ k ih =>
    have hsplit : sn2CollatzWord (k + 1) z₁ = sn2CollatzWord (k + 1) z₂ ↔
        sn2CollatzOdd z₁ = sn2CollatzOdd z₂ ∧
          sn2CollatzWord k (sn2CollatzStep z₁) = sn2CollatzWord k (sn2CollatzStep z₂) := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · have h0 := congrFun h 0
          simpa [sn2CollatzWord, sn2CollatzIter_zero] using h0
        · funext i
          have hi := congrFun h i.succ
          simpa [sn2CollatzWord, Fin.val_succ, sn2CollatzIter_succ] using hi
      · rintro ⟨h0, htail⟩
        funext i
        refine Fin.cases ?_ ?_ i
        · simpa [sn2CollatzWord, sn2CollatzIter_zero] using h0
        · intro j
          have hj := congrFun htail j
          simpa [sn2CollatzWord, Fin.val_succ, sn2CollatzIter_succ] using hj
    rw [hsplit, ih]
    have hodd_iff : sn2CollatzOdd z₁ = sn2CollatzOdd z₂ ↔ (sn2Sub z₁ z₂).a % 2 = 0 := by
      unfold sn2CollatzOdd sn2Sub; dsimp only
      by_cases h1 : z₁.a % 2 = 0 <;> by_cases h2 : z₂.a % 2 = 0 <;> simp [h1, h2] <;> omega
    constructor
    · rintro ⟨hodd, hdvd⟩
      have hpar : (z₁.a % 2 = 0 ↔ z₂.a % 2 = 0) := by
        have := hodd_iff.mp hodd; unfold sn2Sub at this; dsimp only at this; omega
      have hmul_sub : sn2Mul sn2Pi (sn2Sub (sn2CollatzStep z₁) (sn2CollatzStep z₂)) =
          if z₁.a % 2 = 0 then sn2Sub z₁ z₂ else sn2Mul sn2Alpha (sn2Sub z₁ z₂) := by
        rw [sn2Mul_sub, sn2Pi_mul_sn2CollatzStep, sn2Pi_mul_sn2CollatzStep]
        by_cases h1 : z₁.a % 2 = 0
        · have h2 : z₂.a % 2 = 0 := hpar.mp h1
          simp only [h1, h2, ↓reduceIte]
        · have h2 : z₂.a % 2 ≠ 0 := fun hc => h1 (hpar.mpr hc)
          simp only [h1, h2, ↓reduceIte]
          ext <;> dsimp [sn2Sub, sn2Add, sn2Mul, sn2One, sn2Alpha] <;> ring
      have hdvd1 : Sn2PiPowDvd (k + 1) (sn2Mul sn2Pi (sn2Sub (sn2CollatzStep z₁) (sn2CollatzStep z₂))) :=
        (sn2Pi_pow_dvd_mul_pi_iff k _).mpr hdvd
      rw [hmul_sub] at hdvd1
      split_ifs at hdvd1 with h1
      · exact hdvd1
      · exact (sn2Pi_pow_dvd_mul_alpha_iff (k + 1) _).mp hdvd1
    · intro hdvd
      have hdvd1 : ∃ q, sn2Sub z₁ z₂ = sn2Mul sn2Pi q := by
        rcases hdvd with ⟨q, hq⟩
        exact ⟨sn2Mul (sn2Pow sn2Pi k) q, by rw [hq, sn2Pow, sn2Mul_assoc]⟩
      have hsub_even : (sn2Sub z₁ z₂).a % 2 = 0 := (sn2Pi_dvd_iff _).mp hdvd1
      have hodd : sn2CollatzOdd z₁ = sn2CollatzOdd z₂ := hodd_iff.mpr hsub_even
      have hpar : (z₁.a % 2 = 0 ↔ z₂.a % 2 = 0) := by
        unfold sn2Sub at hsub_even; dsimp only at hsub_even; omega
      refine ⟨hodd, (sn2Pi_pow_dvd_mul_pi_iff k _).mp ?_⟩
      have hmul_sub : sn2Mul sn2Pi (sn2Sub (sn2CollatzStep z₁) (sn2CollatzStep z₂)) =
          if z₁.a % 2 = 0 then sn2Sub z₁ z₂ else sn2Mul sn2Alpha (sn2Sub z₁ z₂) := by
        rw [sn2Mul_sub, sn2Pi_mul_sn2CollatzStep, sn2Pi_mul_sn2CollatzStep]
        by_cases h1 : z₁.a % 2 = 0
        · have h2 : z₂.a % 2 = 0 := hpar.mp h1
          simp only [h1, h2, ↓reduceIte]
        · have h2 : z₂.a % 2 ≠ 0 := fun hc => h1 (hpar.mpr hc)
          simp only [h1, h2, ↓reduceIte]
          ext <;> dsimp [sn2Sub, sn2Add, sn2Mul, sn2One, sn2Alpha] <;> ring
      rw [hmul_sub]
      split_ifs with h1
      · exact hdvd
      · exact (sn2Pi_pow_dvd_mul_alpha_iff (k + 1) _).mpr hdvd

private theorem sn2Pow_pi_two_mul (r : ℕ) :
    sn2Pow sn2Pi (2 * r) = ⟨(-2 : ℤ) ^ r, 0⟩ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, sn2Pow, sn2Pow, ih]
    ext <;> dsimp [sn2Mul, sn2Pi]
    · rw [pow_succ']; ring
    · ring

private theorem sn2Pow_pi_two_mul_add_one (r : ℕ) :
    sn2Pow sn2Pi (2 * r + 1) = ⟨0, (-2 : ℤ) ^ r⟩ := by
  rw [sn2Pow, sn2Pow_pi_two_mul]
  ext <;> dsimp [sn2Mul, sn2Pi] <;> ring

private theorem neg_two_pow_dvd_iff (r : ℕ) (x : ℤ) :
    ((-2 : ℤ) ^ r) ∣ x ↔ ((2 ^ r : ℕ) : ℤ) ∣ x := by
  have hsplit : (-2 : ℤ) ^ r = (-1 : ℤ) ^ r * ((2 ^ r : ℕ) : ℤ) := by
    rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, mul_pow]
    norm_cast
  have hunit : (-1 : ℤ) ^ r * (-1 : ℤ) ^ r = 1 := by
    rw [← mul_pow]; norm_num
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨(-1 : ℤ) ^ r * q, ?_⟩
    rw [hq, hsplit]; ring
  · rintro ⟨q, hq⟩
    refine ⟨(-1 : ℤ) ^ r * q, ?_⟩
    rw [hq, hsplit]
    calc ((2 ^ r : ℕ) : ℤ) * q = 1 * (((2 ^ r : ℕ) : ℤ) * q) := by ring
      _ = ((-1 : ℤ) ^ r * (-1 : ℤ) ^ r) * (((2 ^ r : ℕ) : ℤ) * q) := by rw [hunit]
      _ = (-1 : ℤ) ^ r * ((2 ^ r : ℕ) : ℤ) * ((-1 : ℤ) ^ r * q) := by ring

/-- Exact coordinate characterization of `(√-2)^k ∣ z` for EVERY `k : ℕ`:
`(√-2)^k ∣ (a + b√-2) ↔ 2^⌈k/2⌉ ∣ a ∧ 2^⌊k/2⌋ ∣ b`! -/
theorem sn2Pi_pow_dvd_iff (k : ℕ) (z : SqrtNeg2Int) :
    Sn2PiPowDvd k z ↔
      ((2 ^ ((k + 1) / 2) : ℕ) : ℤ) ∣ z.a ∧ ((2 ^ (k / 2) : ℕ) : ℤ) ∣ z.b := by
  set r := k / 2
  by_cases hke : k % 2 = 0
  · have hk : k = 2 * r := by dsimp only [r]; omega
    have hca : (k + 1) / 2 = r := by dsimp only [r]; omega
    rw [hca, hk]
    unfold Sn2PiPowDvd
    rw [sn2Pow_pi_two_mul, ← neg_two_pow_dvd_iff r z.a, ← neg_two_pow_dvd_iff r z.b]
    constructor
    · rintro ⟨q, hq⟩
      have ha : z.a = (-2 : ℤ) ^ r * q.a := by
        have := congrArg SqrtNeg2Int.a hq; dsimp [sn2Mul] at this; linarith only [this]
      have hb : z.b = (-2 : ℤ) ^ r * q.b := by
        have := congrArg SqrtNeg2Int.b hq; dsimp [sn2Mul] at this; linarith only [this]
      exact ⟨⟨q.a, ha⟩, ⟨q.b, hb⟩⟩
    · rintro ⟨⟨qa, ha⟩, ⟨qb, hb⟩⟩
      refine ⟨⟨qa, qb⟩, ?_⟩
      ext <;> dsimp [sn2Mul] <;> linarith only [ha, hb]
  · have hk : k = 2 * r + 1 := by dsimp only [r]; omega
    have hca : (k + 1) / 2 = r + 1 := by dsimp only [r]; omega
    rw [hca, hk]
    unfold Sn2PiPowDvd
    rw [sn2Pow_pi_two_mul_add_one, ← neg_two_pow_dvd_iff (r + 1) z.a, ← neg_two_pow_dvd_iff r z.b]
    constructor
    · rintro ⟨q, hq⟩
      have ha : z.a = (-2 : ℤ) ^ (r + 1) * q.b := by
        have := congrArg SqrtNeg2Int.a hq; dsimp [sn2Mul] at this
        rw [pow_succ']; linarith only [this]
      have hb : z.b = (-2 : ℤ) ^ r * q.a := by
        have := congrArg SqrtNeg2Int.b hq; dsimp [sn2Mul] at this; linarith only [this]
      exact ⟨⟨q.b, ha⟩, ⟨q.a, hb⟩⟩
    · rintro ⟨⟨qa, ha⟩, ⟨qb, hb⟩⟩
      refine ⟨⟨qb, qa⟩, ?_⟩
      ext <;> dsimp [sn2Mul]
      · rw [pow_succ'] at ha; linarith only [ha]
      · linarith only [hb]

/-- Exact coordinate characterization for even powers `(√-2)^(2r)`:
`(√-2)^(2r) ∣ z ↔ 2^r ∣ z.a ∧ 2^r ∣ z.b`. -/
theorem sn2Pi_pow_two_mul_dvd_iff (r : ℕ) (z : SqrtNeg2Int) :
    Sn2PiPowDvd (2 * r) z ↔ ((2 ^ r : ℕ) : ℤ) ∣ z.a ∧ ((2 ^ r : ℕ) : ℤ) ∣ z.b := by
  rw [sn2Pi_pow_dvd_iff, show (2 * r + 1) / 2 = r by omega, show 2 * r / 2 = r by omega]

/-- Canonical complete residue system modulo `(√-2)^k` of size `2^k`:
`a ∈ [0, 2^⌈k/2⌉)` and `b ∈ [0, 2^⌊k/2⌋)`. -/
def sn2Res (k : ℕ) (idx : Fin (2 ^ k)) : SqrtNeg2Int :=
  ⟨((idx.1 % 2 ^ ((k + 1) / 2)) : ℤ), ((idx.1 / 2 ^ ((k + 1) / 2)) : ℤ)⟩

/-- **Exact `(√-2)`-Adic Parity-Word Bijection (`Fin (2^k) ≃ (Fin k → Bool)`)**:
every `k`-bit parity word occurs for a UNIQUE residue class modulo `(√-2)^k`! -/
theorem sn2CollatzWord_bijective (k : ℕ) :
    Function.Bijective (fun idx : Fin (2 ^ k) => sn2CollatzWord k (sn2Res k idx)) := by
  have hcard : Fintype.card (Fin (2 ^ k)) = Fintype.card (Fin k → Bool) := by simp
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
  intro i₁ i₂ heq
  have hdvd : Sn2PiPowDvd k (sn2Sub (sn2Res k i₁) (sn2Res k i₂)) :=
    (sn2CollatzWord_eq_iff_sn2Pi_pow_dvd k _ _).mp heq
  obtain ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩ := (sn2Pi_pow_dvd_iff k _).mp hdvd
  set ca := (k + 1) / 2
  set cb := k / 2
  have hcab : ca + cb = k := by dsimp only [ca, cb]; omega
  have hpow_mul : 2 ^ ca * 2 ^ cb = 2 ^ k := by rw [← pow_add, hcab]
  have ha1 : i₁.1 % 2 ^ ca < 2 ^ ca := Nat.mod_lt _ (Nat.two_pow_pos ca)
  have ha2 : i₂.1 % 2 ^ ca < 2 ^ ca := Nat.mod_lt _ (Nat.two_pow_pos ca)
  have hb1 : i₁.1 / 2 ^ ca < 2 ^ cb := Nat.div_lt_of_lt_mul (hpow_mul.symm ▸ i₁.isLt)
  have hb2 : i₂.1 / 2 ^ ca < 2 ^ cb := Nat.div_lt_of_lt_mul (hpow_mul.symm ▸ i₂.isLt)
  unfold sn2Sub sn2Res at hka hkb; dsimp only at hka hkb
  have h2ca_pos : (0 : ℤ) < ((2 ^ ca : ℕ) : ℤ) := by exact_mod_cast Nat.two_pow_pos ca
  have h2cb_pos : (0 : ℤ) < ((2 ^ cb : ℕ) : ℤ) := by exact_mod_cast Nat.two_pow_pos cb
  have hka0 : ka = 0 := int_eq_zero_of_mul_eq_sub_lt h2ca_pos
    (Int.natCast_nonneg _) (by exact_mod_cast ha1)
    (Int.natCast_nonneg _) (by exact_mod_cast ha2) hka
  have hkb0 : kb = 0 := int_eq_zero_of_mul_eq_sub_lt h2cb_pos
    (Int.natCast_nonneg _) (by exact_mod_cast hb1)
    (Int.natCast_nonneg _) (by exact_mod_cast hb2) hkb
  rw [hka0, mul_zero] at hka; rw [hkb0, mul_zero] at hkb
  change ((i₁.1 % 2 ^ ca : ℕ) : ℤ) - ((i₂.1 % 2 ^ ca : ℕ) : ℤ) = 0 at hka
  change ((i₁.1 / 2 ^ ca : ℕ) : ℤ) - ((i₂.1 / 2 ^ ca : ℕ) : ℤ) = 0 at hkb
  have hmod : i₁.1 % 2 ^ ca = i₂.1 % 2 ^ ca := by omega
  have hdiv : i₁.1 / 2 ^ ca = i₂.1 / 2 ^ ca := by omega
  exact Fin.ext (by rw [← Nat.div_add_mod i₁.1 (2 ^ ca), ← Nat.div_add_mod i₂.1 (2 ^ ca), hmod, hdiv])

/-- Canonical bijection `Fin (2 ^ k) ≃ (Fin k → Bool)` induced by `sn2CollatzWord`. -/
noncomputable def sn2CollatzWordEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective _ (sn2CollatzWord_bijective k)

/-! ### §3.3 Power-Saving Terras Stopping-Time Density `1` on `ℤ[√-2]` -/

/-- Exact numerical sharpening of `Collatz.LogDensity.rhoHalf`:
`ρ(1/2) = (1 + √3) / (2√2) < 97 / 100`. -/
theorem rhoHalf_lt_97_100 : rhoHalf < (97 : ℝ) / 100 := by
  unfold rhoHalf
  rw [div_lt_iff₀ (by positivity)]
  have hsqrt3_lt : Real.sqrt 3 < 1733 / 1000 := by
    have hsq : (Real.sqrt 3) ^ 2 < (1733 / 1000 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [hsq, Real.sqrt_nonneg 3]
  have hsqrt2_gt : (141 / 100 : ℝ) < Real.sqrt 2 := by
    have hsq : (141 / 100 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [hsq, Real.sqrt_nonneg 2]
  nlinarith only [hsqrt3_lt, hsqrt2_gt]

/-- Exponentially rare high-odd-count words on `(Fin k → Bool)` via `L^(1/2)` Markov & `rhoHalf`:
`#{w : Fin k → Bool | 196^k ≤ 100^k · 3^(weight w)} ≤ 2^k · (97 / 98)^k`. -/
theorem card_high_three_pow_words_le (k : ℕ) :
    (((Finset.univ : Finset (Fin k → Bool)).filter
      (fun w => 196 ^ k ≤ 100 ^ k * 3 ^ boolWordTrueCount w)).card : ℝ) ≤
        (2 : ℝ) ^ k * ((97 : ℝ) / 98) ^ k := by
  let Bad := (Finset.univ : Finset (Fin k → Bool)).filter
    (fun w => 196 ^ k ≤ 100 ^ k * 3 ^ boolWordTrueCount w)
  have hsum : ∑ w : Fin k → Bool, (Real.sqrt 3) ^ boolWordTrueCount w / (Real.sqrt 2) ^ k =
      (2 : ℝ) ^ k * rhoHalf ^ k := by
    rw [← Finset.sum_div, sum_pow_boolWordTrueCount]
    unfold rhoHalf
    rw [div_pow, mul_pow, mul_div_assoc', mul_div_mul_left _ _ (by positivity)]
  have hpt : ∀ w ∈ Bad, ((98 : ℝ) / 100) ^ k ≤
      (Real.sqrt 3) ^ boolWordTrueCount w / (Real.sqrt 2) ^ k := by
    intro w hw
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hR : (196 : ℝ) ^ k ≤ (100 : ℝ) ^ k * (3 : ℝ) ^ boolWordTrueCount w := by exact_mod_cast hw
    have hdiv : ((98 : ℝ) / 100) ^ k ≤ (3 : ℝ) ^ boolWordTrueCount w / (2 : ℝ) ^ k := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h196 : (98 : ℝ) ^ k * (2 : ℝ) ^ k = (196 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      linarith only [hR, h196]
    have hle1 : ((98 : ℝ) / 100) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsq_le : (((98 : ℝ) / 100) ^ k) ^ 2 ≤
        ((Real.sqrt 3) ^ boolWordTrueCount w / (Real.sqrt 2) ^ k) ^ 2 := by
      rw [div_pow ((Real.sqrt 3) ^ boolWordTrueCount w) ((Real.sqrt 2) ^ k) 2,
        ← pow_mul (Real.sqrt 3), mul_comm (boolWordTrueCount w) 2, pow_mul (Real.sqrt 3),
        ← pow_mul (Real.sqrt 2), mul_comm k 2, pow_mul (Real.sqrt 2),
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      have hsq1 : (((98 : ℝ) / 100) ^ k) ^ 2 ≤ ((98 : ℝ) / 100) ^ k := by
        nlinarith only [hle1, show (0 : ℝ) ≤ ((98 : ℝ) / 100) ^ k by positivity]
      linarith only [hsq1, hdiv]
    nlinarith only [hsq_le, show (0 : ℝ) ≤ ((98 : ℝ) / 100) ^ k by positivity,
      show (0 : ℝ) ≤ (Real.sqrt 3) ^ boolWordTrueCount w / (Real.sqrt 2) ^ k by positivity]
  have hmarkov : (Bad.card : ℝ) * ((98 : ℝ) / 100) ^ k ≤ (2 : ℝ) ^ k * rhoHalf ^ k := by
    calc (Bad.card : ℝ) * ((98 : ℝ) / 100) ^ k
        = ∑ _w ∈ Bad, ((98 : ℝ) / 100) ^ k := by simp
      _ ≤ ∑ w ∈ Bad, (Real.sqrt 3) ^ boolWordTrueCount w / (Real.sqrt 2) ^ k :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ w : Fin k → Bool, (Real.sqrt 3) ^ boolWordTrueCount w / (Real.sqrt 2) ^ k :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
      _ = (2 : ℝ) ^ k * rhoHalf ^ k := hsum
  have hdiv_le : (Bad.card : ℝ) ≤ (2 : ℝ) ^ k * (rhoHalf / ((98 : ℝ) / 100)) ^ k := by
    rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
    exact hmarkov
  have hbase : rhoHalf / ((98 : ℝ) / 100) ≤ (97 : ℝ) / 98 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith only [rhoHalf_lt_97_100]
  exact le_trans hdiv_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity [rhoHalf_pos]) hbase k) (by positivity))

/-- Square box `[-R, R]² ⊂ ℤ[√-2]` of cardinality `(2R + 1)²`. -/
def sn2Box (R : ℕ) : Finset SqrtNeg2Int :=
  (Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).image (fun p => ⟨p.1, p.2⟩)

theorem card_sn2Box (R : ℕ) : (sn2Box R).card = (2 * R + 1) ^ 2 := by
  unfold sn2Box
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, Int.card_Icc, ← sq]
    congr 1; omega
  · intro p₁ p₂ h
    exact Prod.ext (congrArg SqrtNeg2Int.a h) (congrArg SqrtNeg2Int.b h)

/-- Helper: every point `z ∈ sn2Box R` with `sn2Norm z ≥ R` and a non-bad `k`-step parity word
satisfies BOTH power-saving contraction `N(T^[k] z) < N(z)^(1 - η)` AND strict Terras stopping
time `N(T^[k] z) < N(z)`. -/
private theorem sn2_good_point_contracts {R r : ℕ} (hR16 : 2 ^ 16 ≤ R)
    (h2r_le : (2 : ℝ) ^ r ≤ (R : ℝ) ^ ((1 : ℝ) / 8))
    {η θ : ℝ} (hη : η = 1 / 1000)
    (hθ : θ = Real.log (100 / 98 : ℝ) / (4 * Real.log 2) - 2 * η)
    (hθ_pos : 0 < θ)
    (hR_exp : Real.exp ((Real.log (4 * (3 : ℝ) ^ η * ((100 : ℝ) / 98) ^ 2) + 1) / θ) < (R : ℝ))
    {z : SqrtNeg2Int} (hz : z ∈ sn2Box R) (hNz_ge : R ≤ sn2Norm z)
    {k : ℕ} (hk : k = 2 * r)
    (hk_gt : (1 / 4 : ℝ) * (Real.log (R : ℝ) / Real.log 2) - 2 < (k : ℝ))
    (hm_lt : 100 ^ k * 3 ^ sn2CollatzOddCount k z < 196 ^ k) :
    (sn2Norm (sn2CollatzIter k z) : ℝ) < (sn2Norm z : ℝ) ^ (1 - η) ∧
      sn2Norm (sn2CollatzIter k z) < sn2Norm z := by
  have hR1 : 1 ≤ R := by omega
  have hX_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
  have hNz_pos : (0 : ℝ) < (sn2Norm z : ℝ) := lt_of_lt_of_le hX_pos (by exact_mod_cast hNz_ge)
  have hNz_le : (sn2Norm z : ℝ) ≤ 3 * (R : ℝ) ^ 2 := by
    rcases Finset.mem_image.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
    simp only [Finset.mem_product, Finset.mem_Icc] at hab
    have hZ : (sn2Norm ⟨a, b⟩ : ℤ) ≤ 3 * (R : ℤ) ^ 2 := by
      rw [sn2Norm_cast]; dsimp only
      nlinarith only [hab.1.1, hab.1.2, hab.2.1, hab.2.2]
    exact_mod_cast hZ
  have haff_norm : 2 ^ k * sn2Norm (sn2CollatzIter k z) ≤
      2 * (3 ^ sn2CollatzOddCount k z * sn2Norm z + 16 * 3 ^ k) := by
    have h1 := congrArg sn2Norm (sn2Collatz_affine k z)
    rw [sn2Norm_mul, sn2Norm_pow, sn2Norm_pi] at h1
    have h2 := sn2Norm_add_le_two_mul_add
      (sn2Mul (sn2Pow sn2Alpha (sn2CollatzOddCount k z)) z) (sn2CollatzAffConst k z)
    rw [sn2Norm_mul, sn2Norm_pow, sn2Norm_alpha] at h2
    have h3 := sn2Norm_affConst_le k z
    omega
  have haff_real : (sn2Norm (sn2CollatzIter k z) : ℝ) ≤
      2 * ((3 : ℝ) ^ sn2CollatzOddCount k z / (2 : ℝ) ^ k) * (sn2Norm z : ℝ) +
        32 * ((3 : ℝ) / 2) ^ k := by
    have hcast : (2 : ℝ) ^ k * (sn2Norm (sn2CollatzIter k z) : ℝ) ≤
        2 * ((3 : ℝ) ^ sn2CollatzOddCount k z * (sn2Norm z : ℝ) + 16 * (3 : ℝ) ^ k) := by
      exact_mod_cast haff_norm
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [show 2 * ((3 : ℝ) ^ sn2CollatzOddCount k z / (2 : ℝ) ^ k) * (sn2Norm z : ℝ) +
        32 * ((3 : ℝ) / 2) ^ k =
        (2 * ((3 : ℝ) ^ sn2CollatzOddCount k z * (sn2Norm z : ℝ) + 16 * (3 : ℝ) ^ k)) /
          (2 : ℝ) ^ k by rw [div_pow]; field_simp [h2k_pos.ne']; ring]
    rw [le_div_iff₀ h2k_pos]
    linarith only [hcast]
  have hratio_lt : (3 : ℝ) ^ sn2CollatzOddCount k z / (2 : ℝ) ^ k < ((98 : ℝ) / 100) ^ k := by
    have hmR : (100 : ℝ) ^ k * (3 : ℝ) ^ sn2CollatzOddCount k z < (196 : ℝ) ^ k := by
      exact_mod_cast hm_lt
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h196 : (98 : ℝ) ^ k * (2 : ℝ) ^ k = (196 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    linarith only [hmR, h196]
  have hterm1_strict : 2 * ((3 : ℝ) ^ sn2CollatzOddCount k z / (2 : ℝ) ^ k) * (sn2Norm z : ℝ) <
      2 * ((98 : ℝ) / 100) ^ k * (sn2Norm z : ℝ) := by
    have := mul_lt_mul_of_pos_right hratio_lt hNz_pos
    linarith only [this]
  have hterm1_le : 2 * ((98 : ℝ) / 100) ^ k * (sn2Norm z : ℝ) ≤
      (1 / 2 : ℝ) * (sn2Norm z : ℝ) ^ (1 - η) := by
    have hη_nn : 0 ≤ η := by rw [hη]; norm_num
    have hNz_η : (sn2Norm z : ℝ) ^ η ≤ (3 : ℝ) ^ η * (R : ℝ) ^ (2 * η) := by
      calc (sn2Norm z : ℝ) ^ η
          ≤ (3 * (R : ℝ) ^ 2) ^ η := Real.rpow_le_rpow hNz_pos.le hNz_le hη_nn
        _ = (3 : ℝ) ^ η * ((R : ℝ) ^ 2) ^ η := Real.mul_rpow (by norm_num) (by positivity)
        _ = (3 : ℝ) ^ η * (R : ℝ) ^ (2 * η) := by
            rw [← Real.rpow_natCast (R : ℝ) 2, ← Real.rpow_mul hX_pos.le]; norm_num
    have hlogR_gt : (Real.log (4 * (3 : ℝ) ^ η * ((100 : ℝ) / 98) ^ 2) + 1) / θ <
        Real.log (R : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos _) hR_exp
      rwa [Real.log_exp] at h
    have hθ_mul : Real.log (4 * (3 : ℝ) ^ η * ((100 : ℝ) / 98) ^ 2) < θ * Real.log (R : ℝ) := by
      have := (div_lt_iff₀ hθ_pos).mp hlogR_gt
      linarith only [this]
    have hexp_ge : 4 * (3 : ℝ) ^ η * ((100 : ℝ) / 98) ^ 2 ≤ (R : ℝ) ^ θ := by
      rw [Real.rpow_def_of_pos hX_pos, mul_comm (Real.log (R : ℝ)) θ]
      have h := Real.exp_lt_exp.mpr hθ_mul
      rw [Real.exp_log (by positivity)] at h
      exact h.le
    have h100_lb : (R : ℝ) ^ (Real.log (100 / 98 : ℝ) / (4 * Real.log 2)) /
        ((100 : ℝ) / 98) ^ 2 ≤ ((100 : ℝ) / 98) ^ k := by
      rw [div_le_iff₀ (by positivity), ← pow_add,
        Real.rpow_def_of_pos hX_pos,
        show ((100 : ℝ) / 98) ^ (k + 2) = Real.exp (((k + 2 : ℕ) : ℝ) * Real.log (100 / 98 : ℝ)) by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
      refine Real.exp_le_exp.mpr ?_
      have hlog100 : 0 < Real.log (100 / 98 : ℝ) := Real.log_pos (by norm_num)
      have hrew : Real.log (R : ℝ) * (Real.log (100 / 98 : ℝ) / (4 * Real.log 2)) =
          ((1 / 4 : ℝ) * (Real.log (R : ℝ) / Real.log 2)) * Real.log (100 / 98 : ℝ) := by ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_right ?_ hlog100.le
      push_cast; linarith only [hk_gt]
    have h4_le : 4 * (sn2Norm z : ℝ) ^ η ≤ ((100 : ℝ) / 98) ^ k := by
      have hstep : 4 * (3 : ℝ) ^ η * (R : ℝ) ^ (2 * η) ≤
          (R : ℝ) ^ (Real.log (100 / 98 : ℝ) / (4 * Real.log 2)) / ((100 : ℝ) / 98) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        calc 4 * (3 : ℝ) ^ η * (R : ℝ) ^ (2 * η) * ((100 : ℝ) / 98) ^ 2
            = (4 * (3 : ℝ) ^ η * ((100 : ℝ) / 98) ^ 2) * (R : ℝ) ^ (2 * η) := by ring
          _ ≤ (R : ℝ) ^ θ * (R : ℝ) ^ (2 * η) :=
              mul_le_mul_of_nonneg_right hexp_ge (by positivity)
          _ = (R : ℝ) ^ (Real.log (100 / 98 : ℝ) / (4 * Real.log 2)) := by
              rw [← Real.rpow_add hX_pos, hθ]; congr 1; ring
      linarith only [hNz_η, hstep, h100_lb]
    have hprod1 : ((98 : ℝ) / 100) ^ k * ((100 : ℝ) / 98) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    have h2_le : 2 * ((98 : ℝ) / 100) ^ k * (sn2Norm z : ℝ) ^ η ≤ (1 / 2 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left h4_le (by positivity : (0 : ℝ) ≤ ((98 : ℝ) / 100) ^ k)
      linarith only [hmul, hprod1]
    calc 2 * ((98 : ℝ) / 100) ^ k * (sn2Norm z : ℝ)
        = (2 * ((98 : ℝ) / 100) ^ k * (sn2Norm z : ℝ) ^ η) * (sn2Norm z : ℝ) ^ (1 - η) := by
            rw [mul_assoc (2 * ((98 : ℝ) / 100) ^ k), ← Real.rpow_add hNz_pos,
              show η + (1 - η) = 1 by ring, Real.rpow_one]
      _ ≤ (1 / 2 : ℝ) * (sn2Norm z : ℝ) ^ (1 - η) :=
            mul_le_mul_of_nonneg_right h2_le (by positivity)
  have hterm2_le : 32 * ((3 : ℝ) / 2) ^ k ≤ (1 / 2 : ℝ) * (sn2Norm z : ℝ) ^ (1 - η) := by
    have h32_le : ((3 : ℝ) / 2) ^ k ≤ (R : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : ((3 : ℝ) / 2) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have h2 : (2 : ℝ) ^ k ≤ (R : ℝ) ^ ((1 : ℝ) / 4) := by
        calc (2 : ℝ) ^ k = ((2 : ℝ) ^ r) ^ 2 := by rw [hk, mul_comm 2 r, pow_mul]
          _ ≤ ((R : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := pow_le_pow_left₀ (by positivity) h2r_le 2
          _ = (R : ℝ) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_natCast ((R : ℝ) ^ ((1 : ℝ) / 8)) 2,
                ← Real.rpow_mul hX_pos.le]; norm_num
      exact le_trans h1 h2
    have h64_le : (64 : ℝ) ≤ (R : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : (64 : ℝ) ^ 2 ≤ ((R : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
        rw [← Real.rpow_natCast ((R : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hX_pos.le]
        norm_num
        have : (4096 : ℕ) ≤ R := by omega
        exact_mod_cast this
      nlinarith only [hsq, Real.rpow_nonneg hX_pos.le ((1 : ℝ) / 2)]
    have hR34_le : (R : ℝ) ^ ((3 : ℝ) / 4) ≤ (sn2Norm z : ℝ) ^ (1 - η) := by
      calc (R : ℝ) ^ ((3 : ℝ) / 4)
          ≤ (R : ℝ) ^ (1 - η) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR1 : (1 : ℝ) ≤ (R : ℝ))
              (by rw [hη]; norm_num)
        _ ≤ (sn2Norm z : ℝ) ^ (1 - η) :=
            Real.rpow_le_rpow hX_pos.le (by exact_mod_cast hNz_ge) (by rw [hη]; norm_num)
    have hsplit : (R : ℝ) ^ ((3 : ℝ) / 4) = (R : ℝ) ^ ((1 : ℝ) / 2) * (R : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have h64R : 64 * (R : ℝ) ^ ((1 : ℝ) / 4) ≤ (R : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right h64_le (Real.rpow_nonneg hX_pos.le _)
    linarith only [h32_le, h64R, hR34_le]
  have hmain : (sn2Norm (sn2CollatzIter k z) : ℝ) < (sn2Norm z : ℝ) ^ (1 - η) := by
    linarith only [haff_real, hterm1_strict, hterm1_le, hterm2_le]
  have hstrict_nat : sn2Norm (sn2CollatzIter k z) < sn2Norm z := by
    have hNz_gt1 : (1 : ℝ) < (sn2Norm z : ℝ) := by
      have : 1 < sn2Norm z := by omega
      exact_mod_cast this
    have hrpow_lt : (sn2Norm z : ℝ) ^ (1 - η) < (sn2Norm z : ℝ) := by
      calc (sn2Norm z : ℝ) ^ (1 - η)
          < (sn2Norm z : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt hNz_gt1 (by rw [hη]; norm_num)
        _ = (sn2Norm z : ℝ) := Real.rpow_one _
    exact Nat.cast_lt.mp (lt_trans hmain hrpow_lt)
  exact ⟨hmain, hstrict_nat⟩

/-- **Unconditional Power-Saving Terras Stopping-Time Density `1` on `ℤ[√-2]`**:
there exist explicit constants `c₀ > 0`, `η > 0`, `δ > 0`, `C > 0` such that for ALL `R ≥ 1`,
the fraction of quadratic integers `z ∈ [-R, R]² ⊂ ℤ[√-2]` failing BOTH Korec-type norm
contraction `N(T^[k] z) < N(z)^(1 - η)` AND strict Terras stopping time `N(T^[k] z) < N(z)`
within `k ≤ ⌊c₀ · log R⌋₊` steps is at most `C · R^(-δ)`! -/
theorem sn2Collatz_stoppingTime_power_saving :
    ∃ c₀ η δ C : ℝ, 0 < c₀ ∧ 0 < η ∧ 0 < δ ∧ 0 < C ∧
      ∀ R : ℕ, 1 ≤ R →
        ((((sn2Box R).filter (fun z =>
            ¬ ∃ k ≤ Nat.floor (c₀ * Real.log (R : ℝ)),
              (sn2Norm (sn2CollatzIter k z) : ℝ) < (sn2Norm z : ℝ) ^ (1 - η) ∧
              sn2Norm (sn2CollatzIter k z) < sn2Norm z)).card : ℝ) /
          ((sn2Box R).card : ℝ)) ≤ C * (R : ℝ) ^ (-δ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ρ : ℝ := (97 : ℝ) / 98
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; norm_num
  have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; norm_num
  set δ : ℝ := min (1 / 2) (-(Real.log ρ) / (4 * Real.log 2))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    refine lt_min (by norm_num) (div_pos ?_ (by positivity))
    have := Real.log_neg hρ_pos hρ_lt1
    linarith only [this]
  set c₀ : ℝ := 1 / (4 * Real.log 2)
  set η : ℝ := 1 / 1000
  have hexp_gap : 0 < Real.log (100 / 98 : ℝ) / (4 * Real.log 2) - 2 * η := by
    have hlog_lb : (1 / 50 : ℝ) ≤ Real.log (100 / 98 : ℝ) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 100 / 98)
      norm_num at h1
      linarith only [h1]
    have hdiv_gt : (1 / 200 : ℝ) < Real.log (100 / 98 : ℝ) / (4 * Real.log 2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [hlog_lb, log_two_lt_one_quad]
    dsimp only [η]
    linarith only [hdiv_gt]
  set θ : ℝ := Real.log (100 / 98 : ℝ) / (4 * Real.log 2) - 2 * η
  obtain ⟨R₁, hR₁⟩ := exists_nat_gt
    (Real.exp ((Real.log (4 * (3 : ℝ) ^ η * ((100 : ℝ) / 98) ^ 2) + 1) / θ))
  let R₀ : ℕ := max R₁ (2 ^ 16)
  set C : ℝ := max ((R₀ : ℝ) ^ δ) (4 / ρ ^ 2 + 3)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨c₀, η, δ, C, by dsimp only [c₀]; positivity, by dsimp only [η]; norm_num, hδ_pos, hC_pos,
    fun R hR1 => ?_⟩
  have hX_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR1)
  by_cases hsmallR : R < R₀
  · have hfrac1 :
        ((((sn2Box R).filter (fun z =>
            ¬ ∃ k ≤ Nat.floor (c₀ * Real.log (R : ℝ)),
              (sn2Norm (sn2CollatzIter k z) : ℝ) < (sn2Norm z : ℝ) ^ (1 - η) ∧
              sn2Norm (sn2CollatzIter k z) < sn2Norm z)).card : ℝ) /
          ((sn2Box R).card : ℝ)) ≤ 1 := by
      have hpos : (0 : ℝ) < ((sn2Box R).card : ℝ) := by rw [card_sn2Box]; positivity
      rw [div_le_one hpos]
      exact_mod_cast Finset.card_filter_le _ _
    have h1_le : (1 : ℝ) ≤ C * (R : ℝ) ^ (-δ) := by
      have hR_le : (R : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hsmallR.le
      have hrpow : (R : ℝ) ^ δ ≤ (R₀ : ℝ) ^ δ := Real.rpow_le_rpow hX_pos.le hR_le hδ_pos.le
      have hC_ge : (R₀ : ℝ) ^ δ ≤ C := le_max_left _ _
      rw [Real.rpow_neg hX_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hX_pos δ)]
      exact le_trans hrpow hC_ge
    exact le_trans hfrac1 h1_le
  · push Not at hsmallR
    have hR16 : 2 ^ 16 ≤ R := le_trans (le_max_right _ _) hsmallR
    have hRR1 : R₁ ≤ R := le_trans (le_max_left _ _) hsmallR
    set r : ℕ := Nat.floor ((1 / 8 : ℝ) * (Real.log (R : ℝ) / Real.log 2))
    set k : ℕ := 2 * r
    have hr_le : (r : ℝ) ≤ (1 / 8 : ℝ) * (Real.log (R : ℝ) / Real.log 2) :=
      Nat.floor_le (by positivity)
    have hk_le_floor : k ≤ Nat.floor (c₀ * Real.log (R : ℝ)) := by
      refine Nat.le_floor ?_
      dsimp only [k, c₀]; push_cast
      have hrew : (2 : ℝ) * ((1 / 8 : ℝ) * (Real.log (R : ℝ) / Real.log 2)) =
          (1 / (4 * Real.log 2)) * Real.log (R : ℝ) := by ring
      linarith only [hr_le, hrew]
    have h2r_le : (2 : ℝ) ^ r ≤ (R : ℝ) ^ ((1 : ℝ) / 8) := by
      have hmul : (r : ℝ) * Real.log 2 ≤ (1 / 8 : ℝ) * Real.log (R : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hr_le hlog2.le
        have hrew : (1 / 8 : ℝ) * (Real.log (R : ℝ) / Real.log 2) * Real.log 2 =
            (1 / 8 : ℝ) * Real.log (R : ℝ) := by field_simp [hlog2.ne']
        linarith only [h, hrew]
      calc (2 : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log 2) := by
              rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        _ ≤ Real.exp ((1 / 8 : ℝ) * Real.log (R : ℝ)) := Real.exp_le_exp.mpr hmul
        _ = (R : ℝ) ^ ((1 : ℝ) / 8) := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]
    have h2r_le_R : 2 ^ r ≤ R := by
      have hR8 : (R : ℝ) ^ ((1 : ℝ) / 8) ≤ (R : ℝ) := by
        calc (R : ℝ) ^ ((1 : ℝ) / 8)
            ≤ (R : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR1 : (1 : ℝ) ≤ (R : ℝ))
                (by norm_num)
          _ = (R : ℝ) := Real.rpow_one (R : ℝ)
      have hR_le : ((2 ^ r : ℕ) : ℝ) ≤ (R : ℝ) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using le_trans h2r_le hR8
      exact Nat.cast_le.mp hR_le
    have hr_gt : (1 / 8 : ℝ) * (Real.log (R : ℝ) / Real.log 2) - 1 < (r : ℝ) :=
      Nat.sub_one_lt_floor _
    have hk_gt : (1 / 4 : ℝ) * (Real.log (R : ℝ) / Real.log 2) - 2 < (k : ℝ) := by
      dsimp only [k]; push_cast; linarith only [hr_gt]
    have hR_exp : Real.exp ((Real.log (4 * (3 : ℝ) ^ η * ((100 : ℝ) / 98) ^ 2) + 1) / θ) <
        (R : ℝ) := lt_of_lt_of_le hR₁ (by exact_mod_cast hRR1)
    let boxP := Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)
    let BadWord : ℤ × ℤ → Prop := fun p => 196 ^ k ≤ 100 ^ k * 3 ^ sn2CollatzOddCount k ⟨p.1, p.2⟩
    let SmallNorm : ℤ × ℤ → Prop := fun p => (p.1 ^ 2 + p.2 ^ 2).natAbs < R
    have hfail_le :
        ((sn2Box R).filter (fun z =>
            ¬ ∃ j ≤ Nat.floor (c₀ * Real.log (R : ℝ)),
              (sn2Norm (sn2CollatzIter j z) : ℝ) < (sn2Norm z : ℝ) ^ (1 - η) ∧
              sn2Norm (sn2CollatzIter j z) < sn2Norm z)).card ≤
          (boxP.filter BadWord).card + (boxP.filter SmallNorm).card := by
      have hinj :
          ((sn2Box R).filter (fun z =>
              ¬ ∃ j ≤ Nat.floor (c₀ * Real.log (R : ℝ)),
                (sn2Norm (sn2CollatzIter j z) : ℝ) < (sn2Norm z : ℝ) ^ (1 - η) ∧
                sn2Norm (sn2CollatzIter j z) < sn2Norm z)).card ≤
            (boxP.filter BadWord ∪ boxP.filter SmallNorm).card := by
        refine Finset.card_le_card_of_injOn (fun z => (z.a, z.b)) ?_ ?_
        · intro z hz
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_union] at hz ⊢
          have hp_mem : (z.a, z.b) ∈ boxP := by
            rcases Finset.mem_image.mp hz.1 with ⟨⟨a, b⟩, hab, heq⟩
            cases heq; exact hab
          by_cases hsn : sn2Norm z < R
          · right
            refine ⟨hp_mem, ?_⟩
            dsimp only [SmallNorm]
            have hle_sn2 : (z.a ^ 2 + z.b ^ 2).natAbs ≤ sn2Norm z := by
              zify
              rw [abs_of_nonneg (by positivity), sn2Norm_cast]
              nlinarith only [sq_nonneg z.b]
            omega
          · left
            refine ⟨hp_mem, ?_⟩
            by_contra hle
            have hlt : 100 ^ k * 3 ^ sn2CollatzOddCount k z < 196 ^ k := by
              change ¬ (196 ^ k ≤ 100 ^ k * 3 ^ sn2CollatzOddCount k z) at hle; omega
            have hgood := sn2_good_point_contracts hR16 h2r_le rfl rfl hexp_gap hR_exp
              hz.1 (by omega) rfl hk_gt hlt
            exact hz.2 ⟨k, hk_le_floor, hgood⟩
        · intro z₁ _ z₂ _ h
          exact SqrtNeg2Int.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
      exact le_trans hinj (Finset.card_union_le _ _)
    set B := 2 ^ r
    have hper : ∀ a b qa qb : ℤ,
        BadWord (a + (B : ℤ) * qa, b + (B : ℤ) * qb) ↔ BadWord (a, b) := by
      intro a b qa qb
      have hdvd : Sn2PiPowDvd k (sn2Sub ⟨a + (B : ℤ) * qa, b + (B : ℤ) * qb⟩ ⟨a, b⟩) := by
        dsimp only [k]
        rw [sn2Pi_pow_two_mul_dvd_iff r]
        unfold sn2Sub; dsimp only [B]
        exact ⟨⟨qa, by ring⟩, ⟨qb, by ring⟩⟩
      have hw := (sn2CollatzWord_eq_iff_sn2Pi_pow_dvd k _ _).mpr hdvd
      have hc : sn2CollatzOddCount k ⟨a + (B : ℤ) * qa, b + (B : ℤ) * qb⟩ =
          sn2CollatzOddCount k ⟨a, b⟩ := by
        rw [sn2CollatzOddCount_eq_word_count, sn2CollatzOddCount_eq_word_count, hw]
      dsimp only [BadWord]; rw [hc]
    let BadFin := (Finset.univ : Finset (Fin k → Bool)).filter
      (fun w => 196 ^ k ≤ 100 ^ k * 3 ^ boolWordTrueCount w)
    have hblock : ((Finset.range B ×ˢ Finset.range B).filter
        (fun u => BadWord ((u.1 : ℤ), (u.2 : ℤ)))).card ≤ BadFin.card := by
      refine Finset.card_le_card_of_injOn (fun u => sn2CollatzWord k ⟨(u.1 : ℤ), (u.2 : ℤ)⟩) ?_ ?_
      · intro u hu
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, BadFin, BadWord] at hu ⊢
        rw [← sn2CollatzOddCount_eq_word_count]
        exact hu.2
      · intro u₁ hu₁ u₂ hu₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hu₁ hu₂
        have hdvd := (sn2CollatzWord_eq_iff_sn2Pi_pow_dvd k _ _).mp heq
        dsimp only [k] at hdvd
        obtain ⟨⟨ka, hka⟩, ⟨kb, hkb⟩⟩ := (sn2Pi_pow_two_mul_dvd_iff r _).mp hdvd
        unfold sn2Sub at hka hkb; dsimp only at hka hkb
        have h2r_pos : (0 : ℤ) < ((2 ^ r : ℕ) : ℤ) := by exact_mod_cast Nat.two_pow_pos r
        have hka0 : ka = 0 := int_eq_zero_of_mul_eq_sub_lt h2r_pos
          (Int.natCast_nonneg _) (by exact_mod_cast hu₁.1.1)
          (Int.natCast_nonneg _) (by exact_mod_cast hu₂.1.1) hka
        have hkb0 : kb = 0 := int_eq_zero_of_mul_eq_sub_lt h2r_pos
          (Int.natCast_nonneg _) (by exact_mod_cast hu₁.1.2)
          (Int.natCast_nonneg _) (by exact_mod_cast hu₂.1.2) hkb
        rw [hka0, mul_zero] at hka; rw [hkb0, mul_zero] at hkb
        exact Prod.ext (by omega) (by omega)
    have hbad_box : (boxP.filter BadWord).card ≤ (2 * (R / B) + 2) ^ 2 * BadFin.card :=
      square_box_periodic_bad_card_le (B := B) (M := BadFin.card) (R := R)
        (Nat.two_pow_pos r) BadWord hper hblock
    have hsmall_box : (boxP.filter SmallNorm).card ≤ (2 * Nat.sqrt R + 1) ^ 2 :=
      square_box_small_norm_card_le R
    have hB_posR : (0 : ℝ) < (B : ℝ) := by positivity
    have hbox_posR : (0 : ℝ) < ((sn2Box R).card : ℝ) := by rw [card_sn2Box]; positivity
    have hbad_div : ((boxP.filter BadWord).card : ℝ) / ((sn2Box R).card : ℝ) ≤ 4 * ρ ^ k := by
      have hratio_sq : ((2 * (R / B) + 2 : ℕ) : ℝ) ^ 2 / ((2 * R + 1 : ℕ) : ℝ) ^ 2 ≤
          4 / (2 : ℝ) ^ k := by
        have h2R : ((2 * (R / B) + 2 : ℕ) : ℝ) ≤ 2 * ((2 * R + 1 : ℕ) : ℝ) / (B : ℝ) := by
          have hdiv : (R / B : ℕ) * B ≤ R := Nat.div_mul_le_self R B
          have hdivR : ((R / B : ℕ) : ℝ) * (B : ℝ) ≤ (R : ℝ) := by exact_mod_cast hdiv
          have hBR : (B : ℝ) ≤ (R : ℝ) := by exact_mod_cast h2r_le_R
          rw [le_div_iff₀ hB_posR]; push_cast
          nlinarith only [hdivR, hBR]
        have hsq := pow_le_pow_left₀ (by positivity) h2R 2
        have hB2 : (B : ℝ) ^ 2 = (2 : ℝ) ^ k := by
          dsimp only [B, k]; rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm r 2]
        rw [div_pow, mul_pow, hB2] at hsq
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq' := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp hsq
        linarith only [hsq']
      have hbad_R : ((boxP.filter BadWord).card : ℝ) ≤
          ((2 * (R / B) + 2 : ℕ) : ℝ) ^ 2 * (BadFin.card : ℝ) := by exact_mod_cast hbad_box
      have hBadFin := card_high_three_pow_words_le k
      rw [card_sn2Box]
      calc ((boxP.filter BadWord).card : ℝ) / (((2 * R + 1) ^ 2 : ℕ) : ℝ)
          ≤ (((2 * (R / B) + 2 : ℕ) : ℝ) ^ 2 * (BadFin.card : ℝ)) / ((2 * R + 1 : ℕ) : ℝ) ^ 2 := by
            have hden : (((2 * R + 1) ^ 2 : ℕ) : ℝ) = ((2 * R + 1 : ℕ) : ℝ) ^ 2 := by push_cast; rfl
            rw [hden]
            exact div_le_div_of_nonneg_right hbad_R (by positivity)
        _ = (((2 * (R / B) + 2 : ℕ) : ℝ) ^ 2 / ((2 * R + 1 : ℕ) : ℝ) ^ 2) * (BadFin.card : ℝ) := by
            ring
        _ ≤ (4 / (2 : ℝ) ^ k) * ((2 : ℝ) ^ k * ρ ^ k) :=
            mul_le_mul hratio_sq hBadFin (Nat.cast_nonneg _) (by positivity)
        _ = 4 * ρ ^ k := by field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
    have hρk_le : ρ ^ k ≤ (1 / ρ ^ 2) * (R : ℝ) ^ (-δ) := by
      have hlogρ : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt1
      have hδ_le : δ ≤ -(Real.log ρ) / (4 * Real.log 2) := min_le_right _ _
      have hexp_le : (k : ℝ) * Real.log ρ ≤ -2 * Real.log ρ - δ * Real.log (R : ℝ) := by
        have h1 : (k : ℝ) * Real.log ρ ≤ ((1 / 4 : ℝ) * (Real.log (R : ℝ) / Real.log 2) - 2) * Real.log ρ :=
          mul_le_mul_of_nonpos_right hk_gt.le hlogρ.le
        have h2 : δ * Real.log (R : ℝ) ≤ (-(Real.log ρ) / (4 * Real.log 2)) * Real.log (R : ℝ) :=
          mul_le_mul_of_nonneg_right hδ_le hlogR_nn
        have hrew : ((1 / 4 : ℝ) * (Real.log (R : ℝ) / Real.log 2) - 2) * Real.log ρ =
            -2 * Real.log ρ - (-(Real.log ρ) / (4 * Real.log 2)) * Real.log (R : ℝ) := by ring
        linarith only [h1, h2, hrew]
      calc ρ ^ k = Real.exp ((k : ℝ) * Real.log ρ) := by
              rw [Real.exp_nat_mul, Real.exp_log hρ_pos]
        _ ≤ Real.exp (-2 * Real.log ρ - δ * Real.log (R : ℝ)) := Real.exp_le_exp.mpr hexp_le
        _ = Real.exp (-2 * Real.log ρ) * Real.exp ((-δ) * Real.log (R : ℝ)) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring_nf
        _ = (1 / ρ ^ 2) * (R : ℝ) ^ (-δ) := by
            rw [Real.rpow_def_of_pos hX_pos, mul_comm (-δ),
              show -2 * Real.log ρ = -((2 : ℕ) * Real.log ρ) by norm_num,
              Real.exp_neg, Real.exp_nat_mul, Real.exp_log hρ_pos, one_div]
    have hsmall_div : ((boxP.filter SmallNorm).card : ℝ) / ((sn2Box R).card : ℝ) ≤
        3 * (R : ℝ) ^ (-δ) := by
      have hs_le : ((2 * Nat.sqrt R + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * (R : ℝ) := by
        have hsq : (Nat.sqrt R) ^ 2 ≤ R := by simpa [sq] using Nat.sqrt_le R
        have hs1 : 1 ≤ Nat.sqrt R := Nat.le_sqrt.mpr (by omega)
        have hnat : (2 * Nat.sqrt R + 1) ^ 2 ≤ 9 * R := by nlinarith only [hsq, hs1]
        exact_mod_cast hnat
      have hden_ge : 4 * (R : ℝ) ^ 2 ≤ ((sn2Box R).card : ℝ) := by
        rw [card_sn2Box]; push_cast; nlinarith only [hX_pos]
      have hfrac : ((boxP.filter SmallNorm).card : ℝ) / ((sn2Box R).card : ℝ) ≤
          3 * (R : ℝ) ^ (-(1 : ℝ)) := by
        have hnum : ((boxP.filter SmallNorm).card : ℝ) ≤ 9 * (R : ℝ) :=
          le_trans (by exact_mod_cast hsmall_box) hs_le
        calc ((boxP.filter SmallNorm).card : ℝ) / ((sn2Box R).card : ℝ)
            ≤ (9 * (R : ℝ)) / (4 * (R : ℝ) ^ 2) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden_ge
          _ = (9 / 4 : ℝ) * (R : ℝ)⁻¹ := by field_simp [hX_pos.ne']
          _ ≤ 3 * (R : ℝ) ^ (-(1 : ℝ)) := by
              rw [Real.rpow_neg hX_pos.le, Real.rpow_one]; nlinarith only [inv_pos.mpr hX_pos]
      have hδ1 : -(1 : ℝ) ≤ -δ := by have : δ ≤ 1 / 2 := min_le_left _ _; linarith only [this]
      exact le_trans hfrac (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hR1 : (1 : ℝ) ≤ (R : ℝ)) hδ1)
        (by norm_num))
    have hfail_R :
        (((sn2Box R).filter (fun z =>
            ¬ ∃ j ≤ Nat.floor (c₀ * Real.log (R : ℝ)),
              (sn2Norm (sn2CollatzIter j z) : ℝ) < (sn2Norm z : ℝ) ^ (1 - η) ∧
              sn2Norm (sn2CollatzIter j z) < sn2Norm z)).card : ℝ) ≤
          ((boxP.filter BadWord).card : ℝ) + ((boxP.filter SmallNorm).card : ℝ) := by
      exact_mod_cast hfail_le
    have htot_div :
        (((sn2Box R).filter (fun z =>
            ¬ ∃ j ≤ Nat.floor (c₀ * Real.log (R : ℝ)),
              (sn2Norm (sn2CollatzIter j z) : ℝ) < (sn2Norm z : ℝ) ^ (1 - η) ∧
              sn2Norm (sn2CollatzIter j z) < sn2Norm z)).card : ℝ) /
          ((sn2Box R).card : ℝ) ≤ (4 / ρ ^ 2 + 3) * (R : ℝ) ^ (-δ) := by
      calc _ ≤ (((boxP.filter BadWord).card : ℝ) + ((boxP.filter SmallNorm).card : ℝ)) /
                ((sn2Box R).card : ℝ) := div_le_div_of_nonneg_right hfail_R hbox_posR.le
        _ = ((boxP.filter BadWord).card : ℝ) / ((sn2Box R).card : ℝ) +
            ((boxP.filter SmallNorm).card : ℝ) / ((sn2Box R).card : ℝ) := add_div _ _ _
        _ ≤ 4 * ((1 / ρ ^ 2) * (R : ℝ) ^ (-δ)) + 3 * (R : ℝ) ^ (-δ) := by
            linarith only [hbad_div, hρk_le, hsmall_div]
        _ = (4 / ρ ^ 2 + 3) * (R : ℝ) ^ (-δ) := by ring
    exact le_trans htot_div (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Immediate pure-norm Terras stopping-time corollary on `ℤ[√-2]`:
the fraction of `z ∈ [-R, R]² ⊂ ℤ[√-2]` failing `∃ k ≤ ⌊c₀ · log R⌋₊, N(T^[k] z) < N(z)`
decays as `O(R^(-δ))`! -/
theorem sn2Collatz_finite_stoppingTime_power_saving :
    ∃ c₀ δ C : ℝ, 0 < c₀ ∧ 0 < δ ∧ 0 < C ∧
      ∀ R : ℕ, 1 ≤ R →
        ((((sn2Box R).filter (fun z =>
            ¬ ∃ k ≤ Nat.floor (c₀ * Real.log (R : ℝ)),
              sn2Norm (sn2CollatzIter k z) < sn2Norm z)).card : ℝ) /
          ((sn2Box R).card : ℝ)) ≤ C * (R : ℝ) ^ (-δ) := by
  obtain ⟨c₀, η, δ, C, hc₀, _, hδ, hC, hmain⟩ := sn2Collatz_stoppingTime_power_saving
  refine ⟨c₀, δ, C, hc₀, hδ, hC, fun R hR => ?_⟩
  have hsub :
      (sn2Box R).filter (fun z =>
          ¬ ∃ k ≤ Nat.floor (c₀ * Real.log (R : ℝ)),
            sn2Norm (sn2CollatzIter k z) < sn2Norm z) ⊆
      (sn2Box R).filter (fun z =>
          ¬ ∃ k ≤ Nat.floor (c₀ * Real.log (R : ℝ)),
            (sn2Norm (sn2CollatzIter k z) : ℝ) < (sn2Norm z : ℝ) ^ (1 - η) ∧
            sn2Norm (sn2CollatzIter k z) < sn2Norm z) := by
    intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, fun ⟨k, hk, _, hlt⟩ => hz.2 ⟨k, hk, hlt⟩⟩
  have hcard :
      (((sn2Box R).filter (fun z =>
          ¬ ∃ k ≤ Nat.floor (c₀ * Real.log (R : ℝ)),
            sn2Norm (sn2CollatzIter k z) < sn2Norm z)).card : ℝ) ≤
      (((sn2Box R).filter (fun z =>
          ¬ ∃ k ≤ Nat.floor (c₀ * Real.log (R : ℝ)),
            (sn2Norm (sn2CollatzIter k z) : ℝ) < (sn2Norm z : ℝ) ^ (1 - η) ∧
            sn2Norm (sn2CollatzIter k z) < sn2Norm z)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans (div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)) (hmain R hR)

end SqrtNeg2Collatz

/-!
## §4. Master Trichotomy Across `ℤ[ω]`, `ℤ[i]`, and `ℤ[√-2]`
-/

/-- **Master Quadratic-Integer Collatz Trichotomy Across `ℤ[ω]`, `ℤ[i]`, and `ℤ[√-2]`**:
bundles the three canonical Euclidean imaginary quadratic rings into one unified unconditional
theorem:
1. **Globally Contractive Rings (`ℤ[ω]` & `ℤ[i]` under `(1 + i)/2`)**:
   - Every Eisenstein integer `z ∈ ℤ[ω]` enters `{N ≤ 3}` (in fact the exact four fixed points
     `{(0, 0), (1, 0), (0, -1), (1, 1)}` of norm `≤ 1`) in `O(log(N(z) + 1))` steps, with zero
     divergent orbits and complete cycle classification.
   - Every Gaussian integer `z ∈ ℤ[i]` under `(1 + i)/2` enters `{N ≤ 2}` (in fact `{(0, 0), (0, 1)}`)
     in `O(log(N(z) + 1))` steps, with zero divergent orbits.
2. **Gaussian Norm-`3` Obstruction & Expansive `(1 + 2i)/(1 + i)` Escape on `ℤ[i]`**:
   - No Gaussian integer has norm `3` (`∀ z : GaussInt, gaussNorm z ≠ 3`), blocking any `3/2`-norm
     Gaussian twin; the next smallest norm-`5` multiplier `1 + 2i` gives an exact `(1 + i)`-adic
     parity-word bijection `Fin (2^k) ≃ (Fin k → Bool)` and power-saving expansive escape density `1`
     on `[-R, R]²`.
3. **Exact `√3 / 2` Contractive Quadratic Collatz Twin on `ℤ[√-2]`**:
   - Multiplier `1 + √-2` (`N = 3`) and divisor `√-2` (`N = 2`) yield exact cycles `(0, 0)`,
     `(-1, 0)`, and the minimal `5`-cycle `(1, 0) → (1, -1) → (0, -2) → (-2, 0) → (0, 1) → (1, 0)`,
     an exact `(√-2)`-adic parity-word bijection `Fin (2^k) ≃ (Fin k → Bool)`, and unconditional
     power-saving Terras stopping-time density `1` on `[-R, R]²`! -/
theorem quadratic_integer_collatz_trichotomy :
    -- (1) Eisenstein `ℤ[ω]` global convergence & complete cycle classification
    (∀ z : EisenInt, ∃ k : ℕ, k ≤ 16 * Nat.log 2 (eisenNorm z + 1) + 17 ∧
        eisenNorm (eisenCollatzIter k z) ≤ 3) ∧
    (∀ z : EisenInt, ∃ k : ℕ, k ≤ 16 * Nat.log 2 (eisenNorm z + 1) + 17 ∧
        IsEisenFixedPoint (eisenCollatzIter k z)) ∧
    (∀ z : EisenInt, ∀ p : ℕ, 0 < p → eisenCollatzIter p z = z → IsEisenFixedPoint z) ∧
    -- (2) Gaussian `ℤ[i]` exact norm-3 obstruction, contractive convergence, & expansive escape
    (∀ z : GaussInt, gaussNorm z ≠ 3) ∧
    (∀ z : GaussInt, ∃ k : ℕ, k ≤ 3 * Nat.log 2 (gaussNorm z + 1) + 18 ∧
        (gaussContractiveIter k z = ⟨0, 0⟩ ∨ gaussContractiveIter k z = ⟨0, 1⟩) ∧
        gaussNorm (gaussContractiveIter k z) ≤ 2) ∧
    (∀ k : ℕ, Function.Bijective (fun idx : Fin (2 ^ k) => gaussExpWord k (gaussRes k idx))) ∧
    (∃ c₀ η δ C : ℝ, 0 < c₀ ∧ 0 < η ∧ 0 < δ ∧ 0 < C ∧
      ∀ R : ℕ, 1 ≤ R →
        let k : ℕ := 2 * Nat.floor ((1 / 16 : ℝ) * (Real.log (R : ℝ) / Real.log 2))
        (k : ℝ) ≤ c₀ * Real.log (R : ℝ) ∧
        ((((gaussBox R).filter (fun z =>
            ¬ ((gaussNorm z : ℝ) ^ (1 + η) ≤ (gaussNorm (gaussExpIter k z) : ℝ)))).card : ℝ) /
          ((gaussBox R).card : ℝ)) ≤ C * (R : ℝ) ^ (-δ)) ∧
    -- (3) Quadratic Collatz twin `ℤ[√-2]` exact cycles, `(√-2)`-adic bijection, & Terras density 1
    (sn2CollatzStep ⟨0, 0⟩ = ⟨0, 0⟩ ∧
      sn2CollatzStep ⟨-1, 0⟩ = ⟨-1, 0⟩ ∧
      sn2CollatzIter 5 ⟨1, 0⟩ = ⟨1, 0⟩) ∧
    (∀ k : ℕ, Function.Bijective (fun idx : Fin (2 ^ k) => sn2CollatzWord k (sn2Res k idx))) ∧
    (∃ c₀ η δ C : ℝ, 0 < c₀ ∧ 0 < η ∧ 0 < δ ∧ 0 < C ∧
      ∀ R : ℕ, 1 ≤ R →
        ((((sn2Box R).filter (fun z =>
            ¬ ∃ k ≤ Nat.floor (c₀ * Real.log (R : ℝ)),
              (sn2Norm (sn2CollatzIter k z) : ℝ) < (sn2Norm z : ℝ) ^ (1 - η) ∧
              sn2Norm (sn2CollatzIter k z) < sn2Norm z)).card : ℝ) /
          ((sn2Box R).card : ℝ)) ≤ C * (R : ℝ) ^ (-δ)) :=
  ⟨eisenCollatz_eventually_le_three,
   eisenCollatz_reaches_fixed_in_log_steps,
   eisenCollatz_cycle_classification.2,
   no_gaussInt_norm_three,
   gaussContractive_eventually_le_two,
   gaussExpWord_bijective,
   gaussExp_growth_power_saving,
   ⟨sn2Collatz_fixed_zero, sn2Collatz_fixed_neg_one, sn2Collatz_five_cycle_one.2.2.2.2.2.1⟩,
   sn2CollatzWord_bijective,
   sn2Collatz_stoppingTime_power_saving⟩

end
