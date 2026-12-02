module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prime-Power Cyclotomic `ℤ[ζ_9]` (`Φ_9`) & First Rank-`3` Biquadratic `ℤ[√2, √3]` Collatz

This standalone module develops exact ring arithmetic, Galois automorphisms, ideal factorization,
unit-lattice structure, and Collatz dynamical classifications across two new algebraic rings:

1. **§1. Prime-Power Conductor Cyclotomic `ℤ[ζ_9]` (`Φ_9(X) = X^6 + X^3 + 1`, `Gal = ℤ/6ℤ`)**:
   - Concrete `Cyc9 := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ` (`a_0 + a_1 ζ + ... + a_5 ζ^5`), ring laws,
     cyclotomic relations (`ζ^6 + ζ^3 + 1 = 0`, `ζ^9 = 1`), and order-`6` cyclic Galois generator
     `cyc9Sigma2 : ζ ↦ ζ^2` (`σ_2^2 = σ_4` fixing Eisenstein `ℤ[ω]` with `ω = ζ_9^3`;
     `σ_2^3 = σ_8` conjugation fixing totally real cubic `ℤ[η]` with `η = ζ_9 + ζ_9⁻¹`,
     `η^3 - 3η + 1 = 0`).
   - Exact relative Eisenstein norm `cyc9Norm x ≥ 0`, multiplicativity, integral-domain cancellation
     via `(2)`-inert infinite descent, and positive-definite trace-Gram `cyc9TrPos x = 6 * cyc9A x`
     splitting orthogonally into three Eisenstein blocks with `3 a_i^2 ≤ 4 cyc9A x`,
     exact torsion isometry `cyc9A (ζ_9 * x) = cyc9A x`, and `3 cyc9A ((1 + ζ_9) * x) ≤ 11 cyc9A x`.
   - Inert `(2)` (`N = 64`, `𝔽_{64}` invertibility), totally ramified `(3) = (1 - ζ_9)^6`
     (`N(π_9) = 3`), `18` torsion units (`±ζ_9^k`), infinite units `1 + ζ_9` and `η = ζ_9 + ζ_9^{-1}`
     with `N = 1` and exponential height blowup.
   - **`mod π_9` vs `mod 2` dichotomy**: because `|1 - e^{2πi/9}|^2 = 2 - 2 cos(2π/9) < 1/2 < 1`,
     `cyc9ModPiStep` suffers severe complex-contractive exponential escape even for `m = ±1, ζ_9`
     (`(6/5)^k * 25 ≤ cpNormSq`), whereas `cyc9Mod2Step` (`N = 64`) globally contracts torsion
     multipliers `1, -1, ζ_9` to finite attractors (`{0, 1}^6` or `{0}`) and `1 + ζ_9` into
     `cyc9A ≤ 910` (contrasting supercritical `m = 3`).

2. **§2. Totally Real Biquadratic `ℤ[√2, √3]` (`Gal = ℤ/2 × ℤ/2`, First Rank-`3` Unit Lattice)**:
   - Concrete `Biquad23 := ℤ × ℤ × ℤ × ℤ` (`a + b√2 + c√3 + d√6`), ring laws, Klein-4 Galois group
     `{id, σ_2, σ_3, σ_6}`, injective embeddings of `ℤ[√2]`, `ℤ[√3]`, `ℤ[√6]`, multiplicative norm
     `biquadNorm` (which takes both positive and negative signs, vanishing iff `x = 0` via `3`-adic
     infinite descent), and positive-definite trace quadratic form `biquadA x = a^2 + 2b^2 + 3c^2 + 6d^2`.
   - First **rank-`3` unit lattice**: fundamental units `u_2 = 1 + √2`, `u_3 = 2 + √3`,
     `u_6 = 5 + 2√6` (`biquadNorm = 1`), full `ℤ^3` powers `biquadPowZ`, algebraic multiplicative
     independence `u_2^i u_3^j u_6^k = 1 → i = j = k = 0` (via paired Galois products), and
     exponential height explosion along all three axes (`2^n, 3^n, 9^n`).
   - Total ramification `(2) = (√2)^2`, `(3) = (√3)^2` and complete **`mod 2` (`N = 16`),
     `mod √2` (`N = 4`), & `mod √3` (`N = 9`)** Collatz classifications contrasting `±1` global
     convergence (with universal strict collapse `∀ x ≠ 0` to `{0}` in `mod √3`!) against
     `3`-axis hyperbolic unit escape along `u_2, u_3, u_6`.

3. **§3. Master Capstone (`cyclotomic_ninth_and_biquadratic_subfield_master`)**.
-/

@[expose] public section

namespace Collatz.CyclotomicNinthAndBiquadraticSubfieldCollatz

/-!
===============================================================================
§0. FINITE-BOX BOOLEAN EXHAUSTION & ITERATION HELPERS (PURE `ℕ` RECURSION)
===============================================================================
-/

section FiniteBoxHelpers

/-- Pure `ℕ` checker over `0 .. n - 1` (zero list allocation). -/
def checkNatLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && checkNatLt n f

private theorem checkNatLt_sound {n : ℕ} {f : ℕ → Bool} (h : checkNatLt n f = true) :
    ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    dsimp [checkNatLt] at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.2 i hlt
    · exact h.1

/-- Check `pred x = true` on all `6`-tuples in `[-2..2]^6` satisfying Eisenstein-block trace `≤ 3`. -/
def checkCyc9A3 (pred : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → Bool) : Bool :=
  checkNatLt 5 fun i0 =>
    let a0 := (i0 : ℤ) - 2
    checkNatLt 5 fun i3 =>
      let a3 := (i3 : ℤ) - 2
      let e0 := a0 * a0 - a0 * a3 + a3 * a3
      if e0 ≤ 3 then
        checkNatLt 5 fun i1 =>
          let a1 := (i1 : ℤ) - 2
          checkNatLt 5 fun i4 =>
            let a4 := (i4 : ℤ) - 2
            let e1 := a1 * a1 - a1 * a4 + a4 * a4
            if e0 + e1 ≤ 3 then
              checkNatLt 5 fun i2 =>
                let a2 := (i2 : ℤ) - 2
                checkNatLt 5 fun i5 =>
                  let a5 := (i5 : ℤ) - 2
                  let e2 := a2 * a2 - a2 * a5 + a5 * a5
                  if e0 + e1 + e2 ≤ 3 then
                    pred (a0, a1, a2, a3, a4, a5)
                  else true
            else true
      else true

private theorem bool_ite_true {c : Prop} [Decidable c] {t : Bool}
    (hc : c) (h : (if c then t else true) = true) : t = true := by
  split_ifs at h; exact h

theorem checkCyc9A3_sound {pred : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → Bool}
    (h : checkCyc9A3 pred = true) (x : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)
    (h0 : -2 ≤ x.1 ∧ x.1 ≤ 2) (h1 : -2 ≤ x.2.1 ∧ x.2.1 ≤ 2)
    (h2 : -2 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 2) (h3 : -2 ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ 2)
    (h4 : -2 ≤ x.2.2.2.2.1 ∧ x.2.2.2.2.1 ≤ 2) (h5 : -2 ≤ x.2.2.2.2.2 ∧ x.2.2.2.2.2 ≤ 2)
    (hA : (x.1 * x.1 - x.1 * x.2.2.2.1 + x.2.2.2.1 * x.2.2.2.1) +
        (x.2.1 * x.2.1 - x.2.1 * x.2.2.2.2.1 + x.2.2.2.2.1 * x.2.2.2.2.1) +
        (x.2.2.1 * x.2.2.1 - x.2.2.1 * x.2.2.2.2.2 + x.2.2.2.2.2 * x.2.2.2.2.2) ≤ 3) :
    pred x = true := by
  have he0_nn : 0 ≤ x.1 * x.1 - x.1 * x.2.2.2.1 + x.2.2.2.1 * x.2.2.2.1 := by nlinarith
  have he1_nn : 0 ≤ x.2.1 * x.2.1 - x.2.1 * x.2.2.2.2.1 + x.2.2.2.2.1 * x.2.2.2.2.1 := by nlinarith
  have he2_nn : 0 ≤ x.2.2.1 * x.2.2.1 - x.2.2.1 * x.2.2.2.2.2 + x.2.2.2.2.2 * x.2.2.2.2.2 := by
    nlinarith
  have s0 := checkNatLt_sound h (x.1 + 2).toNat (by omega)
  have s3 := checkNatLt_sound s0 (x.2.2.2.1 + 2).toNat (by omega)
  have hx0 : ((x.1 + 2).toNat : ℤ) - 2 = x.1 := by omega
  have hx3 : ((x.2.2.2.1 + 2).toNat : ℤ) - 2 = x.2.2.2.1 := by omega
  rw [hx0, hx3] at s3
  have s3' := bool_ite_true (by omega) s3
  have s1 := checkNatLt_sound s3' (x.2.1 + 2).toNat (by omega)
  have s4 := checkNatLt_sound s1 (x.2.2.2.2.1 + 2).toNat (by omega)
  have hx1 : ((x.2.1 + 2).toNat : ℤ) - 2 = x.2.1 := by omega
  have hx4 : ((x.2.2.2.2.1 + 2).toNat : ℤ) - 2 = x.2.2.2.2.1 := by omega
  rw [hx1, hx4] at s4
  have s4' := bool_ite_true (by omega) s4
  have s2 := checkNatLt_sound s4' (x.2.2.1 + 2).toNat (by omega)
  have s5 := checkNatLt_sound s2 (x.2.2.2.2.2 + 2).toNat (by omega)
  have hx2 : ((x.2.2.1 + 2).toNat : ℤ) - 2 = x.2.2.1 := by omega
  have hx5 : ((x.2.2.2.2.2 + 2).toNat : ℤ) - 2 = x.2.2.2.2.2 := by omega
  rw [hx2, hx5] at s5
  exact bool_ite_true (by omega) s5

/-- Check `pred (a, b, c, d) = true` over `[-3..3] × [-2..2] × [-2..2] × [-1..1]`. -/
def checkBiquadBox (pred : ℤ × ℤ × ℤ × ℤ → Bool) : Bool :=
  checkNatLt 7 fun ia =>
    checkNatLt 5 fun ib =>
      checkNatLt 5 fun ic =>
        checkNatLt 3 fun id =>
          pred ((ia : ℤ) - 3, (ib : ℤ) - 2, (ic : ℤ) - 2, (id : ℤ) - 1)

theorem checkBiquadBox_sound {pred : ℤ × ℤ × ℤ × ℤ → Bool}
    (h : checkBiquadBox pred = true) (x : ℤ × ℤ × ℤ × ℤ)
    (ha : -3 ≤ x.1 ∧ x.1 ≤ 3) (hb : -2 ≤ x.2.1 ∧ x.2.1 ≤ 2)
    (hc : -2 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 2) (hd : -1 ≤ x.2.2.2 ∧ x.2.2.2 ≤ 1) :
    pred x = true := by
  have sa := checkNatLt_sound h (x.1 + 3).toNat (by omega)
  have sb := checkNatLt_sound sa (x.2.1 + 2).toNat (by omega)
  have sc := checkNatLt_sound sb (x.2.2.1 + 2).toNat (by omega)
  have sd := checkNatLt_sound sc (x.2.2.2 + 1).toNat (by omega)
  have ex :
      (((x.1 + 3).toNat : ℤ) - 3, ((x.2.1 + 2).toNat : ℤ) - 2,
        ((x.2.2.1 + 2).toNat : ℤ) - 2, ((x.2.2.2 + 1).toNat : ℤ) - 1) = x :=
    Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
  rw [ex] at sd
  exact sd

private theorem int_sq_le_bound (a b : ℤ) (h : a * a < (b + 1) * (b + 1)) (hb : 0 ≤ b) :
    -b ≤ a ∧ a ≤ b := by
  constructor
  · by_contra hlt
    have : (b + 1) * (b + 1) ≤ a * a := by nlinarith
    linarith
  · by_contra hgt
    have : (b + 1) * (b + 1) ≤ a * a := by nlinarith
    linarith

private theorem step2_eq_iter {α : Type*} (f : α → α) (x : α) : f (f x) = (f^[2]) x := rfl
private theorem step3_eq_iter {α : Type*} (f : α → α) (x : α) : f (f (f x)) = (f^[3]) x := rfl
private theorem step4_eq_iter {α : Type*} (f : α → α) (x : α) :
    f (f (f (f x))) = (f^[4]) x := rfl
private theorem step7_eq_iter {α : Type*} (f : α → α) (x : α) :
    f (f (f (f (f (f (f x)))))) = (f^[7]) x := rfl

end FiniteBoxHelpers

/-!
===============================================================================
§1. PRIME-POWER CYCLOTOMIC RING `ℤ[ζ_9]` (`Φ_9(X) = X^6 + X^3 + 1`)
===============================================================================
-/

section Cyc9Algebra

/-- Elements of `ℤ[ζ_9]` represented by `(a_0, a_1, a_2, a_3, a_4, a_5)` for
`a_0 + a_1 ζ_9 + a_2 ζ_9^2 + a_3 ζ_9^3 + a_4 ζ_9^4 + a_5 ζ_9^5` (`ζ_9^6 = -ζ_9^3 - 1`). -/
abbrev Cyc9 := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

def cyc9Zero : Cyc9 := (0, 0, 0, 0, 0, 0)
def cyc9One : Cyc9 := (1, 0, 0, 0, 0, 0)
def cyc9Zeta : Cyc9 := (0, 1, 0, 0, 0, 0)
def cyc9Omega : Cyc9 := (0, 0, 0, 1, 0, 0)
def cyc9Eta : Cyc9 := (0, 1, -1, 0, 0, -1)
def cyc9Pi9 : Cyc9 := (1, -1, 0, 0, 0, 0)
def cyc9OnePlusZeta : Cyc9 := (1, 1, 0, 0, 0, 0)

def cyc9Add (x y : Cyc9) : Cyc9 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1,
    x.2.2.2.1 + y.2.2.2.1, x.2.2.2.2.1 + y.2.2.2.2.1, x.2.2.2.2.2 + y.2.2.2.2.2)

def cyc9Neg (x : Cyc9) : Cyc9 :=
  (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2.1, -x.2.2.2.2.1, -x.2.2.2.2.2)

def cyc9Sub (x y : Cyc9) : Cyc9 := cyc9Add x (cyc9Neg y)

def cyc9Scale (c : ℤ) (x : Cyc9) : Cyc9 :=
  (c * x.1, c * x.2.1, c * x.2.2.1, c * x.2.2.2.1, c * x.2.2.2.2.1, c * x.2.2.2.2.2)

/-- Exact multiplication in `ℤ[ζ_9]` reduced via `ζ^6 = -ζ^3 - 1`, `ζ^7 = -ζ^4 - ζ`,
`ζ^8 = -ζ^5 - ζ^2`, `ζ^9 = 1`, `ζ^10 = ζ`. -/
def cyc9Mul (x y : Cyc9) : Cyc9 :=
  let (a0, a1, a2, a3, a4, a5) := x
  let (b0, b1, b2, b3, b4, b5) := y
  let c0 := a0 * b0 + a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1
  let c1 := a0 * b1 + a1 * b0 + a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2
  let c2 := a0 * b2 + a1 * b1 + a2 * b0 + a3 * b5 + a4 * b4 + a5 * b3
  let c3 := a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * b5 + a5 * b4
  let c4 := a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 + a5 * b5
  let c5 := a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0
  let c6 := a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1
  let c7 := a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2
  let c8 := a3 * b5 + a4 * b4 + a5 * b3
  let c9 := a4 * b5 + a5 * b4
  let c10 := a5 * b5
  let d0 := a0 * b0 - c6 + c9
  let d1 := a0 * b1 + a1 * b0 - c7 + c10
  let d2 := a0 * b2 + a1 * b1 + a2 * b0 - c8
  let d3 := a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 - c6
  let d4 := a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 - c7
  let d5 := a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0 - c8
  let _ := (c0, c1, c2, c3, c4, c5)
  (d0, d1, d2, d3, d4, d5)

def cyc9Pow (x : Cyc9) : ℕ → Cyc9
  | 0 => cyc9One
  | n + 1 => cyc9Mul (cyc9Pow x n) x

theorem cyc9Add_comm (x y : Cyc9) : cyc9Add x y = cyc9Add y x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  dsimp [cyc9Add]; ext <;> ring

theorem cyc9Add_assoc (x y z : Cyc9) :
    cyc9Add (cyc9Add x y) z = cyc9Add x (cyc9Add y z) := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  rcases z with ⟨c0, c1, c2, c3, c4, c5⟩
  dsimp [cyc9Add]; ext <;> ring

theorem cyc9Add_zero_right (x : Cyc9) : cyc9Add x cyc9Zero = x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  dsimp [cyc9Add, cyc9Zero]; ext <;> ring

theorem cyc9Add_neg_self (x : Cyc9) : cyc9Add x (cyc9Neg x) = cyc9Zero := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  dsimp [cyc9Add, cyc9Neg, cyc9Zero]; ext <;> ring

theorem cyc9Mul_comm (x y : Cyc9) : cyc9Mul x y = cyc9Mul y x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  dsimp [cyc9Mul]; ext <;> ring

theorem cyc9Mul_assoc (x y z : Cyc9) :
    cyc9Mul (cyc9Mul x y) z = cyc9Mul x (cyc9Mul y z) := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  rcases z with ⟨c0, c1, c2, c3, c4, c5⟩
  dsimp [cyc9Mul]; ext <;> ring

theorem cyc9Mul_one_left (x : Cyc9) : cyc9Mul cyc9One x = x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  dsimp [cyc9Mul, cyc9One]; ext <;> ring

theorem cyc9Mul_one_right (x : Cyc9) : cyc9Mul x cyc9One = x := by
  rw [cyc9Mul_comm, cyc9Mul_one_left]

theorem cyc9Mul_zero_left (x : Cyc9) : cyc9Mul cyc9Zero x = cyc9Zero := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  dsimp [cyc9Mul, cyc9Zero]; ext <;> ring

theorem cyc9Mul_zero_right (x : Cyc9) : cyc9Mul x cyc9Zero = cyc9Zero := by
  rw [cyc9Mul_comm, cyc9Mul_zero_left]

theorem cyc9Mul_add (x y z : Cyc9) :
    cyc9Mul x (cyc9Add y z) = cyc9Add (cyc9Mul x y) (cyc9Mul x z) := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  rcases z with ⟨c0, c1, c2, c3, c4, c5⟩
  dsimp [cyc9Mul, cyc9Add]; ext <;> ring

theorem cyc9Add_mul (x y z : Cyc9) :
    cyc9Mul (cyc9Add x y) z = cyc9Add (cyc9Mul x z) (cyc9Mul y z) := by
  rw [cyc9Mul_comm, cyc9Mul_add, cyc9Mul_comm x z, cyc9Mul_comm y z]

theorem cyc9Mul_sub (x y z : Cyc9) :
    cyc9Mul x (cyc9Sub y z) = cyc9Sub (cyc9Mul x y) (cyc9Mul x z) := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  rcases z with ⟨c0, c1, c2, c3, c4, c5⟩
  dsimp [cyc9Mul, cyc9Sub, cyc9Add, cyc9Neg]; ext <;> ring

theorem cyc9Mul_scale_left (c : ℤ) (x y : Cyc9) :
    cyc9Mul (cyc9Scale c x) y = cyc9Scale c (cyc9Mul x y) := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  dsimp [cyc9Mul, cyc9Scale]; ext <;> ring

theorem cyc9Pow_add (x : Cyc9) (m n : ℕ) :
    cyc9Pow x (m + n) = cyc9Mul (cyc9Pow x m) (cyc9Pow x n) := by
  induction n with
  | zero => simp [cyc9Pow, cyc9Mul_one_right]
  | succ n ih =>
    rw [← Nat.add_assoc, cyc9Pow, ih, cyc9Pow, cyc9Mul_assoc]

theorem cyc9_cyclotomic_relations :
    cyc9Add (cyc9Add (cyc9Pow cyc9Zeta 6) (cyc9Pow cyc9Zeta 3)) cyc9One = cyc9Zero ∧
    cyc9Pow cyc9Zeta 9 = cyc9One ∧
    cyc9Add (cyc9Add (cyc9Pow cyc9Omega 2) cyc9Omega) cyc9One = cyc9Zero ∧
    cyc9Add (cyc9Sub (cyc9Pow cyc9Eta 3) (cyc9Scale 3 cyc9Eta)) cyc9One = cyc9Zero := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Cyclic Galois generator `σ_2 : ζ_9 ↦ ζ_9^2` (`Gal(ℚ(ζ_9)/ℚ) ≅ ℤ/6ℤ`). -/
def cyc9Sigma2 (x : Cyc9) : Cyc9 :=
  (x.1 - x.2.2.2.1, x.2.2.2.2.2, x.2.1 - x.2.2.2.2.1, -x.2.2.2.1, x.2.2.1, -x.2.2.2.2.1)

def cyc9Sigma4 (x : Cyc9) : Cyc9 := cyc9Sigma2 (cyc9Sigma2 x)
def cyc9Sigma8 (x : Cyc9) : Cyc9 := cyc9Sigma2 (cyc9Sigma4 x)
def cyc9Sigma7 (x : Cyc9) : Cyc9 := cyc9Sigma2 (cyc9Sigma8 x)
def cyc9Sigma5 (x : Cyc9) : Cyc9 := cyc9Sigma2 (cyc9Sigma7 x)

theorem cyc9Sigma2_add (x y : Cyc9) :
    cyc9Sigma2 (cyc9Add x y) = cyc9Add (cyc9Sigma2 x) (cyc9Sigma2 y) := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  dsimp [cyc9Sigma2, cyc9Add]; ext <;> ring

theorem cyc9Sigma2_mul (x y : Cyc9) :
    cyc9Sigma2 (cyc9Mul x y) = cyc9Mul (cyc9Sigma2 x) (cyc9Sigma2 y) := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  dsimp [cyc9Sigma2, cyc9Mul]; ext <;> ring

theorem cyc9Sigma4_mul (x y : Cyc9) :
    cyc9Sigma4 (cyc9Mul x y) = cyc9Mul (cyc9Sigma4 x) (cyc9Sigma4 y) := by
  dsimp [cyc9Sigma4]; rw [cyc9Sigma2_mul, cyc9Sigma2_mul]

theorem cyc9Sigma8_mul (x y : Cyc9) :
    cyc9Sigma8 (cyc9Mul x y) = cyc9Mul (cyc9Sigma8 x) (cyc9Sigma8 y) := by
  dsimp [cyc9Sigma8]; rw [cyc9Sigma4_mul, cyc9Sigma2_mul]

theorem cyc9Sigma7_mul (x y : Cyc9) :
    cyc9Sigma7 (cyc9Mul x y) = cyc9Mul (cyc9Sigma7 x) (cyc9Sigma7 y) := by
  dsimp [cyc9Sigma7]; rw [cyc9Sigma8_mul, cyc9Sigma2_mul]

/-- Eisenstein quadratic subring embedding `u + v ω ↦ (u, 0, 0, v, 0, 0)` (`ω = ζ_9^3`). -/
def eisenToCyc9 (z : ℤ × ℤ) : Cyc9 := (z.1, 0, 0, z.2, 0, 0)

/-- Totally real cubic subring embedding `a + b η + c η^2` (`η = ζ_9 + ζ_9⁻¹`). -/
def realCubic9ToCyc9 (t : ℤ × ℤ × ℤ) : Cyc9 :=
  cyc9Add (t.1, 0, 0, 0, 0, 0)
    (cyc9Add (cyc9Scale t.2.1 cyc9Eta) (cyc9Scale t.2.2 (cyc9Pow cyc9Eta 2)))

theorem cyc9Sigma_cyclic_order6 (x : Cyc9) (z : ℤ × ℤ) (t : ℤ × ℤ × ℤ) :
    cyc9Sigma2 cyc9Zeta = cyc9Pow cyc9Zeta 2 ∧
    cyc9Sigma4 cyc9Zeta = cyc9Pow cyc9Zeta 4 ∧
    cyc9Sigma8 cyc9Zeta = cyc9Pow cyc9Zeta 8 ∧
    cyc9Sigma2 (cyc9Sigma5 x) = x ∧
    cyc9Sigma4 (eisenToCyc9 z) = eisenToCyc9 z ∧
    cyc9Sigma8 (realCubic9ToCyc9 t) = realCubic9ToCyc9 t := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
    dsimp [cyc9Sigma5, cyc9Sigma7, cyc9Sigma8, cyc9Sigma4, cyc9Sigma2]; ext <;> ring
  · rcases z with ⟨u, v⟩
    dsimp [eisenToCyc9, cyc9Sigma4, cyc9Sigma2]; ext <;> ring
  · rcases t with ⟨a, b, c⟩
    dsimp [realCubic9ToCyc9, cyc9Sigma8, cyc9Sigma4, cyc9Sigma2, cyc9Add, cyc9Scale, cyc9Eta,
      cyc9Pow, cyc9Mul, cyc9One]
    ext <;> ring

theorem eisenToCyc9_hom (z w : ℤ × ℤ) :
    Function.Injective eisenToCyc9 ∧
    eisenToCyc9 (z.1 + w.1, z.2 + w.2) = cyc9Add (eisenToCyc9 z) (eisenToCyc9 w) ∧
    eisenToCyc9 (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1 - z.2 * w.2) =
      cyc9Mul (eisenToCyc9 z) (eisenToCyc9 w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    dsimp [eisenToCyc9] at hab
    exact Prod.ext (congrArg (fun p : Cyc9 => p.1) hab) (congrArg (fun p : Cyc9 => p.2.2.2.1) hab)
  · rcases z with ⟨u1, v1⟩; rcases w with ⟨u2, v2⟩; rfl
  · rcases z with ⟨u1, v1⟩; rcases w with ⟨u2, v2⟩
    dsimp [eisenToCyc9, cyc9Mul]; ext <;> ring

/-- Relative norm `N_{ℚ(ζ_9)/ℚ(ω)}(x) = x · σ_4(x) · σ_7(x) ∈ ℤ[ω]` represented as `(u, v)`. -/
def cyc9RelEisen (x : Cyc9) : ℤ × ℤ :=
  let p := cyc9Mul x (cyc9Mul (cyc9Sigma4 x) (cyc9Sigma7 x))
  (p.1, p.2.2.2.1)

theorem cyc9RelEisen_exact (x : Cyc9) :
    cyc9Mul x (cyc9Mul (cyc9Sigma4 x) (cyc9Sigma7 x)) = eisenToCyc9 (cyc9RelEisen x) := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  dsimp [cyc9RelEisen, eisenToCyc9, cyc9Sigma7, cyc9Sigma8, cyc9Sigma4, cyc9Sigma2, cyc9Mul]
  ext <;> ring

theorem cyc9RelEisen_mul (x y : Cyc9) :
    cyc9RelEisen (cyc9Mul x y) =
      ((cyc9RelEisen x).1 * (cyc9RelEisen y).1 - (cyc9RelEisen x).2 * (cyc9RelEisen y).2,
       (cyc9RelEisen x).1 * (cyc9RelEisen y).2 + (cyc9RelEisen x).2 * (cyc9RelEisen y).1 -
         (cyc9RelEisen x).2 * (cyc9RelEisen y).2) := by
  apply (eisenToCyc9_hom (0, 0) (0, 0)).1
  rw [← cyc9RelEisen_exact, (eisenToCyc9_hom (cyc9RelEisen x) (cyc9RelEisen y)).2.2]
  rw [← cyc9RelEisen_exact x, ← cyc9RelEisen_exact y, cyc9Sigma4_mul, cyc9Sigma7_mul]
  have hc : ∀ a b c d : Cyc9,
      cyc9Mul (cyc9Mul a b) (cyc9Mul c d) = cyc9Mul (cyc9Mul a c) (cyc9Mul b d) := by
    intro a b c d
    rw [cyc9Mul_assoc, ← cyc9Mul_assoc b c d, cyc9Mul_comm b c, cyc9Mul_assoc c b d,
      ← cyc9Mul_assoc]
  rw [hc (cyc9Sigma4 x) (cyc9Sigma4 y) (cyc9Sigma7 x) (cyc9Sigma7 y)]
  rw [hc x y (cyc9Mul (cyc9Sigma4 x) (cyc9Sigma7 x)) (cyc9Mul (cyc9Sigma4 y) (cyc9Sigma7 y))]

/-- Exact field norm `N_{ℚ(ζ_9)/ℚ}(x) = u^2 - uv + v^2 ≥ 0`. -/
def cyc9Norm (x : Cyc9) : ℤ :=
  let (u, v) := cyc9RelEisen x
  u * u - u * v + v * v

theorem cyc9Norm_nonneg (x : Cyc9) : 0 ≤ cyc9Norm x := by
  dsimp [cyc9Norm]; nlinarith [sq_nonneg ((cyc9RelEisen x).1 * 2 - (cyc9RelEisen x).2),
    sq_nonneg (cyc9RelEisen x).2]

theorem cyc9Norm_mul (x y : Cyc9) : cyc9Norm (cyc9Mul x y) = cyc9Norm x * cyc9Norm y := by
  dsimp [cyc9Norm]; rw [cyc9RelEisen_mul]; dsimp only; ring

theorem cyc9Norm_pow (x : Cyc9) (n : ℕ) : cyc9Norm (cyc9Pow x n) = (cyc9Norm x) ^ n := by
  induction n with
  | zero => simp [cyc9Pow]; decide
  | succ n ih => rw [cyc9Pow, cyc9Norm_mul, ih, pow_succ]

theorem cyc9Norm_sigma2 (x : Cyc9) : cyc9Norm (cyc9Sigma2 x) = cyc9Norm x := by
  have heq : cyc9RelEisen (cyc9Sigma2 x) =
      ((cyc9RelEisen x).1 - (cyc9RelEisen x).2, -(cyc9RelEisen x).2) := by
    have hmul : cyc9Mul (cyc9Sigma2 x)
        (cyc9Mul (cyc9Sigma4 (cyc9Sigma2 x)) (cyc9Sigma7 (cyc9Sigma2 x))) =
        eisenToCyc9 ((cyc9RelEisen x).1 - (cyc9RelEisen x).2, -(cyc9RelEisen x).2) := by
      have hcyc : cyc9Mul (cyc9Sigma2 x)
          (cyc9Mul (cyc9Sigma4 (cyc9Sigma2 x)) (cyc9Sigma7 (cyc9Sigma2 x))) =
          cyc9Sigma2 (cyc9Mul x (cyc9Mul (cyc9Sigma4 x) (cyc9Sigma7 x))) := by
        have hs4 : cyc9Sigma4 (cyc9Sigma2 x) = cyc9Sigma2 (cyc9Sigma4 x) := rfl
        have hs7 : cyc9Sigma7 (cyc9Sigma2 x) = cyc9Sigma2 (cyc9Sigma7 x) := rfl
        rw [hs4, hs7, ← cyc9Sigma2_mul, ← cyc9Sigma2_mul]
      rw [hcyc, cyc9RelEisen_exact]
      simp [cyc9Sigma2, eisenToCyc9]
    have h1 := cyc9RelEisen_exact (cyc9Sigma2 x)
    rw [hmul] at h1
    exact ((eisenToCyc9_hom (0, 0) (0, 0)).1 h1).symm
  dsimp [cyc9Norm]; rw [heq]; dsimp only; ring

/-- Reduced positive-definite trace quadratic form `cyc9A x = cyc9TrPos x / 6`,
orthogonally decomposing into three Eisenstein norm blocks. -/
def cyc9A (x : Cyc9) : ℤ :=
  (x.1 * x.1 - x.1 * x.2.2.2.1 + x.2.2.2.1 * x.2.2.2.1) +
  (x.2.1 * x.2.1 - x.2.1 * x.2.2.2.2.1 + x.2.2.2.2.1 * x.2.2.2.2.1) +
  (x.2.2.1 * x.2.2.1 - x.2.2.1 * x.2.2.2.2.2 + x.2.2.2.2.2 * x.2.2.2.2.2)

def cyc9TrPos (x : Cyc9) : ℤ := 6 * cyc9A x

def cyc9Bilin2 (x y : Cyc9) : ℤ := cyc9A (cyc9Add x y) - cyc9A x - cyc9A y

theorem cyc9TrPos_eq_trace_conj (x : Cyc9) :
    let p := cyc9Mul x (cyc9Sigma8 x)
    cyc9TrPos x = 6 * p.1 - 3 * p.2.2.2.1 := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  dsimp [cyc9TrPos, cyc9A, cyc9Sigma8, cyc9Sigma4, cyc9Sigma2, cyc9Mul]; ring

theorem cyc9A_nonneg (x : Cyc9) : 0 ≤ cyc9A x := by
  dsimp [cyc9A]; nlinarith [sq_nonneg (2 * x.1 - x.2.2.2.1), sq_nonneg x.2.2.2.1,
    sq_nonneg (2 * x.2.1 - x.2.2.2.2.1), sq_nonneg x.2.2.2.2.1,
    sq_nonneg (2 * x.2.2.1 - x.2.2.2.2.2), sq_nonneg x.2.2.2.2.2]

theorem cyc9A_eq_zero_iff (x : Cyc9) : cyc9A x = 0 ↔ x = cyc9Zero := by
  constructor
  · intro h
    dsimp [cyc9A] at h
    have h4 : 4 * (x.1 * x.1 - x.1 * x.2.2.2.1 + x.2.2.2.1 * x.2.2.2.1) +
        4 * (x.2.1 * x.2.1 - x.2.1 * x.2.2.2.2.1 + x.2.2.2.2.1 * x.2.2.2.2.1) +
        4 * (x.2.2.1 * x.2.2.1 - x.2.2.1 * x.2.2.2.2.2 + x.2.2.2.2.2 * x.2.2.2.2.2) =
        ((2 * x.1 - x.2.2.2.1) ^ 2 + 3 * x.2.2.2.1 ^ 2) +
        ((2 * x.2.1 - x.2.2.2.2.1) ^ 2 + 3 * x.2.2.2.2.1 ^ 2) +
        ((2 * x.2.2.1 - x.2.2.2.2.2) ^ 2 + 3 * x.2.2.2.2.2 ^ 2) := by ring
    have ha3 : x.2.2.2.1 = 0 := by nlinarith
    have ha0 : x.1 = 0 := by nlinarith
    have ha4 : x.2.2.2.2.1 = 0 := by nlinarith
    have ha1 : x.2.1 = 0 := by nlinarith
    have ha5 : x.2.2.2.2.2 = 0 := by nlinarith
    have ha2 : x.2.2.1 = 0 := by nlinarith
    rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
    dsimp only at ha0 ha1 ha2 ha3 ha4 ha5
    subst ha0; subst ha1; subst ha2; subst ha3; subst ha4; subst ha5; rfl
  · rintro rfl; decide

theorem cyc9A_sigma2 (x : Cyc9) : cyc9A (cyc9Sigma2 x) = cyc9A x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  dsimp [cyc9A, cyc9Sigma2]; ring

theorem cyc9A_mul_torsion (x : Cyc9) :
    cyc9A (cyc9Neg x) = cyc9A x ∧ cyc9A (cyc9Mul cyc9Zeta x) = cyc9A x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  dsimp [cyc9A, cyc9Neg, cyc9Mul, cyc9Zeta]; constructor <;> ring

theorem cyc9A_scale (c : ℤ) (x : Cyc9) : cyc9A (cyc9Scale c x) = c * c * cyc9A x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  dsimp [cyc9A, cyc9Scale]; ring

theorem cyc9Bilin2_sq_le (x y : Cyc9) : cyc9Bilin2 x y ^ 2 ≤ 4 * cyc9A x * cyc9A y := by
  have hdisc : ∀ t : ℤ, 0 ≤ t * t * cyc9A x + t * cyc9Bilin2 x y + cyc9A y := by
    intro t
    have hid : t * t * cyc9A x + t * cyc9Bilin2 x y + cyc9A y =
        cyc9A (cyc9Add (cyc9Scale t x) y) := by
      rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
      dsimp [cyc9Bilin2, cyc9A, cyc9Add, cyc9Scale]; ring
    rw [hid]; exact cyc9A_nonneg _
  have h1 := hdisc (cyc9Bilin2 x y)
  have h2 := hdisc (-(2 * cyc9A y))
  by_cases hx : cyc9A x = 0
  · have hx0 : x = cyc9Zero := (cyc9A_eq_zero_iff x).mp hx
    have hb : cyc9Bilin2 x y = 0 := by
      rw [hx0]; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
      dsimp [cyc9Bilin2, cyc9A, cyc9Add, cyc9Zero]; ring
    rw [hb, hx]; norm_num
  · have hqp := hdisc 1
    have hval := cyc9A_nonneg (cyc9Add (cyc9Scale (cyc9Bilin2 x y) x) (cyc9Scale (-(2 * cyc9A x)) y))
    have hid2 : cyc9A (cyc9Add (cyc9Scale (cyc9Bilin2 x y) x) (cyc9Scale (-(2 * cyc9A x)) y)) =
        cyc9A x * (4 * cyc9A x * cyc9A y - cyc9Bilin2 x y ^ 2) := by
      rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
      dsimp [cyc9Bilin2, cyc9A, cyc9Add, cyc9Scale]; ring
    rw [hid2] at hval
    have hx_pos : 0 < cyc9A x := lt_of_le_of_ne (cyc9A_nonneg x) (Ne.symm hx)
    nlinarith

theorem cyc9A_coord_bounds (x : Cyc9) :
    3 * x.1 ^ 2 ≤ 4 * cyc9A x ∧ 3 * x.2.1 ^ 2 ≤ 4 * cyc9A x ∧
    3 * x.2.2.1 ^ 2 ≤ 4 * cyc9A x ∧ 3 * x.2.2.2.1 ^ 2 ≤ 4 * cyc9A x ∧
    3 * x.2.2.2.2.1 ^ 2 ≤ 4 * cyc9A x ∧ 3 * x.2.2.2.2.2 ^ 2 ≤ 4 * cyc9A x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  dsimp [cyc9A]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [
    sq_nonneg (2 * a0 - a3), sq_nonneg (2 * a3 - a0),
    sq_nonneg (2 * a1 - a4), sq_nonneg (2 * a4 - a1),
    sq_nonneg (2 * a2 - a5), sq_nonneg (2 * a5 - a2)]

theorem cyc9A_mul_onePlusZeta_bound (x : Cyc9) :
    3 * cyc9A (cyc9Mul cyc9OnePlusZeta x) ≤ 11 * cyc9A x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  have hsos :
      37871680 * (11 * cyc9A (a0, a1, a2, a3, a4, a5) -
        3 * cyc9A (cyc9Mul cyc9OnePlusZeta (a0, a1, a2, a3, a4, a5))) =
      1893584 * (10 * a0 - 6 * a1 + 3 * a2 - 5 * a3 + 3 * a4 + 3 * a5) ^ 2 +
      118349 * (32 * a1 - 21 * a2 - 16 * a4 + 24 * a5) ^ 2 +
      2915 * (203 * a2 - 144 * a3 - 88 * a5) ^ 2 +
      240 * (583 * a3 - 609 * a4 + 345 * a5) ^ 2 +
      51765 * (32 * a4 - 21 * a5) ^ 2 +
      30178995 * a5 ^ 2 := by
    dsimp [cyc9A, cyc9Mul, cyc9OnePlusZeta]; ring
  nlinarith [sq_nonneg (10 * a0 - 6 * a1 + 3 * a2 - 5 * a3 + 3 * a4 + 3 * a5),
    sq_nonneg (32 * a1 - 21 * a2 - 16 * a4 + 24 * a5),
    sq_nonneg (203 * a2 - 144 * a3 - 88 * a5),
    sq_nonneg (583 * a3 - 609 * a4 + 345 * a5),
    sq_nonneg (32 * a4 - 21 * a5),
    sq_nonneg a5]

theorem cyc9A_drop_of_bounds {q y s x : Cyc9}
    {d_den m_num m_den R : ℤ}
    (hq : d_den * cyc9A q ≤ cyc9A (cyc9Add y s))
    (hm : m_den * cyc9A y ≤ m_num * cyc9A x)
    (hs : cyc9A s ≤ R)
    (hd_pos : 0 < d_den) (hm_pos : 0 < m_den) (hm_nn : 0 ≤ m_num)
    (_hr_nn : 0 ≤ R) (hx_nn : 0 ≤ cyc9A x)
    (hnonneg : m_den * R ≤ (d_den * m_den - m_num) * cyc9A x)
    (hquad : 4 * m_num * m_den * R * cyc9A x <
      ((d_den * m_den - m_num) * cyc9A x - m_den * R) ^ 2) :
    cyc9A q < cyc9A x := by
  have hcs := cyc9Bilin2_sq_le y s
  have hy_nn := cyc9A_nonneg y
  have hs_nn := cyc9A_nonneg s
  have hcs_m : (m_den * cyc9Bilin2 y s) ^ 2 ≤ 4 * m_num * m_den * R * cyc9A x := by
    have h1 : (m_den * cyc9Bilin2 y s) ^ 2 = m_den ^ 2 * cyc9Bilin2 y s ^ 2 := by ring
    have h2 : m_den ^ 2 * cyc9Bilin2 y s ^ 2 ≤ 4 * (m_den * cyc9A y) * (m_den * cyc9A s) := by
      nlinarith [sq_nonneg m_den]
    have hms := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ m_den)
    have hpd := mul_le_mul hm hms (mul_nonneg (by positivity) hs_nn) (mul_nonneg hm_nn hx_nn)
    linarith
  have hlin_b : m_den * cyc9Bilin2 y s < (d_den * m_den - m_num) * cyc9A x - m_den * R := by
    by_contra hnot
    have hge : (d_den * m_den - m_num) * cyc9A x - m_den * R ≤ m_den * cyc9Bilin2 y s := by
      linarith
    have hnon : 0 ≤ (d_den * m_den - m_num) * cyc9A x - m_den * R := by linarith
    have hsq : ((d_den * m_den - m_num) * cyc9A x - m_den * R) ^ 2 ≤
        (m_den * cyc9Bilin2 y s) ^ 2 := by nlinarith
    linarith
  have hsum : cyc9A (cyc9Add y s) = cyc9A y + cyc9Bilin2 y s + cyc9A s := by
    dsimp [cyc9Bilin2]; ring
  have hm_sum : m_den * cyc9A (cyc9Add y s) < d_den * m_den * cyc9A x := by
    rw [hsum]
    have h4 : m_den * (cyc9A y + cyc9Bilin2 y s + cyc9A s) =
        m_den * cyc9A y + m_den * cyc9Bilin2 y s + m_den * cyc9A s := by ring
    nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ m_den)]
  have hm1 := mul_le_mul_of_nonneg_left hq (le_of_lt hm_pos)
  have hlt : d_den * m_den * cyc9A q < d_den * m_den * cyc9A x := by linarith
  have hdm : 0 < d_den * m_den := mul_pos hd_pos hm_pos
  nlinarith

/-! ### Ideal Splitting (`(2)` Inert, `(3) = π_9^6` Ramified), `18` Torsion Units & Infinite Unit Blowup -/

private theorem f2_64_even_norm_check :
    checkNatLt 64 (fun mask =>
      if mask = 0 then true
      else
        let x : Cyc9 :=
          ((mask % 2 : ℕ), ((mask / 2) % 2 : ℕ), ((mask / 4) % 2 : ℕ),
           ((mask / 8) % 2 : ℕ), ((mask / 16) % 2 : ℕ), ((mask / 32) % 2 : ℕ))
        decide (cyc9Norm x % 2 = 1)) = true := by
  decide

private theorem cyc9Norm_mod2_depends_only (x y : Cyc9)
    (h0 : x.1 % 2 = y.1 % 2) (h1 : x.2.1 % 2 = y.2.1 % 2)
    (h2 : x.2.2.1 % 2 = y.2.2.1 % 2) (h3 : x.2.2.2.1 % 2 = y.2.2.2.1 % 2)
    (h4 : x.2.2.2.2.1 % 2 = y.2.2.2.2.1 % 2) (h5 : x.2.2.2.2.2 % 2 = y.2.2.2.2.2 % 2) :
    cyc9Norm x % 2 = cyc9Norm y % 2 := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  dsimp only at h0 h1 h2 h3 h4 h5
  obtain ⟨q0, hq0⟩ : ∃ q, a0 - b0 = 2 * q := ⟨(a0 - b0) / 2, by omega⟩
  obtain ⟨q1, hq1⟩ : ∃ q, a1 - b1 = 2 * q := ⟨(a1 - b1) / 2, by omega⟩
  obtain ⟨q2, hq2⟩ : ∃ q, a2 - b2 = 2 * q := ⟨(a2 - b2) / 2, by omega⟩
  obtain ⟨q3, hq3⟩ : ∃ q, a3 - b3 = 2 * q := ⟨(a3 - b3) / 2, by omega⟩
  obtain ⟨q4, hq4⟩ : ∃ q, a4 - b4 = 2 * q := ⟨(a4 - b4) / 2, by omega⟩
  obtain ⟨q5, hq5⟩ : ∃ q, a5 - b5 = 2 * q := ⟨(a5 - b5) / 2, by omega⟩
  let q : Cyc9 := (q0, q1, q2, q3, q4, q5)
  have hx : (a0, a1, a2, a3, a4, a5) = cyc9Add (b0, b1, b2, b3, b4, b5) (cyc9Scale 2 q) := by
    dsimp [q, cyc9Add, cyc9Scale]
    simp only [Prod.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  rw [hx]
  have hmul2 : ∀ u v a b : Cyc9,
      ∃ w : Cyc9, cyc9Mul (cyc9Add u (cyc9Scale 2 a)) (cyc9Add v (cyc9Scale 2 b)) =
        cyc9Add (cyc9Mul u v) (cyc9Scale 2 w) := by
    intro u v a b
    refine ⟨cyc9Add (cyc9Add (cyc9Mul u b) (cyc9Mul a v)) (cyc9Scale 2 (cyc9Mul a b)), ?_⟩
    rcases u with ⟨u0, u1, u2, u3, u4, u5⟩; rcases v with ⟨v0, v1, v2, v3, v4, v5⟩
    rcases a with ⟨c0, c1, c2, c3, c4, c5⟩; rcases b with ⟨d0, d1, d2, d3, d4, d5⟩
    dsimp [cyc9Mul, cyc9Add, cyc9Scale]; simp only [Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  have hsig4 : cyc9Sigma4 (cyc9Add (b0, b1, b2, b3, b4, b5) (cyc9Scale 2 q)) =
      cyc9Add (cyc9Sigma4 (b0, b1, b2, b3, b4, b5)) (cyc9Scale 2 (cyc9Sigma4 q)) := by
    dsimp [cyc9Sigma4, cyc9Sigma2, cyc9Add, cyc9Scale]; simp only [Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  have hsig7 : cyc9Sigma7 (cyc9Add (b0, b1, b2, b3, b4, b5) (cyc9Scale 2 q)) =
      cyc9Add (cyc9Sigma7 (b0, b1, b2, b3, b4, b5)) (cyc9Scale 2 (cyc9Sigma7 q)) := by
    dsimp [cyc9Sigma7, cyc9Sigma8, cyc9Sigma4, cyc9Sigma2, cyc9Add, cyc9Scale]
    simp only [Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  obtain ⟨w1, hw1⟩ := hmul2 (cyc9Sigma4 (b0, b1, b2, b3, b4, b5))
    (cyc9Sigma7 (b0, b1, b2, b3, b4, b5)) (cyc9Sigma4 q) (cyc9Sigma7 q)
  obtain ⟨w2, hw2⟩ := hmul2 (b0, b1, b2, b3, b4, b5)
    (cyc9Mul (cyc9Sigma4 (b0, b1, b2, b3, b4, b5)) (cyc9Sigma7 (b0, b1, b2, b3, b4, b5))) q w1
  rcases w2 with ⟨k0, k1, k2, k3, k4, k5⟩
  set u : ℤ := (cyc9RelEisen (b0, b1, b2, b3, b4, b5)).1
  set v : ℤ := (cyc9RelEisen (b0, b1, b2, b3, b4, b5)).2
  have hrel : cyc9RelEisen (cyc9Add (b0, b1, b2, b3, b4, b5) (cyc9Scale 2 q)) =
      (u + 2 * k0, v + 2 * k3) := by
    dsimp [u, v, cyc9RelEisen]
    rw [hsig4, hsig7, hw1, hw2]
    simp only [cyc9Add, cyc9Scale]
  dsimp [cyc9Norm]
  rw [hrel]
  dsimp only
  change ((u + 2 * k0) * (u + 2 * k0) - (u + 2 * k0) * (v + 2 * k3) +
      (v + 2 * k3) * (v + 2 * k3)) % 2 =
      (u * u - u * v + v * v) % 2
  have hev : (u + 2 * k0) * (u + 2 * k0) - (u + 2 * k0) * (v + 2 * k3) +
      (v + 2 * k3) * (v + 2 * k3) - (u * u - u * v + v * v) =
      2 * (2 * k0 * u + 2 * k0 ^ 2 - k0 * v - u * k3 -
        2 * k0 * k3 + 2 * k3 * v + 2 * k3 ^ 2) := by
    ring
  omega

theorem cyc9_two_inert (x : Cyc9) :
    (2 ∣ cyc9Norm x ↔ 64 ∣ cyc9Norm x) ∧
    (2 ∣ cyc9Norm x ↔ (2 ∣ x.1 ∧ 2 ∣ x.2.1 ∧ 2 ∣ x.2.2.1 ∧
      2 ∣ x.2.2.2.1 ∧ 2 ∣ x.2.2.2.2.1 ∧ 2 ∣ x.2.2.2.2.2)) := by
  have hiff : 2 ∣ cyc9Norm x ↔ (2 ∣ x.1 ∧ 2 ∣ x.2.1 ∧ 2 ∣ x.2.2.1 ∧
      2 ∣ x.2.2.2.1 ∧ 2 ∣ x.2.2.2.2.1 ∧ 2 ∣ x.2.2.2.2.2) := by
    let r0 := (x.1 % 2).natAbs
    let r1 := (x.2.1 % 2).natAbs
    let r2 := (x.2.2.1 % 2).natAbs
    let r3 := (x.2.2.2.1 % 2).natAbs
    let r4 := (x.2.2.2.2.1 % 2).natAbs
    let r5 := (x.2.2.2.2.2 % 2).natAbs
    let mask := r0 + 2 * r1 + 4 * r2 + 8 * r3 + 16 * r4 + 32 * r5
    have hlt : mask < 64 := by dsimp [mask, r0, r1, r2, r3, r4, r5]; omega
    let y : Cyc9 :=
      ((mask % 2 : ℕ), ((mask / 2) % 2 : ℕ), ((mask / 4) % 2 : ℕ),
       ((mask / 8) % 2 : ℕ), ((mask / 16) % 2 : ℕ), ((mask / 32) % 2 : ℕ))
    have hmod : cyc9Norm x % 2 = cyc9Norm y % 2 := by
      apply cyc9Norm_mod2_depends_only
      all_goals dsimp [y, mask, r0, r1, r2, r3, r4, r5]; omega
    constructor
    · intro h2
      by_cases hm0 : mask = 0
      · have hzero : r0 = 0 ∧ r1 = 0 ∧ r2 = 0 ∧ r3 = 0 ∧ r4 = 0 ∧ r5 = 0 := by
          dsimp [mask] at hm0; omega
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact Int.dvd_of_emod_eq_zero (by omega)
      · have hchk := checkNatLt_sound f2_64_even_norm_check mask hlt
        dsimp only at hchk
        split_ifs at hchk
        simp only [decide_eq_true_eq] at hchk
        have h2m : cyc9Norm x % 2 = 0 := Int.emod_eq_zero_of_dvd h2
        have hyn : cyc9Norm y % 2 = 1 := hchk
        omega
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩
      have hm0 : mask = 0 := by dsimp [mask, r0, r1, r2, r3, r4, r5]; omega
      have hy0 : y = cyc9Zero := by dsimp [y]; rw [hm0]; decide
      have hz0 : cyc9Norm cyc9Zero = 0 := by decide
      rw [hy0, hz0] at hmod
      exact Int.dvd_of_emod_eq_zero hmod
  refine ⟨⟨fun h => ?_, fun h => Int.dvd_trans (by decide : (2 : ℤ) ∣ 64) h⟩, hiff⟩
  rcases hiff.mp h with ⟨⟨q0, h0⟩, ⟨q1, h1⟩, ⟨q2, h2⟩, ⟨q3, h3⟩, ⟨q4, h4⟩, ⟨q5, h5⟩⟩
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  dsimp only at h0 h1 h2 h3 h4 h5
  have hx : (a0, a1, a2, a3, a4, a5) = cyc9Mul (2, 0, 0, 0, 0, 0) (q0, q1, q2, q3, q4, q5) := by
    dsimp [cyc9Mul]; simp only [Prod.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  rw [hx, cyc9Norm_mul]
  have h64 : cyc9Norm (2, 0, 0, 0, 0, 0) = 64 := by decide
  rw [h64]; exact ⟨cyc9Norm (q0, q1, q2, q3, q4, q5), by ring⟩

theorem cyc9Norm_eq_zero_iff (x : Cyc9) : cyc9Norm x = 0 ↔ x = cyc9Zero := by
  constructor
  · intro hn
    by_contra hne
    have hnpos : 0 < cyc9A x :=
      lt_of_le_of_ne (cyc9A_nonneg x) (fun h => hne ((cyc9A_eq_zero_iff x).mp h.symm))
    let P : ℕ → Prop := fun n => ∀ y : Cyc9, (cyc9A y).natAbs = n → cyc9Norm y = 0 → y = cyc9Zero
    have hstrong : ∀ n : ℕ, P n := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro y hy hy_norm
        by_cases hyz : y = cyc9Zero
        · exact hyz
        · have hyA : 0 < cyc9A y :=
            lt_of_le_of_ne (cyc9A_nonneg y) (fun h => hyz ((cyc9A_eq_zero_iff y).mp h.symm))
          have h2 : 2 ∣ cyc9Norm y := by rw [hy_norm]; exact dvd_zero 2
          rcases (cyc9_two_inert y).2.mp h2 with
            ⟨⟨q0, hq0⟩, ⟨q1, hq1⟩, ⟨q2, hq2⟩, ⟨q3, hq3⟩, ⟨q4, hq4⟩, ⟨q5, hq5⟩⟩
          let q : Cyc9 := (q0, q1, q2, q3, q4, q5)
          have hyeq : y = cyc9Scale 2 q := by
            rcases y with ⟨a0, a1, a2, a3, a4, a5⟩
            dsimp [q, cyc9Scale] at *; ext <;> omega
          have h64 : 64 * cyc9Norm q = cyc9Norm y := by
            have hm : y = cyc9Mul (2, 0, 0, 0, 0, 0) q := by
              rw [hyeq]; dsimp [cyc9Scale, cyc9Mul]; ext <;> ring
            rw [hm, cyc9Norm_mul]; exact congrArg (· * cyc9Norm q) (by decide)
          have hqn : cyc9Norm q = 0 := by omega
          have hAq : 4 * cyc9A q = cyc9A y := by
            rw [hyeq, cyc9A_scale]; ring
          have hqlt : (cyc9A q).natAbs < n := by
            have := cyc9A_nonneg q; omega
          have hqz := ih _ hqlt q rfl hqn
          rw [hyeq, hqz]; decide
    exact hne (hstrong (cyc9A x).natAbs x rfl hn)
  · rintro rfl; decide

theorem cyc9Mul_left_cancel {a b c : Cyc9} (ha : a ≠ cyc9Zero)
    (h : cyc9Mul a b = cyc9Mul a c) : b = c := by
  have hsub : cyc9Mul a (cyc9Sub b c) = cyc9Zero := by
    rw [cyc9Mul_sub, h]
    rcases cyc9Mul a c with ⟨u0, u1, u2, u3, u4, u5⟩
    dsimp [cyc9Sub, cyc9Add, cyc9Neg, cyc9Zero]; ext <;> ring
  have hn : cyc9Norm (cyc9Mul a (cyc9Sub b c)) = 0 := by rw [hsub]; decide
  rw [cyc9Norm_mul, mul_eq_zero] at hn
  rcases hn with ha0 | hbc0
  · exact absurd ((cyc9Norm_eq_zero_iff a).mp ha0) ha
  · have hbc := (cyc9Norm_eq_zero_iff (cyc9Sub b c)).mp hbc0
    rcases b with ⟨b0, b1, b2, b3, b4, b5⟩; rcases c with ⟨c0, c1, c2, c3, c4, c5⟩
    simp only [cyc9Sub, cyc9Add, cyc9Neg, cyc9Zero, Prod.mk.injEq] at hbc
    rcases hbc with ⟨e0, e1, e2, e3, e4, e5⟩
    simp only [Prod.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Exact coordinate sum `a_0 + a_1 + a_2 + a_3 + a_4 + a_5`, vanishing mod `3` iff `π_9 ∣ x`. -/
def cyc9CoordSum (x : Cyc9) : ℤ :=
  x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2

/-- Exact division by `π_9 = 1 - ζ_9` when `3 ∣ cyc9CoordSum x`, using `3 / π_9 = (2,2,2,1,1,1)`. -/
def cyc9DivPi9 (x : Cyc9) : Cyc9 :=
  let p := cyc9Mul x (2, 2, 2, 1, 1, 1)
  (p.1 / 3, p.2.1 / 3, p.2.2.1 / 3, p.2.2.2.1 / 3, p.2.2.2.2.1 / 3, p.2.2.2.2.2 / 3)

theorem cyc9Pi9_mul_divPi9 {x : Cyc9} (h : cyc9CoordSum x % 3 = 0) :
    cyc9Mul cyc9Pi9 (cyc9DivPi9 x) = x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  dsimp [cyc9CoordSum] at h
  obtain ⟨s, hs⟩ : ∃ s : ℤ, a0 + a1 + a2 + a3 + a4 + a5 = 3 * s :=
    ⟨(a0 + a1 + a2 + a3 + a4 + a5) / 3, by omega⟩
  have hp : cyc9Mul (a0, a1, a2, a3, a4, a5) (2, 2, 2, 1, 1, 1) =
      (3 * (a0 - s), 3 * (a0 + a1 - s), 3 * (a0 + a1 + a2 - s),
       3 * (s - a4 - a5), 3 * (s - a5), 3 * s) := by
    dsimp [cyc9Mul]; ext <;> linarith
  have hdiv : cyc9DivPi9 (a0, a1, a2, a3, a4, a5) =
      (a0 - s, a0 + a1 - s, a0 + a1 + a2 - s, s - a4 - a5, s - a5, s) := by
    dsimp [cyc9DivPi9]
    rw [hp]
    simp only [Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0)]
  rw [hdiv]
  dsimp [cyc9Pi9, cyc9Mul]
  ext <;> linarith

private theorem cyc9Pi9_mul_coordSum_mod3 (q : Cyc9) :
    cyc9CoordSum (cyc9Mul cyc9Pi9 q) % 3 = 0 := by
  rcases q with ⟨q0, q1, q2, q3, q4, q5⟩
  dsimp [cyc9CoordSum, cyc9Mul, cyc9Pi9]
  have hid : (q0 + q5) + (-q0 + q1) + (-q1 + q2) + (-q2 + q3 - q5) + (-q3 + q4) + (-q4 + q5) =
      3 * 0 + (q5 + (q5 - q5)) + 0 := by ring
  omega

theorem cyc9_three_ramification (x : Cyc9) :
    cyc9Norm cyc9Pi9 = 3 ∧
    cyc9Norm (3, 0, 0, 0, 0, 0) = 729 ∧
    cyc9Norm (10, 11, 7, 10, 4, -4) = 1 ∧
    cyc9Mul (10, 11, 7, 10, 4, -4) (cyc9Pow cyc9Pi9 6) = (3, 0, 0, 0, 0, 0) ∧
    ((∃ q : Cyc9, x = cyc9Mul cyc9Pi9 q) ↔ cyc9CoordSum x % 3 = 0) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  constructor
  · rintro ⟨q, rfl⟩; exact cyc9Pi9_mul_coordSum_mod3 q
  · intro h; exact ⟨cyc9DivPi9 x, (cyc9Pi9_mul_divPi9 h).symm⟩

/-- All `18` torsion units `±ζ_9^k` (`0 ≤ k < 9`) in `ℤ[ζ_9]`. -/
def cyc9TorsionUnits : List Cyc9 :=
  (List.range 9).map (fun k => cyc9Pow cyc9Zeta k) ++
  (List.range 9).map (fun k => cyc9Neg (cyc9Pow cyc9Zeta k))

private theorem cyc9Torsion_nodup : cyc9TorsionUnits.Nodup := by decide

private theorem cyc9Torsion_norm_all :
    cyc9TorsionUnits.all (fun u => decide (cyc9Norm u = 1)) = true := by decide

private theorem cyc9Torsion_mul_all :
    cyc9TorsionUnits.all (fun u =>
      cyc9TorsionUnits.all (fun v => decide (cyc9Mul u v ∈ cyc9TorsionUnits))) = true := by
  decide

theorem cyc9TorsionUnits_properties :
    cyc9TorsionUnits.length = 18 ∧
    cyc9TorsionUnits.Nodup ∧
    (∀ u ∈ cyc9TorsionUnits, cyc9Norm u = 1) ∧
    (∀ u ∈ cyc9TorsionUnits, ∀ v ∈ cyc9TorsionUnits, cyc9Mul u v ∈ cyc9TorsionUnits) := by
  refine ⟨by decide, cyc9Torsion_nodup, ?_, ?_⟩
  · intro u hu
    exact decide_eq_true_eq.mp (List.all_eq_true.mp cyc9Torsion_norm_all u hu)
  · intro u hu v hv
    exact decide_eq_true_eq.mp (List.all_eq_true.mp
      (List.all_eq_true.mp cyc9Torsion_mul_all u hu) v hv)

theorem cyc9_unit_cos_bound :
    let c1 : ℝ := Real.cos (2 * Real.pi / 9)
    let s1 : ℝ := Real.sin (2 * Real.pi / 9)
    c1 ^ 2 + s1 ^ 2 = 1 ∧
    (3 / 4 : ℝ) < c1 ∧
    c1 < 1 ∧
    2 - 2 * c1 < 1 / 2 ∧
    (7 / 2 : ℝ) < 2 + 2 * c1 := by
  intro c1 s1
  have hsq : c1 ^ 2 + s1 ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * Real.pi / 9)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hhalf : (1 / 2 : ℝ) < c1 := by
    have hcos_pi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    rw [← hcos_pi3]
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
      (by linarith)
  have hcub : (2 * c1) ^ 3 - 3 * (2 * c1) + 1 = 0 := by
    have h3 := Real.cos_three_mul (2 * Real.pi / 9)
    have harg : 3 * (2 * Real.pi / 9) = 2 * Real.pi / 3 := by ring
    have h2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    rw [harg, h2pi3] at h3
    change -(1 / 2 : ℝ) = 4 * c1 ^ 3 - 3 * c1 at h3
    linarith
  have hc1_gt : (3 / 4 : ℝ) < c1 := by
    by_contra hle
    have h2le : 2 * c1 ≤ 3 / 2 := by linarith
    have h2gt : (1 : ℝ) < 2 * c1 := by linarith
    have hfac : 8 * ((2 * c1) ^ 3 - 3 * (2 * c1) + 1) =
        (2 * (2 * c1) - 3) * (4 * (2 * c1) ^ 2 + 6 * (2 * c1) - 3) - 1 := by ring
    have hpos : 0 < 4 * (2 * c1) ^ 2 + 6 * (2 * c1) - 3 := by nlinarith
    have hneg : (2 * (2 * c1) - 3) * (4 * (2 * c1) ^ 2 + 6 * (2 * c1) - 3) - 1 ≤ -1 := by
      nlinarith
    linarith
  have hc1_lt : c1 < 1 := by
    have hcos0 : Real.cos 0 = 1 := Real.cos_zero
    rw [← hcos0]
    exact Real.strictAntiOn_cos ⟨le_refl 0, by linarith⟩ ⟨by positivity, by linarith⟩
      (by positivity)
  refine ⟨hsq, hc1_gt, hc1_lt, by linarith, by linarith⟩

/-- Complex embedding `(Re, Im)` at `ζ_9 = c1 + i s1` where `c1 + i s1` is a primitive 9th root. -/
def cyc9Emb1 (c1 s1 : ℝ) (x : Cyc9) : ℝ × ℝ :=
  let c2 := c1 ^ 2 - s1 ^ 2
  let s2 := 2 * c1 * s1
  let c3 := c1 * c2 - s1 * s2
  let s3 := c1 * s2 + s1 * c2
  let c4 := c2 ^ 2 - s2 ^ 2
  let s4 := 2 * c2 * s2
  let c5 := c1 * c4 - s1 * s4
  let s5 := c1 * s4 + s1 * c4
  ((x.1 : ℝ) + x.2.1 * c1 + x.2.2.1 * c2 + x.2.2.2.1 * c3 + x.2.2.2.2.1 * c4 + x.2.2.2.2.2 * c5,
   (x.2.1 : ℝ) * s1 + x.2.2.1 * s2 + x.2.2.2.1 * s3 + x.2.2.2.2.1 * s4 + x.2.2.2.2.2 * s5)

def cpNormSq9 (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + z.2 ^ 2

theorem cpNormSq9_nonneg (z : ℝ × ℝ) : 0 ≤ cpNormSq9 z := by
  dsimp [cpNormSq9]; positivity

/-- Complex-pair multiplication `(u_1 + i u_2)(v_1 + i v_2)`. -/
def cpMul9 (u v : ℝ × ℝ) : ℝ × ℝ := (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

def cpAdd9 (u v : ℝ × ℝ) : ℝ × ℝ := (u.1 + v.1, u.2 + v.2)
def cpScale9 (c : ℝ) (u : ℝ × ℝ) : ℝ × ℝ := (c * u.1, c * u.2)
def cpPow9 (z : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n + 1 => cpMul9 (cpPow9 z n) z

theorem cpNormSq9_mul (u v : ℝ × ℝ) :
    cpNormSq9 (cpMul9 u v) = cpNormSq9 u * cpNormSq9 v := by
  dsimp [cpNormSq9, cpMul9]; ring

private theorem cpMul9_assoc (a b c : ℝ × ℝ) :
    cpMul9 (cpMul9 a b) c = cpMul9 a (cpMul9 b c) := by
  dsimp [cpMul9]; ext <;> ring

private theorem cpMul9_comm (a b : ℝ × ℝ) : cpMul9 a b = cpMul9 b a := by
  dsimp [cpMul9]; ext <;> ring

private theorem cpMul9_add (a b c : ℝ × ℝ) :
    cpMul9 a (cpAdd9 b c) = cpAdd9 (cpMul9 a b) (cpMul9 a c) := by
  dsimp [cpMul9, cpAdd9]; ext <;> ring

theorem cyc9Emb1_add (c1 s1 : ℝ) (x y : Cyc9) :
    cyc9Emb1 c1 s1 (cyc9Add x y) = cpAdd9 (cyc9Emb1 c1 s1 x) (cyc9Emb1 c1 s1 y) := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  dsimp [cyc9Emb1, cyc9Add, cpAdd9]; push_cast; ext <;> ring

theorem cyc9Emb1_sub (c1 s1 : ℝ) (x y : Cyc9) :
    cyc9Emb1 c1 s1 (cyc9Sub x y) =
      ((cyc9Emb1 c1 s1 x).1 - (cyc9Emb1 c1 s1 y).1,
       (cyc9Emb1 c1 s1 x).2 - (cyc9Emb1 c1 s1 y).2) := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  dsimp [cyc9Emb1, cyc9Sub, cyc9Add, cyc9Neg]; push_cast; ext <;> ring

theorem cyc9Emb1_mul (c1 s1 : ℝ) (hsq : c1 ^ 2 + s1 ^ 2 = 1)
    (hc3 : 4 * c1 ^ 3 - 3 * c1 = -(1 / 2 : ℝ)) (x y : Cyc9) :
    cyc9Emb1 c1 s1 (cyc9Mul x y) = cpMul9 (cyc9Emb1 c1 s1 x) (cyc9Emb1 c1 s1 y) := by
  have hs2 : s1 ^ 2 = 1 - c1 ^ 2 := by linarith
  let z0 : ℝ × ℝ := (c1, s1)
  have hz3 : cpPow9 z0 3 = (-(1 / 2 : ℝ), 3 * c1 ^ 2 * s1 - s1 ^ 3) := by
    dsimp [cpPow9, cpMul9, z0]; ext
    · have hpow3 : (((1 * c1 - 0 * s1) * c1 - (1 * s1 + 0 * c1) * s1) * c1 -
          ((1 * c1 - 0 * s1) * s1 + (1 * s1 + 0 * c1) * c1) * s1) = 4 * c1 ^ 3 - 3 * c1 := by
        calc (((1 * c1 - 0 * s1) * c1 - (1 * s1 + 0 * c1) * s1) * c1 -
            ((1 * c1 - 0 * s1) * s1 + (1 * s1 + 0 * c1) * c1) * s1)
            = c1 ^ 3 - 3 * c1 * s1 ^ 2 := by ring
          _ = 4 * c1 ^ 3 - 3 * c1 := by rw [hs2]; ring
      rw [hpow3, hc3]
    · ring
  have hs3_sq : (3 * c1 ^ 2 * s1 - s1 ^ 3) ^ 2 = 3 / 4 := by
    have hns : cpNormSq9 (cpPow9 z0 3) = 1 := by
      have h1 : cpNormSq9 z0 = 1 := by dsimp [cpNormSq9, z0]; exact hsq
      have h10 : cpNormSq9 (1, 0) = 1 := by dsimp [cpNormSq9]; norm_num
      dsimp [cpPow9]
      rw [cpNormSq9_mul, cpNormSq9_mul, cpNormSq9_mul, h1, h10]; norm_num
    rw [hz3] at hns
    dsimp [cpNormSq9] at hns
    linarith
  have hz6 : cpAdd9 (cpAdd9 (cpPow9 z0 6) (cpPow9 z0 3)) (1, 0) = (0, 0) := by
    have h6 : cpPow9 z0 6 = cpMul9 (cpPow9 z0 3) (cpPow9 z0 3) := by
      dsimp [cpPow9, cpMul9]; ext <;> ring
    rw [h6, hz3]; dsimp [cpMul9, cpAdd9]; ext
    · linarith [hs3_sq]
    · ring
  have h1re : (cpAdd9 (cpAdd9 (cpPow9 z0 6) (cpPow9 z0 3)) (1, 0)).1 = 0 := by rw [hz6]
  have h1im : (cpAdd9 (cpAdd9 (cpPow9 z0 6) (cpPow9 z0 3)) (1, 0)).2 = 0 := by rw [hz6]
  have hmod6 : cpPow9 z0 6 = cpAdd9 (cpScale9 (-1) (cpPow9 z0 3)) (-1, 0) := by
    ext <;> dsimp [cpAdd9, cpScale9] at h1re h1im ⊢ <;> linarith
  have hlin : ∀ w : Cyc9, cyc9Emb1 c1 s1 w =
      cpAdd9 (w.1, 0) (cpAdd9 (cpScale9 w.2.1 z0)
        (cpAdd9 (cpScale9 w.2.2.1 (cpPow9 z0 2))
          (cpAdd9 (cpScale9 w.2.2.2.1 (cpPow9 z0 3))
            (cpAdd9 (cpScale9 w.2.2.2.2.1 (cpPow9 z0 4))
              (cpScale9 w.2.2.2.2.2 (cpPow9 z0 5)))))) := by
    intro w; rcases w with ⟨w0, w1, w2, w3, w4, w5⟩
    dsimp [cyc9Emb1, cpAdd9, cpScale9, cpPow9, cpMul9, z0]
    ext <;> ring
  have hscale : ∀ (c : ℤ) (w : Cyc9),
      cyc9Emb1 c1 s1 (cyc9Scale c w) = cpScale9 c (cyc9Emb1 c1 s1 w) := by
    intro c w; rcases w with ⟨w0, w1, w2, w3, w4, w5⟩
    dsimp [cyc9Emb1, cyc9Scale, cpScale9]; push_cast; ext <;> ring
  have hcp_add_left : ∀ a b c : ℝ × ℝ,
      cpMul9 (cpAdd9 a b) c = cpAdd9 (cpMul9 a c) (cpMul9 b c) := fun a b c => by
    dsimp [cpMul9, cpAdd9]; ext <;> ring
  have hcp_scale_left : ∀ (r : ℝ) (a b : ℝ × ℝ),
      cpMul9 (cpScale9 r a) b = cpScale9 r (cpMul9 a b) := fun r a b => by
    dsimp [cpMul9, cpScale9]; ext <;> ring
  have hcp_mul_pow : ∀ k : ℕ, cpMul9 (cpPow9 z0 k) z0 = cpPow9 z0 (k + 1) := fun _ => rfl
  have hcp_one_mul : ∀ r : ℝ, cpMul9 (r, 0) z0 = cpScale9 r z0 := fun r => by
    dsimp [cpMul9, cpScale9, z0]; ext <;> ring
  have hcp1 : cpPow9 z0 1 = z0 := by dsimp [cpPow9, cpMul9, z0]; ext <;> ring
  have hcp2 : cpMul9 z0 z0 = cpPow9 z0 2 := by dsimp [cpPow9, cpMul9, z0]; ext <;> ring
  have hwz : ∀ w : Cyc9, cyc9Mul w cyc9Zeta =
      (-w.2.2.2.2.2, w.1, w.2.1, w.2.2.1 - w.2.2.2.2.2, w.2.2.2.1, w.2.2.2.2.1) := by
    intro w; rcases w with ⟨w0, w1, w2, w3, w4, w5⟩
    dsimp [cyc9Mul, cyc9Zeta]; ext <;> ring
  have hzeta : ∀ w : Cyc9,
      cyc9Emb1 c1 s1 (cyc9Mul w cyc9Zeta) = cpMul9 (cyc9Emb1 c1 s1 w) z0 := by
    intro w
    rw [hwz, hlin, hlin w]
    simp only [hcp_add_left, hcp_scale_left, hcp_one_mul, hcp_mul_pow, hmod6, hcp2]
    rcases w with ⟨w0, w1, w2, w3, w4, w5⟩
    push_cast
    dsimp [cpAdd9, cpScale9]
    simp only [Prod.mk.injEq]
    exact ⟨by ring, by ring⟩
  have hzeta_pow : ∀ (w : Cyc9) (k : ℕ),
      cyc9Emb1 c1 s1 (cyc9Mul w (cyc9Pow cyc9Zeta k)) =
      cpMul9 (cyc9Emb1 c1 s1 w) (cpPow9 z0 k) := by
    intro w k; induction k with
    | zero =>
      dsimp [cyc9Pow, cpPow9]; rw [cyc9Mul_one_right]
      dsimp [cpMul9]; ext <;> ring
    | succ k ih =>
      rw [cyc9Pow, ← cyc9Mul_assoc, hzeta, ih, cpPow9, cpMul9_assoc]
  have hy_decomp : cyc9Mul x y =
      cyc9Add (cyc9Scale y.1 x)
        (cyc9Add (cyc9Scale y.2.1 (cyc9Mul x (cyc9Pow cyc9Zeta 1)))
          (cyc9Add (cyc9Scale y.2.2.1 (cyc9Mul x (cyc9Pow cyc9Zeta 2)))
            (cyc9Add (cyc9Scale y.2.2.2.1 (cyc9Mul x (cyc9Pow cyc9Zeta 3)))
              (cyc9Add (cyc9Scale y.2.2.2.2.1 (cyc9Mul x (cyc9Pow cyc9Zeta 4)))
                (cyc9Scale y.2.2.2.2.2 (cyc9Mul x (cyc9Pow cyc9Zeta 5))))))) := by
    rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
    dsimp [cyc9Mul, cyc9Add, cyc9Scale, cyc9Pow, cyc9Zeta, cyc9One]; ext <;> ring
  rw [hy_decomp]
  simp only [cyc9Emb1_add, hscale, hzeta_pow]
  rw [hlin y]
  have hcp_scale : ∀ (r : ℝ) (a b : ℝ × ℝ),
      cpMul9 a (cpScale9 r b) = cpScale9 r (cpMul9 a b) := fun r a b => by
    dsimp [cpMul9, cpScale9]; ext <;> ring
  have hcp_one : ∀ a : ℝ × ℝ, ∀ r : ℝ, cpMul9 a (r, 0) = cpScale9 r a := fun a r => by
    dsimp [cpMul9, cpScale9]; ext <;> ring
  rw [cpMul9_add, cpMul9_add, cpMul9_add, cpMul9_add, cpMul9_add]
  simp only [hcp_scale, hcp_one, hcp1]

theorem cyc9Emb1_normSq_le_A (c1 s1 : ℝ) (hsq : c1 ^ 2 + s1 ^ 2 = 1) (x : Cyc9) :
    cpNormSq9 (cyc9Emb1 c1 s1 x) ≤ 12 * (cyc9A x : ℝ) := by
  let c2 := c1 ^ 2 - s1 ^ 2
  let s2 := 2 * c1 * s1
  let c3 := c1 * c2 - s1 * s2
  let s3 := c1 * s2 + s1 * c2
  let c4 := c2 ^ 2 - s2 ^ 2
  let s4 := 2 * c2 * s2
  let c5 := c1 * c4 - s1 * s4
  let s5 := c1 * s4 + s1 * c4
  have hc2 : c2 ^ 2 + s2 ^ 2 = 1 := by
    dsimp [c2, s2]; nlinarith only [hsq]
  have hc3 : c3 ^ 2 + s3 ^ 2 = 1 := by
    dsimp [c3, s3]; nlinarith only [hsq, hc2]
  have hc4 : c4 ^ 2 + s4 ^ 2 = 1 := by
    dsimp [c4, s4]; nlinarith only [hc2]
  have hc5 : c5 ^ 2 + s5 ^ 2 = 1 := by
    dsimp [c5, s5]; nlinarith only [hsq, hc4]
  have h6sq : ∀ u0 u1 u2 u3 u4 u5 : ℝ,
      (u0 + u1 + u2 + u3 + u4 + u5) ^ 2 ≤
      6 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 + u5 ^ 2) := by
    intro u0 u1 u2 u3 u4 u5
    nlinarith only [sq_nonneg (u0 - u1), sq_nonneg (u0 - u2), sq_nonneg (u0 - u3),
      sq_nonneg (u0 - u4), sq_nonneg (u0 - u5), sq_nonneg (u1 - u2),
      sq_nonneg (u1 - u3), sq_nonneg (u1 - u4), sq_nonneg (u1 - u5),
      sq_nonneg (u2 - u3), sq_nonneg (u2 - u4), sq_nonneg (u2 - u5),
      sq_nonneg (u3 - u4), sq_nonneg (u3 - u5), sq_nonneg (u4 - u5)]
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  have hre := h6sq (a0 : ℝ) (a1 * c1) (a2 * c2) (a3 * c3) (a4 * c4) (a5 * c5)
  have him := h6sq 0 (a1 * s1) (a2 * s2) (a3 * s3) (a4 * s4) (a5 * s5)
  have hcr : (a0 : ℝ) ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 ≤
      2 * ((cyc9A (a0, a1, a2, a3, a4, a5) : ℤ) : ℝ) := by
    have he0 : ((a0 : ℝ) ^ 2 + a3 ^ 2) ≤ 2 * ((a0 : ℝ) ^ 2 - a0 * a3 + a3 ^ 2) := by
      nlinarith only [sq_nonneg ((a0 : ℝ) - a3)]
    have he1 : ((a1 : ℝ) ^ 2 + a4 ^ 2) ≤ 2 * ((a1 : ℝ) ^ 2 - a1 * a4 + a4 ^ 2) := by
      nlinarith only [sq_nonneg ((a1 : ℝ) - a4)]
    have he2 : ((a2 : ℝ) ^ 2 + a5 ^ 2) ≤ 2 * ((a2 : ℝ) ^ 2 - a2 * a5 + a5 ^ 2) := by
      nlinarith only [sq_nonneg ((a2 : ℝ) - a5)]
    dsimp [cyc9A]; push_cast; linarith only [he0, he1, he2]
  have hsum : 6 * (((a0 : ℝ) ^ 2 + (a1 * c1) ^ 2 + (a2 * c2) ^ 2 + (a3 * c3) ^ 2 +
        (a4 * c4) ^ 2 + (a5 * c5) ^ 2) +
      ((0 : ℝ) ^ 2 + (a1 * s1) ^ 2 + (a2 * s2) ^ 2 + (a3 * s3) ^ 2 +
        (a4 * s4) ^ 2 + (a5 * s5) ^ 2)) =
      6 * ((a0 : ℝ) ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2) := by
    have hb1 : (a1 * c1) ^ 2 + (a1 * s1) ^ 2 = a1 ^ 2 := by nlinarith only [hsq]
    have hb2 : (a2 * c2) ^ 2 + (a2 * s2) ^ 2 = a2 ^ 2 := by nlinarith only [hc2]
    have hb3 : (a3 * c3) ^ 2 + (a3 * s3) ^ 2 = a3 ^ 2 := by nlinarith only [hc3]
    have hb4 : (a4 * c4) ^ 2 + (a4 * s4) ^ 2 = a4 ^ 2 := by nlinarith only [hc4]
    have hb5 : (a5 * c5) ^ 2 + (a5 * s5) ^ 2 = a5 ^ 2 := by nlinarith only [hc5]
    linarith only [hb1, hb2, hb3, hb4, hb5]
  dsimp [cpNormSq9, cyc9Emb1]
  linarith only [hre, him, hsum, hcr]

theorem cyc9_unit_height_explosion :
    cyc9Norm cyc9OnePlusZeta = 1 ∧
    cyc9Norm cyc9Eta = 1 ∧
    (∀ n : ℕ, cyc9Norm (cyc9Pow cyc9OnePlusZeta n) = 1) ∧
    (∀ n : ℕ, cyc9Norm (cyc9Pow cyc9Eta n) = 1) ∧
    (∀ n : ℕ, (7 / 2 : ℝ) ^ n ≤ cpNormSq9
      (cyc9Emb1 (Real.cos (2 * Real.pi / 9)) (Real.sin (2 * Real.pi / 9))
        (cyc9Pow cyc9OnePlusZeta n))) ∧
    (∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, (B : ℤ) < cyc9A (cyc9Pow cyc9OnePlusZeta n)) := by
  have hb := cyc9_unit_cos_bound
  set c1 := Real.cos (2 * Real.pi / 9)
  set s1 := Real.sin (2 * Real.pi / 9)
  have hsq : c1 ^ 2 + s1 ^ 2 = 1 := hb.1
  have hc3 : 4 * c1 ^ 3 - 3 * c1 = -(1 / 2 : ℝ) := by
    have h3 := Real.cos_three_mul (2 * Real.pi / 9)
    have harg : 3 * (2 * Real.pi / 9) = 2 * Real.pi / 3 := by ring
    have h2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    rw [harg, h2pi3] at h3
    change -(1 / 2 : ℝ) = 4 * c1 ^ 3 - 3 * c1 at h3
    linarith
  have hu : (7 / 2 : ℝ) ≤ cpNormSq9 (cyc9Emb1 c1 s1 cyc9OnePlusZeta) := by
    have hval : cpNormSq9 (cyc9Emb1 c1 s1 cyc9OnePlusZeta) = 2 + 2 * c1 := by
      dsimp [cpNormSq9, cyc9Emb1, cyc9OnePlusZeta]; push_cast
      nlinarith [hsq]
    linarith [hb.2.2.2.2]
  have hpow : ∀ n : ℕ, (7 / 2 : ℝ) ^ n ≤
      cpNormSq9 (cyc9Emb1 c1 s1 (cyc9Pow cyc9OnePlusZeta n)) := by
    intro n; induction n with
    | zero => dsimp [cyc9Pow, cpNormSq9, cyc9Emb1, cyc9One]; norm_num
    | succ n ih =>
      rw [cyc9Pow, cyc9Emb1_mul c1 s1 hsq hc3, cpNormSq9_mul, pow_succ]
      exact mul_le_mul ih hu (by norm_num) (cpNormSq9_nonneg _)
  have hn1 : cyc9Norm cyc9OnePlusZeta = 1 := by decide
  have hn2 : cyc9Norm cyc9Eta = 1 := by decide
  refine ⟨hn1, hn2, fun n => by rw [cyc9Norm_pow, hn1, one_pow],
    fun n => by rw [cyc9Norm_pow, hn2, one_pow], hpow, ?_⟩
  intro B
  have hbern : ∀ n : ℕ, (1 : ℝ) + 2 * (n : ℝ) ≤ (7 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      push_cast
      nlinarith
  refine ⟨6 * B + 6, fun n hn => ?_⟩
  have h12 : (12 : ℝ) * (B : ℝ) + 12 ≤ (7 / 2 : ℝ) ^ n := by
    have hb' := hbern n
    have hBn : (6 * (B : ℝ) + 6) ≤ n := by exact_mod_cast hn
    linarith
  have hcp := hpow n
  have hup := cyc9Emb1_normSq_le_A c1 s1 hsq (cyc9Pow cyc9OnePlusZeta n)
  have hAreal : ((B : ℝ)) < (cyc9A (cyc9Pow cyc9OnePlusZeta n) : ℝ) := by linarith
  exact_mod_cast hAreal

/-! ### `mod π_9` (`N = 3`, Severe Complex-Contractive Escape!) vs `mod 2` (`N = 64`, Torsion Global Contraction) -/

def cyc9RemPi9 (x : Cyc9) : Cyc9 :=
  if cyc9CoordSum x % 3 = 1 then cyc9One
  else if cyc9CoordSum x % 3 = 2 then cyc9Neg cyc9One
  else cyc9Zero

def cyc9ModPiStep (m x : Cyc9) : Cyc9 :=
  if cyc9CoordSum x % 3 = 0 then cyc9DivPi9 x
  else
    let y := cyc9Mul m x
    cyc9DivPi9 (cyc9Sub y (cyc9RemPi9 y))

theorem cyc9RemPi9_spec (x : Cyc9) :
    cyc9CoordSum (cyc9Sub x (cyc9RemPi9 x)) % 3 = 0 ∧
    (cyc9RemPi9 x = cyc9Zero ∨ cyc9RemPi9 x = cyc9One ∨ cyc9RemPi9 x = cyc9Neg cyc9One) := by
  by_cases h1 : cyc9CoordSum x % 3 = 1
  · have hr : cyc9RemPi9 x = cyc9One := by simp [cyc9RemPi9, h1]
    rw [hr]; refine ⟨?_, Or.inr (Or.inl rfl)⟩
    dsimp [cyc9CoordSum, cyc9Sub, cyc9Add, cyc9Neg, cyc9One] at h1 ⊢; omega
  · by_cases h2 : cyc9CoordSum x % 3 = 2
    · have hr : cyc9RemPi9 x = cyc9Neg cyc9One := by simp [cyc9RemPi9, h2]
      rw [hr]; refine ⟨?_, Or.inr (Or.inr rfl)⟩
      dsimp [cyc9CoordSum, cyc9Sub, cyc9Add, cyc9Neg, cyc9One] at h1 h2 ⊢; omega
    · have hr : cyc9RemPi9 x = cyc9Zero := by simp [cyc9RemPi9, h1, h2]
      rw [hr]; refine ⟨?_, Or.inl rfl⟩
      dsimp [cyc9CoordSum, cyc9Sub, cyc9Add, cyc9Neg, cyc9Zero] at h1 h2 ⊢; omega

theorem cyc9ModPi_classification :
    (cyc9ModPiStep cyc9One (1, 0, 0, 0, 0, 0) = cyc9Zero ∧
      cyc9ModPiStep cyc9One cyc9Zero = cyc9Zero ∧
      cyc9ModPiStep (cyc9Neg cyc9One) (1, 0, 0, 0, 0, 0) = cyc9Zero ∧
      ((cyc9ModPiStep cyc9Zeta)^[2]) (1, 0, 0, 0, 0, 0) = (1, 0, 0, 0, 0, 0)) ∧
    (∀ m : Cyc9, (m = cyc9One ∨ m = cyc9Neg cyc9One ∨ m = cyc9Zeta ∨
        m = cyc9OnePlusZeta ∨ m = (2, 0, 0, 0, 0, 0)) →
      (∀ k : ℕ, (6 / 5 : ℝ) ^ k * 25 ≤ cpNormSq9
        (cyc9Emb1 (Real.cos (2 * Real.pi / 9)) (Real.sin (2 * Real.pi / 9))
          (((cyc9ModPiStep m)^[k]) (5, 0, 0, 0, 0, 0)))) ∧
      (∀ B : ℕ, ∃ N : ℕ, ∀ k ≥ N,
        (B : ℤ) < cyc9A (((cyc9ModPiStep m)^[k]) (5, 0, 0, 0, 0, 0)))) := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  intro m hm
  have hb := cyc9_unit_cos_bound
  set c1 := Real.cos (2 * Real.pi / 9)
  set s1 := Real.sin (2 * Real.pi / 9)
  have hsq : c1 ^ 2 + s1 ^ 2 = 1 := hb.1
  have hc3 : 4 * c1 ^ 3 - 3 * c1 = -(1 / 2 : ℝ) := by
    have h3 := Real.cos_three_mul (2 * Real.pi / 9)
    have harg : 3 * (2 * Real.pi / 9) = 2 * Real.pi / 3 := by ring
    have h2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    rw [harg, h2pi3] at h3
    change -(1 / 2 : ℝ) = 4 * c1 ^ 3 - 3 * c1 at h3
    linarith
  have hpi9_norm : cpNormSq9 (cyc9Emb1 c1 s1 cyc9Pi9) = 2 - 2 * c1 := by
    dsimp [cpNormSq9, cyc9Emb1, cyc9Pi9]; push_cast; nlinarith [hsq]
  have hpi9_lt : cpNormSq9 (cyc9Emb1 c1 s1 cyc9Pi9) < 1 / 2 := by
    rw [hpi9_norm]; exact hb.2.2.2.1
  have hm_ge : (1 : ℝ) ≤ cpNormSq9 (cyc9Emb1 c1 s1 m) := by
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · dsimp [cpNormSq9, cyc9Emb1, cyc9One]; norm_num
    · dsimp [cpNormSq9, cyc9Emb1, cyc9Neg, cyc9One]; norm_num
    · dsimp [cpNormSq9, cyc9Emb1, cyc9Zeta]; push_cast; nlinarith [hsq]
    · have : cpNormSq9 (cyc9Emb1 c1 s1 cyc9OnePlusZeta) = 2 + 2 * c1 := by
        dsimp [cpNormSq9, cyc9Emb1, cyc9OnePlusZeta]; push_cast; nlinarith [hsq]
      linarith [hb.2.2.2.2]
    · dsimp [cpNormSq9, cyc9Emb1]; norm_num
  have hstep : ∀ z : Cyc9, 25 ≤ cpNormSq9 (cyc9Emb1 c1 s1 z) →
      (6 / 5 : ℝ) * cpNormSq9 (cyc9Emb1 c1 s1 z) ≤
        cpNormSq9 (cyc9Emb1 c1 s1 (cyc9ModPiStep m z)) := by
    intro z hz25
    unfold cyc9ModPiStep; split_ifs with hdiv
    · have hpi := cyc9Pi9_mul_divPi9 hdiv
      have he := congrArg (fun w => cpNormSq9 (cyc9Emb1 c1 s1 w)) hpi
      rw [cyc9Emb1_mul c1 s1 hsq hc3, cpNormSq9_mul] at he
      have hnn := cpNormSq9_nonneg (cyc9Emb1 c1 s1 (cyc9DivPi9 z))
      have h_up : cpNormSq9 (cyc9Emb1 c1 s1 cyc9Pi9) *
          cpNormSq9 (cyc9Emb1 c1 s1 (cyc9DivPi9 z)) ≤
          (1 / 2 : ℝ) * cpNormSq9 (cyc9Emb1 c1 s1 (cyc9DivPi9 z)) :=
        mul_le_mul_of_nonneg_right (le_of_lt hpi9_lt) hnn
      linarith
    · set y := cyc9Mul m z
      set r := cyc9RemPi9 y
      have hy_ge : cpNormSq9 (cyc9Emb1 c1 s1 z) ≤ cpNormSq9 (cyc9Emb1 c1 s1 y) := by
        dsimp [y]; rw [cyc9Emb1_mul c1 s1 hsq hc3, cpNormSq9_mul]
        nlinarith [cpNormSq9_nonneg (cyc9Emb1 c1 s1 z)]
      have hy25 : 25 ≤ cpNormSq9 (cyc9Emb1 c1 s1 y) := by linarith
      have hpi := cyc9Pi9_mul_divPi9 (cyc9RemPi9_spec y).1
      have he := congrArg (fun w => cpNormSq9 (cyc9Emb1 c1 s1 w)) hpi
      rw [cyc9Emb1_mul c1 s1 hsq hc3, cpNormSq9_mul] at he
      have hr_le : cpNormSq9 (cyc9Emb1 c1 s1 r) ≤ 1 := by
        rcases (cyc9RemPi9_spec y).2 with hr0 | hr1 | hrn1
        · rw [show r = cyc9Zero from hr0]; dsimp [cpNormSq9, cyc9Emb1, cyc9Zero]; norm_num
        · rw [show r = cyc9One from hr1]; dsimp [cpNormSq9, cyc9Emb1, cyc9One]; norm_num
        · rw [show r = cyc9Neg cyc9One from hrn1]
          dsimp [cpNormSq9, cyc9Emb1, cyc9Neg, cyc9One]; norm_num
      rw [cyc9Emb1_sub] at he
      set a := (cyc9Emb1 c1 s1 y).1; set b := (cyc9Emb1 c1 s1 y).2
      set u := (cyc9Emb1 c1 s1 r).1; set v := (cyc9Emb1 c1 s1 r).2
      have hcs : (a * u + b * v) ^ 2 ≤ (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) := by
        nlinarith [sq_nonneg (a * v - b * u)]
      have hcs2 : 4 * (a * u + b * v) ^ 2 ≤ 4 * cpNormSq9 (cyc9Emb1 c1 s1 y) := by
        change 4 * (a * u + b * v) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2)
        change u ^ 2 + v ^ 2 ≤ 1 at hr_le
        nlinarith [sq_nonneg a, sq_nonneg b]
      have hlin_au : 2 * (a * u + b * v) ≤ (2 / 5 : ℝ) * cpNormSq9 (cyc9Emb1 c1 s1 y) := by
        by_contra hnot
        have hgt : (2 / 5 : ℝ) * cpNormSq9 (cyc9Emb1 c1 s1 y) < 2 * (a * u + b * v) := by linarith
        have hsq' : ((2 / 5 : ℝ) * cpNormSq9 (cyc9Emb1 c1 s1 y)) ^ 2 <
            4 * (a * u + b * v) ^ 2 := by nlinarith
        have h25' : 4 * cpNormSq9 (cyc9Emb1 c1 s1 y) ≤
            ((2 / 5 : ℝ) * cpNormSq9 (cyc9Emb1 c1 s1 y)) ^ 2 := by nlinarith
        linarith
      have hsub_ge : (3 / 5 : ℝ) * cpNormSq9 (cyc9Emb1 c1 s1 y) ≤
          cpNormSq9 (a - u, b - v) := by
        dsimp [cpNormSq9] at hr_le ⊢
        have hr_nn : 0 ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg u, sq_nonneg v]
        change (3 / 5 : ℝ) * (a ^ 2 + b ^ 2) ≤ (a - u) ^ 2 + (b - v) ^ 2
        change 2 * (a * u + b * v) ≤ (2 / 5 : ℝ) * (a ^ 2 + b ^ 2) at hlin_au
        linarith
      change cpNormSq9 (cyc9Emb1 c1 s1 cyc9Pi9) *
          cpNormSq9 (cyc9Emb1 c1 s1 (cyc9DivPi9 (cyc9Sub y r))) = cpNormSq9 (a - u, b - v) at he
      have hnn_q := cpNormSq9_nonneg (cyc9Emb1 c1 s1 (cyc9DivPi9 (cyc9Sub y r)))
      have h_up : cpNormSq9 (cyc9Emb1 c1 s1 cyc9Pi9) *
          cpNormSq9 (cyc9Emb1 c1 s1 (cyc9DivPi9 (cyc9Sub y r))) ≤
          (1 / 2 : ℝ) * cpNormSq9 (cyc9Emb1 c1 s1 (cyc9DivPi9 (cyc9Sub y r))) :=
        mul_le_mul_of_nonneg_right (le_of_lt hpi9_lt) hnn_q
      linarith
  have hpow : ∀ k : ℕ, (6 / 5 : ℝ) ^ k * 25 ≤
      cpNormSq9 (cyc9Emb1 c1 s1 (((cyc9ModPiStep m)^[k]) (5, 0, 0, 0, 0, 0))) := by
    intro k; induction k with
    | zero => dsimp [cpNormSq9, cyc9Emb1]; norm_num
    | succ k ih =>
      have hk25 : 25 ≤ cpNormSq9 (cyc9Emb1 c1 s1 (((cyc9ModPiStep m)^[k]) (5, 0, 0, 0, 0, 0))) := by
        have h1 : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      have hs' := hstep _ hk25
      rw [Function.iterate_succ_apply']
      calc (6 / 5 : ℝ) ^ (k + 1) * 25
          = (6 / 5 : ℝ) * ((6 / 5 : ℝ) ^ k * 25) := by rw [pow_succ']; ring
        _ ≤ (6 / 5 : ℝ) * cpNormSq9 (cyc9Emb1 c1 s1 (((cyc9ModPiStep m)^[k]) (5, 0, 0, 0, 0, 0))) := by
            nlinarith
        _ ≤ _ := hs'
  refine ⟨hpow, fun B => ?_⟩
  have hbern : ∀ k : ℕ, (1 : ℝ) + (k : ℝ) / 5 ≤ (6 / 5 : ℝ) ^ k := fun k => by
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨5 * B + 5, fun k hk => ?_⟩
  have hk_low : (B : ℝ) + 1 ≤ (6 / 5 : ℝ) ^ k := by
    have hb' := hbern k
    have hk' : 5 * (B : ℝ) + 5 ≤ k := by exact_mod_cast hk
    linarith
  have hcp25 : (25 : ℝ) * ((B : ℝ) + 1) ≤ (6 / 5 : ℝ) ^ k * 25 := by linarith
  have hB_nn : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hcp := hpow k
  have hup := cyc9Emb1_normSq_le_A c1 s1 hsq (((cyc9ModPiStep m)^[k]) (5, 0, 0, 0, 0, 0))
  have hAreal : (B : ℝ) < (cyc9A (((cyc9ModPiStep m)^[k]) (5, 0, 0, 0, 0, 0)) : ℝ) := by linarith
  exact_mod_cast hAreal

def cyc9Div2 (x : Cyc9) : Cyc9 :=
  (x.1 / 2, x.2.1 / 2, x.2.2.1 / 2, x.2.2.2.1 / 2, x.2.2.2.2.1 / 2, x.2.2.2.2.2 / 2)

def cyc9Rem2 (x : Cyc9) : Cyc9 :=
  (x.1 % 2, x.2.1 % 2, x.2.2.1 % 2, x.2.2.2.1 % 2, x.2.2.2.2.1 % 2, x.2.2.2.2.2 % 2)

def cyc9Mod2Step (m x : Cyc9) : Cyc9 :=
  if x.1 % 2 = 0 ∧ x.2.1 % 2 = 0 ∧ x.2.2.1 % 2 = 0 ∧
      x.2.2.2.1 % 2 = 0 ∧ x.2.2.2.2.1 % 2 = 0 ∧ x.2.2.2.2.2 % 2 = 0 then
    cyc9Div2 x
  else
    let y := cyc9Mul m x
    cyc9Div2 (cyc9Add y (cyc9Rem2 y))

private theorem cyc9A_div2_eq (y : Cyc9) :
    4 * cyc9A (cyc9Div2 (cyc9Add y (cyc9Rem2 y))) = cyc9A (cyc9Add y (cyc9Rem2 y)) := by
  have hev := fun (t : ℤ) => show (t + t % 2) = 2 * ((t + t % 2) / 2) by omega
  rcases y with ⟨a0, a1, a2, a3, a4, a5⟩
  dsimp [cyc9Div2, cyc9Add, cyc9Rem2]
  have e0 := hev a0; have e1 := hev a1; have e2 := hev a2
  have e3 := hev a3; have e4 := hev a4; have e5 := hev a5
  have h4 : cyc9A (cyc9Scale 2 ((a0 + a0 % 2) / 2, (a1 + a1 % 2) / 2, (a2 + a2 % 2) / 2,
      (a3 + a3 % 2) / 2, (a4 + a4 % 2) / 2, (a5 + a5 % 2) / 2)) =
      4 * cyc9A ((a0 + a0 % 2) / 2, (a1 + a1 % 2) / 2, (a2 + a2 % 2) / 2,
      (a3 + a3 % 2) / 2, (a4 + a4 % 2) / 2, (a5 + a5 % 2) / 2) := by
    rw [cyc9A_scale]; ring
  rw [← h4]
  congr 1
  dsimp [cyc9Scale]; ext <;> dsimp only <;> linarith

private theorem cyc9Rem2_A_le (y : Cyc9) : cyc9A (cyc9Rem2 y) ≤ 3 := by
  have hb : ∀ u v : ℤ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → u * u - u * v + v * v ≤ 1 := by
    intro u v hu0 hu1 hv0 hv1; nlinarith
  dsimp [cyc9A, cyc9Rem2]
  have h03 := hb (y.1 % 2) (y.2.2.2.1 % 2) (Int.emod_nonneg _ (by decide))
    (by have := Int.emod_lt_of_pos y.1 (by decide : (0 : ℤ) < 2); omega)
    (Int.emod_nonneg _ (by decide))
    (by have := Int.emod_lt_of_pos y.2.2.2.1 (by decide : (0 : ℤ) < 2); omega)
  have h14 := hb (y.2.1 % 2) (y.2.2.2.2.1 % 2) (Int.emod_nonneg _ (by decide))
    (by have := Int.emod_lt_of_pos y.2.1 (by decide : (0 : ℤ) < 2); omega)
    (Int.emod_nonneg _ (by decide))
    (by have := Int.emod_lt_of_pos y.2.2.2.2.1 (by decide : (0 : ℤ) < 2); omega)
  have h25 := hb (y.2.2.1 % 2) (y.2.2.2.2.2 % 2) (Int.emod_nonneg _ (by decide))
    (by have := Int.emod_lt_of_pos y.2.2.1 (by decide : (0 : ℤ) < 2); omega)
    (Int.emod_nonneg _ (by decide))
    (by have := Int.emod_lt_of_pos y.2.2.2.2.2 (by decide : (0 : ℤ) < 2); omega)
  omega

theorem cyc9Mod2_drop_thresholds {m x : Cyc9} :
    ((m = cyc9One ∨ m = cyc9Neg cyc9One ∨ m = cyc9Zeta) → 4 ≤ cyc9A x →
      cyc9A (cyc9Mod2Step m x) < cyc9A x) ∧
    (m = cyc9OnePlusZeta → 420 ≤ cyc9A x →
      cyc9A (cyc9Mod2Step m x) < cyc9A x) := by
  have hdiv2 : ∀ z : Cyc9, z.1 % 2 = 0 ∧ z.2.1 % 2 = 0 ∧ z.2.2.1 % 2 = 0 ∧
      z.2.2.2.1 % 2 = 0 ∧ z.2.2.2.2.1 % 2 = 0 ∧ z.2.2.2.2.2 % 2 = 0 →
      1 ≤ cyc9A z → cyc9A (cyc9Div2 z) < cyc9A z := by
    intro z hz hzp
    have heq : z = cyc9Scale 2 (cyc9Div2 z) := by
      dsimp [cyc9Scale, cyc9Div2]; ext <;> dsimp only <;> omega
    have h4 : 4 * cyc9A (cyc9Div2 z) = cyc9A z := by
      conv_rhs => rw [heq]
      rw [cyc9A_scale]; ring
    omega
  refine ⟨?_, ?_⟩
  · intro hm hx
    unfold cyc9Mod2Step; split_ifs with hd
    · exact hdiv2 x hd (by omega)
    · set y := cyc9Mul m x
      have hy : cyc9A y = cyc9A x := by
        rcases hm with rfl | rfl | rfl
        · rw [show y = cyc9Mul cyc9One x from rfl, cyc9Mul_one_left]
        · have hneg : cyc9Mul (cyc9Neg cyc9One) x = cyc9Neg x := by
            rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; dsimp [cyc9Mul, cyc9Neg, cyc9One]; ext <;> ring
          rw [show y = cyc9Mul (cyc9Neg cyc9One) x from rfl, hneg]; exact (cyc9A_mul_torsion x).1
        · exact (cyc9A_mul_torsion x).2
      exact @cyc9A_drop_of_bounds (cyc9Div2 (cyc9Add y (cyc9Rem2 y))) y (cyc9Rem2 y) x 4 1 1 3
        (by rw [cyc9A_div2_eq]) (by rw [hy]) (cyc9Rem2_A_le y)
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by nlinarith)
  · rintro rfl hx
    unfold cyc9Mod2Step; split_ifs with hd
    · exact hdiv2 x hd (by omega)
    · set y := cyc9Mul cyc9OnePlusZeta x
      exact @cyc9A_drop_of_bounds (cyc9Div2 (cyc9Add y (cyc9Rem2 y))) y (cyc9Rem2 y) x 4 11 3 3
        (by rw [cyc9A_div2_eq]) (cyc9A_mul_onePlusZeta_bound x) (cyc9Rem2_A_le y)
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by nlinarith)

private def cyc9Mod2Step2 (m x : Cyc9) : Cyc9 := cyc9Mod2Step m (cyc9Mod2Step m x)
private def cyc9Mod2Step3 (m x : Cyc9) : Cyc9 := cyc9Mod2Step m (cyc9Mod2Step2 m x)
private def cyc9Mod2Step7 (m x : Cyc9) : Cyc9 :=
  cyc9Mod2Step m (cyc9Mod2Step3 m (cyc9Mod2Step3 m x))

private theorem mod2_tor_le3_bool :
    checkCyc9A3 (fun x =>
      let q2 := cyc9Mod2Step2 cyc9One x
      decide (0 ≤ q2.1 ∧ q2.1 ≤ 1 ∧ 0 ≤ q2.2.1 ∧ q2.2.1 ≤ 1 ∧
        0 ≤ q2.2.2.1 ∧ q2.2.2.1 ≤ 1 ∧ 0 ≤ q2.2.2.2.1 ∧ q2.2.2.2.1 ≤ 1 ∧
        0 ≤ q2.2.2.2.2.1 ∧ q2.2.2.2.2.1 ≤ 1 ∧ 0 ≤ q2.2.2.2.2.2 ∧ q2.2.2.2.2.2 ≤ 1) &&
      decide (cyc9Mod2Step3 (cyc9Neg cyc9One) x = cyc9Zero) &&
      decide (cyc9Mod2Step7 cyc9Zeta x = cyc9Zero)) = true := by
  decide

theorem cyc9Mod2_classification :
    ((∀ x : Cyc9, 0 ≤ x.1 ∧ x.1 ≤ 1 → 0 ≤ x.2.1 ∧ x.2.1 ≤ 1 →
        0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 1 → 0 ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ 1 →
        0 ≤ x.2.2.2.2.1 ∧ x.2.2.2.2.1 ≤ 1 → 0 ≤ x.2.2.2.2.2 ∧ x.2.2.2.2.2 ≤ 1 →
        cyc9Mod2Step cyc9One x = x) ∧
      (∀ x : Cyc9, ∃ k : ℕ, let y := ((cyc9Mod2Step cyc9One)^[k]) x;
        0 ≤ y.1 ∧ y.1 ≤ 1 ∧ 0 ≤ y.2.1 ∧ y.2.1 ≤ 1 ∧
        0 ≤ y.2.2.1 ∧ y.2.2.1 ≤ 1 ∧ 0 ≤ y.2.2.2.1 ∧ y.2.2.2.1 ≤ 1 ∧
        0 ≤ y.2.2.2.2.1 ∧ y.2.2.2.2.1 ≤ 1 ∧ 0 ≤ y.2.2.2.2.2 ∧ y.2.2.2.2.2 ≤ 1) ∧
      (∀ x : Cyc9, ∃ k : ℕ, ((cyc9Mod2Step (cyc9Neg cyc9One))^[k]) x = cyc9Zero) ∧
      (∀ x : Cyc9, ∃ k : ℕ, ((cyc9Mod2Step cyc9Zeta)^[k]) x = cyc9Zero)) ∧
    (∀ x : Cyc9, ∃ k : ℕ, cyc9A (((cyc9Mod2Step cyc9OnePlusZeta)^[k]) x) ≤ 419) ∧
    (∀ k : ℕ, ((cyc9Mod2Step (3, 0, 0, 0, 0, 0))^[k])
        (cyc9Add (cyc9Neg cyc9One) (cyc9Pow (2, 0, 0, 0, 0, 0) k)) =
        cyc9Add (cyc9Neg cyc9One) (cyc9Pow (3, 0, 0, 0, 0, 0) k) ∧
      cyc9Norm (cyc9Pow (2, 0, 0, 0, 0, 0) k) = 64 ^ k ∧
      cyc9Norm (cyc9Pow (3, 0, 0, 0, 0, 0) k) = 729 ^ k) := by
  have h1fix : ∀ x : Cyc9, 0 ≤ x.1 ∧ x.1 ≤ 1 → 0 ≤ x.2.1 ∧ x.2.1 ≤ 1 →
      0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 1 → 0 ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ 1 →
      0 ≤ x.2.2.2.2.1 ∧ x.2.2.2.2.1 ≤ 1 → 0 ≤ x.2.2.2.2.2 ∧ x.2.2.2.2.2 ≤ 1 →
      cyc9Mod2Step cyc9One x = x := by
    intro x h0 h1 h2 h3 h4 h5
    unfold cyc9Mod2Step; split_ifs with hd
    · dsimp [cyc9Div2]; ext <;> dsimp only <;> omega
    · rw [cyc9Mul_one_left]; dsimp [cyc9Div2, cyc9Add, cyc9Rem2]
      ext <;> dsimp only <;> omega
  have hsmall : ∀ x : Cyc9, cyc9A x ≤ 3 →
      (let q2 := ((cyc9Mod2Step cyc9One)^[2]) x
       0 ≤ q2.1 ∧ q2.1 ≤ 1 ∧ 0 ≤ q2.2.1 ∧ q2.2.1 ≤ 1 ∧
       0 ≤ q2.2.2.1 ∧ q2.2.2.1 ≤ 1 ∧ 0 ≤ q2.2.2.2.1 ∧ q2.2.2.2.1 ≤ 1 ∧
       0 ≤ q2.2.2.2.2.1 ∧ q2.2.2.2.2.1 ≤ 1 ∧ 0 ≤ q2.2.2.2.2.2 ∧ q2.2.2.2.2.2 ≤ 1) ∧
      ((cyc9Mod2Step (cyc9Neg cyc9One))^[3]) x = cyc9Zero ∧
      ((cyc9Mod2Step cyc9Zeta)^[7]) x = cyc9Zero := by
    intro x hx
    have hcb := cyc9A_coord_bounds x
    have hchk := checkCyc9A3_sound mod2_tor_le3_bool x
      (int_sq_le_bound x.1 2 (by nlinarith [hcb.1]) (by decide))
      (int_sq_le_bound x.2.1 2 (by nlinarith [hcb.2.1]) (by decide))
      (int_sq_le_bound x.2.2.1 2 (by nlinarith [hcb.2.2.1]) (by decide))
      (int_sq_le_bound x.2.2.2.1 2 (by nlinarith [hcb.2.2.2.1]) (by decide))
      (int_sq_le_bound x.2.2.2.2.1 2 (by nlinarith [hcb.2.2.2.2.1]) (by decide))
      (int_sq_le_bound x.2.2.2.2.2 2 (by nlinarith [hcb.2.2.2.2.2]) (by decide))
      hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    change _ ∧ ((cyc9Mod2Step (cyc9Neg cyc9One))^[3]) x = cyc9Zero ∧
      ((cyc9Mod2Step cyc9Zeta)^[7]) x = cyc9Zero
    exact ⟨hchk.1.1, hchk.1.2, hchk.2⟩
  have hdesc_box : ∀ m : Cyc9, ∀ T : ℕ, (∀ y : Cyc9, (T + 1 : ℤ) ≤ cyc9A y →
      cyc9A (cyc9Mod2Step m y) < cyc9A y) →
      ∀ n : ℕ, ∀ x : Cyc9, (cyc9A x).natAbs = n →
        ∃ k : ℕ, cyc9A (((cyc9Mod2Step m)^[k]) x) ≤ T := by
    intro m T hdrop n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hle : cyc9A x ≤ T
      · exact ⟨0, by simpa using hle⟩
      · have hlt := hdrop x (by omega)
        have hnn := cyc9A_nonneg (cyc9Mod2Step m x)
        have hnat : (cyc9A (cyc9Mod2Step m x)).natAbs < n := by omega
        rcases ih _ hnat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  refine ⟨⟨h1fix, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    rcases hdesc_box cyc9One 3
      (fun y hy => (cyc9Mod2_drop_thresholds (x := y)).1 (Or.inl rfl) hy)
      (cyc9A x).natAbs x rfl with ⟨k, hk⟩
    exact ⟨2 + k, by rw [Function.iterate_add_apply]; exact (hsmall _ hk).1⟩
  · intro x
    rcases hdesc_box (cyc9Neg cyc9One) 3
      (fun y hy => (cyc9Mod2_drop_thresholds (x := y)).1 (Or.inr (Or.inl rfl)) hy)
      (cyc9A x).natAbs x rfl with ⟨k, hk⟩
    exact ⟨3 + k, by rw [Function.iterate_add_apply]; exact (hsmall _ hk).2.1⟩
  · intro x
    rcases hdesc_box cyc9Zeta 3
      (fun y hy => (cyc9Mod2_drop_thresholds (x := y)).1 (Or.inr (Or.inr rfl)) hy)
      (cyc9A x).natAbs x rfl with ⟨k, hk⟩
    exact ⟨7 + k, by rw [Function.iterate_add_apply]; exact (hsmall _ hk).2.2⟩
  · intro x
    exact hdesc_box cyc9OnePlusZeta 419
      (fun y hy => (cyc9Mod2_drop_thresholds (x := y)).2 rfl hy)
      (cyc9A x).natAbs x rfl
  · have hshift : ∀ m x q : Cyc9, (m.1 % 2 = 1 ∧ m.2.1 % 2 = 0 ∧ m.2.2.1 % 2 = 0 ∧
          m.2.2.2.1 % 2 = 0 ∧ m.2.2.2.2.1 % 2 = 0 ∧ m.2.2.2.2.2 % 2 = 0) →
        (x.1 % 2 = 1 ∧ x.2.1 % 2 = 0 ∧ x.2.2.1 % 2 = 0 ∧
          x.2.2.2.1 % 2 = 0 ∧ x.2.2.2.2.1 % 2 = 0 ∧ x.2.2.2.2.2 % 2 = 0) →
        cyc9Mod2Step m (cyc9Add x (cyc9Scale 2 q)) =
          cyc9Add (cyc9Mod2Step m x) (cyc9Mul m q) := by
      intro m x q hm hx
      have hnd1 : ¬ (x.1 % 2 = 0 ∧ x.2.1 % 2 = 0 ∧ x.2.2.1 % 2 = 0 ∧
          x.2.2.2.1 % 2 = 0 ∧ x.2.2.2.2.1 % 2 = 0 ∧ x.2.2.2.2.2 % 2 = 0) := by omega
      have hnd2 : ¬ ((x.1 + 2 * q.1) % 2 = 0 ∧ (x.2.1 + 2 * q.2.1) % 2 = 0 ∧
          (x.2.2.1 + 2 * q.2.2.1) % 2 = 0 ∧ (x.2.2.2.1 + 2 * q.2.2.2.1) % 2 = 0 ∧
          (x.2.2.2.2.1 + 2 * q.2.2.2.2.1) % 2 = 0 ∧ (x.2.2.2.2.2 + 2 * q.2.2.2.2.2) % 2 = 0) := by
        omega
      have hite2 : cyc9Mod2Step m (x.1 + 2 * q.1, x.2.1 + 2 * q.2.1, x.2.2.1 + 2 * q.2.2.1,
          x.2.2.2.1 + 2 * q.2.2.2.1, x.2.2.2.2.1 + 2 * q.2.2.2.2.1,
          x.2.2.2.2.2 + 2 * q.2.2.2.2.2) =
          cyc9Div2 (cyc9Add (cyc9Mul m (x.1 + 2 * q.1, x.2.1 + 2 * q.2.1, x.2.2.1 + 2 * q.2.2.1,
            x.2.2.2.1 + 2 * q.2.2.2.1, x.2.2.2.2.1 + 2 * q.2.2.2.2.1,
            x.2.2.2.2.2 + 2 * q.2.2.2.2.2))
            (cyc9Rem2 (cyc9Mul m (x.1 + 2 * q.1, x.2.1 + 2 * q.2.1, x.2.2.1 + 2 * q.2.2.1,
              x.2.2.2.1 + 2 * q.2.2.2.1, x.2.2.2.2.1 + 2 * q.2.2.2.2.1,
              x.2.2.2.2.2 + 2 * q.2.2.2.2.2)))) := by
        unfold cyc9Mod2Step; exact ite_eq_right_iff.mpr (fun ha => absurd ha hnd2)
      have hite1 : cyc9Mod2Step m x =
          cyc9Div2 (cyc9Add (cyc9Mul m x) (cyc9Rem2 (cyc9Mul m x))) := by
        unfold cyc9Mod2Step; split_ifs; rfl
      dsimp [cyc9Add, cyc9Scale]
      rw [hite2, hite1]
      rw [show cyc9Mul m (x.1 + 2 * q.1, x.2.1 + 2 * q.2.1, x.2.2.1 + 2 * q.2.2.1,
          x.2.2.2.1 + 2 * q.2.2.2.1, x.2.2.2.2.1 + 2 * q.2.2.2.2.1,
          x.2.2.2.2.2 + 2 * q.2.2.2.2.2) =
        cyc9Add (cyc9Mul m x) (cyc9Scale 2 (cyc9Mul m q)) by
          rcases m with ⟨m0, m1, m2, m3, m4, m5⟩
          rcases x with ⟨x0, x1, x2, x3, x4, x5⟩
          rcases q with ⟨q0, q1, q2, q3, q4, q5⟩
          dsimp [cyc9Mul, cyc9Add, cyc9Scale]; ext <;> ring]
      dsimp [cyc9Div2, cyc9Add, cyc9Scale, cyc9Rem2]
      ext <;> dsimp only <;> omega
    have hiter3 : ∀ k (q : Cyc9),
        ((cyc9Mod2Step (3, 0, 0, 0, 0, 0))^[k])
          (cyc9Add (cyc9Neg cyc9One) (cyc9Mul (cyc9Pow (2, 0, 0, 0, 0, 0) k) q)) =
          cyc9Add (cyc9Neg cyc9One) (cyc9Mul (cyc9Pow (3, 0, 0, 0, 0, 0) k) q) := by
      intro k
      induction k with
      | zero => intro q; simp [cyc9Pow, cyc9Mul_one_left]
      | succ k ih =>
        intro q
        have hpow_mul : cyc9Pow (2, 0, 0, 0, 0, 0) (k + 1) =
            cyc9Mul (cyc9Pow (2, 0, 0, 0, 0, 0) k) (2, 0, 0, 0, 0, 0) := rfl
        have h2q : cyc9Mul (cyc9Pow (2, 0, 0, 0, 0, 0) (k + 1)) q =
            cyc9Scale 2 (cyc9Mul (cyc9Pow (2, 0, 0, 0, 0, 0) k) q) := by
          rw [hpow_mul, cyc9Mul_assoc, cyc9Mul_comm (2, 0, 0, 0, 0, 0) q, ← cyc9Mul_assoc]
          have hs : ∀ w : Cyc9, cyc9Mul w (2, 0, 0, 0, 0, 0) = cyc9Scale 2 w := by
            intro w; rcases w with ⟨w0, w1, w2, w3, w4, w5⟩
            dsimp [cyc9Mul, cyc9Scale]; ext <;> ring
          rw [hs]
        rw [Function.iterate_succ_apply, h2q]
        rw [hshift (3, 0, 0, 0, 0, 0) (cyc9Neg cyc9One) _ (by decide) (by decide)]
        have h3fix : cyc9Mod2Step (3, 0, 0, 0, 0, 0) (cyc9Neg cyc9One) = cyc9Neg cyc9One := by
          decide
        rw [h3fix]
        have hcomm : cyc9Mul (3, 0, 0, 0, 0, 0) (cyc9Mul (cyc9Pow (2, 0, 0, 0, 0, 0) k) q) =
            cyc9Mul (cyc9Pow (2, 0, 0, 0, 0, 0) k) (cyc9Mul (3, 0, 0, 0, 0, 0) q) := by
          rw [← cyc9Mul_assoc, cyc9Mul_comm (3, 0, 0, 0, 0, 0), cyc9Mul_assoc]
        rw [hcomm, ih (cyc9Mul (3, 0, 0, 0, 0, 0) q)]
        have h3pow : cyc9Mul (cyc9Pow (3, 0, 0, 0, 0, 0) k) (cyc9Mul (3, 0, 0, 0, 0, 0) q) =
            cyc9Mul (cyc9Pow (3, 0, 0, 0, 0, 0) (k + 1)) q := by
          rw [← cyc9Mul_assoc]; rfl
        rw [h3pow]
    intro k
    have h64 : cyc9Norm (2, 0, 0, 0, 0, 0) = 64 := by decide
    have h729 : cyc9Norm (3, 0, 0, 0, 0, 0) = 729 := by decide
    refine ⟨?_, ?_, ?_⟩
    · simpa [cyc9Mul_one_right] using hiter3 k cyc9One
    · rw [cyc9Norm_pow, h64]
    · rw [cyc9Norm_pow, h729]

end Cyc9Algebra

/-!
===============================================================================
§2. TOTALLY REAL BIQUADRATIC RING `ℤ[√2, √3]` (`Gal = ℤ/2ℤ × ℤ/2ℤ`, RANK-3 UNITS)
===============================================================================
-/

section Biquad23Algebra

/-- Elements of `ℤ[√2, √3]` represented as `(a, b, c, d)` for `a + b√2 + c√3 + d√6`. -/
abbrev Biquad23 := ℤ × ℤ × ℤ × ℤ

def biquadZero : Biquad23 := (0, 0, 0, 0)
def biquadOne : Biquad23 := (1, 0, 0, 0)
def biquadSqrt2 : Biquad23 := (0, 1, 0, 0)
def biquadSqrt3 : Biquad23 := (0, 0, 1, 0)
def biquadSqrt6 : Biquad23 := (0, 0, 0, 1)

def biquadU2 : Biquad23 := (1, 1, 0, 0)
def biquadU2Inv : Biquad23 := (-1, 1, 0, 0)
def biquadU3 : Biquad23 := (2, 0, 1, 0)
def biquadU3Inv : Biquad23 := (2, 0, -1, 0)
def biquadU6 : Biquad23 := (5, 0, 0, 2)
def biquadU6Inv : Biquad23 := (5, 0, 0, -2)

def biquadAdd (x y : Biquad23) : Biquad23 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

def biquadNeg (x : Biquad23) : Biquad23 := (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2)
def biquadSub (x y : Biquad23) : Biquad23 := biquadAdd x (biquadNeg y)
def biquadScale (c : ℤ) (x : Biquad23) : Biquad23 := (c * x.1, c * x.2.1, c * x.2.2.1, c * x.2.2.2)

def biquadMul (x y : Biquad23) : Biquad23 :=
  let (a0, b0, c0, d0) := x
  let (a1, b1, c1, d1) := y
  (a0 * a1 + 2 * b0 * b1 + 3 * c0 * c1 + 6 * d0 * d1,
   a0 * b1 + b0 * a1 + 3 * c0 * d1 + 3 * d0 * c1,
   a0 * c1 + c0 * a1 + 2 * b0 * d1 + 2 * d0 * b1,
   a0 * d1 + d0 * a1 + b0 * c1 + c0 * b1)

def biquadPow (x : Biquad23) : ℕ → Biquad23
  | 0 => biquadOne
  | n + 1 => biquadMul (biquadPow x n) x

def biquadPowZ (u uinv : Biquad23) (z : ℤ) : Biquad23 :=
  if 0 ≤ z then biquadPow u z.natAbs else biquadPow uinv z.natAbs

theorem biquadAdd_comm (x y : Biquad23) : biquadAdd x y = biquadAdd y x := by
  rcases x with ⟨a0, b0, c0, d0⟩; rcases y with ⟨a1, b1, c1, d1⟩
  dsimp [biquadAdd]; ext <;> ring

theorem biquadAdd_assoc (x y z : Biquad23) :
    biquadAdd (biquadAdd x y) z = biquadAdd x (biquadAdd y z) := by
  rcases x with ⟨a0, b0, c0, d0⟩; rcases y with ⟨a1, b1, c1, d1⟩
  rcases z with ⟨a2, b2, c2, d2⟩
  dsimp [biquadAdd]; ext <;> ring

theorem biquadMul_comm (x y : Biquad23) : biquadMul x y = biquadMul y x := by
  rcases x with ⟨a0, b0, c0, d0⟩; rcases y with ⟨a1, b1, c1, d1⟩
  dsimp [biquadMul]; ext <;> ring

theorem biquadMul_assoc (x y z : Biquad23) :
    biquadMul (biquadMul x y) z = biquadMul x (biquadMul y z) := by
  rcases x with ⟨a0, b0, c0, d0⟩; rcases y with ⟨a1, b1, c1, d1⟩
  rcases z with ⟨a2, b2, c2, d2⟩
  dsimp [biquadMul]; ext <;> ring

theorem biquadMul_one_left (x : Biquad23) : biquadMul biquadOne x = x := by
  rcases x with ⟨a, b, c, d⟩; dsimp [biquadMul, biquadOne]; ext <;> ring

theorem biquadMul_one_right (x : Biquad23) : biquadMul x biquadOne = x := by
  rw [biquadMul_comm, biquadMul_one_left]

theorem biquadMul_add (x y z : Biquad23) :
    biquadMul x (biquadAdd y z) = biquadAdd (biquadMul x y) (biquadMul x z) := by
  rcases x with ⟨a0, b0, c0, d0⟩; rcases y with ⟨a1, b1, c1, d1⟩
  rcases z with ⟨a2, b2, c2, d2⟩
  dsimp [biquadMul, biquadAdd]; ext <;> ring

theorem biquadAdd_mul (x y z : Biquad23) :
    biquadMul (biquadAdd x y) z = biquadAdd (biquadMul x z) (biquadMul y z) := by
  rw [biquadMul_comm, biquadMul_add, biquadMul_comm x z, biquadMul_comm y z]

theorem biquadMul_scale_left (c : ℤ) (x y : Biquad23) :
    biquadMul (biquadScale c x) y = biquadScale c (biquadMul x y) := by
  rcases x with ⟨a0, b0, c0, d0⟩; rcases y with ⟨a1, b1, c1, d1⟩
  dsimp [biquadMul, biquadScale]; ext <;> ring

theorem biquadPow_add (x : Biquad23) (m n : ℕ) :
    biquadPow x (m + n) = biquadMul (biquadPow x m) (biquadPow x n) := by
  induction n with
  | zero => simp [biquadPow, biquadMul_one_right]
  | succ n ih => rw [← Nat.add_assoc, biquadPow, ih, biquadPow, biquadMul_assoc]

/-- Klein-4 Galois group `Gal(ℚ(√2, √3)/ℚ) ≅ ℤ/2ℤ × ℤ/2ℤ`. -/
def biquadS2 (x : Biquad23) : Biquad23 := (x.1, -x.2.1, x.2.2.1, -x.2.2.2)
def biquadS3 (x : Biquad23) : Biquad23 := (x.1, x.2.1, -x.2.2.1, -x.2.2.2)
def biquadS6 (x : Biquad23) : Biquad23 := (x.1, -x.2.1, -x.2.2.1, x.2.2.2)

theorem biquadS2_mul (x y : Biquad23) :
    biquadS2 (biquadMul x y) = biquadMul (biquadS2 x) (biquadS2 y) := by
  rcases x with ⟨a0, b0, c0, d0⟩; rcases y with ⟨a1, b1, c1, d1⟩
  dsimp [biquadS2, biquadMul]; ext <;> ring

theorem biquadS3_mul (x y : Biquad23) :
    biquadS3 (biquadMul x y) = biquadMul (biquadS3 x) (biquadS3 y) := by
  rcases x with ⟨a0, b0, c0, d0⟩; rcases y with ⟨a1, b1, c1, d1⟩
  dsimp [biquadS3, biquadMul]; ext <;> ring

theorem biquadS6_mul (x y : Biquad23) :
    biquadS6 (biquadMul x y) = biquadMul (biquadS6 x) (biquadS6 y) := by
  rcases x with ⟨a0, b0, c0, d0⟩; rcases y with ⟨a1, b1, c1, d1⟩
  dsimp [biquadS6, biquadMul]; ext <;> ring

theorem biquadGalois_klein4 (x : Biquad23) (a b : ℤ) :
    biquadS2 (biquadS2 x) = x ∧
    biquadS3 (biquadS3 x) = x ∧
    biquadS6 (biquadS6 x) = x ∧
    biquadS6 x = biquadS2 (biquadS3 x) ∧
    biquadS2 (biquadS3 x) = biquadS3 (biquadS2 x) ∧
    biquadS2 (a, 0, b, 0) = (a, 0, b, 0) ∧
    biquadS3 (a, b, 0, 0) = (a, b, 0, 0) ∧
    biquadS6 (a, 0, 0, b) = (a, 0, 0, b) := by
  rcases x with ⟨x0, x1, x2, x3⟩
  dsimp [biquadS2, biquadS3, biquadS6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp

/-- Relative norm `N_{ℚ(√2,√3)/ℚ(√2)}(x) = x · σ_3(x) ∈ ℤ[√2]` as `(u, v)`. -/
def biquadRel2 (x : Biquad23) : ℤ × ℤ :=
  let p := biquadMul x (biquadS3 x)
  (p.1, p.2.1)

theorem biquadRel2_exact (x : Biquad23) :
    biquadMul x (biquadS3 x) = ((biquadRel2 x).1, (biquadRel2 x).2, 0, 0) := by
  rcases x with ⟨a, b, c, d⟩
  dsimp [biquadRel2, biquadMul, biquadS3]; ext <;> ring

theorem biquadRel2_mul (x y : Biquad23) :
    biquadRel2 (biquadMul x y) =
      ((biquadRel2 x).1 * (biquadRel2 y).1 + 2 * (biquadRel2 x).2 * (biquadRel2 y).2,
       (biquadRel2 x).1 * (biquadRel2 y).2 + (biquadRel2 x).2 * (biquadRel2 y).1) := by
  have hinj : ∀ p q : ℤ × ℤ, (p.1, p.2, (0 : ℤ), (0 : ℤ)) = (q.1, q.2, 0, 0) → p = q := by
    rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq
    exact Prod.ext (congrArg (fun z : Biquad23 => z.1) hpq)
      (congrArg (fun z : Biquad23 => z.2.1) hpq)
  apply hinj
  rw [← biquadRel2_exact]
  have hr : ((biquadRel2 x).1 * (biquadRel2 y).1 + 2 * (biquadRel2 x).2 * (biquadRel2 y).2,
      (biquadRel2 x).1 * (biquadRel2 y).2 + (biquadRel2 x).2 * (biquadRel2 y).1,
      (0 : ℤ), (0 : ℤ)) =
      biquadMul ((biquadRel2 x).1, (biquadRel2 x).2, 0, 0)
        ((biquadRel2 y).1, (biquadRel2 y).2, 0, 0) := by
    dsimp [biquadMul]; ext <;> ring
  rw [hr, ← biquadRel2_exact x, ← biquadRel2_exact y, biquadS3_mul]
  have hc : ∀ a b c d : Biquad23,
      biquadMul (biquadMul a b) (biquadMul c d) = biquadMul (biquadMul a c) (biquadMul b d) := by
    intro a b c d
    rw [biquadMul_assoc, ← biquadMul_assoc b c d, biquadMul_comm b c, biquadMul_assoc c b d,
      ← biquadMul_assoc]
  rw [hc x y (biquadS3 x) (biquadS3 y)]

/-- Exact field norm `N_{ℚ(√2,√3)/ℚ}(x) = u^2 - 2 v^2` (sign-indefinite!). -/
def biquadNorm (x : Biquad23) : ℤ :=
  let (u, v) := biquadRel2 x
  u * u - 2 * v * v

theorem biquadNorm_mul (x y : Biquad23) : biquadNorm (biquadMul x y) = biquadNorm x * biquadNorm y := by
  dsimp [biquadNorm]; rw [biquadRel2_mul]; dsimp only; ring

theorem biquadNorm_pow (x : Biquad23) (n : ℕ) : biquadNorm (biquadPow x n) = (biquadNorm x) ^ n := by
  induction n with
  | zero => simp [biquadPow]; decide
  | succ n ih => rw [biquadPow, biquadNorm_mul, ih, pow_succ]

theorem biquadNorm_galois (x : Biquad23) :
    biquadNorm (biquadS2 x) = biquadNorm x ∧
    biquadNorm (biquadS3 x) = biquadNorm x ∧
    biquadNorm (biquadS6 x) = biquadNorm x := by
  rcases x with ⟨a, b, c, d⟩
  refine ⟨?_, ?_, ?_⟩ <;> dsimp [biquadNorm, biquadRel2, biquadS2, biquadS3, biquadS6, biquadMul] <;>
    ring

theorem biquadNorm_sign_indefinite :
    biquadNorm biquadU2 = 1 ∧
    biquadNorm biquadU3 = 1 ∧
    biquadNorm biquadU6 = 1 ∧
    biquadNorm (1, 1, 1, 0) = -8 ∧
    biquadNorm biquadSqrt2 = 4 ∧
    biquadNorm biquadSqrt3 = 9 ∧
    biquadNorm (2, 0, 0, 0) = 16 ∧
    biquadNorm (3, 0, 0, 0) = 81 := by
  decide

private theorem int_sq_eq_two_sq_zero {u v : ℤ} (h : u * u = 2 * v * v) : u = 0 ∧ v = 0 := by
  have hdesc : ∀ n : ℕ, ∀ u v : ℤ, u.natAbs = n → u * u = 2 * v * v → u = 0 ∧ v = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u v hn huv
      by_cases hu0 : u = 0
      · exact ⟨hu0, by nlinarith⟩
      · have huv' : u * u = 2 * (v * v) := by linarith
        have hu2 : u % 2 = 0 := by
          by_contra hne
          have h1 : u % 2 = 1 := by omega
          obtain ⟨q, rfl⟩ : ∃ q, u = 2 * q + 1 := ⟨u / 2, by omega⟩
          have hsq : (2 * q + 1) * (2 * q + 1) = 2 * (2 * q * q + 2 * q) + 1 := by ring
          rw [hsq] at huv'
          omega
        obtain ⟨u', rfl⟩ : ∃ u', u = 2 * u' := ⟨u / 2, by omega⟩
        have hv2' : v * v = 2 * (u' * u') := by linarith
        have hv_ev : v % 2 = 0 := by
          by_contra hne
          obtain ⟨q, rfl⟩ : ∃ q, v = 2 * q + 1 := ⟨v / 2, by omega⟩
          have hsq : (2 * q + 1) * (2 * q + 1) = 2 * (2 * q * q + 2 * q) + 1 := by ring
          rw [hsq] at hv2'
          omega
        obtain ⟨v', rfl⟩ : ∃ v', v = 2 * v' := ⟨v / 2, by omega⟩
        have hu'v' : u' * u' = 2 * v' * v' := by linarith
        have hlt : u'.natAbs < n := by omega
        rcases ih u'.natAbs hlt u' v' rfl hu'v' with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
  exact hdesc u.natAbs u v rfl h

/-- Reduced positive-definite trace quadratic form `biquadA x = biquadTrPos x / 4 = a^2 + 2b^2 + 3c^2 + 6d^2`. -/
def biquadA (x : Biquad23) : ℤ :=
  x.1 * x.1 + 2 * x.2.1 * x.2.1 + 3 * x.2.2.1 * x.2.2.1 + 6 * x.2.2.2 * x.2.2.2

def biquadTrPos (x : Biquad23) : ℤ := 4 * biquadA x

def biquadBilin2 (x y : Biquad23) : ℤ := biquadA (biquadAdd x y) - biquadA x - biquadA y

theorem biquadTrPos_eq_sum_galois_sq (x : Biquad23) :
    biquadTrPos x =
      ((biquadMul x x).1 + (biquadMul (biquadS2 x) (biquadS2 x)).1 +
       (biquadMul (biquadS3 x) (biquadS3 x)).1 + (biquadMul (biquadS6 x) (biquadS6 x)).1) := by
  rcases x with ⟨a, b, c, d⟩
  dsimp [biquadTrPos, biquadA, biquadMul, biquadS2, biquadS3, biquadS6]; ring

theorem biquadA_nonneg (x : Biquad23) : 0 ≤ biquadA x := by
  dsimp [biquadA]
  nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2.1, sq_nonneg x.2.2.2]

theorem biquadA_eq_zero_iff (x : Biquad23) : biquadA x = 0 ↔ x = biquadZero := by
  constructor
  · intro h
    rcases x with ⟨a, b, c, d⟩; dsimp [biquadA] at h
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    subst ha; subst hb; subst hc; subst hd; rfl
  · rintro rfl; decide

/-- `3`-adic infinite descent proving `ℤ[√2, √3]` is an integral domain (`N(x) = 0 ↔ x = 0`). -/
theorem biquadNorm_eq_zero_iff (x : Biquad23) : biquadNorm x = 0 ↔ x = biquadZero := by
  constructor
  · intro hnorm
    have hdesc : ∀ n : ℕ, ∀ z : Biquad23, (biquadA z).natAbs = n → biquadNorm z = 0 →
        z = biquadZero := by
      intro n; induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro z hn hnz
        by_cases hz0 : z = biquadZero
        · exact hz0
        · have hrel0 : (biquadRel2 z).1 = 0 ∧ (biquadRel2 z).2 = 0 :=
            int_sq_eq_two_sq_zero (by dsimp [biquadNorm] at hnz; linarith)
          rcases z with ⟨a, b, c, d⟩
          dsimp [biquadRel2, biquadMul, biquadS3] at hrel0
          have eq1 : a * a + 2 * b * b = 3 * (c * c + 2 * d * d) := by linarith [hrel0.1]
          have eq2 : a * b = 3 * (c * d) := by linarith [hrel0.2]
          have hmod3_zero : ∀ u v : ℤ, (u * u + 2 * v * v) % 3 = 0 → (u * v) % 3 = 0 →
              u % 3 = 0 ∧ v % 3 = 0 := by
            intro u v hs hp
            have hcases : (u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) ∧
                (v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2) := by omega
            have hu_eq : u = 3 * (u / 3) + u % 3 := by omega
            have hv_eq : v = 3 * (v / 3) + v % 3 := by omega
            have hsq3 : (u * u + 2 * v * v) % 3 = ((u % 3) ^ 2 + 2 * (v % 3) ^ 2) % 3 := by
              have hpol : u * u + 2 * v * v - ((u % 3) ^ 2 + 2 * (v % 3) ^ 2) =
                  3 * (3 * (u / 3) ^ 2 + 2 * (u / 3) * (u % 3) +
                    6 * (v / 3) ^ 2 + 4 * (v / 3) * (v % 3)) := by
                calc u * u + 2 * v * v - ((u % 3) ^ 2 + 2 * (v % 3) ^ 2)
                    = (3 * (u / 3) + u % 3) * (3 * (u / 3) + u % 3) +
                      2 * (3 * (v / 3) + v % 3) * (3 * (v / 3) + v % 3) -
                      ((u % 3) ^ 2 + 2 * (v % 3) ^ 2) := by rw [← hu_eq, ← hv_eq]
                  _ = _ := by ring
              omega
            have hp3 : (u * v) % 3 = ((u % 3) * (v % 3)) % 3 := by
              have hpol : u * v - (u % 3) * (v % 3) =
                  3 * (3 * (u / 3) * (v / 3) + (u / 3) * (v % 3) + (v / 3) * (u % 3)) := by
                calc u * v - (u % 3) * (v % 3)
                    = (3 * (u / 3) + u % 3) * (3 * (v / 3) + v % 3) - (u % 3) * (v % 3) := by
                        rw [← hu_eq, ← hv_eq]
                  _ = _ := by ring
              omega
            rcases hcases with ⟨hu | hu | hu, hv | hv | hv⟩ <;>
              rw [hu, hv] at hsq3 hp3 <;> omega
          have hab3 := hmod3_zero a b (by omega) (by omega)
          obtain ⟨a', rfl⟩ : ∃ a', a = 3 * a' := ⟨a / 3, by omega⟩
          obtain ⟨b', rfl⟩ : ∃ b', b = 3 * b' := ⟨b / 3, by omega⟩
          have eq1' : c * c + 2 * d * d = 3 * (a' * a' + 2 * b' * b') := by linarith
          have eq2' : c * d = 3 * (a' * b') := by linarith
          have hcd3 := hmod3_zero c d (by omega) (by omega)
          obtain ⟨c', rfl⟩ : ∃ c', c = 3 * c' := ⟨c / 3, by omega⟩
          obtain ⟨d', rfl⟩ : ∃ d', d = 3 * d' := ⟨d / 3, by omega⟩
          have hA_pos : 0 < biquadA (3 * a', 3 * b', 3 * c', 3 * d') := by
            have hne := mt (biquadA_eq_zero_iff (3 * a', 3 * b', 3 * c', 3 * d')).mp hz0
            exact lt_of_le_of_ne (biquadA_nonneg _) (Ne.symm hne)
          have hA_eq : biquadA (3 * a', 3 * b', 3 * c', 3 * d') = 9 * biquadA (a', b', c', d') := by
            dsimp [biquadA]; ring
          have hnn' := biquadA_nonneg (a', b', c', d')
          have hlt : (biquadA (a', b', c', d')).natAbs < n := by omega
          have hnz' : biquadNorm (a', b', c', d') = 0 := by
            have h9 : biquadNorm (3 * a', 3 * b', 3 * c', 3 * d') =
                81 * biquadNorm (a', b', c', d') := by
              dsimp [biquadNorm, biquadRel2, biquadMul, biquadS3]; ring
            omega
          have hrec := ih (biquadA (a', b', c', d')).natAbs hlt (a', b', c', d') rfl hnz'
          simp only [biquadZero, Prod.mk.injEq] at hrec
          rcases hrec with ⟨rfl, rfl, rfl, rfl⟩
          rfl
    exact hdesc (biquadA x).natAbs x rfl hnorm
  · rintro rfl; decide

theorem biquadMul_cancel_left {a b c : Biquad23} (ha : a ≠ biquadZero)
    (h : biquadMul a b = biquadMul a c) : b = c := by
  have hsub : biquadMul a (biquadSub b c) = biquadZero := by
    rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩; rcases c with ⟨c0, c1, c2, c3⟩
    have h0 := congrArg (fun z : Biquad23 => z.1) h
    have h1 := congrArg (fun z : Biquad23 => z.2.1) h
    have h2 := congrArg (fun z : Biquad23 => z.2.2.1) h
    have h3 := congrArg (fun z : Biquad23 => z.2.2.2) h
    dsimp [biquadMul] at h0 h1 h2 h3
    dsimp [biquadMul, biquadSub, biquadAdd, biquadNeg, biquadZero]
    simp only [Prod.mk.injEq]; refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hn : biquadNorm (biquadMul a (biquadSub b c)) = 0 := by rw [hsub]; decide
  rw [biquadNorm_mul, mul_eq_zero] at hn
  rcases hn with ha0 | hbc0
  · exact absurd ((biquadNorm_eq_zero_iff a).mp ha0) ha
  · have hbc := (biquadNorm_eq_zero_iff (biquadSub b c)).mp hbc0
    rcases b with ⟨b0, b1, b2, b3⟩; rcases c with ⟨c0, c1, c2, c3⟩
    simp only [biquadSub, biquadAdd, biquadNeg, biquadZero, Prod.mk.injEq] at hbc
    rcases hbc with ⟨e0, e1, e2, e3⟩
    simp only [Prod.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega⟩

theorem biquadA_galois (x : Biquad23) :
    biquadA (biquadS2 x) = biquadA x ∧
    biquadA (biquadS3 x) = biquadA x ∧
    biquadA (biquadS6 x) = biquadA x ∧
    biquadA (biquadNeg x) = biquadA x := by
  rcases x with ⟨a, b, c, d⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [biquadA, biquadS2, biquadS3, biquadS6, biquadNeg] <;> ring

theorem biquadA_scale (c : ℤ) (x : Biquad23) : biquadA (biquadScale c x) = c * c * biquadA x := by
  rcases x with ⟨a, b, c0, d⟩; dsimp [biquadA, biquadScale]; ring

theorem biquadA_mul_sqrt2 (x : Biquad23) : biquadA (biquadMul biquadSqrt2 x) = 2 * biquadA x := by
  rcases x with ⟨a, b, c, d⟩; dsimp [biquadA, biquadMul, biquadSqrt2]; ring

theorem biquadA_mul_sqrt3 (x : Biquad23) : biquadA (biquadMul biquadSqrt3 x) = 3 * biquadA x := by
  rcases x with ⟨a, b, c, d⟩; dsimp [biquadA, biquadMul, biquadSqrt3]; ring

theorem biquadA_mul_unit_bounds (x : Biquad23) :
    biquadA (biquadMul biquadU2 x) ≤ 6 * biquadA x ∧
    biquadA (biquadMul biquadU3 x) ≤ 14 * biquadA x ∧
    biquadA (biquadMul biquadU6 x) ≤ 98 * biquadA x := by
  rcases x with ⟨a, b, c, d⟩
  dsimp [biquadA, biquadMul, biquadU2, biquadU3, biquadU6]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 3 * (6 * (a * a + 2 * b * b) -
        ((a + 2 * b) * (a + 2 * b) + 2 * (a + b) * (a + b))) =
        (3 * a - 4 * b) ^ 2 + 2 * b ^ 2 := by ring
    have h2 : 3 * (6 * (3 * c * c + 6 * d * d) -
        (3 * (c + 2 * d) * (c + 2 * d) + 6 * (c + d) * (c + d))) =
        3 * ((3 * c - 4 * d) ^ 2 + 2 * d ^ 2) := by ring
    nlinarith [sq_nonneg (3 * a - 4 * b), sq_nonneg b, sq_nonneg (3 * c - 4 * d), sq_nonneg d]
  · have h1 : 7 * (14 * (a * a + 3 * c * c) -
        ((2 * a + 3 * c) * (2 * a + 3 * c) + 3 * (2 * c + a) * (2 * c + a))) =
        (7 * a - 12 * c) ^ 2 + 3 * c ^ 2 := by ring
    have h2 : 7 * (14 * (2 * b * b + 6 * d * d) -
        (2 * (2 * b + 3 * d) * (2 * b + 3 * d) + 6 * (2 * d + b) * (2 * d + b))) =
        2 * ((7 * b - 12 * d) ^ 2 + 3 * d ^ 2) := by ring
    nlinarith [sq_nonneg (7 * a - 12 * c), sq_nonneg c, sq_nonneg (7 * b - 12 * d), sq_nonneg d]
  · have h1 : 49 * (98 * (a * a + 6 * d * d) -
        ((5 * a + 12 * d) * (5 * a + 12 * d) + 6 * (5 * d + 2 * a) * (5 * d + 2 * a))) =
        (49 * a - 120 * d) ^ 2 + 6 * d ^ 2 := by ring
    have h2 : 49 * (98 * (2 * b * b + 3 * c * c) -
        (2 * (5 * b + 6 * c) * (5 * b + 6 * c) + 3 * (5 * c + 4 * b) * (5 * c + 4 * b))) =
        2 * (49 * b - 60 * c) ^ 2 + 3 * c ^ 2 := by ring
    nlinarith [sq_nonneg (49 * a - 120 * d), sq_nonneg d, sq_nonneg (49 * b - 60 * c), sq_nonneg c]

theorem biquadBilin2_sq_le (x y : Biquad23) :
    biquadBilin2 x y ^ 2 ≤ 4 * biquadA x * biquadA y := by
  have hdisc : ∀ t : ℤ, 0 ≤ t * t * biquadA x + t * biquadBilin2 x y + biquadA y := by
    intro t
    have hid : t * t * biquadA x + t * biquadBilin2 x y + biquadA y =
        biquadA (biquadAdd (biquadScale t x) y) := by
      rcases x with ⟨a0, b0, c0, d0⟩; rcases y with ⟨a1, b1, c1, d1⟩
      dsimp [biquadBilin2, biquadA, biquadAdd, biquadScale]; ring
    rw [hid]; exact biquadA_nonneg _
  by_cases hx : biquadA x = 0
  · have hx0 : x = biquadZero := (biquadA_eq_zero_iff x).mp hx
    have hb : biquadBilin2 x y = 0 := by
      rw [hx0]; rcases y with ⟨a1, b1, c1, d1⟩
      dsimp [biquadBilin2, biquadA, biquadAdd, biquadZero]; ring
    rw [hb, hx]; norm_num
  · have hval := biquadA_nonneg (biquadAdd (biquadScale (biquadBilin2 x y) x)
        (biquadScale (-(2 * biquadA x)) y))
    have hid2 : biquadA (biquadAdd (biquadScale (biquadBilin2 x y) x)
          (biquadScale (-(2 * biquadA x)) y)) =
        biquadA x * (4 * biquadA x * biquadA y - biquadBilin2 x y ^ 2) := by
      rcases x with ⟨a0, b0, c0, d0⟩; rcases y with ⟨a1, b1, c1, d1⟩
      dsimp [biquadBilin2, biquadA, biquadAdd, biquadScale]; ring
    rw [hid2] at hval
    have hx_pos : 0 < biquadA x := lt_of_le_of_ne (biquadA_nonneg x) (Ne.symm hx)
    nlinarith

theorem biquadA_drop_of_bounds {q y s x : Biquad23}
    {d_den m_num m_den R : ℤ}
    (hq : d_den * biquadA q ≤ biquadA (biquadAdd y s))
    (hm : m_den * biquadA y ≤ m_num * biquadA x)
    (hs : biquadA s ≤ R)
    (hd_pos : 0 < d_den) (hm_pos : 0 < m_den) (hm_nn : 0 ≤ m_num)
    (_hr_nn : 0 ≤ R) (hx_nn : 0 ≤ biquadA x)
    (hnonneg : m_den * R ≤ (d_den * m_den - m_num) * biquadA x)
    (hquad : 4 * m_num * m_den * R * biquadA x <
      ((d_den * m_den - m_num) * biquadA x - m_den * R) ^ 2) :
    biquadA q < biquadA x := by
  have hcs := biquadBilin2_sq_le y s
  have hs_nn := biquadA_nonneg s
  have hcs_m : (m_den * biquadBilin2 y s) ^ 2 ≤ 4 * m_num * m_den * R * biquadA x := by
    have h1 : (m_den * biquadBilin2 y s) ^ 2 = m_den ^ 2 * biquadBilin2 y s ^ 2 := by ring
    have h2 : m_den ^ 2 * biquadBilin2 y s ^ 2 ≤ 4 * (m_den * biquadA y) * (m_den * biquadA s) := by
      nlinarith [sq_nonneg m_den]
    have hms := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ m_den)
    have hpd := mul_le_mul hm hms (mul_nonneg (by positivity) hs_nn) (mul_nonneg hm_nn hx_nn)
    linarith
  have hlin_b : m_den * biquadBilin2 y s < (d_den * m_den - m_num) * biquadA x - m_den * R := by
    by_contra hnot
    have hge : (d_den * m_den - m_num) * biquadA x - m_den * R ≤ m_den * biquadBilin2 y s := by
      linarith
    have hnon : 0 ≤ (d_den * m_den - m_num) * biquadA x - m_den * R := by linarith
    have hsq : ((d_den * m_den - m_num) * biquadA x - m_den * R) ^ 2 ≤
        (m_den * biquadBilin2 y s) ^ 2 := by nlinarith
    linarith
  have hsum : biquadA (biquadAdd y s) = biquadA y + biquadBilin2 y s + biquadA s := by
    dsimp [biquadBilin2]; ring
  have hm_sum : m_den * biquadA (biquadAdd y s) < d_den * m_den * biquadA x := by
    rw [hsum]
    have h4 : m_den * (biquadA y + biquadBilin2 y s + biquadA s) =
        m_den * biquadA y + m_den * biquadBilin2 y s + m_den * biquadA s := by ring
    nlinarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ m_den)]
  have hm1 := mul_le_mul_of_nonneg_left hq (le_of_lt hm_pos)
  have hlt : d_den * m_den * biquadA q < d_den * m_den * biquadA x := by linarith
  have hdm : 0 < d_den * m_den := mul_pos hd_pos hm_pos
  nlinarith

/-! ### Rank-3 Fundamental Unit Lattice `(1+√2)^i (2+√3)^j (5+2√6)^k` & Ramification of `(2), (3)` -/

private theorem biquadPow_mul_inv_eq_one {u uinv : Biquad23}
    (hinv : biquadMul u uinv = biquadOne) (n : ℕ) :
    biquadMul (biquadPow u n) (biquadPow uinv n) = biquadOne := by
  induction n with
  | zero => simp [biquadPow, biquadMul_one_left]
  | succ n ih =>
    rw [biquadPow, biquadPow, biquadMul_assoc, ← biquadMul_assoc u (biquadPow uinv n) uinv,
      biquadMul_comm u (biquadPow uinv n), biquadMul_assoc, hinv, biquadMul_one_right, ih]

private theorem biquadPow_gal {σ : Biquad23 → Biquad23}
    (hmul : ∀ x y, σ (biquadMul x y) = biquadMul (σ x) (σ y))
    (hone : σ biquadOne = biquadOne) (u : Biquad23) (n : ℕ) :
    σ (biquadPow u n) = biquadPow (σ u) n := by
  induction n with
  | zero => simp [biquadPow, hone]
  | succ n ih => rw [biquadPow, hmul, ih, biquadPow]

private theorem biquadPowZ_gal_self {σ : Biquad23 → Biquad23}
    (hmul : ∀ x y, σ (biquadMul x y) = biquadMul (σ x) (σ y))
    (hone : σ biquadOne = biquadOne)
    {u uinv : Biquad23} (hu : σ u = u) (huinv : σ uinv = uinv) (z : ℤ) :
    biquadMul (biquadPowZ u uinv z) (σ (biquadPowZ u uinv z)) = biquadPowZ u uinv (2 * z) := by
  unfold biquadPowZ
  split_ifs with h1 h2 h2
  · rw [biquadPow_gal hmul hone, hu, ← biquadPow_add]
    congr 1; omega
  · omega
  · omega
  · rw [biquadPow_gal hmul hone, huinv, ← biquadPow_add]
    congr 1; omega

private theorem biquadPowZ_gal_inv {σ : Biquad23 → Biquad23}
    (hmul : ∀ x y, σ (biquadMul x y) = biquadMul (σ x) (σ y))
    (hone : σ biquadOne = biquadOne)
    {u uinv : Biquad23} (hinv : biquadMul u uinv = biquadOne)
    (hu : σ u = uinv) (huinv : σ uinv = u) (z : ℤ) :
    biquadMul (biquadPowZ u uinv z) (σ (biquadPowZ u uinv z)) = biquadOne := by
  unfold biquadPowZ
  split_ifs
  · rw [biquadPow_gal hmul hone, hu, biquadPow_mul_inv_eq_one hinv]
  · rw [biquadPow_gal hmul hone, huinv, biquadMul_comm, biquadPow_mul_inv_eq_one hinv]

private theorem biquadPowZ_eq_one_zero {u uinv : Biquad23}
    (hinv : biquadMul u uinv = biquadOne)
    (hpos : ∀ n : ℕ, 0 < n → biquadPow u n ≠ biquadOne)
    {z : ℤ} (hz : biquadPowZ u uinv z = biquadOne) : z = 0 := by
  unfold biquadPowZ at hz
  split_ifs at hz with h0
  · by_contra hne
    have hgt : 0 < z.natAbs := by omega
    exact hpos z.natAbs hgt hz
  · have hgt : 0 < z.natAbs := by omega
    have hprod := biquadPow_mul_inv_eq_one hinv z.natAbs
    rw [hz, biquadMul_one_right] at hprod
    exact False.elim (hpos z.natAbs hgt hprod)

theorem biquad_rank3_unit_independence :
    (biquadMul biquadU2 biquadU2Inv = biquadOne ∧
      biquadMul biquadU3 biquadU3Inv = biquadOne ∧
      biquadMul biquadU6 biquadU6Inv = biquadOne) ∧
    (∀ i j k : ℤ,
      biquadMul (biquadPowZ biquadU2 biquadU2Inv i)
        (biquadMul (biquadPowZ biquadU3 biquadU3Inv j)
          (biquadPowZ biquadU6 biquadU6Inv k)) = biquadOne →
      i = 0 ∧ j = 0 ∧ k = 0) ∧
    (∀ n : ℕ,
      (4 : ℤ) ^ n ≤ 3 * biquadA (biquadPow biquadU2 n) ∧
      (9 : ℤ) ^ n ≤ 2 * biquadA (biquadPow biquadU3 n) ∧
      (49 : ℤ) ^ n ≤ 2 * biquadA (biquadPow biquadU6 n)) ∧
    (∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (B : ℤ) < biquadA (biquadPow biquadU2 n) ∧
      (B : ℤ) < biquadA (biquadPow biquadU3 n) ∧
      (B : ℤ) < biquadA (biquadPow biquadU6 n)) := by
  have hinv2 : biquadMul biquadU2 biquadU2Inv = biquadOne := by decide
  have hinv3 : biquadMul biquadU3 biquadU3Inv = biquadOne := by decide
  have hinv6 : biquadMul biquadU6 biquadU6Inv = biquadOne := by decide
  have hs3_one : biquadS3 biquadOne = biquadOne := by decide
  have hs2_one : biquadS2 biquadOne = biquadOne := by decide
  have hu2_pos : ∀ n : ℕ,
      1 ≤ (biquadPow biquadU2 n).1 ∧ (n : ℤ) ≤ (biquadPow biquadU2 n).2.1 ∧
      (biquadPow biquadU2 n).2.2.1 = 0 ∧ (biquadPow biquadU2 n).2.2.2 = 0 ∧
      (2 : ℤ) ^ n ≤ (biquadPow biquadU2 n).1 + 2 * (biquadPow biquadU2 n).2.1 := by
    intro n; induction n with
    | zero => dsimp [biquadPow, biquadOne]; norm_num
    | succ n ih =>
      rcases ih with ⟨ha, hb, hc, hd, h2n⟩
      rw [biquadPow]
      rcases hcur : biquadPow biquadU2 n with ⟨a0, b0, c0, d0⟩
      rw [hcur] at ha hb hc hd h2n
      dsimp only at ha hb hc hd h2n
      subst hc; subst hd
      dsimp [biquadMul, biquadU2]
      refine ⟨by omega, by omega, by ring, by ring, ?_⟩
      rw [pow_succ]; omega
  have hu3_pos : ∀ n : ℕ,
      1 ≤ (biquadPow biquadU3 n).1 ∧ (n : ℤ) ≤ (biquadPow biquadU3 n).2.2.1 ∧
      (biquadPow biquadU3 n).2.1 = 0 ∧ (biquadPow biquadU3 n).2.2.2 = 0 ∧
      (3 : ℤ) ^ n ≤ (biquadPow biquadU3 n).1 + (biquadPow biquadU3 n).2.2.1 := by
    intro n; induction n with
    | zero => dsimp [biquadPow, biquadOne]; norm_num
    | succ n ih =>
      rcases ih with ⟨ha, hc, hb, hd, h3n⟩
      rw [biquadPow]
      rcases hcur : biquadPow biquadU3 n with ⟨a0, b0, c0, d0⟩
      rw [hcur] at ha hc hb hd h3n
      dsimp only at ha hc hb hd h3n
      subst hb; subst hd
      dsimp [biquadMul, biquadU3]
      refine ⟨by omega, by omega, by ring, by ring, ?_⟩
      rw [pow_succ]; omega
  have hu6_pos : ∀ n : ℕ,
      1 ≤ (biquadPow biquadU6 n).1 ∧ 2 * (n : ℤ) ≤ (biquadPow biquadU6 n).2.2.2 ∧
      (biquadPow biquadU6 n).2.1 = 0 ∧ (biquadPow biquadU6 n).2.2.1 = 0 ∧
      (7 : ℤ) ^ n ≤ (biquadPow biquadU6 n).1 + (biquadPow biquadU6 n).2.2.2 := by
    intro n; induction n with
    | zero => dsimp [biquadPow, biquadOne]; norm_num
    | succ n ih =>
      rcases ih with ⟨ha, hd, hb, hc, h7n⟩
      rw [biquadPow]
      rcases hcur : biquadPow biquadU6 n with ⟨a0, b0, c0, d0⟩
      rw [hcur] at ha hd hb hc h7n
      dsimp only at ha hd hb hc h7n
      subst hb; subst hc
      dsimp [biquadMul, biquadU6]
      refine ⟨by omega, by omega, by ring, by ring, ?_⟩
      rw [pow_succ]; omega
  have hind : ∀ i j k : ℤ,
      biquadMul (biquadPowZ biquadU2 biquadU2Inv i)
        (biquadMul (biquadPowZ biquadU3 biquadU3Inv j)
          (biquadPowZ biquadU6 biquadU6Inv k)) = biquadOne →
      i = 0 ∧ j = 0 ∧ k = 0 := by
    intro i j k heq
    have hi2 : biquadPowZ biquadU2 biquadU2Inv (2 * i) = biquadOne := by
      have hpr := congrArg (fun w => biquadMul w (biquadS3 w)) heq
      rw [hs3_one, biquadMul_one_left] at hpr
      rw [biquadS3_mul, biquadS3_mul] at hpr
      have hc : ∀ a b c d e f : Biquad23,
          biquadMul (biquadMul a (biquadMul b c)) (biquadMul d (biquadMul e f)) =
          biquadMul (biquadMul a d) (biquadMul (biquadMul b e) (biquadMul c f)) := by
        intro a b c d e f
        have hswap : ∀ x y z w : Biquad23,
            biquadMul (biquadMul x y) (biquadMul z w) = biquadMul (biquadMul x z) (biquadMul y w) :=
          fun x y z w => by
            rw [biquadMul_assoc, ← biquadMul_assoc y z w, biquadMul_comm y z,
              biquadMul_assoc z y w, ← biquadMul_assoc]
        rw [hswap, hswap b c e f]
      rw [hc] at hpr
      rw [biquadPowZ_gal_self biquadS3_mul hs3_one (by decide) (by decide) i,
        biquadPowZ_gal_inv biquadS3_mul hs3_one hinv3 (by decide) (by decide) j,
        biquadPowZ_gal_inv biquadS3_mul hs3_one hinv6 (by decide) (by decide) k,
        biquadMul_one_left, biquadMul_one_right] at hpr
      exact hpr
    have hi0 : i = 0 := by
      have h2i : 2 * i = 0 := biquadPowZ_eq_one_zero hinv2 (fun n hn heq1 => by
        have h2p := (hu2_pos n).2.1
        rw [heq1] at h2p; dsimp [biquadOne] at h2p; omega) hi2
      omega
    subst hi0
    have hz0 : biquadPowZ biquadU2 biquadU2Inv 0 = biquadOne := rfl
    rw [hz0, biquadMul_one_left] at heq
    have hj2 : biquadPowZ biquadU3 biquadU3Inv (2 * j) = biquadOne := by
      have hpr := congrArg (fun w => biquadMul w (biquadS2 w)) heq
      rw [hs2_one, biquadMul_one_left, biquadS2_mul] at hpr
      have hswap : ∀ x y z w : Biquad23,
          biquadMul (biquadMul x y) (biquadMul z w) = biquadMul (biquadMul x z) (biquadMul y w) :=
        fun x y z w => by
          rw [biquadMul_assoc, ← biquadMul_assoc y z w, biquadMul_comm y z,
            biquadMul_assoc z y w, ← biquadMul_assoc]
      rw [hswap,
        biquadPowZ_gal_self biquadS2_mul hs2_one (by decide) (by decide) j,
        biquadPowZ_gal_inv biquadS2_mul hs2_one hinv6 (by decide) (by decide) k,
        biquadMul_one_right] at hpr
      exact hpr
    have hj0 : j = 0 := by
      have h2j : 2 * j = 0 := biquadPowZ_eq_one_zero hinv3 (fun n hn heq1 => by
        have h3p := (hu3_pos n).2.1
        rw [heq1] at h3p; dsimp [biquadOne] at h3p; omega) hj2
      omega
    subst hj0
    have hz30 : biquadPowZ biquadU3 biquadU3Inv 0 = biquadOne := rfl
    rw [hz30, biquadMul_one_left] at heq
    have hk0 : k = 0 := biquadPowZ_eq_one_zero hinv6 (fun n hn heq1 => by
      have h6p := (hu6_pos n).2.1
      rw [heq1] at h6p; dsimp [biquadOne] at h6p; omega) heq
    exact ⟨rfl, rfl, hk0⟩
  have hgrowth : ∀ n : ℕ,
      (4 : ℤ) ^ n ≤ 3 * biquadA (biquadPow biquadU2 n) ∧
      (9 : ℤ) ^ n ≤ 2 * biquadA (biquadPow biquadU3 n) ∧
      (49 : ℤ) ^ n ≤ 2 * biquadA (biquadPow biquadU6 n) := by
    intro n
    have h2 := (hu2_pos n).2.2.2.2
    have h3 := (hu3_pos n).2.2.2.2
    have h6 := (hu6_pos n).2.2.2.2
    refine ⟨?_, ?_, ?_⟩
    · have h4 : (4 : ℤ) ^ n = ((2 : ℤ) ^ n) ^ 2 := by
        rw [show (4 : ℤ) = 2 ^ 2 by decide, ← pow_mul, Nat.mul_comm, pow_mul]
      have hle : ((biquadPow biquadU2 n).1 + 2 * (biquadPow biquadU2 n).2.1) ^ 2 ≤
          3 * biquadA (biquadPow biquadU2 n) := by
        dsimp [biquadA]
        nlinarith [sq_nonneg ((biquadPow biquadU2 n).1 - (biquadPow biquadU2 n).2.1),
          sq_nonneg (biquadPow biquadU2 n).2.2.1, sq_nonneg (biquadPow biquadU2 n).2.2.2]
      have h2nn : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
      have hsq : ((2 : ℤ) ^ n) ^ 2 ≤
          ((biquadPow biquadU2 n).1 + 2 * (biquadPow biquadU2 n).2.1) ^ 2 := by nlinarith
      linarith
    · have h9 : (9 : ℤ) ^ n = ((3 : ℤ) ^ n) ^ 2 := by
        rw [show (9 : ℤ) = 3 ^ 2 by decide, ← pow_mul, Nat.mul_comm, pow_mul]
      have hle : ((biquadPow biquadU3 n).1 + (biquadPow biquadU3 n).2.2.1) ^ 2 ≤
          2 * biquadA (biquadPow biquadU3 n) := by
        dsimp [biquadA]
        nlinarith [sq_nonneg ((biquadPow biquadU3 n).1 - (biquadPow biquadU3 n).2.2.1),
          sq_nonneg (biquadPow biquadU3 n).2.1, sq_nonneg (biquadPow biquadU3 n).2.2.2]
      have h3nn : (0 : ℤ) ≤ (3 : ℤ) ^ n := by positivity
      have hsq : ((3 : ℤ) ^ n) ^ 2 ≤
          ((biquadPow biquadU3 n).1 + (biquadPow biquadU3 n).2.2.1) ^ 2 := by nlinarith
      linarith
    · have h49 : (49 : ℤ) ^ n = ((7 : ℤ) ^ n) ^ 2 := by
        rw [show (49 : ℤ) = 7 ^ 2 by decide, ← pow_mul, Nat.mul_comm, pow_mul]
      have hle : ((biquadPow biquadU6 n).1 + (biquadPow biquadU6 n).2.2.2) ^ 2 ≤
          2 * biquadA (biquadPow biquadU6 n) := by
        dsimp [biquadA]
        nlinarith [sq_nonneg ((biquadPow biquadU6 n).1 - (biquadPow biquadU6 n).2.2.2),
          sq_nonneg (biquadPow biquadU6 n).2.1, sq_nonneg (biquadPow biquadU6 n).2.2.1,
          sq_nonneg (biquadPow biquadU6 n).2.2.2]
      have h7nn : (0 : ℤ) ≤ (7 : ℤ) ^ n := by positivity
      have hsq : ((7 : ℤ) ^ n) ^ 2 ≤
          ((biquadPow biquadU6 n).1 + (biquadPow biquadU6 n).2.2.2) ^ 2 := by nlinarith
      linarith
  refine ⟨⟨hinv2, hinv3, hinv6⟩, hind, hgrowth, ?_⟩
  intro B
  have h4b : ∀ n : ℕ, 1 + 3 * (n : ℤ) ≤ (4 : ℤ) ^ n := fun n => by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; push_cast; nlinarith
  have h9b : ∀ n : ℕ, 1 + 8 * (n : ℤ) ≤ (9 : ℤ) ^ n := fun n => by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; push_cast; nlinarith
  have h49b : ∀ n : ℕ, 1 + 48 * (n : ℤ) ≤ (49 : ℤ) ^ n := fun n => by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; push_cast; nlinarith
  refine ⟨B + 1, fun n hn => ?_⟩
  have hn' : (B : ℤ) + 1 ≤ n := by exact_mod_cast hn
  have g := hgrowth n
  have e4 := h4b n
  have e9 := h9b n
  have e49 := h49b n
  refine ⟨by omega, by omega, by omega⟩

def biquadDivRt2 (x : Biquad23) : Biquad23 := (x.2.1, x.1 / 2, x.2.2.2, x.2.2.1 / 2)
def biquadDivRt3 (x : Biquad23) : Biquad23 := (x.2.2.1, x.2.2.2, x.1 / 3, x.2.1 / 3)

theorem biquadRt2_mul_divRt2 {x : Biquad23} (h : x.1 % 2 = 0 ∧ x.2.2.1 % 2 = 0) :
    biquadMul biquadSqrt2 (biquadDivRt2 x) = x := by
  rcases x with ⟨a, b, c, d⟩; dsimp only at h
  dsimp [biquadSqrt2, biquadDivRt2, biquadMul]
  simp only [Prod.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega⟩

theorem biquadRt3_mul_divRt3 {x : Biquad23} (h : x.1 % 3 = 0 ∧ x.2.1 % 3 = 0) :
    biquadMul biquadSqrt3 (biquadDivRt3 x) = x := by
  rcases x with ⟨a, b, c, d⟩; dsimp only at h
  dsimp [biquadSqrt3, biquadDivRt3, biquadMul]
  simp only [Prod.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega⟩

theorem biquad_total_ramification_2_3 (x : Biquad23) :
    (biquadMul biquadSqrt2 biquadSqrt2 = (2, 0, 0, 0) ∧
      biquadMul biquadSqrt3 biquadSqrt3 = (3, 0, 0, 0)) ∧
    ((∃ q : Biquad23, x = biquadMul biquadSqrt2 q) ↔ (x.1 % 2 = 0 ∧ x.2.2.1 % 2 = 0)) ∧
    ((∃ q : Biquad23, x = biquadMul biquadSqrt3 q) ↔ (x.1 % 3 = 0 ∧ x.2.1 % 3 = 0)) := by
  refine ⟨⟨by decide, by decide⟩, ?_, ?_⟩
  · constructor
    · rintro ⟨⟨q0, q1, q2, q3⟩, rfl⟩; dsimp [biquadSqrt2, biquadMul]; omega
    · intro h; exact ⟨biquadDivRt2 x, (biquadRt2_mul_divRt2 h).symm⟩
  · constructor
    · rintro ⟨⟨q0, q1, q2, q3⟩, rfl⟩; dsimp [biquadSqrt3, biquadMul]; omega
    · intro h; exact ⟨biquadDivRt3 x, (biquadRt3_mul_divRt3 h).symm⟩

/-! ### Three Contrasting `ℤ[√2, √3]` Collatz Classifications: `mod 2` (`N=16`), `mod √2` (`N=4`), `mod √3` (`N=9`) -/

def biquadDiv2 (x : Biquad23) : Biquad23 := (x.1 / 2, x.2.1 / 2, x.2.2.1 / 2, x.2.2.2 / 2)
def biquadRem2 (x : Biquad23) : Biquad23 := (x.1 % 2, x.2.1 % 2, x.2.2.1 % 2, x.2.2.2 % 2)

def biquadMod2Step (m x : Biquad23) : Biquad23 :=
  if x.1 % 2 = 0 ∧ x.2.1 % 2 = 0 ∧ x.2.2.1 % 2 = 0 ∧ x.2.2.2 % 2 = 0 then biquadDiv2 x
  else
    let y := biquadMul m x
    biquadDiv2 (biquadAdd y (biquadRem2 y))

private theorem biquadA_div2_eq (y : Biquad23) :
    4 * biquadA (biquadDiv2 (biquadAdd y (biquadRem2 y))) =
      biquadA (biquadAdd y (biquadRem2 y)) := by
  rcases y with ⟨a, b, c, d⟩
  have h4 : biquadA (biquadScale 2 ((a + a % 2) / 2, (b + b % 2) / 2,
      (c + c % 2) / 2, (d + d % 2) / 2)) =
      4 * biquadA ((a + a % 2) / 2, (b + b % 2) / 2,
      (c + c % 2) / 2, (d + d % 2) / 2) := by
    rw [biquadA_scale]; ring
  dsimp [biquadDiv2, biquadAdd, biquadRem2]
  rw [← h4]; congr 1
  dsimp [biquadScale]; simp only [Prod.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem biquadRem2_A_le (y : Biquad23) : biquadA (biquadRem2 y) ≤ 12 := by
  dsimp [biquadA, biquadRem2]
  have h0 : 0 ≤ y.1 % 2 ∧ y.1 % 2 ≤ 1 := by omega
  have h1 : 0 ≤ y.2.1 % 2 ∧ y.2.1 % 2 ≤ 1 := by omega
  have h2 : 0 ≤ y.2.2.1 % 2 ∧ y.2.2.1 % 2 ≤ 1 := by omega
  have h3 : 0 ≤ y.2.2.2 % 2 ∧ y.2.2.2 % 2 ≤ 1 := by omega
  nlinarith

theorem biquadMod2_drop_thresholds {m x : Biquad23}
    (hm : m = biquadOne ∨ m = biquadNeg biquadOne) (hx : 13 ≤ biquadA x) :
    biquadA (biquadMod2Step m x) < biquadA x := by
  unfold biquadMod2Step; split_ifs with hd
  · have heq : x = biquadScale 2 (biquadDiv2 x) := by
      dsimp [biquadScale, biquadDiv2]; ext <;> dsimp only <;> omega
    have h4 : 4 * biquadA (biquadDiv2 x) = biquadA x := by
      conv_rhs => rw [heq]
      rw [biquadA_scale]; ring
    omega
  · set y := biquadMul m x
    have hy : biquadA y = biquadA x := by
      rcases hm with rfl | rfl
      · rw [show y = biquadMul biquadOne x from rfl, biquadMul_one_left]
      · have hn : biquadMul (biquadNeg biquadOne) x = biquadNeg x := by
          rcases x with ⟨a, b, c, d⟩; dsimp [biquadMul, biquadNeg, biquadOne]; ext <;> ring
        rw [show y = biquadMul (biquadNeg biquadOne) x from rfl, hn]
        exact (biquadA_galois x).2.2.2
    exact @biquadA_drop_of_bounds (biquadDiv2 (biquadAdd y (biquadRem2 y))) y (biquadRem2 y) x
      4 1 1 12 (by rw [biquadA_div2_eq]) (by rw [hy]) (biquadRem2_A_le y)
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by nlinarith)

private theorem biquadMod2_fix_bool :
    checkNatLt 16 (fun mask =>
      let x : Biquad23 :=
        ((mask % 2 : ℕ), ((mask / 2) % 2 : ℕ), ((mask / 4) % 2 : ℕ), ((mask / 8) % 2 : ℕ))
      decide (biquadMod2Step biquadOne x = x)) = true := by
  decide

private theorem biquadMod2_box12_bool :
    checkBiquadBox (fun x =>
      if biquadA x ≤ 12 then
        let q1 := biquadMod2Step biquadOne x
        let q2 := biquadMod2Step biquadOne q1
        let n1 := biquadMod2Step (biquadNeg biquadOne) x
        let n2 := biquadMod2Step (biquadNeg biquadOne) n1
        let n3 := biquadMod2Step (biquadNeg biquadOne) n2
        let n4 := biquadMod2Step (biquadNeg biquadOne) n3
        decide (0 ≤ q2.1 ∧ q2.1 ≤ 1 ∧ 0 ≤ q2.2.1 ∧ q2.2.1 ≤ 1 ∧
          0 ≤ q2.2.2.1 ∧ q2.2.2.1 ≤ 1 ∧ 0 ≤ q2.2.2.2 ∧ q2.2.2.2 ≤ 1) &&
        decide (n4 = biquadZero)
      else true) = true := by
  decide

private theorem dvd15_pow16_sub1 (t : ℕ) : (2 : ℤ) ^ (4 * t) - 1 = 15 * (((2 : ℤ) ^ (4 * t) - 1) / 15) := by
  have hdvd : (15 : ℤ) ∣ (2 : ℤ) ^ (4 * t) - 1 := by
    induction t with
    | zero => decide
    | succ t ih =>
      rcases ih with ⟨q, hq⟩
      refine ⟨16 * q + 1, ?_⟩
      have he : (2 : ℤ) ^ (4 * (t + 1)) = 16 * (2 : ℤ) ^ (4 * t) := by
        rw [Nat.mul_add, pow_add]; ring
      linarith
  exact (Int.mul_ediv_cancel' hdvd).symm

private def biquadIter4 (f : Biquad23 → Biquad23) (x : Biquad23) : Biquad23 := f (f (f (f x)))
private def biquadIter16 (f : Biquad23 → Biquad23) (x : Biquad23) : Biquad23 :=
  biquadIter4 f (biquadIter4 f (biquadIter4 f (biquadIter4 f x)))

private theorem biquadIter16_eq (f : Biquad23 → Biquad23) (x : Biquad23) :
    biquadIter16 f x = (f^[16]) x := rfl

theorem biquadMod2_classification :
    (∀ x : Biquad23, 0 ≤ x.1 ∧ x.1 ≤ 1 → 0 ≤ x.2.1 ∧ x.2.1 ≤ 1 →
      0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 1 → 0 ≤ x.2.2.2 ∧ x.2.2.2 ≤ 1 →
      biquadMod2Step biquadOne x = x) ∧
    (∀ x : Biquad23, ∃ k,
      let y := ((biquadMod2Step biquadOne)^[k]) x
      0 ≤ y.1 ∧ y.1 ≤ 1 ∧ 0 ≤ y.2.1 ∧ y.2.1 ≤ 1 ∧
      0 ≤ y.2.2.1 ∧ y.2.2.1 ≤ 1 ∧ 0 ≤ y.2.2.2 ∧ y.2.2.2 ≤ 1) ∧
    (∀ x : Biquad23, ∃ k, ((biquadMod2Step (biquadNeg biquadOne))^[k]) x = biquadZero) ∧
    (∀ k : ℕ,
      ((biquadMod2Step biquadU2)^[k])
        (biquadAdd (-3, -2, 0, 0) (biquadPow (2, 0, 0, 0) k)) =
      biquadAdd (-3, -2, 0, 0) (biquadPow biquadU2 k)) ∧
    (∀ k : ℕ,
      ((biquadMod2Step biquadU3)^[k])
        (biquadAdd (-1, 0, 0, 0) (biquadPow (2, 0, 0, 0) k)) =
      biquadAdd (-1, 0, 0, 0) (biquadPow biquadU3 k)) ∧
    (∀ t : ℕ, let q_t : ℤ := ((2 : ℤ) ^ (4 * t) - 1) / 15
      ∀ k ≤ 4 * t,
        biquadAdd (biquadScale 15 (((biquadMod2Step biquadU6)^[k]) (-3 * q_t, 0, 0, 2 * q_t)))
          (-3, 0, 0, 2) =
        biquadMul (biquadPow (2, 0, 0, 0) (4 * t - k))
          (biquadMul (biquadPow biquadU6 k) (-3, 0, 0, 2))) ∧
    ((10 : ℤ) ^ 18 < biquadA (((biquadMod2Step biquadU6)^[16]) (1, 1, 0, 0))) ∧
    (∀ k : ℕ,
      ((biquadMod2Step (3, 0, 0, 0))^[k])
        (biquadAdd (biquadNeg biquadOne) (biquadPow (2, 0, 0, 0) k)) =
      biquadAdd (biquadNeg biquadOne) (biquadPow (3, 0, 0, 0) k)) := by
  have h1fix : ∀ x : Biquad23, 0 ≤ x.1 ∧ x.1 ≤ 1 → 0 ≤ x.2.1 ∧ x.2.1 ≤ 1 →
      0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 1 → 0 ≤ x.2.2.2 ∧ x.2.2.2 ≤ 1 →
      biquadMod2Step biquadOne x = x := by
    intro x h0 h1 h2 h3
    let mask := x.1.natAbs + 2 * x.2.1.natAbs + 4 * x.2.2.1.natAbs + 8 * x.2.2.2.natAbs
    have hlt : mask < 16 := by dsimp [mask]; omega
    have hchk := checkNatLt_sound biquadMod2_fix_bool mask hlt
    dsimp only at hchk
    rw [decide_eq_true_eq] at hchk
    have hx : x = (((mask % 2 : ℕ) : ℤ), (((mask / 2) % 2 : ℕ) : ℤ),
        (((mask / 4) % 2 : ℕ) : ℤ), (((mask / 8) % 2 : ℕ) : ℤ)) := by
      rcases x with ⟨a, b, c, d⟩; dsimp only [mask] at *; ext <;> dsimp only <;> omega
    rwa [hx]
  have hbox12 : ∀ x : Biquad23, biquadA x ≤ 12 →
      (let q2 := ((biquadMod2Step biquadOne)^[2] x);
        0 ≤ q2.1 ∧ q2.1 ≤ 1 ∧ 0 ≤ q2.2.1 ∧ q2.2.1 ≤ 1 ∧
        0 ≤ q2.2.2.1 ∧ q2.2.2.1 ≤ 1 ∧ 0 ≤ q2.2.2.2 ∧ q2.2.2.2 ≤ 1) ∧
      ((biquadMod2Step (biquadNeg biquadOne))^[4]) x = biquadZero := by
    intro x hx
    dsimp [biquadA] at hx
    have ha := int_sq_le_bound x.1 3 (by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2.1, sq_nonneg x.2.2.2]) (by decide)
    have hb := int_sq_le_bound x.2.1 2 (by nlinarith [sq_nonneg x.1, sq_nonneg x.2.2.1, sq_nonneg x.2.2.2]) (by decide)
    have hc := int_sq_le_bound x.2.2.1 2 (by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2.2]) (by decide)
    have hd := int_sq_le_bound x.2.2.2 1 (by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2.1]) (by decide)
    have hchk := checkBiquadBox_sound biquadMod2_box12_bool x ha hb hc hd
    have hle : biquadA x ≤ 12 := hx
    have hbt := bool_ite_true hle hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbt
    exact ⟨hbt.1, hbt.2⟩
  have hdesc12 : ∀ m : Biquad23, (∀ y : Biquad23, 13 ≤ biquadA y → biquadA (biquadMod2Step m y) < biquadA y) →
      ∀ (n : ℕ) (x : Biquad23), (biquadA x).natAbs = n → ∃ k, biquadA (((biquadMod2Step m)^[k]) x) ≤ 12 := by
    intro m hdrop n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hle : biquadA x ≤ 12
      · exact ⟨0, by simpa using hle⟩
      · have hlt := hdrop x (by omega)
        have hnn := biquadA_nonneg (biquadMod2Step m x)
        have hnat : (biquadA (biquadMod2Step m x)).natAbs < n := by omega
        rcases ih _ hnat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hshift2 : ∀ m x q : Biquad23,
      (x.1 % 2 = 1 ∨ x.2.1 % 2 = 1 ∨ x.2.2.1 % 2 = 1 ∨ x.2.2.2 % 2 = 1) →
      (∀ z : Biquad23, (z.1 % 2 = 0 ∧ z.2.1 % 2 = 0 ∧ z.2.2.1 % 2 = 0 ∧ z.2.2.2 % 2 = 0) →
        biquadRem2 (biquadAdd (biquadMul m x) z) = biquadRem2 (biquadMul m x)) →
      biquadMod2Step m (biquadAdd x (biquadScale 2 q)) =
        biquadAdd (biquadMod2Step m x) (biquadMul m q) := by
    intro m x q hx hrem
    have hnd1 : ¬ (x.1 % 2 = 0 ∧ x.2.1 % 2 = 0 ∧ x.2.2.1 % 2 = 0 ∧ x.2.2.2 % 2 = 0) := by omega
    have hnd2 : ¬ ((x.1 + 2 * q.1) % 2 = 0 ∧ (x.2.1 + 2 * q.2.1) % 2 = 0 ∧
        (x.2.2.1 + 2 * q.2.2.1) % 2 = 0 ∧ (x.2.2.2 + 2 * q.2.2.2) % 2 = 0) := by omega
    have hite2 : biquadMod2Step m (biquadAdd x (biquadScale 2 q)) =
        biquadDiv2 (biquadAdd (biquadMul m (biquadAdd x (biquadScale 2 q)))
          (biquadRem2 (biquadMul m (biquadAdd x (biquadScale 2 q))))) := by
      unfold biquadMod2Step; dsimp [biquadAdd, biquadScale]
      exact ite_eq_right_iff.mpr (fun ha => absurd ha hnd2)
    have hite1 : biquadMod2Step m x =
        biquadDiv2 (biquadAdd (biquadMul m x) (biquadRem2 (biquadMul m x))) := by
      unfold biquadMod2Step; split_ifs; rfl
    have hmadd : biquadMul m (biquadAdd x (biquadScale 2 q)) =
        biquadAdd (biquadMul m x) (biquadScale 2 (biquadMul m q)) := by
      rcases m with ⟨m0, m1, m2, m3⟩; rcases x with ⟨x0, x1, x2, x3⟩; rcases q with ⟨q0, q1, q2, q3⟩
      dsimp [biquadMul, biquadAdd, biquadScale]; ext <;> ring
    have hev : ((biquadScale 2 (biquadMul m q)).1 % 2 = 0 ∧
        (biquadScale 2 (biquadMul m q)).2.1 % 2 = 0 ∧
        (biquadScale 2 (biquadMul m q)).2.2.1 % 2 = 0 ∧
        (biquadScale 2 (biquadMul m q)).2.2.2 % 2 = 0) := by
      dsimp [biquadScale]; omega
    rw [hite2, hite1, hmadd, hrem _ hev]
    dsimp [biquadDiv2, biquadAdd, biquadScale, biquadRem2]
    ext <;> dsimp only <;> omega
  have hpow2_mul : ∀ k (q : Biquad23),
      biquadMul (biquadPow (2, 0, 0, 0) (k + 1)) q =
        biquadScale 2 (biquadMul (biquadPow (2, 0, 0, 0) k) q) := by
    intro k q
    have hmul : biquadPow (2, 0, 0, 0) (k + 1) =
        biquadMul (biquadPow (2, 0, 0, 0) k) (2, 0, 0, 0) := rfl
    rw [hmul, biquadMul_assoc, biquadMul_comm (2, 0, 0, 0) q, ← biquadMul_assoc]
    have hs : ∀ w : Biquad23, biquadMul w (2, 0, 0, 0) = biquadScale 2 w := by
      intro w; rcases w with ⟨w0, w1, w2, w3⟩; dsimp [biquadMul, biquadScale]; ext <;> ring
    rw [hs]
  have hrem_even : ∀ (y z : Biquad23),
      (z.1 % 2 = 0 ∧ z.2.1 % 2 = 0 ∧ z.2.2.1 % 2 = 0 ∧ z.2.2.2 % 2 = 0) →
      biquadRem2 (biquadAdd y z) = biquadRem2 y := by
    intro y z hz
    dsimp [biquadRem2, biquadAdd]
    ext <;> dsimp only <;> omega
  have htor_fix : ∀ (m f : Biquad23),
      (f.1 % 2 = 1 ∨ f.2.1 % 2 = 1 ∨ f.2.2.1 % 2 = 1 ∨ f.2.2.2 % 2 = 1) →
      biquadMod2Step m f = f →
      ∀ k (q : Biquad23),
        ((biquadMod2Step m)^[k]) (biquadAdd f (biquadMul (biquadPow (2, 0, 0, 0) k) q)) =
          biquadAdd f (biquadMul (biquadPow m k) q) := by
    intro m f hf hfix k
    induction k with
    | zero => intro q; simp [biquadPow, biquadMul_one_left]
    | succ k ih =>
      intro q
      rw [Function.iterate_succ_apply, hpow2_mul, hshift2 m f _ hf (fun z hz => hrem_even _ z hz), hfix]
      have hc : biquadMul m (biquadMul (biquadPow (2, 0, 0, 0) k) q) =
          biquadMul (biquadPow (2, 0, 0, 0) k) (biquadMul m q) := by
        rw [← biquadMul_assoc, biquadMul_comm m, biquadMul_assoc]
      rw [hc, ih (biquadMul m q)]
      have hm1 : biquadMul (biquadPow m k) (biquadMul m q) = biquadMul (biquadPow m (k + 1)) q := by
        rw [← biquadMul_assoc]; rfl
      rw [hm1]
  have hu6_hensel : ∀ t : ℕ, let q_t : ℤ := ((2 : ℤ) ^ (4 * t) - 1) / 15
      ∀ k ≤ 4 * t,
        biquadAdd (biquadScale 15 (((biquadMod2Step biquadU6)^[k]) (-3 * q_t, 0, 0, 2 * q_t)))
          (-3, 0, 0, 2) =
        biquadMul (biquadPow (2, 0, 0, 0) (4 * t - k))
          (biquadMul (biquadPow biquadU6 k) (-3, 0, 0, 2)) := by
    intro t q_t k hk
    have hpow2_explicit : ∀ m : ℕ, biquadPow (2, 0, 0, 0) m = ((2 : ℤ) ^ m, 0, 0, 0) := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [biquadPow, ih, pow_succ]; dsimp [biquadMul]; ext <;> ring
    induction k with
    | zero =>
      dsimp [biquadPow]
      rw [biquadMul_one_left, hpow2_explicit]
      have hqt := dvd15_pow16_sub1 t
      dsimp [biquadAdd, biquadScale, biquadMul, q_t]
      simp only [Prod.mk.injEq]
      refine ⟨by linarith, by ring, by ring, by linarith⟩
    | succ k ih =>
      have ihk := ih (Nat.le_of_succ_le hk)
      set xk := ((biquadMod2Step biquadU6)^[k]) (-3 * q_t, 0, 0, 2 * q_t)
      have hpow_m : 1 ≤ 4 * t - k := by omega
      have hsub : 4 * t - k = (4 * t - (k + 1)) + 1 := by omega
      have h2rhs : biquadMul (biquadPow (2, 0, 0, 0) (4 * t - k))
          (biquadMul (biquadPow biquadU6 k) (-3, 0, 0, 2)) =
          biquadScale 2 (biquadMul (biquadPow (2, 0, 0, 0) (4 * t - (k + 1)))
            (biquadMul (biquadPow biquadU6 k) (-3, 0, 0, 2))) := by
        rw [hsub]; exact hpow2_mul _ _
      rw [h2rhs] at ihk
      have hpar : xk.1 % 2 = 1 ∧ xk.2.1 % 2 = 0 ∧ xk.2.2.1 % 2 = 0 ∧ xk.2.2.2 % 2 = 0 := by
        have h0 := congrArg (fun z : Biquad23 => z.1) ihk
        have h1 := congrArg (fun z : Biquad23 => z.2.1) ihk
        have h2 := congrArg (fun z : Biquad23 => z.2.2.1) ihk
        have h3 := congrArg (fun z : Biquad23 => z.2.2.2) ihk
        dsimp [biquadAdd, biquadScale] at h0 h1 h2 h3
        omega
      have hstep_eq : biquadScale 2 (biquadMod2Step biquadU6 xk) =
          biquadAdd (biquadMul biquadU6 xk) biquadOne := by
        have hpar_u6 : (biquadMul biquadU6 xk).1 % 2 = 1 ∧ (biquadMul biquadU6 xk).2.1 % 2 = 0 ∧
            (biquadMul biquadU6 xk).2.2.1 % 2 = 0 ∧ (biquadMul biquadU6 xk).2.2.2 % 2 = 0 := by
          rcases xk with ⟨a, b, c, d⟩; dsimp only at hpar; dsimp [biquadMul, biquadU6]; omega
        have hite : biquadMod2Step biquadU6 xk =
            biquadDiv2 (biquadAdd (biquadMul biquadU6 xk) (biquadRem2 (biquadMul biquadU6 xk))) := by
          unfold biquadMod2Step
          have hnd : ¬ (xk.1 % 2 = 0 ∧ xk.2.1 % 2 = 0 ∧ xk.2.2.1 % 2 = 0 ∧ xk.2.2.2 % 2 = 0) := by
            omega
          exact ite_eq_right_iff.mpr (fun h0 => absurd h0 hnd)
        have hdiv2 : ∀ w : Biquad23, w.1 % 2 = 1 → w.2.1 % 2 = 0 → w.2.2.1 % 2 = 0 → w.2.2.2 % 2 = 0 →
            biquadScale 2 (biquadDiv2 (biquadAdd w (biquadRem2 w))) = biquadAdd w biquadOne := by
          rintro ⟨w0, w1, w2, w3⟩ hp0 hp1 hp2 hp3
          dsimp [biquadRem2, biquadScale, biquadDiv2, biquadAdd, biquadOne] at hp0 hp1 hp2 hp3 ⊢
          ext <;> dsimp only <;> omega
        rw [hite]
        exact hdiv2 (biquadMul biquadU6 xk) hpar_u6.1 hpar_u6.2.1 hpar_u6.2.2.1 hpar_u6.2.2.2
      have hkey : biquadMul biquadU6 (-3, 0, 0, 2) =
          biquadAdd (biquadScale 2 (-3, 0, 0, 2)) (15, 0, 0, 0) := by decide
      have hx_succ : ((biquadMod2Step biquadU6)^[k + 1]) (-3 * q_t, 0, 0, 2 * q_t) =
          biquadMod2Step biquadU6 xk := Function.iterate_succ_apply' _ _ _
      rw [hx_succ]
      have hscale2_inj : ∀ a b : Biquad23, biquadScale 2 a = biquadScale 2 b → a = b := by
        rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ h2
        dsimp [biquadScale] at h2
        simp only [Prod.mk.injEq] at h2 ⊢
        refine ⟨by omega, by omega, by omega, by omega⟩
      apply hscale2_inj
      have h2lhs : biquadScale 2 (biquadAdd (biquadScale 15 (biquadMod2Step biquadU6 xk))
          (-3, 0, 0, 2)) =
          biquadAdd (biquadScale 15 (biquadScale 2 (biquadMod2Step biquadU6 xk)))
            (biquadScale 2 (-3, 0, 0, 2)) := by
        dsimp [biquadScale, biquadAdd]; ext <;> ring
      rw [h2lhs, hstep_eq]
      have h15x : biquadAdd (biquadScale 15 (biquadAdd (biquadMul biquadU6 xk) biquadOne))
          (biquadScale 2 (-3, 0, 0, 2)) =
          biquadMul biquadU6 (biquadAdd (biquadScale 15 xk) (-3, 0, 0, 2)) := by
        have h15e : biquadAdd (biquadScale 15 biquadOne) (biquadScale 2 (-3, 0, 0, 2)) =
            biquadMul biquadU6 (-3, 0, 0, 2) := by decide
        have hlin1 : biquadScale 15 (biquadAdd (biquadMul biquadU6 xk) biquadOne) =
            biquadAdd (biquadMul biquadU6 (biquadScale 15 xk)) (biquadScale 15 biquadOne) := by
          rcases xk with ⟨a, b, c, d⟩; dsimp [biquadScale, biquadAdd, biquadMul, biquadU6, biquadOne]
          ext <;> ring
        rw [hlin1, biquadAdd_assoc, h15e, ← biquadMul_add]
      rw [h15x, ihk, biquadMul_comm biquadU6 (biquadScale 2 _)]
      have hs2m : ∀ w : Biquad23, biquadMul (biquadScale 2 w) biquadU6 =
          biquadScale 2 (biquadMul w biquadU6) := by
        intro w; rw [biquadMul_scale_left]
      rw [hs2m, biquadMul_comm _ biquadU6]
      congr 1
      have hc2 : ∀ z : Biquad23, biquadMul biquadU6 (biquadMul (biquadPow (2, 0, 0, 0) (4 * t - (k + 1))) z) =
          biquadMul (biquadPow (2, 0, 0, 0) (4 * t - (k + 1))) (biquadMul biquadU6 z) := by
        intro z; rw [← biquadMul_assoc, biquadMul_comm biquadU6, biquadMul_assoc]
      have hk1 : biquadMul biquadU6 (biquadMul (biquadPow biquadU6 k) (-3, 0, 0, 2)) =
          biquadMul (biquadPow biquadU6 (k + 1)) (-3, 0, 0, 2) := by
        rw [← biquadMul_assoc, biquadMul_comm biquadU6 (biquadPow biquadU6 k)]; rfl
      rw [hc2, hk1]
  have hu6_16 : (10 : ℤ) ^ 18 < biquadA (((biquadMod2Step biquadU6)^[16]) (1, 1, 0, 0)) := by
    rw [← biquadIter16_eq]; decide
  refine ⟨h1fix, ?_, ?_, ?_, ?_, hu6_hensel, hu6_16, ?_⟩
  · intro x
    rcases hdesc12 biquadOne (fun y hy => biquadMod2_drop_thresholds (Or.inl rfl) hy)
      (biquadA x).natAbs x rfl with ⟨k, hk⟩
    exact ⟨2 + k, by rw [Function.iterate_add_apply]; exact (hbox12 _ hk).1⟩
  · intro x
    rcases hdesc12 (biquadNeg biquadOne)
      (fun y hy => biquadMod2_drop_thresholds (Or.inr rfl) hy)
      (biquadA x).natAbs x rfl with ⟨k, hk⟩
    exact ⟨4 + k, by rw [Function.iterate_add_apply]; exact (hbox12 _ hk).2⟩
  · intro k; simpa [biquadMul_one_right] using
      htor_fix biquadU2 (-3, -2, 0, 0) (by decide) (by decide) k biquadOne
  · intro k; simpa [biquadMul_one_right] using
      htor_fix biquadU3 (-1, 0, 0, 0) (by decide) (by decide) k biquadOne
  · intro k; simpa [biquadMul_one_right] using
      htor_fix (3, 0, 0, 0) (biquadNeg biquadOne) (by decide) (by decide) k biquadOne

def biquadRemRt2 (y : Biquad23) : Biquad23 := (y.1 % 2, 0, y.2.2.1 % 2, 0)

def biquadModRt2Step (m x : Biquad23) : Biquad23 :=
  if x.1 % 2 = 0 ∧ x.2.2.1 % 2 = 0 then biquadDivRt2 x
  else
    let y := biquadMul m x
    biquadDivRt2 (biquadAdd y (biquadRemRt2 y))

private theorem int_mod2_sq_bound (t : ℤ) :
    (t = 1 → t * t - 2 * t * (t % 2) - (t % 2) ^ 2 = -2) ∧
    (t = 3 → t * t - 2 * t * (t % 2) - (t % 2) ^ 2 = 2) ∧
    (t ≠ 1 → 0 ≤ t * t - 2 * t * (t % 2) - (t % 2) ^ 2) := by
  refine ⟨by rintro rfl; decide, by rintro rfl; decide, ?_⟩
  intro ht1
  have hmod : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases hmod with hm0 | hm1
  · rw [hm0]; nlinarith
  · rw [hm1]
    have hcase : t ≤ -1 ∨ t ≥ 3 := by omega
    rcases hcase with hle | hge <;> nlinarith

theorem biquadModRt2_drop_thresholds {m x : Biquad23}
    (hm : m = biquadOne ∨ m = biquadNeg biquadOne) (hx : 15 ≤ biquadA x) :
    biquadA (biquadModRt2Step m x) < biquadA x := by
  unfold biquadModRt2Step; split_ifs with hd
  · have h2 : 2 * biquadA (biquadDivRt2 x) = biquadA x := by
      conv_rhs => rw [← biquadRt2_mul_divRt2 hd]
      rw [biquadA_mul_sqrt2]
    omega
  · set y := biquadMul m x
    have hyA : biquadA y = biquadA x := by
      rcases hm with rfl | rfl
      · rw [show y = biquadMul biquadOne x from rfl, biquadMul_one_left]
      · have hn : biquadMul (biquadNeg biquadOne) x = biquadNeg x := by
          rcases x with ⟨a, b, c, d⟩; dsimp [biquadMul, biquadNeg, biquadOne]; ext <;> ring
        rw [show y = biquadMul (biquadNeg biquadOne) x from rfl, hn]
        exact (biquadA_galois x).2.2.2
    rcases hy : y with ⟨a, b, c, d⟩
    have hdiv_par : (biquadAdd y (biquadRemRt2 y)).1 % 2 = 0 ∧
        (biquadAdd y (biquadRemRt2 y)).2.2.1 % 2 = 0 := by
      dsimp [biquadAdd, biquadRemRt2]; omega
    have h2 : 2 * biquadA (biquadDivRt2 (biquadAdd y (biquadRemRt2 y))) =
        biquadA (biquadAdd y (biquadRemRt2 y)) := by
      conv_rhs => rw [← biquadRt2_mul_divRt2 hdiv_par]
      rw [biquadA_mul_sqrt2]
    have hdiff : 2 * biquadA y - biquadA (biquadAdd y (biquadRemRt2 y)) =
        (a * a - 2 * a * (a % 2) - (a % 2) ^ 2) +
        3 * (c * c - 2 * c * (c % 2) - (c % 2) ^ 2) + 2 * b * b + 6 * d * d := by
      rw [hy]
      dsimp [biquadA, biquadAdd, biquadRemRt2]; ring
    have hAabcd : 15 ≤ a * a + 2 * b * b + 3 * c * c + 6 * d * d := by
      rw [← hyA, hy] at hx; dsimp [biquadA] at hx; exact hx
    have ha := int_mod2_sq_bound a
    have hc := int_mod2_sq_bound c
    have h1m : (1 : ℤ) % 2 = 1 := rfl
    have h3m : (3 : ℤ) % 2 = 1 := rfl
    have hpos_diff : 0 < (a * a - 2 * a * (a % 2) - (a % 2) ^ 2) +
        3 * (c * c - 2 * c * (c % 2) - (c % 2) ^ 2) + 2 * b * b + 6 * d * d := by
      by_cases hc1 : c = 1
      · subst hc1
        rw [h1m]
        by_cases ha1 : a = 1
        · subst ha1; rw [h1m]; omega
        · by_cases ha3 : a = 3
          · subst ha3; rw [h3m]
            by_cases hd0 : d = 0
            · subst hd0
              have hb2 : b ≤ -2 ∨ 2 ≤ b := by
                by_contra hn; have hb1 : -1 ≤ b ∧ b ≤ 1 := by omega
                nlinarith
              rcases hb2 with bl | bg <;> nlinarith
            · nlinarith [sq_nonneg d, mul_self_pos.mpr hd0, sq_nonneg b]
          · have ha0 := ha.2.2 ha1
            by_cases ha_sm : -2 ≤ a ∧ a ≤ 2
            · have ha4 : a * a ≤ 4 := by nlinarith
              omega
            · have ha_bg : a ≤ -3 ∨ 4 ≤ a := by omega
              have hm : a % 2 = 0 ∨ a % 2 = 1 := by omega
              rcases ha_bg with hle | hge <;> rcases hm with hm0 | hm1 <;>
                [rw [hm0]; rw [hm1]; rw [hm0]; rw [hm1]] <;> nlinarith [sq_nonneg b, sq_nonneg d]
      · have hc0 := hc.2.2 hc1
        by_cases ha1 : a = 1
        · subst ha1; rw [h1m]
          by_cases hbd0 : b = 0 ∧ d = 0
          · rcases hbd0 with ⟨rfl, rfl⟩
            have hc3 : c ≤ -2 ∨ 3 ≤ c := by
              by_contra hn; have hcs : -1 ≤ c ∧ c ≤ 2 := by omega
              nlinarith
            have hcm : c % 2 = 0 ∨ c % 2 = 1 := by omega
            rcases hc3 with hcl | hcg <;> rcases hcm with cm0 | cm1 <;>
              [rw [cm0]; rw [cm1]; rw [cm0]; rw [cm1]] <;> nlinarith
          · by_cases hd0 : d = 0
            · subst hd0; have hb_nz : b ≠ 0 := fun h => hbd0 ⟨h, rfl⟩
              have hbn : 2 ≤ 2 * b * b := by nlinarith [sq_nonneg b, mul_self_pos.mpr hb_nz]
              by_cases hb1 : b = 1 ∨ b = -1
              · have hc_nz : c ≠ 0 := by
                  intro hc0'
                  rcases hb1 with rfl | rfl <;> (subst hc0'; omega)
                have hcm : c % 2 = 0 ∨ c % 2 = 1 := by omega
                rcases hcm with cm0 | cm1
                · rw [cm0]
                  have hc_sq : 1 ≤ c * c := mul_self_pos.mpr hc_nz
                  rcases hb1 with rfl | rfl <;> linarith only [hc_sq]
                · rw [cm1]
                  have hc_case : c ≤ -1 ∨ 3 ≤ c := by omega
                  have hc_quad : 2 ≤ c * c - 2 * c * 1 - 1 ^ 2 := by
                    rcases hc_case with hl | hg
                    · nlinarith only [hl]
                    · nlinarith only [hg]
                  rcases hb1 with rfl | rfl <;> linarith only [hc_quad]
              · have hb2 : 4 ≤ b * b := by
                  have hbm : b ≤ -2 ∨ 2 ≤ b := by omega
                  rcases hbm with bl | bg
                  · nlinarith only [bl]
                  · nlinarith only [bg]
                linarith only [hc0, hb2]
            · have hd2 : 6 ≤ 6 * d * d := by linarith only [mul_self_pos.mpr hd0]
              have hbsq : 0 ≤ 2 * b * b := by nlinarith only [sq_nonneg b]
              linarith only [hc0, hd2, hbsq]
        · have ha0 := ha.2.2 ha1
          have hpos_t : ∀ t : ℤ, t ≠ 0 → t ≠ 1 → 0 < t * t - 2 * t * (t % 2) - (t % 2) ^ 2 := by
            intro t ht0 ht1
            have hm : t % 2 = 0 ∨ t % 2 = 1 := by omega
            rcases hm with hm0 | hm1
            · rw [hm0]; simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
                zero_pow]
              exact mul_self_pos.mpr ht0
            · rw [hm1]
              have hcase : t ≤ -1 ∨ t ≥ 3 := by omega
              rcases hcase with hl | hg
              · nlinarith only [hl]
              · nlinarith only [hg]
          by_cases hb0 : b = 0
          · subst hb0
            by_cases hd0 : d = 0
            · subst hd0
              by_cases ha0' : a = 0
              · subst ha0'
                have hc0' : c ≠ 0 := by intro h; subst h; omega
                have hpc := hpos_t c hc0' hc1
                have ha_z : (0 : ℤ) * 0 - 2 * 0 * (0 % 2) - (0 % 2) ^ 2 = 0 := rfl
                rw [ha_z]; linarith only [hpc]
              · have hpa := hpos_t a ha0' ha1
                linarith only [hc0, hpa]
            · have hdn : 6 ≤ 6 * d * d := by linarith only [mul_self_pos.mpr hd0]
              linarith only [ha0, hc0, hdn]
          · have hbn : 2 ≤ 2 * b * b := by linarith only [mul_self_pos.mpr hb0]
            have hdsq : 0 ≤ 6 * d * d := by nlinarith only [sq_nonneg d]
            linarith only [ha0, hc0, hbn, hdsq]
    have hAx_lt : biquadA (biquadDivRt2 (biquadAdd y (biquadRemRt2 y))) < biquadA y := by
      linarith only [h2, hdiff, hpos_diff]
    rw [hyA, hy] at hAx_lt
    dsimp only
    exact hAx_lt

private theorem biquadModRt2_fix_bool :
    checkNatLt 16 (fun mask =>
      let x : Biquad23 :=
        ((mask % 2 : ℕ), ((mask / 2) % 2 : ℕ), ((mask / 4) % 2 : ℕ), ((mask / 8) % 2 : ℕ))
      decide (((biquadModRt2Step biquadOne)^[2]) x = x)) = true := by
  decide

private theorem biquadModRt2_box14_bool :
    checkBiquadBox (fun x =>
      if biquadA x ≤ 14 then
        let q1 := biquadModRt2Step biquadOne x
        let q2 := biquadModRt2Step biquadOne q1
        let q3 := biquadModRt2Step biquadOne q2
        let q4 := biquadModRt2Step biquadOne q3
        let n1 := biquadModRt2Step (biquadNeg biquadOne) x
        let n2 := biquadModRt2Step (biquadNeg biquadOne) n1
        let n3 := biquadModRt2Step (biquadNeg biquadOne) n2
        let n4 := biquadModRt2Step (biquadNeg biquadOne) n3
        decide (0 ≤ q4.1 ∧ q4.1 ≤ 1 ∧ 0 ≤ q4.2.1 ∧ q4.2.1 ≤ 1 ∧
          0 ≤ q4.2.2.1 ∧ q4.2.2.1 ≤ 1 ∧ 0 ≤ q4.2.2.2 ∧ q4.2.2.2 ≤ 1) &&
        decide (biquadA n4 ≤ 12)
      else true) = true := by
  decide

theorem biquadModRt2_classification :
    (∀ x : Biquad23, 0 ≤ x.1 ∧ x.1 ≤ 1 → 0 ≤ x.2.1 ∧ x.2.1 ≤ 1 →
      0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 1 → 0 ≤ x.2.2.2 ∧ x.2.2.2 ≤ 1 →
      ((biquadModRt2Step biquadOne)^[2]) x = x) ∧
    (∀ x : Biquad23, ∃ k,
      let y := ((biquadModRt2Step biquadOne)^[k]) x
      0 ≤ y.1 ∧ y.1 ≤ 1 ∧ 0 ≤ y.2.1 ∧ y.2.1 ≤ 1 ∧
      0 ≤ y.2.2.1 ∧ y.2.2.1 ≤ 1 ∧ 0 ≤ y.2.2.2 ∧ y.2.2.2 ≤ 1) ∧
    (∀ x : Biquad23, ∃ k, biquadA (((biquadModRt2Step (biquadNeg biquadOne))^[k]) x) ≤ 12) ∧
    (∀ x : Biquad23, (x.1 % 2 = 1 ∨ x.2.2.1 % 2 = 1) →
      ((biquadModRt2Step (2, 0, 0, 0))^[2]) x = x) ∧
    (∀ k : ℕ,
      ((biquadModRt2Step biquadU2)^[k])
        (biquadAdd (biquadNeg biquadOne) (biquadPow biquadSqrt2 k)) =
      biquadAdd (biquadNeg biquadOne) (biquadPow biquadU2 k)) ∧
    (∀ k : ℕ,
      ((biquadModRt2Step biquadU3)^[2 * k])
        (biquadAdd (biquadNeg biquadOne) (biquadPow (2, 0, 0, 0) k)) =
      biquadAdd (biquadNeg biquadOne) (biquadPow biquadU3 k)) ∧
    (∀ k : ℕ,
      ((biquadModRt2Step biquadSqrt3)^[k])
        (biquadAdd (0, -1, -1, 0) (biquadPow biquadSqrt2 k)) =
      biquadAdd (0, -1, -1, 0) (biquadPow biquadSqrt3 k)) ∧
    ((10 : ℤ) ^ 23 < biquadA (((biquadModRt2Step biquadU6)^[16]) (1, 1, 0, 0))) := by
  have h1fix : ∀ x : Biquad23, 0 ≤ x.1 ∧ x.1 ≤ 1 → 0 ≤ x.2.1 ∧ x.2.1 ≤ 1 →
      0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 1 → 0 ≤ x.2.2.2 ∧ x.2.2.2 ≤ 1 →
      ((biquadModRt2Step biquadOne)^[2]) x = x := by
    intro x h0 h1 h2 h3
    let mask := x.1.natAbs + 2 * x.2.1.natAbs + 4 * x.2.2.1.natAbs + 8 * x.2.2.2.natAbs
    have hlt : mask < 16 := by dsimp [mask]; omega
    have hchk := checkNatLt_sound biquadModRt2_fix_bool mask hlt
    dsimp only at hchk
    rw [decide_eq_true_eq] at hchk
    have hx : x = (((mask % 2 : ℕ) : ℤ), (((mask / 2) % 2 : ℕ) : ℤ),
        (((mask / 4) % 2 : ℕ) : ℤ), (((mask / 8) % 2 : ℕ) : ℤ)) := by
      rcases x with ⟨a, b, c, d⟩; dsimp only [mask] at *; ext <;> dsimp only <;> omega
    rwa [hx]
  have hbox14 : ∀ x : Biquad23, biquadA x ≤ 14 →
      (let q4 := ((biquadModRt2Step biquadOne)^[4] x);
        0 ≤ q4.1 ∧ q4.1 ≤ 1 ∧ 0 ≤ q4.2.1 ∧ q4.2.1 ≤ 1 ∧
        0 ≤ q4.2.2.1 ∧ q4.2.2.1 ≤ 1 ∧ 0 ≤ q4.2.2.2 ∧ q4.2.2.2 ≤ 1) ∧
      biquadA (((biquadModRt2Step (biquadNeg biquadOne))^[4]) x) ≤ 12 := by
    intro x hx
    dsimp [biquadA] at hx
    have ha := int_sq_le_bound x.1 3 (by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2.1, sq_nonneg x.2.2.2]) (by decide)
    have hb := int_sq_le_bound x.2.1 2 (by nlinarith [sq_nonneg x.1, sq_nonneg x.2.2.1, sq_nonneg x.2.2.2]) (by decide)
    have hc := int_sq_le_bound x.2.2.1 2 (by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2.2]) (by decide)
    have hd := int_sq_le_bound x.2.2.2 1 (by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2.1]) (by decide)
    have hchk := checkBiquadBox_sound biquadModRt2_box14_bool x ha hb hc hd
    have hle : biquadA x ≤ 14 := hx
    have hbt := bool_ite_true hle hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbt
    exact ⟨hbt.1, hbt.2⟩
  have hdesc14 : ∀ m : Biquad23, (∀ y : Biquad23, 15 ≤ biquadA y → biquadA (biquadModRt2Step m y) < biquadA y) →
      ∀ (n : ℕ) (x : Biquad23), (biquadA x).natAbs = n → ∃ k, biquadA (((biquadModRt2Step m)^[k]) x) ≤ 14 := by
    intro m hdrop n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hle : biquadA x ≤ 14
      · exact ⟨0, by simpa using hle⟩
      · have hlt := hdrop x (by omega)
        have hnn := biquadA_nonneg (biquadModRt2Step m x)
        have hnat : (biquadA (biquadModRt2Step m x)).natAbs < n := by omega
        rcases ih _ hnat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hm2 : ∀ x : Biquad23, (x.1 % 2 = 1 ∨ x.2.2.1 % 2 = 1) →
      ((biquadModRt2Step (2, 0, 0, 0))^[2]) x = x := by
    intro x hx
    have hnd : ¬ (x.1 % 2 = 0 ∧ x.2.2.1 % 2 = 0) := by omega
    have hstep1 : biquadModRt2Step (2, 0, 0, 0) x = biquadMul biquadSqrt2 x := by
      unfold biquadModRt2Step
      rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 hnd)]
      rcases x with ⟨a, b, c, d⟩
      dsimp [biquadMul, biquadRemRt2, biquadAdd, biquadDivRt2, biquadSqrt2]
      simp only [Prod.mk.injEq]
      refine ⟨by omega, by omega, by omega, by omega⟩
    have hev : (biquadMul biquadSqrt2 x).1 % 2 = 0 ∧ (biquadMul biquadSqrt2 x).2.2.1 % 2 = 0 := by
      rcases x with ⟨a, b, c, d⟩; dsimp [biquadMul, biquadSqrt2]; omega
    have hstep2 : biquadModRt2Step (2, 0, 0, 0) (biquadMul biquadSqrt2 x) = x := by
      unfold biquadModRt2Step
      rw [ite_eq_left_iff.mpr (fun h0 => absurd hev h0)]
      rw [biquadDivRt2]; rcases x with ⟨a, b, c, d⟩
      dsimp [biquadMul, biquadSqrt2]
      simp only [Prod.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega⟩
    rw [Function.iterate_succ_apply', Function.iterate_one, hstep1, hstep2]
  have hshift_s2 : ∀ m x q : Biquad23,
      (x.1 % 2 = 1 ∨ x.2.2.1 % 2 = 1) →
      biquadModRt2Step m (biquadAdd x (biquadMul biquadSqrt2 q)) =
        biquadAdd (biquadModRt2Step m x) (biquadMul m q) := by
    intro m x q hx
    have hnd1 : ¬ (x.1 % 2 = 0 ∧ x.2.2.1 % 2 = 0) := by omega
    have hpar_s2 : (biquadMul biquadSqrt2 q).1 % 2 = 0 ∧ (biquadMul biquadSqrt2 q).2.2.1 % 2 = 0 := by
      rcases q with ⟨q0, q1, q2, q3⟩; dsimp [biquadMul, biquadSqrt2]; omega
    have hnd2 : ¬ ((biquadAdd x (biquadMul biquadSqrt2 q)).1 % 2 = 0 ∧
        (biquadAdd x (biquadMul biquadSqrt2 q)).2.2.1 % 2 = 0) := by
      dsimp [biquadAdd]; omega
    have hite2 : biquadModRt2Step m (biquadAdd x (biquadMul biquadSqrt2 q)) =
        biquadDivRt2 (biquadAdd (biquadMul m (biquadAdd x (biquadMul biquadSqrt2 q)))
          (biquadRemRt2 (biquadMul m (biquadAdd x (biquadMul biquadSqrt2 q))))) := by
      unfold biquadModRt2Step
      exact ite_eq_right_iff.mpr (fun h0 => absurd h0 hnd2)
    have hite1 : biquadModRt2Step m x =
        biquadDivRt2 (biquadAdd (biquadMul m x) (biquadRemRt2 (biquadMul m x))) := by
      unfold biquadModRt2Step; split_ifs; rfl
    have hmadd : biquadMul m (biquadAdd x (biquadMul biquadSqrt2 q)) =
        biquadAdd (biquadMul m x) (biquadMul biquadSqrt2 (biquadMul m q)) := by
      rw [biquadMul_add, ← biquadMul_assoc, biquadMul_comm m biquadSqrt2, biquadMul_assoc]
    have hrem : biquadRemRt2 (biquadAdd (biquadMul m x) (biquadMul biquadSqrt2 (biquadMul m q))) =
        biquadRemRt2 (biquadMul m x) := by
      rcases biquadMul m q with ⟨r0, r1, r2, r3⟩
      dsimp [biquadRemRt2, biquadAdd, biquadMul, biquadSqrt2]
      ext <;> dsimp only <;> omega
    rw [hite2, hite1, hmadd, hrem]
    set y := biquadMul m x
    set r := biquadRemRt2 y
    set z := biquadMul m q
    rcases y with ⟨y0, y1, y2, y3⟩; rcases r with ⟨r0, r1, r2, r3⟩; rcases z with ⟨z0, z1, z2, z3⟩
    dsimp [biquadDivRt2, biquadAdd, biquadMul, biquadSqrt2]
    simp only [Prod.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega⟩
  have htor_s2 : ∀ (m f : Biquad23), (f.1 % 2 = 1 ∨ f.2.2.1 % 2 = 1) →
      biquadModRt2Step m f = f →
      ∀ k (q : Biquad23),
        ((biquadModRt2Step m)^[k]) (biquadAdd f (biquadMul (biquadPow biquadSqrt2 k) q)) =
          biquadAdd f (biquadMul (biquadPow m k) q) := by
    intro m f hf hfix k
    induction k with
    | zero => intro q; simp [biquadPow, biquadMul_one_left]
    | succ k ih =>
      intro q
      have hp : biquadMul (biquadPow biquadSqrt2 (k + 1)) q =
          biquadMul biquadSqrt2 (biquadMul (biquadPow biquadSqrt2 k) q) := by
        rw [biquadPow, biquadMul_comm (biquadPow biquadSqrt2 k) biquadSqrt2, biquadMul_assoc]
      rw [Function.iterate_succ_apply, hp, hshift_s2 m f _ hf, hfix]
      have hc : biquadMul m (biquadMul (biquadPow biquadSqrt2 k) q) =
          biquadMul (biquadPow biquadSqrt2 k) (biquadMul m q) := by
        rw [← biquadMul_assoc, biquadMul_comm m, biquadMul_assoc]
      rw [hc, ih (biquadMul m q)]
      have hm1 : biquadMul (biquadPow m k) (biquadMul m q) = biquadMul (biquadPow m (k + 1)) q := by
        rw [← biquadMul_assoc]; rfl
      rw [hm1]
  have hu3_rt2 : ∀ k : ℕ,
      ((biquadModRt2Step biquadU3)^[2 * k])
        (biquadAdd (biquadNeg biquadOne) (biquadPow (2, 0, 0, 0) k)) =
      biquadAdd (biquadNeg biquadOne) (biquadPow biquadU3 k) := by
    have h2eq : ∀ z : Biquad23, biquadMul (2, 0, 0, 0) z =
        biquadMul biquadSqrt2 (biquadMul biquadSqrt2 z) := by
      intro z; rcases z with ⟨z0, z1, z2, z3⟩; dsimp [biquadMul, biquadSqrt2]; ext <;> ring
    have hstep12_u3 : ∀ z : Biquad23,
        biquadModRt2Step biquadU3 (biquadModRt2Step biquadU3
          (biquadAdd (biquadNeg biquadOne) (biquadMul (2, 0, 0, 0) z))) =
        biquadAdd (biquadNeg biquadOne) (biquadMul biquadU3 z) := by
      intro z
      rw [h2eq, hshift_s2 biquadU3 (biquadNeg biquadOne) _ (by decide)]
      rw [show biquadModRt2Step biquadU3 (biquadNeg biquadOne) = (0, -1, 0, 0) by decide]
      have hc : biquadMul biquadU3 (biquadMul biquadSqrt2 z) =
          biquadMul biquadSqrt2 (biquadMul biquadU3 z) := by
        rw [← biquadMul_assoc, biquadMul_comm biquadU3, biquadMul_assoc]
      rw [hc]
      unfold biquadModRt2Step
      have hdiv_w : (biquadAdd (0, -1, 0, 0) (biquadMul biquadSqrt2 (biquadMul biquadU3 z))).1 % 2 = 0 ∧
          (biquadAdd (0, -1, 0, 0) (biquadMul biquadSqrt2 (biquadMul biquadU3 z))).2.2.1 % 2 = 0 := by
        rcases biquadMul biquadU3 z with ⟨w0, w1, w2, w3⟩
        dsimp [biquadAdd, biquadMul, biquadSqrt2]; omega
      rw [ite_eq_left_iff.mpr (fun h0 => absurd hdiv_w h0)]
      rcases biquadMul biquadU3 z with ⟨w0, w1, w2, w3⟩
      dsimp [biquadDivRt2, biquadAdd, biquadMul, biquadSqrt2, biquadNeg, biquadOne]
      ext <;> dsimp only <;> omega
    have hgen_u3 : ∀ k (q : Biquad23),
        ((biquadModRt2Step biquadU3)^[2 * k])
          (biquadAdd (biquadNeg biquadOne) (biquadMul (biquadPow (2, 0, 0, 0) k) q)) =
        biquadAdd (biquadNeg biquadOne) (biquadMul (biquadPow biquadU3 k) q) := by
      intro k; induction k with
      | zero => intro q; simp [biquadPow, biquadMul_one_left]
      | succ k ih =>
        intro q
        have h2k : 2 * (k + 1) = 2 * k + 2 := by ring
        have hpow_m : biquadMul (biquadPow (2, 0, 0, 0) (k + 1)) q =
            biquadMul (2, 0, 0, 0) (biquadMul (biquadPow (2, 0, 0, 0) k) q) := by
          rw [biquadPow, biquadMul_comm (biquadPow (2, 0, 0, 0) k) (2, 0, 0, 0), biquadMul_assoc]
        rw [h2k, Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_one,
          hpow_m, hstep12_u3]
        have hc2 : biquadMul biquadU3 (biquadMul (biquadPow (2, 0, 0, 0) k) q) =
            biquadMul (biquadPow (2, 0, 0, 0) k) (biquadMul biquadU3 q) := by
          rw [← biquadMul_assoc, biquadMul_comm biquadU3, biquadMul_assoc]
        rw [hc2, ih (biquadMul biquadU3 q)]
        congr 1; rw [← biquadMul_assoc]; rfl
    intro k; simpa [biquadMul_one_right] using hgen_u3 k biquadOne
  have hu6_16 : (10 : ℤ) ^ 23 < biquadA (((biquadModRt2Step biquadU6)^[16]) (1, 1, 0, 0)) := by
    rw [← biquadIter16_eq]; decide
  refine ⟨h1fix, ?_, ?_, hm2, ?_, hu3_rt2, ?_, hu6_16⟩
  · intro x
    rcases hdesc14 biquadOne (fun y hy => biquadModRt2_drop_thresholds (Or.inl rfl) hy)
      (biquadA x).natAbs x rfl with ⟨k, hk⟩
    exact ⟨4 + k, by rw [Function.iterate_add_apply]; exact (hbox14 _ hk).1⟩
  · intro x
    rcases hdesc14 (biquadNeg biquadOne)
      (fun y hy => biquadModRt2_drop_thresholds (Or.inr rfl) hy)
      (biquadA x).natAbs x rfl with ⟨k, hk⟩
    exact ⟨4 + k, by rw [Function.iterate_add_apply]; exact (hbox14 _ hk).2⟩
  · intro k; simpa [biquadMul_one_right] using
      htor_s2 biquadU2 (biquadNeg biquadOne) (by decide) (by decide) k biquadOne
  · intro k; simpa [biquadMul_one_right] using
      htor_s2 biquadSqrt3 (0, -1, -1, 0) (by decide) (by decide) k biquadOne

def biquadMod3S (t : ℤ) : ℤ :=
  if t % 3 = 1 then 1 else if t % 3 = 2 then -1 else 0

def biquadRemRt3 (y : Biquad23) : Biquad23 := (biquadMod3S y.1, biquadMod3S y.2.1, 0, 0)

def biquadModRt3Step (m x : Biquad23) : Biquad23 :=
  if x.1 % 3 = 0 ∧ x.2.1 % 3 = 0 then biquadDivRt3 x
  else
    let y := biquadMul m x
    biquadDivRt3 (biquadSub y (biquadRemRt3 y))

private theorem biquadMod3S_spec (t : ℤ) :
    (t - biquadMod3S t) % 3 = 0 ∧ -1 ≤ biquadMod3S t ∧ biquadMod3S t ≤ 1 := by
  unfold biquadMod3S; split_ifs <;> omega

private theorem biquadRemRt3_spec (y : Biquad23) :
    (biquadSub y (biquadRemRt3 y)).1 % 3 = 0 ∧
    (biquadSub y (biquadRemRt3 y)).2.1 % 3 = 0 ∧
    biquadA (biquadRemRt3 y) ≤ 3 := by
  have s0 := biquadMod3S_spec y.1
  have s1 := biquadMod3S_spec y.2.1
  dsimp [biquadSub, biquadAdd, biquadNeg, biquadRemRt3, biquadA]
  refine ⟨by omega, by omega, ?_⟩
  nlinarith [sq_nonneg (biquadMod3S y.1), sq_nonneg (biquadMod3S y.2.1)]

private theorem biquadModRt3_box5_bool :
    checkBiquadBox (fun x =>
      if 1 ≤ biquadA x ∧ biquadA x ≤ 5 then
        decide (biquadA (biquadModRt3Step biquadOne x) < biquadA x) &&
        decide (biquadA (biquadModRt3Step (biquadNeg biquadOne) x) < biquadA x)
      else true) = true := by
  decide

theorem biquadModRt3_drop_thresholds {m x : Biquad23} :
    ((m = biquadOne ∨ m = biquadNeg biquadOne) → x ≠ biquadZero →
      biquadA (biquadModRt3Step m x) < biquadA x) ∧
    (m = biquadSqrt2 → 30 ≤ biquadA x →
      biquadA (biquadModRt3Step m x) < biquadA x) := by
  have hdiv3 : ∀ z : Biquad23, z.1 % 3 = 0 ∧ z.2.1 % 3 = 0 →
      3 * biquadA (biquadDivRt3 z) = biquadA z := by
    intro z hz
    conv_rhs => rw [← biquadRt3_mul_divRt3 hz]
    rw [biquadA_mul_sqrt3]
  refine ⟨?_, ?_⟩
  · intro hm hne
    have hAx_pos : 1 ≤ biquadA x := by
      have hn0 := mt (biquadA_eq_zero_iff x).mp hne
      have hnn := biquadA_nonneg x
      omega
    by_cases hx6 : 6 ≤ biquadA x
    · unfold biquadModRt3Step; split_ifs with hd
      · have h3 := hdiv3 x hd; omega
      · set y := biquadMul m x
        have hy : biquadA y = biquadA x := by
          rcases hm with rfl | rfl
          · rw [show y = biquadMul biquadOne x from rfl, biquadMul_one_left]
          · have hn : biquadMul (biquadNeg biquadOne) x = biquadNeg x := by
              rcases x with ⟨a, b, c, d⟩; dsimp [biquadMul, biquadNeg, biquadOne]; ext <;> ring
            rw [show y = biquadMul (biquadNeg biquadOne) x from rfl, hn]
            exact (biquadA_galois x).2.2.2
        have hrem := biquadRemRt3_spec y
        have h3 : 3 * biquadA (biquadDivRt3 (biquadSub y (biquadRemRt3 y))) =
            biquadA (biquadAdd y (biquadNeg (biquadRemRt3 y))) :=
          hdiv3 _ ⟨hrem.1, hrem.2.1⟩
        have hs_le : biquadA (biquadNeg (biquadRemRt3 y)) ≤ 3 := by
          rw [(biquadA_galois _).2.2.2]; exact hrem.2.2
        exact @biquadA_drop_of_bounds (biquadDivRt3 (biquadSub y (biquadRemRt3 y))) y
          (biquadNeg (biquadRemRt3 y)) x 3 1 1 3 (le_of_eq h3) (by rw [hy]) hs_le
          (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by nlinarith)
    · have hle5 : 1 ≤ biquadA x ∧ biquadA x ≤ 5 := by omega
      dsimp [biquadA] at hx6
      have ha := int_sq_le_bound x.1 3 (by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2.1, sq_nonneg x.2.2.2]) (by decide)
      have hb := int_sq_le_bound x.2.1 2 (by nlinarith [sq_nonneg x.1, sq_nonneg x.2.2.1, sq_nonneg x.2.2.2]) (by decide)
      have hc := int_sq_le_bound x.2.2.1 2 (by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2.2]) (by decide)
      have hd := int_sq_le_bound x.2.2.2 1 (by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2.1]) (by decide)
      have hchk := checkBiquadBox_sound biquadModRt3_box5_bool x ha hb hc hd
      have hbt := bool_ite_true hle5 hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbt
      rcases hm with rfl | rfl
      · exact hbt.1
      · exact hbt.2
  · rintro rfl hx
    unfold biquadModRt3Step; split_ifs with hd
    · have h3 := hdiv3 x hd; omega
    · set y := biquadMul biquadSqrt2 x
      have hrem := biquadRemRt3_spec y
      have h3 : 3 * biquadA (biquadDivRt3 (biquadSub y (biquadRemRt3 y))) =
          biquadA (biquadAdd y (biquadNeg (biquadRemRt3 y))) :=
        hdiv3 _ ⟨hrem.1, hrem.2.1⟩
      have hs_le : biquadA (biquadNeg (biquadRemRt3 y)) ≤ 3 := by
        rw [(biquadA_galois _).2.2.2]; exact hrem.2.2
      exact @biquadA_drop_of_bounds (biquadDivRt3 (biquadSub y (biquadRemRt3 y))) y
        (biquadNeg (biquadRemRt3 y)) x 3 2 1 3 (le_of_eq h3)
        (by rw [show y = biquadMul biquadSqrt2 x from rfl, biquadA_mul_sqrt2]; simp) hs_le
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by nlinarith)

private theorem biquadMod3S_add_three_mul (u v : ℤ) :
    biquadMod3S (u + 3 * v) = biquadMod3S u := by
  unfold biquadMod3S
  have hmod : (u + 3 * v) % 3 = u % 3 := by omega
  rw [hmod]

theorem biquadModRt3_classification :
    (∀ x : Biquad23, ∃ k, ((biquadModRt3Step biquadOne)^[k]) x = biquadZero) ∧
    (∀ x : Biquad23, ∃ k, ((biquadModRt3Step (biquadNeg biquadOne))^[k]) x = biquadZero) ∧
    (∀ x : Biquad23, ∃ k, biquadA (((biquadModRt3Step biquadSqrt2)^[k]) x) ≤ 29) ∧
    (biquadModRt3Step biquadU2 biquadU2 = (0, 0, 1, 1) ∧
      biquadModRt3Step biquadU2 (0, 0, 1, 1) = biquadU2 ∧
      ∀ k : ℕ, ((biquadModRt3Step biquadU2)^[2 * k])
          (biquadAdd biquadU2 (biquadPow (3, 0, 0, 0) k)) =
        biquadAdd biquadU2 (biquadPow biquadU2 k)) ∧
    (∀ t : ℕ, let x_t : Biquad23 := (((3 : ℤ) ^ t - 1) / 2, 0, 0, 0);
      biquadAdd (biquadScale 2 (((biquadModRt3Step biquadU3)^[2 * t]) x_t)) biquadOne =
        biquadPow biquadU3 (2 * t)) ∧
    (∀ k : ℕ,
      ((biquadModRt3Step (2, 0, 0, 0))^[k])
        (biquadAdd (biquadNeg biquadU3) (biquadPow biquadSqrt3 k)) =
      biquadAdd (biquadNeg biquadU3) (biquadPow (2, 0, 0, 0) k)) ∧
    ((3 : ℤ) * 10 ^ 20 < biquadA (((biquadModRt3Step biquadU6)^[16]) (1, 1, 0, 0))) := by
  have hzero : ∀ m : Biquad23, (∀ y : Biquad23, y ≠ biquadZero → biquadA (biquadModRt3Step m y) < biquadA y) →
      ∀ (n : ℕ) (x : Biquad23), (biquadA x).natAbs = n →
      ∃ k, ((biquadModRt3Step m)^[k]) x = biquadZero := by
    intro m hdrop n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hx0 : x = biquadZero
      · exact ⟨0, by simpa using hx0⟩
      · have hlt := hdrop x hx0
        have hnn := biquadA_nonneg (biquadModRt3Step m x)
        have hnat : (biquadA (biquadModRt3Step m x)).natAbs < n := by omega
        rcases ih _ hnat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdesc29 : ∀ (n : ℕ) (x : Biquad23), (biquadA x).natAbs = n →
      ∃ k, biquadA (((biquadModRt3Step biquadSqrt2)^[k]) x) ≤ 29 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hle : biquadA x ≤ 29
      · exact ⟨0, by simpa using hle⟩
      · have hlt := (biquadModRt3_drop_thresholds (m := biquadSqrt2) (x := x)).2 rfl (by omega)
        have hnn := biquadA_nonneg (biquadModRt3Step biquadSqrt2 x)
        have hnat : (biquadA (biquadModRt3Step biquadSqrt2 x)).natAbs < n := by omega
        rcases ih _ hnat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hshift_s3 : ∀ m x q : Biquad23, (x.1 % 3 ≠ 0 ∨ x.2.1 % 3 ≠ 0) →
      biquadModRt3Step m (biquadAdd x (biquadMul biquadSqrt3 q)) =
        biquadAdd (biquadModRt3Step m x) (biquadMul m q) := by
    intro m x q hx
    have hnd1 : ¬ (x.1 % 3 = 0 ∧ x.2.1 % 3 = 0) := by omega
    have hs3_par : (biquadMul biquadSqrt3 q).1 % 3 = 0 ∧ (biquadMul biquadSqrt3 q).2.1 % 3 = 0 := by
      rcases q with ⟨q0, q1, q2, q3⟩; dsimp [biquadMul, biquadSqrt3]; omega
    have hnd2 : ¬ ((biquadAdd x (biquadMul biquadSqrt3 q)).1 % 3 = 0 ∧
        (biquadAdd x (biquadMul biquadSqrt3 q)).2.1 % 3 = 0) := by
      dsimp [biquadAdd]; omega
    have hite2 : biquadModRt3Step m (biquadAdd x (biquadMul biquadSqrt3 q)) =
        biquadDivRt3 (biquadSub (biquadMul m (biquadAdd x (biquadMul biquadSqrt3 q)))
          (biquadRemRt3 (biquadMul m (biquadAdd x (biquadMul biquadSqrt3 q))))) := by
      unfold biquadModRt3Step
      exact ite_eq_right_iff.mpr (fun h0 => absurd h0 hnd2)
    have hite1 : biquadModRt3Step m x =
        biquadDivRt3 (biquadSub (biquadMul m x) (biquadRemRt3 (biquadMul m x))) := by
      unfold biquadModRt3Step
      exact ite_eq_right_iff.mpr (fun h0 => absurd h0 hnd1)
    have hmadd : biquadMul m (biquadAdd x (biquadMul biquadSqrt3 q)) =
        biquadAdd (biquadMul m x) (biquadMul biquadSqrt3 (biquadMul m q)) := by
      rw [biquadMul_add, ← biquadMul_assoc, biquadMul_comm m biquadSqrt3, biquadMul_assoc]
    have hrem : biquadRemRt3 (biquadAdd (biquadMul m x) (biquadMul biquadSqrt3 (biquadMul m q))) =
        biquadRemRt3 (biquadMul m x) := by
      rcases biquadMul m q with ⟨r0, r1, r2, r3⟩
      have ha0 : (biquadAdd (biquadMul m x) (biquadMul biquadSqrt3 (r0, r1, r2, r3))).1 =
          (biquadMul m x).1 + 3 * r2 := by
        dsimp [biquadAdd, biquadMul, biquadSqrt3]; ring
      have ha1 : (biquadAdd (biquadMul m x) (biquadMul biquadSqrt3 (r0, r1, r2, r3))).2.1 =
          (biquadMul m x).2.1 + 3 * r3 := by
        dsimp [biquadAdd, biquadMul, biquadSqrt3]; ring
      dsimp [biquadRemRt3]
      rw [ha0, ha1, biquadMod3S_add_three_mul, biquadMod3S_add_three_mul]
    rw [hite2, hite1, hmadd, hrem]
    set y := biquadMul m x
    set r := biquadRemRt3 y
    set z := biquadMul m q
    rcases y with ⟨y0, y1, y2, y3⟩; rcases r with ⟨r0, r1, r2, r3⟩; rcases z with ⟨z0, z1, z2, z3⟩
    dsimp [biquadDivRt3, biquadSub, biquadAdd, biquadNeg, biquadMul, biquadSqrt3]
    simp only [Prod.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega⟩
  have htor_s3 : ∀ (m f : Biquad23), (f.1 % 3 ≠ 0 ∨ f.2.1 % 3 ≠ 0) →
      biquadModRt3Step m f = f →
      ∀ k (q : Biquad23),
        ((biquadModRt3Step m)^[k]) (biquadAdd f (biquadMul (biquadPow biquadSqrt3 k) q)) =
          biquadAdd f (biquadMul (biquadPow m k) q) := by
    intro m f hf hfix k
    induction k with
    | zero => intro q; simp [biquadPow, biquadMul_one_left]
    | succ k ih =>
      intro q
      have hp : biquadMul (biquadPow biquadSqrt3 (k + 1)) q =
          biquadMul biquadSqrt3 (biquadMul (biquadPow biquadSqrt3 k) q) := by
        rw [biquadPow, biquadMul_comm (biquadPow biquadSqrt3 k) biquadSqrt3, biquadMul_assoc]
      rw [Function.iterate_succ_apply, hp, hshift_s3 m f _ hf, hfix]
      have hc : biquadMul m (biquadMul (biquadPow biquadSqrt3 k) q) =
          biquadMul (biquadPow biquadSqrt3 k) (biquadMul m q) := by
        rw [← biquadMul_assoc, biquadMul_comm m, biquadMul_assoc]
      rw [hc, ih (biquadMul m q)]
      have hm1 : biquadMul (biquadPow m k) (biquadMul m q) = biquadMul (biquadPow m (k + 1)) q := by
        rw [← biquadMul_assoc]; rfl
      rw [hm1]
  have hu2_2step : biquadModRt3Step biquadU2 biquadU2 = (0, 0, 1, 1) ∧
      biquadModRt3Step biquadU2 (0, 0, 1, 1) = biquadU2 := ⟨by decide, by decide⟩
  have hu2_3pow : ∀ k : ℕ,
      ((biquadModRt3Step biquadU2)^[2 * k])
          (biquadAdd biquadU2 (biquadPow (3, 0, 0, 0) k)) =
        biquadAdd biquadU2 (biquadPow biquadU2 k) := by
    have h3eq : ∀ q : Biquad23, biquadMul (3, 0, 0, 0) q =
        biquadMul biquadSqrt3 (biquadMul biquadSqrt3 q) := by
      intro q; rcases q with ⟨q0, q1, q2, q3⟩; dsimp [biquadMul, biquadSqrt3]; ext <;> ring
    have hgen : ∀ k (q : Biquad23),
        ((biquadModRt3Step biquadU2)^[2 * k])
            (biquadAdd biquadU2 (biquadMul (biquadPow (3, 0, 0, 0) k) q)) =
          biquadAdd biquadU2 (biquadMul (biquadPow biquadU2 k) q) := by
      intro k; induction k with
      | zero => intro q; simp [biquadPow, biquadMul_one_left]
      | succ k ih =>
        intro q
        have hstep12 : ∀ z : Biquad23,
            biquadModRt3Step biquadU2 (biquadModRt3Step biquadU2
              (biquadAdd biquadU2 (biquadMul (3, 0, 0, 0) z))) =
            biquadAdd biquadU2 (biquadMul biquadU2 z) := by
          intro z
          rw [h3eq, hshift_s3 biquadU2 biquadU2 _ (by decide), hu2_2step.1]
          have hc : biquadMul biquadU2 (biquadMul biquadSqrt3 z) =
              biquadMul biquadSqrt3 (biquadMul biquadU2 z) := by
            rw [← biquadMul_assoc, biquadMul_comm biquadU2, biquadMul_assoc]
          rw [hc]
          unfold biquadModRt3Step
          have hdiv_w : ((biquadAdd (0, 0, 1, 1) (biquadMul biquadSqrt3 (biquadMul biquadU2 z))).1 % 3 = 0 ∧
              (biquadAdd (0, 0, 1, 1) (biquadMul biquadSqrt3 (biquadMul biquadU2 z))).2.1 % 3 = 0) := by
            rcases biquadMul biquadU2 z with ⟨w0, w1, w2, w3⟩
            dsimp [biquadAdd, biquadMul, biquadSqrt3]; omega
          rw [ite_eq_left_iff.mpr (fun h0 => absurd hdiv_w h0)]
          rcases biquadMul biquadU2 z with ⟨w0, w1, w2, w3⟩
          dsimp [biquadDivRt3, biquadAdd, biquadMul, biquadSqrt3, biquadU2]
          simp only [Prod.mk.injEq]; refine ⟨by omega, by omega, by omega, by omega⟩
        have h2k : 2 * (k + 1) = 2 * k + 2 := by ring
        have hpow_m : biquadMul (biquadPow (3, 0, 0, 0) (k + 1)) q =
            biquadMul (3, 0, 0, 0) (biquadMul (biquadPow (3, 0, 0, 0) k) q) := by
          rw [biquadPow, biquadMul_comm (biquadPow (3, 0, 0, 0) k) (3, 0, 0, 0), biquadMul_assoc]
        rw [h2k, Function.iterate_add_apply, Function.iterate_succ_apply,
          Function.iterate_one, hpow_m, hstep12]
        have hc2 : biquadMul biquadU2 (biquadMul (biquadPow (3, 0, 0, 0) k) q) =
            biquadMul (biquadPow (3, 0, 0, 0) k) (biquadMul biquadU2 q) := by
          rw [← biquadMul_assoc, biquadMul_comm biquadU2, biquadMul_assoc]
        rw [hc2, ih (biquadMul biquadU2 q)]
        congr 1; rw [← biquadMul_assoc]; rfl
    intro k; simpa [biquadMul_one_right] using hgen k biquadOne
  have hu3_hensel : ∀ t : ℕ, let x_t : Biquad23 := (((3 : ℤ) ^ t - 1) / 2, 0, 0, 0);
      biquadAdd (biquadScale 2 (((biquadModRt3Step biquadU3)^[2 * t]) x_t)) biquadOne =
        biquadPow biquadU3 (2 * t) := by
    intro t x_t
    have hdvd2 : (2 : ℤ) ∣ (3 : ℤ) ^ t - 1 := by
      induction t with
      | zero => decide
      | succ t ih =>
        rcases ih with ⟨q, hq⟩; refine ⟨3 * q + 1, ?_⟩; rw [pow_succ]; linarith
    have hinv : ∀ k ≤ 2 * t,
        biquadAdd (biquadScale 2 (((biquadModRt3Step biquadU3)^[k]) x_t)) biquadOne =
        biquadMul (biquadPow biquadU3 k) (biquadPow biquadSqrt3 (2 * t - k)) := by
      intro k hk; induction k with
      | zero =>
        dsimp [biquadPow]; rw [biquadMul_one_left]
        have heven : ∀ m : ℕ, biquadPow biquadSqrt3 (2 * m) = ((3 : ℤ) ^ m, 0, 0, 0) := by
          intro m; induction m with
          | zero => rfl
          | succ m ih =>
            rw [Nat.mul_add, biquadPow_add, ih, pow_succ]
            have h32 : biquadPow biquadSqrt3 2 = (3, 0, 0, 0) := by decide
            rw [h32]; dsimp [biquadMul]; ext <;> ring
        rw [heven]
        have hqt := Int.mul_ediv_cancel' hdvd2
        dsimp [x_t, biquadAdd, biquadScale, biquadOne]
        exact Prod.ext (by linarith) (Prod.ext rfl (Prod.ext rfl rfl))
      | succ k ih =>
        have ihk := ih (Nat.le_of_succ_le hk)
        set xk := ((biquadModRt3Step biquadU3)^[k]) x_t
        have hsub : 2 * t - k = (2 * t - (k + 1)) + 1 := by omega
        have hdiv_s3 : (biquadMul (biquadPow biquadU3 k) (biquadPow biquadSqrt3 (2 * t - k))).1 % 3 = 0 ∧
            (biquadMul (biquadPow biquadU3 k) (biquadPow biquadSqrt3 (2 * t - k))).2.1 % 3 = 0 := by
          have hp : biquadMul (biquadPow biquadU3 k) (biquadPow biquadSqrt3 (2 * t - k)) =
              biquadMul biquadSqrt3 (biquadMul (biquadPow biquadU3 k)
                (biquadPow biquadSqrt3 (2 * t - (k + 1)))) := by
            rw [hsub, biquadPow, biquadMul_comm (biquadPow biquadSqrt3 _) biquadSqrt3,
              ← biquadMul_assoc, biquadMul_comm (biquadPow biquadU3 k) biquadSqrt3, biquadMul_assoc]
          rw [hp]; rcases biquadMul (biquadPow biquadU3 k) (biquadPow biquadSqrt3 (2 * t - (k + 1)))
            with ⟨z0, z1, z2, z3⟩; dsimp [biquadMul, biquadSqrt3]; omega
        have hpar : xk.1 % 3 = 1 ∧ xk.2.1 % 3 = 0 := by
          have h0 := congrArg (fun z : Biquad23 => z.1) ihk
          have h1 := congrArg (fun z : Biquad23 => z.2.1) ihk
          dsimp [biquadAdd, biquadScale, biquadOne] at h0 h1
          omega
        have hx_succ : ((biquadModRt3Step biquadU3)^[k + 1]) x_t = biquadModRt3Step biquadU3 xk :=
          Function.iterate_succ_apply' _ _ _
        rw [hx_succ]
        have hstep_eq : biquadModRt3Step biquadU3 xk =
            biquadDivRt3 (biquadAdd (biquadMul biquadU3 xk) biquadOne) := by
          unfold biquadModRt3Step
          have hnd : ¬ (xk.1 % 3 = 0 ∧ xk.2.1 % 3 = 0) := by omega
          rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 hnd)]
          have hrem : biquadRemRt3 (biquadMul biquadU3 xk) = (-1, 0, 0, 0) := by
            rcases xk with ⟨a, b, c, d⟩; dsimp only at hpar
            have hy0 : (biquadMul biquadU3 (a, b, c, d)).1 % 3 = 2 := by
              dsimp [biquadMul, biquadU3]; omega
            have hy1 : (biquadMul biquadU3 (a, b, c, d)).2.1 % 3 = 0 := by
              dsimp [biquadMul, biquadU3]; omega
            dsimp [biquadRemRt3, biquadMod3S]
            split_ifs
            all_goals first | exact False.elim (by omega) | rfl
          dsimp only; rw [hrem]; rfl
        rw [hstep_eq]
        apply biquadMul_cancel_left (by decide : biquadSqrt3 ≠ biquadZero)
        have hsub_par : (biquadAdd (biquadMul biquadU3 xk) biquadOne).1 % 3 = 0 ∧
            (biquadAdd (biquadMul biquadU3 xk) biquadOne).2.1 % 3 = 0 := by
          rcases xk with ⟨a, b, c, d⟩; dsimp only at hpar
          dsimp [biquadAdd, biquadMul, biquadU3, biquadOne]; omega
        have hmul_lhs : biquadMul biquadSqrt3
            (biquadAdd (biquadScale 2 (biquadDivRt3 (biquadAdd (biquadMul biquadU3 xk) biquadOne)))
              biquadOne) =
            biquadMul biquadU3 (biquadAdd (biquadScale 2 xk) biquadOne) := by
          rw [biquadMul_add, biquadMul_one_right, biquadMul_comm biquadSqrt3 (biquadScale 2 _),
            biquadMul_scale_left, biquadMul_comm _ biquadSqrt3, biquadRt3_mul_divRt3 hsub_par]
          rcases xk with ⟨a, b, c, d⟩
          dsimp [biquadScale, biquadAdd, biquadMul, biquadU3, biquadOne, biquadSqrt3]
          ext <;> ring
        rw [hmul_lhs, ihk, hsub, biquadPow]
        have hm : ∀ a b c d : Biquad23,
            biquadMul a (biquadMul b (biquadMul c d)) =
            biquadMul d (biquadMul (biquadMul b a) c) := by
          intro a b c d
          rw [← biquadMul_assoc a b, biquadMul_comm a b, ← biquadMul_assoc,
            biquadMul_comm (biquadMul (biquadMul b a) c) d]
        exact hm _ _ _ _
    simpa [biquadPow, biquadMul_one_right] using hinv (2 * t) (le_refl _)
  have hu6_16 : (3 : ℤ) * 10 ^ 20 < biquadA (((biquadModRt3Step biquadU6)^[16]) (1, 1, 0, 0)) := by
    rw [← biquadIter16_eq]; decide
  refine ⟨fun x => hzero _ (fun y hy => (biquadModRt3_drop_thresholds (x := y)).1 (Or.inl rfl) hy)
      (biquadA x).natAbs x rfl,
    fun x => hzero _ (fun y hy => (biquadModRt3_drop_thresholds (x := y)).1 (Or.inr rfl) hy)
      (biquadA x).natAbs x rfl,
    fun x => hdesc29 (biquadA x).natAbs x rfl,
    ⟨hu2_2step.1, hu2_2step.2, hu2_3pow⟩,
    hu3_hensel,
    (fun k => by simpa [biquadMul_one_right] using htor_s3 (2, 0, 0, 0) (biquadNeg biquadU3) (by decide) (by decide) k biquadOne),
    hu6_16⟩

end Biquad23Algebra

/-!
===============================================================================
§3. MASTER SYNTHESIS: CYCLOTOMIC 9TH-ROOT & BIQUADRATIC SUBFIELD COLLATZ
===============================================================================
-/

/-- Master Phase 21 Wave 1 synthesis theorem unifying:
1. `ℤ[ζ_9]` (`Φ_9 = X^6 + X^3 + 1`): cyclic order-`6` Galois group (`ℤ[ω]`, `ℤ[η]` subrings),
   multiplicative norm `cyc9Norm ≥ 0`, inert `(2)` (`N = 64`), totally ramified `(3) = π_9^6`,
   `18` torsion units vs infinite unit `1 + ζ_9` explosion, severe complex-contractive
   `mod π_9` escape (`(6/5)^k * 25 ≤ |emb_1|^2`) vs global `mod 2` torsion convergence.
2. `ℤ[√2, √3]` (`Gal = ℤ/2ℤ × ℤ/2ℤ`): first rank-`3` unit lattice `u_2, u_3, u_6`
   (`ℤ^3` independence + exponential `4^n, 9^n, 49^n` height blowup), `(2) = (√2)^2`,
   `(3) = (√3)^2` ramification, `mod 2` (`N = 16`) & `mod √2` (`N = 4`) `±1` convergence +
   `3`-axis unit escape + `mod √3` (`N = 9`) **global contraction to `0`** for `m = ±1`. -/
theorem cyclotomic_ninth_and_biquadratic_subfield_master :
    (∀ x y : Cyc9, cyc9Norm (cyc9Mul x y) = cyc9Norm x * cyc9Norm y ∧ 0 ≤ cyc9Norm x) ∧
    (∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, (B : ℤ) < cyc9A (cyc9Pow cyc9OnePlusZeta n)) ∧
    (∀ m : Cyc9, (m = cyc9One ∨ m = cyc9Neg cyc9One ∨ m = cyc9Zeta ∨
        m = cyc9OnePlusZeta ∨ m = (2, 0, 0, 0, 0, 0)) →
      ∀ B : ℕ, ∃ N : ℕ, ∀ k ≥ N, (B : ℤ) < cyc9A (((cyc9ModPiStep m)^[k]) (5, 0, 0, 0, 0, 0))) ∧
    (∀ x : Cyc9, ∃ k, ((cyc9Mod2Step (cyc9Neg cyc9One))^[k]) x = cyc9Zero) ∧
    (∀ x : Cyc9, ∃ k, ((cyc9Mod2Step cyc9Zeta)^[k]) x = cyc9Zero) ∧
    (∀ i j k : ℤ,
      biquadMul (biquadPowZ biquadU2 biquadU2Inv i)
        (biquadMul (biquadPowZ biquadU3 biquadU3Inv j)
          (biquadPowZ biquadU6 biquadU6Inv k)) = biquadOne →
      i = 0 ∧ j = 0 ∧ k = 0) ∧
    (∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (B : ℤ) < biquadA (biquadPow biquadU2 n) ∧
      (B : ℤ) < biquadA (biquadPow biquadU3 n) ∧
      (B : ℤ) < biquadA (biquadPow biquadU6 n)) ∧
    (∀ x : Biquad23, ∃ k, ((biquadMod2Step (biquadNeg biquadOne))^[k]) x = biquadZero) ∧
    (∀ x : Biquad23, ∃ k, biquadA (((biquadModRt2Step (biquadNeg biquadOne))^[k]) x) ≤ 12) ∧
    (∀ x : Biquad23, ∃ k, ((biquadModRt3Step biquadOne)^[k]) x = biquadZero) ∧
    (∀ x : Biquad23, ∃ k, ((biquadModRt3Step (biquadNeg biquadOne))^[k]) x = biquadZero) := by
  refine ⟨fun x y => ⟨cyc9Norm_mul x y, cyc9Norm_nonneg x⟩,
    cyc9_unit_height_explosion.2.2.2.2.2,
    fun m hm => (cyc9ModPi_classification.2 m hm).2,
    cyc9Mod2_classification.1.2.2.1,
    cyc9Mod2_classification.1.2.2.2,
    biquad_rank3_unit_independence.2.1,
    biquad_rank3_unit_independence.2.2.2,
    biquadMod2_classification.2.2.1,
    biquadModRt2_classification.2.2.1,
    biquadModRt3_classification.1,
    biquadModRt3_classification.2.1⟩

end Collatz.CyclotomicNinthAndBiquadraticSubfieldCollatz

end

