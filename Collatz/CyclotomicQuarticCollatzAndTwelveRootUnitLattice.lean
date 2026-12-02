module

public import Collatz.FunctionFieldAndCyclotomicCollatz
public import Collatz.QuadraticIntegerCollatz
public import Collatz.RealQuadraticPellUnitNormIndefinitenessAndConductorDuality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Degree-4 Cyclotomic Collatz Ring Theory on `ℤ[ζ_8]` (`ℚ(i, √2)`) and `ℤ[ζ_{12}]` (`ℚ(i, √3)`)

This standalone module lifts our Collatz algebraic-number-theoretic framework into the two
canonical degree-`4` cyclotomic integer rings `ℤ[ζ_8]` (`ℚ(i, √2)`) and `ℤ[ζ_{12}]` (`ℚ(i, √3)`),
using strictly standard Lean foundations (`{propext, Classical.choice, Quot.sound}`), zero
overrides, and purely elementary integer and Archimedean algebra:

1. **§1. Degree-`4` Ring `ℤ[ζ_8]` (`ζ_8^4 + 1 = 0`), Total Ramification `(2) = (π_8)^4`,
   Unit Lattice `{±1, ±ζ_8, ±ζ_8^2, ±ζ_8^3} × ⟨1 + √2⟩`, & `mod π_8` vs `mod 2` Collatz**:
   - Concrete `Cyc8 := ℤ × ℤ × ℤ × ℤ` (`a_0 + a_1 ζ_8 + a_2 ζ_8^2 + a_3 ζ_8^3`), exact
     multiplication `cyc8Mul`, Galois automorphisms `σ_1, σ_3, σ_5, σ_7` forming `ℤ/2ℤ × ℤ/2ℤ`,
     exact quartic field norm `cyc8Norm` (`= (a_0^2 - a_2^2 + 2 a_1 a_3)^2 + (2 a_0 a_2 - a_1^2 + a_3^2)^2 ≥ 0`),
     non-negativity, multiplicativity via `ℤ[i]` relative norm, zero-characterization, and exact
     bridge to `FunctionFieldAndCyclotomicCollatz.Zeta8`.
   - Total ramification `(2) = (π_8)^4`: `π_8 = 1 - ζ_8` (`cyc8Norm π_8 = 2`), prime/irreducible,
     `1 + ζ_8 = (ζ_8 + ζ_8^2 + ζ_8^3) * π_8`, `(1 - ζ_8)^4 ∣ 2` and `2 ∣ (1 - ζ_8)^4`
     (`cyc8Norm 2 = 16 = 2^4`), and exact `π_8`-divisibility (`π_8 ∣ x ↔ 2 ∣ a_0 + a_1 + a_2 + a_3`).
   - Exact `8` torsion units (`±1, ±ζ_8, ±ζ_8^2, ±ζ_8^3`, order `8`, `N = 1`) vs embedded real
     quadratic Pell unit `ε_2 = 1 + √2 = 1 + ζ_8 - ζ_8^3` (`N(ε_2^n) = 1` with unbounded trace
     height `2^{2n - 2} ≤ cyc8Height (ε_2^n)` for `n ≥ 1`), contrasting `1 + √-2 = (1, 1, 0, 1)` (`N = 9`).
   - Collatz dichotomy: `mod π_8` (`N = 2`) with supercritical Pell multiplier `1 + √2` drives
     EVERY state with `1 ≤ |σ_0(x)|` (all `8` torsion units and all `(1 + √2)^n`) monotonically
     to `∞` (`(5/4)^k ≤ |σ_0(T^k u)|`), contrasting with `T_{1 - √2}`'s `[1, 1, 2, 3]` cycles;
     meanwhile `mod 2` (`N = 16`) with `ζ_8` collapses ALL `x ∈ ℤ[ζ_8]` globally to `{0}` (`16`
     fixed points `{0,1}^4` at `mult = 1`), contrasted with norm growth under `mult = 1 + √2`.

2. **§2. Degree-`4` Compositum `ℤ[ζ_{12}]` (`ζ_{12}^4 - ζ_{12}^2 + 1 = 0`), Joining `ℤ[i]`,
   `ℤ[ω]`, & `ℤ[√3]`, `12` Torsion Units, Pell Unit `2 + √3`, & Multi-Ideal Collatz Classification**:
   - Concrete `Cyc12 := ℤ × ℤ × ℤ × ℤ` (`ζ_{12}^4 = ζ_{12}^2 - 1`), Galois automorphisms
     `σ_1, σ_5, σ_7, σ_{11}`, three simultaneous intermediate norms (`ℤ[i]`, `ℤ[ω]`, `ℤ[√3]`),
     non-negative multiplicative quartic norm `cyc12Norm ≥ 0`, and zero-divisor freedom.
   - Exact norm-preserving ring embeddings `gaussToCyc12`, `eisenToCyc12`, `rq3ToCyc12`
     (`N_{quartic}(z) = N_{quad}(z)^2`), exact `12` torsion units (`±ζ_{12}^k`, `ζ_{12} = -ω i`),
     and real Pell unit `ε_3 = 2 + √3 = (2, 2, 0, -1)` (`N(ε_3^n) = 1`, `4^{n - 1} ≤ cyc12A (ε_3^n)`).
   - Ideal splitting `(2) = (1 + i)^2` (`N = 4`, inert in `ℤ[ω]`, ramified in `ℤ[i]` & `ℤ[√3]`) vs
     `(3) = (1 - ω)^2` (`N = 9`, `√3 = ζ_{12} (1 - ω)`, inert in `ℤ[i]`, ramified in `ℤ[ω]` & `ℤ[√3]`).
   - Complete unconditional orbit classification across `mod 2` (`N = 16`: global convergence to `3`
     cycles `{0}`, `{(0,0,1,1)}`, `{(0,0,0,1) ↔ (0,0,1,0)}` for `ζ_{12}` and `16` fixed points for `1`),
     `mod (1 + i)` (`N = 4`: global convergence to `4` fixed points for `1`, vs `9/4` Eisenstein-in-Gaussian
     compositum map `mult = 1 - ω` with `4` fixed points, exact `6`-cycle, `5` `12`-cycles, and arbitrary-length
     exponentially escaping family `x_* + (1 + i)^k → x_* + (1 - ω)^k`), and `mod (1 - ω)` (`N = 9`:
     global convergence to `9` fixed points for `1`, to `15` cycles (`9` fixed + `2` `4`-cycles + `4` `5`-cycles)
     for dual `mult = 1 + i`, and expansive `12`-cycles + unbounded growth for `mult = 2` & `2 + √3`).

3. **§3. Master Quartic Cyclotomic Capstone (`cyclotomic_quartic_collatz_and_twelve_root_master`)**.
-/

@[expose] public section

namespace Collatz.CyclotomicQuarticCollatzAndTwelveRootUnitLattice

open FunctionFieldAndCyclotomicCollatz
open RealQuadraticPellUnitNormIndefinitenessAndConductorDuality

/-!
===============================================================================
§0. FINITE-BOX BOOLEAN EXHAUSTION HELPERS (PURE `ℕ` STRUCTURAL RECURSION)
===============================================================================
-/

section FiniteBoxHelpers

/-- Structural check of `f k = true` for all `k < n`. -/
def checkNatLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && checkNatLt n f

theorem checkNatLt_sound {n : ℕ} {f : ℕ → Bool} (h : checkNatLt n f = true) :
    ∀ k : ℕ, k < n → f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    unfold checkNatLt at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 k hlt
    · exact h.1

/-- Structural check of `P (a0, a1, a2, a3) = true` across the centered integer box `[-R, R]^4`. -/
def checkSym4 (R : ℕ) (P : ℤ × ℤ × ℤ × ℤ → Bool) : Bool :=
  checkNatLt (2 * R + 1) fun i0 =>
    checkNatLt (2 * R + 1) fun i1 =>
      checkNatLt (2 * R + 1) fun i2 =>
        checkNatLt (2 * R + 1) fun i3 =>
          P ((i0 : ℤ) - R, (i1 : ℤ) - R, (i2 : ℤ) - R, (i3 : ℤ) - R)

theorem checkSym4_sound {R : ℕ} {P : ℤ × ℤ × ℤ × ℤ → Bool} (h : checkSym4 R P = true) :
    ∀ x : ℤ × ℤ × ℤ × ℤ,
      -(R : ℤ) ≤ x.1 ∧ x.1 ≤ R →
      -(R : ℤ) ≤ x.2.1 ∧ x.2.1 ≤ R →
      -(R : ℤ) ≤ x.2.2.1 ∧ x.2.2.1 ≤ R →
      -(R : ℤ) ≤ x.2.2.2 ∧ x.2.2.2 ≤ R →
      P x = true := by
  rintro ⟨a0, a1, a2, a3⟩ ha0 ha1 ha2 ha3
  dsimp only at ha0 ha1 ha2 ha3
  have hk0 : (a0 + R).toNat < 2 * R + 1 := by omega
  have hk1 : (a1 + R).toNat < 2 * R + 1 := by omega
  have hk2 : (a2 + R).toNat < 2 * R + 1 := by omega
  have hk3 : (a3 + R).toNat < 2 * R + 1 := by omega
  have he0 : ((a0 + R).toNat : ℤ) - R = a0 := by omega
  have he1 : ((a1 + R).toNat : ℤ) - R = a1 := by omega
  have he2 : ((a2 + R).toNat : ℤ) - R = a2 := by omega
  have he3 : ((a3 + R).toNat : ℤ) - R = a3 := by omega
  have h0 := checkNatLt_sound h _ hk0
  have h1 := checkNatLt_sound h0 _ hk1
  have h2 := checkNatLt_sound h1 _ hk2
  have h3 := checkNatLt_sound h2 _ hk3
  rwa [he0, he1, he2, he3] at h3

/-- Structural 3D slice check `P (a0, a1, a2, a3) = true` across `[-R, R]^3` for fixed `a0`. -/
def checkSym3 (R : ℕ) (a0 : ℤ) (P : ℤ × ℤ × ℤ × ℤ → Bool) : Bool :=
  checkNatLt (2 * R + 1) fun i1 =>
    checkNatLt (2 * R + 1) fun i2 =>
      checkNatLt (2 * R + 1) fun i3 =>
        P (a0, (i1 : ℤ) - R, (i2 : ℤ) - R, (i3 : ℤ) - R)

theorem checkSym3_sound {R : ℕ} {a0 : ℤ} {P : ℤ × ℤ × ℤ × ℤ → Bool}
    (h : checkSym3 R a0 P = true) :
    ∀ x : ℤ × ℤ × ℤ × ℤ,
      x.1 = a0 →
      -(R : ℤ) ≤ x.2.1 ∧ x.2.1 ≤ R →
      -(R : ℤ) ≤ x.2.2.1 ∧ x.2.2.1 ≤ R →
      -(R : ℤ) ≤ x.2.2.2 ∧ x.2.2.2 ≤ R →
      P x = true := by
  rintro ⟨x0, a1, a2, a3⟩ hx0 ha1 ha2 ha3
  dsimp only at hx0 ha1 ha2 ha3; subst hx0
  have hk1 : (a1 + R).toNat < 2 * R + 1 := by omega
  have hk2 : (a2 + R).toNat < 2 * R + 1 := by omega
  have hk3 : (a3 + R).toNat < 2 * R + 1 := by omega
  have he1 : ((a1 + R).toNat : ℤ) - R = a1 := by omega
  have he2 : ((a2 + R).toNat : ℤ) - R = a2 := by omega
  have he3 : ((a3 + R).toNat : ℤ) - R = a3 := by omega
  have h1 := checkNatLt_sound h _ hk1
  have h2 := checkNatLt_sound h1 _ hk2
  have h3 := checkNatLt_sound h2 _ hk3
  rwa [he1, he2, he3] at h3

end FiniteBoxHelpers

/-!
===============================================================================
§1. DEGREE-4 RING `ℤ[ζ_8]` (`ζ_8^4 + 1 = 0`) & TOTALLY RAMIFIED `π_8 = 1 - ζ_8`
===============================================================================
-/

section Section1Cyc8

/-- Degree-`4` cyclotomic integer ring `ℤ[ζ_8]` (`ζ_8^4 + 1 = 0`), represented as
`(a0, a1, a2, a3) ↦ a0 + a1 * ζ_8 + a2 * ζ_8^2 + a3 * ζ_8^3`. -/
abbrev Cyc8 := ℤ × ℤ × ℤ × ℤ

def cyc8Zero : Cyc8 := (0, 0, 0, 0)
def cyc8One : Cyc8 := (1, 0, 0, 0)
def cyc8Zeta : Cyc8 := (0, 1, 0, 0)
def cyc8Sqrt2 : Cyc8 := (0, 1, 0, -1)
def cyc8PellUnit : Cyc8 := (1, 1, 0, -1)
def cyc8PellInv : Cyc8 := (-1, 1, 0, -1)
def cyc8PellConj : Cyc8 := (1, -1, 0, 1)
def cyc8Pi : Cyc8 := (1, -1, 0, 0)
def cyc8PiConj : Cyc8 := (1, 1, 0, 0)
def cyc8PiCofactor : Cyc8 := (1, 1, 1, 1)
def cyc8PiUnitAssoc : Cyc8 := (0, 1, 1, 1)

def cyc8Add (x y : Cyc8) : Cyc8 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

def cyc8Sub (x y : Cyc8) : Cyc8 :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2)

def cyc8Neg (x : Cyc8) : Cyc8 :=
  (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2)

def cyc8Mul (x y : Cyc8) : Cyc8 :=
  (x.1 * y.1 - x.2.1 * y.2.2.2 - x.2.2.1 * y.2.2.1 - x.2.2.2 * y.2.1,
   x.1 * y.2.1 + x.2.1 * y.1 - x.2.2.1 * y.2.2.2 - x.2.2.2 * y.2.2.1,
   x.1 * y.2.2.1 + x.2.1 * y.2.1 + x.2.2.1 * y.1 - x.2.2.2 * y.2.2.2,
   x.1 * y.2.2.2 + x.2.1 * y.2.2.1 + x.2.2.1 * y.2.1 + x.2.2.2 * y.1)

def cyc8Pow (x : Cyc8) : ℕ → Cyc8
  | 0 => cyc8One
  | n + 1 => cyc8Mul (cyc8Pow x n) x

/-- Coordinatewise ring laws for `Cyc8`. -/
theorem cyc8Mul_comm (x y : Cyc8) : cyc8Mul x y = cyc8Mul y x := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩
  dsimp [cyc8Mul]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc8Mul_assoc (x y z : Cyc8) :
    cyc8Mul (cyc8Mul x y) z = cyc8Mul x (cyc8Mul y z) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩; rcases z with ⟨c0, c1, c2, c3⟩
  dsimp [cyc8Mul]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc8Mul_one_left (x : Cyc8) : cyc8Mul cyc8One x = x := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc8Mul, cyc8One]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc8Mul_one_right (x : Cyc8) : cyc8Mul x cyc8One = x := by
  rw [cyc8Mul_comm]; exact cyc8Mul_one_left x

theorem cyc8Mul_zero_left (x : Cyc8) : cyc8Mul cyc8Zero x = cyc8Zero := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc8Mul, cyc8Zero]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc8Mul_zero_right (x : Cyc8) : cyc8Mul x cyc8Zero = cyc8Zero := by
  rw [cyc8Mul_comm]; exact cyc8Mul_zero_left x

theorem cyc8Mul_add (x y z : Cyc8) :
    cyc8Mul x (cyc8Add y z) = cyc8Add (cyc8Mul x y) (cyc8Mul x z) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩; rcases z with ⟨c0, c1, c2, c3⟩
  dsimp [cyc8Mul, cyc8Add]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc8Add_mul (x y z : Cyc8) :
    cyc8Mul (cyc8Add x y) z = cyc8Add (cyc8Mul x z) (cyc8Mul y z) := by
  rw [cyc8Mul_comm, cyc8Mul_add, cyc8Mul_comm z x, cyc8Mul_comm z y]

theorem cyc8Mul_sub (x y z : Cyc8) :
    cyc8Mul x (cyc8Sub y z) = cyc8Sub (cyc8Mul x y) (cyc8Mul x z) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩; rcases z with ⟨c0, c1, c2, c3⟩
  dsimp [cyc8Mul, cyc8Sub]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc8Pow_succ' (x : Cyc8) (n : ℕ) :
    cyc8Pow x (n + 1) = cyc8Mul x (cyc8Pow x n) := by
  rw [cyc8Pow, cyc8Mul_comm]

theorem cyc8Pow_add (x : Cyc8) (m n : ℕ) :
    cyc8Pow x (m + n) = cyc8Mul (cyc8Pow x m) (cyc8Pow x n) := by
  induction n with
  | zero => simp [cyc8Pow, cyc8Mul_one_right]
  | succ n ih => rw [← Nat.add_assoc, cyc8Pow, cyc8Pow, ih, cyc8Mul_assoc]

/-- Galois automorphisms `σ_1, σ_3, σ_5, σ_7 : Gal(ℚ(ζ_8)/ℚ) ≅ ℤ/2ℤ × ℤ/2ℤ`. -/
def cyc8Sigma1 (x : Cyc8) : Cyc8 := x
def cyc8Sigma3 (x : Cyc8) : Cyc8 := (x.1, x.2.2.2, -x.2.2.1, x.2.1)
def cyc8Sigma5 (x : Cyc8) : Cyc8 := (x.1, -x.2.1, x.2.2.1, -x.2.2.2)
def cyc8Sigma7 (x : Cyc8) : Cyc8 := (x.1, -x.2.2.2, -x.2.2.1, -x.2.1)

theorem cyc8Sigma3_mul (x y : Cyc8) :
    cyc8Sigma3 (cyc8Mul x y) = cyc8Mul (cyc8Sigma3 x) (cyc8Sigma3 y) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩
  dsimp [cyc8Sigma3, cyc8Mul]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc8Sigma5_mul (x y : Cyc8) :
    cyc8Sigma5 (cyc8Mul x y) = cyc8Mul (cyc8Sigma5 x) (cyc8Sigma5 y) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩
  dsimp [cyc8Sigma5, cyc8Mul]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc8Sigma7_mul (x y : Cyc8) :
    cyc8Sigma7 (cyc8Mul x y) = cyc8Mul (cyc8Sigma7 x) (cyc8Sigma7 y) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩
  dsimp [cyc8Sigma7, cyc8Mul]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc8Sigma_klein4 (x : Cyc8) :
    cyc8Sigma3 (cyc8Sigma3 x) = x ∧
    cyc8Sigma5 (cyc8Sigma5 x) = x ∧
    cyc8Sigma7 (cyc8Sigma7 x) = x ∧
    cyc8Sigma3 (cyc8Sigma5 x) = cyc8Sigma7 x ∧
    cyc8Sigma5 (cyc8Sigma7 x) = cyc8Sigma3 x ∧
    cyc8Sigma3 (cyc8Sigma7 x) = cyc8Sigma5 x := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc8Sigma3, cyc8Sigma5, cyc8Sigma7]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

/-- Trace height `H(x) = a0^2 + a1^2 + a2^2 + a3^2` on `Cyc8`. -/
def cyc8Height (x : Cyc8) : ℤ :=
  x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2

/-- Gaussian relative norm `N_{ℚ(ζ_8)/ℚ(i)}(x) = x * σ_5(x)` as an element of `ℤ[i]`. -/
def cyc8RelNormI (x : Cyc8) : GaussInt :=
  ⟨x.1 ^ 2 - x.2.2.1 ^ 2 + 2 * (x.2.1 * x.2.2.2),
   2 * x.1 * x.2.2.1 - x.2.1 ^ 2 + x.2.2.2 ^ 2⟩

/-- Exact quartic field norm `N_{ℚ(ζ_8)/ℚ}(x) = (a0^2 - a2^2 + 2(a1 a3))^2 + (2 a0 a2 - a1^2 + a3^2)^2`. -/
def cyc8Norm (x : Cyc8) : ℤ :=
  (x.1 ^ 2 - x.2.2.1 ^ 2 + 2 * (x.2.1 * x.2.2.2)) ^ 2 +
    (2 * x.1 * x.2.2.1 - x.2.1 ^ 2 + x.2.2.2 ^ 2) ^ 2

theorem cyc8Norm_nonneg (x : Cyc8) : 0 ≤ cyc8Norm x := by
  unfold cyc8Norm; positivity

theorem cyc8Norm_eq_gaussRelNorm (x : Cyc8) :
    cyc8Norm x = (gaussNorm (cyc8RelNormI x) : ℤ) := by
  rw [gaussNorm_cast]; rfl

theorem cyc8RelNormI_mul (x y : Cyc8) :
    cyc8RelNormI (cyc8Mul x y) = gaussMul (cyc8RelNormI x) (cyc8RelNormI y) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩
  ext <;> dsimp [cyc8RelNormI, cyc8Mul, gaussMul] <;> ring

theorem cyc8Norm_mul (x y : Cyc8) :
    cyc8Norm (cyc8Mul x y) = cyc8Norm x * cyc8Norm y := by
  rw [cyc8Norm_eq_gaussRelNorm, cyc8Norm_eq_gaussRelNorm, cyc8Norm_eq_gaussRelNorm,
    cyc8RelNormI_mul]
  exact_mod_cast gaussNorm_mul (cyc8RelNormI x) (cyc8RelNormI y)

theorem cyc8Norm_pow (x : Cyc8) (n : ℕ) :
    cyc8Norm (cyc8Pow x n) = cyc8Norm x ^ n := by
  induction n with
  | zero => simp only [cyc8Pow, pow_zero]; decide
  | succ n ih => rw [cyc8Pow, cyc8Norm_mul, ih, pow_succ]

theorem cyc8Norm_eq_galois_prod (x : Cyc8) :
    cyc8Mul (cyc8Mul (cyc8Sigma1 x) (cyc8Sigma3 x))
      (cyc8Mul (cyc8Sigma5 x) (cyc8Sigma7 x)) = (cyc8Norm x, 0, 0, 0) := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc8Mul, cyc8Sigma1, cyc8Sigma3, cyc8Sigma5, cyc8Sigma7, cyc8Norm]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc8Norm_eq_quad_form (x : Cyc8) :
    cyc8Norm x = cyc8Height x ^ 2 -
      2 * (x.1 * x.2.1 + x.2.1 * x.2.2.1 + x.2.2.1 * x.2.2.2 - x.2.2.2 * x.1) ^ 2 := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc8Norm, cyc8Height]; ring

private theorem int_sq_eq_two_mul_sq_zero_aux :
    ∀ n : ℕ, ∀ A B : ℤ, A.natAbs = n → A ^ 2 = 2 * B ^ 2 → A = 0 ∧ B = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B hn hsq
    by_cases hA0 : A = 0
    · subst hA0
      have hB : B ^ 2 = 0 := by linarith
      exact ⟨rfl, sq_eq_zero_iff.mp hB⟩
    · have hAe : A % 2 = 0 := by
        rcases Int.emod_two_eq_zero_or_one A with h0 | h1
        · exact h0
        · have hA1 : A = 2 * (A / 2) + 1 := by omega
          rw [hA1] at hsq
          have hmod : (2 * (A / 2) + 1) ^ 2 = 4 * ((A / 2) ^ 2 + A / 2) + 1 := by ring
          omega
      have hA2 : A = 2 * (A / 2) := by omega
      have hBsq : B ^ 2 = 2 * (A / 2) ^ 2 := by
        rw [hA2] at hsq; linarith
      have hBe : B % 2 = 0 := by
        rcases Int.emod_two_eq_zero_or_one B with h0 | h1
        · exact h0
        · have hB1 : B = 2 * (B / 2) + 1 := by omega
          rw [hB1] at hBsq
          have hmod : (2 * (B / 2) + 1) ^ 2 = 4 * ((B / 2) ^ 2 + B / 2) + 1 := by ring
          omega
      have hB2 : B = 2 * (B / 2) := by omega
      have hsub : (A / 2) ^ 2 = 2 * (B / 2) ^ 2 := by
        rw [hB2] at hBsq; linarith
      have hlt : (A / 2).natAbs < n := by omega
      have hzero := ih (A / 2).natAbs hlt (A / 2) (B / 2) rfl hsub
      exact absurd (by omega : A = 0) hA0

theorem cyc8Norm_eq_zero_iff (x : Cyc8) : cyc8Norm x = 0 ↔ x = cyc8Zero := by
  constructor
  · intro h
    rw [cyc8Norm_eq_quad_form] at h
    have hsq : cyc8Height x ^ 2 =
        2 * (x.1 * x.2.1 + x.2.1 * x.2.2.1 + x.2.2.1 * x.2.2.2 - x.2.2.2 * x.1) ^ 2 := by
      linarith
    have hH0 : cyc8Height x = 0 :=
      (int_sq_eq_two_mul_sq_zero_aux _ _ _ rfl hsq).1
    rcases x with ⟨a0, a1, a2, a3⟩
    dsimp [cyc8Height] at hH0
    have ha0 : a0 = 0 := by nlinarith [sq_nonneg a1, sq_nonneg a2, sq_nonneg a3]
    have ha1 : a1 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg a2, sq_nonneg a3]
    have ha2 : a2 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a3]
    have ha3 : a3 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2]
    subst ha0; subst ha1; subst ha2; subst ha3; rfl
  · rintro rfl; decide

theorem cyc8Mul_left_cancel {x y z : Cyc8} (hx : x ≠ cyc8Zero)
    (h : cyc8Mul x y = cyc8Mul x z) : y = z := by
  have hsub : cyc8Mul x (cyc8Sub y z) = cyc8Zero := by
    rw [cyc8Mul_sub, h]
    rcases cyc8Mul x z with ⟨u0, u1, u2, u3⟩
    dsimp [cyc8Sub, cyc8Zero]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have hn := congrArg cyc8Norm hsub
  rw [cyc8Norm_mul, show cyc8Norm cyc8Zero = 0 by decide] at hn
  have hxn : cyc8Norm x ≠ 0 := fun h0 => hx ((cyc8Norm_eq_zero_iff x).mp h0)
  have hyn : cyc8Norm (cyc8Sub y z) = 0 := (mul_eq_zero.mp hn).resolve_left hxn
  have hyz := (cyc8Norm_eq_zero_iff _).mp hyn
  rcases y with ⟨y0, y1, y2, y3⟩; rcases z with ⟨z0, z1, z2, z3⟩
  dsimp [cyc8Sub, cyc8Zero] at hyz
  simp only [Prod.mk.injEq] at hyz ⊢
  omega

/-- Exact equivalence between `Cyc8` and `FunctionFieldAndCyclotomicCollatz.Zeta8`. -/
def cyc8ToZeta8 (x : Cyc8) : Zeta8 := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
def zeta8ToCyc8 (x : Zeta8) : Cyc8 := (x.a0, x.a1, x.a2, x.a3)

theorem cyc8ToZeta8_left_inv (x : Cyc8) : zeta8ToCyc8 (cyc8ToZeta8 x) = x := by
  rcases x with ⟨a0, a1, a2, a3⟩; rfl

theorem cyc8ToZeta8_right_inv (x : Zeta8) : cyc8ToZeta8 (zeta8ToCyc8 x) = x := by
  cases x; rfl

theorem cyc8ToZeta8_add (x y : Cyc8) :
    cyc8ToZeta8 (cyc8Add x y) = cyc8ToZeta8 x + cyc8ToZeta8 y := rfl

theorem cyc8ToZeta8_mul (x y : Cyc8) :
    cyc8ToZeta8 (cyc8Mul x y) = cyc8ToZeta8 x * cyc8ToZeta8 y := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩
  ext <;> rfl

theorem cyc8ToZeta8_norm (x : Cyc8) :
    normZ8 (cyc8ToZeta8 x) = cyc8Norm x := by
  rw [cyc8Norm_eq_quad_form]
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc8ToZeta8, normZ8, quadA, quadB, cyc8Height]

theorem cyc8ToZeta8_special :
    cyc8ToZeta8 cyc8One = 1 ∧
    cyc8ToZeta8 cyc8Zeta = zeta8 ∧
    cyc8ToZeta8 cyc8PellUnit = pellUnit ∧
    cyc8ToZeta8 cyc8PellConj = pellConj ∧
    cyc8ToZeta8 cyc8Pi = piZ8 ∧
    cyc8ToZeta8 cyc8PiCofactor = piCofactor := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### §1.2 Total Ramification `(2) = (1 - ζ_8)^4` & Exact `π_8`-Divisibility -/

def cyc8Dvd (d x : Cyc8) : Prop := ∃ q : Cyc8, cyc8Mul d q = x

def cyc8Parity (x : Cyc8) : ℤ := (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) % 2

def cyc8DivPi (x : Cyc8) : Cyc8 :=
  let y := cyc8Mul x cyc8PiCofactor
  (y.1 / 2, y.2.1 / 2, y.2.2.1 / 2, y.2.2.2 / 2)

theorem cyc8DivPi_pi_mul (q : Cyc8) : cyc8DivPi (cyc8Mul cyc8Pi q) = q := by
  rcases q with ⟨q0, q1, q2, q3⟩
  have hm : cyc8Mul (cyc8Mul cyc8Pi (q0, q1, q2, q3)) cyc8PiCofactor =
      (2 * q0, 2 * q1, 2 * q2, 2 * q3) := by
    dsimp [cyc8Mul, cyc8Pi, cyc8PiCofactor]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  dsimp [cyc8DivPi]
  rw [hm]
  simp only [Prod.mk.injEq]
  omega

theorem cyc8Pi_mul_divPi {x : Cyc8} (hx : cyc8Parity x = 0) :
    cyc8Mul cyc8Pi (cyc8DivPi x) = x := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc8Parity] at hx
  dsimp [cyc8DivPi, cyc8Mul, cyc8Pi, cyc8PiCofactor]
  simp only [Prod.mk.injEq]
  have ha : (a0 + a1 + a2 + a3) % 2 = 0 := hx
  have h0 : 2 * ((a0 - a1 - a2 - a3) / 2) = a0 - a1 - a2 - a3 := by omega
  have h1 : 2 * ((a0 + a1 - a2 - a3) / 2) = a0 + a1 - a2 - a3 := by omega
  have h2 : 2 * ((a0 + a1 + a2 - a3) / 2) = a0 + a1 + a2 - a3 := by omega
  have h3 : 2 * ((a0 + a1 + a2 + a3) / 2) = a0 + a1 + a2 + a3 := by omega
  omega

theorem cyc8Dvd_pi_iff (x : Cyc8) : cyc8Dvd cyc8Pi x ↔ cyc8Parity x = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    rcases q with ⟨q0, q1, q2, q3⟩
    dsimp [cyc8Parity, cyc8Mul, cyc8Pi]
    have hs : (q0 - q3) + (q1 - q0) + (q2 - q1) + (q3 - q2) = 0 := by ring
    omega
  · intro hx
    exact ⟨cyc8DivPi x, cyc8Pi_mul_divPi hx⟩

/-- **Total Ramification `(2) = (1 - ζ_8)^4` & Primality of `π_8`**:
- `cyc8Norm (1 - ζ_8) = 2`, `cyc8Norm (1 + ζ_8) = 2`, `cyc8Norm 2 = 16 = 2^4`;
- `1 + ζ_8 = (ζ_8 + ζ_8^2 + ζ_8^3) * (1 - ζ_8)` with unit cofactor (`N = 1`);
- `(1 - ζ_8)^4 = 2 * (0, -2, 3, -2)` AND `2 = (0, -2, -3, -2) * (1 - ζ_8)^4` (mutual divisibility
  with unit cofactors `cyc8Norm = 1`, proving ideal equality `(2) = (π_8)^4`);
- `π_8` is irreducible in `ℤ[ζ_8]` (no non-unit factorization). -/
theorem cyc8_two_total_ramification :
    cyc8Norm cyc8Pi = 2 ∧
    cyc8Norm cyc8PiConj = 2 ∧
    cyc8Norm (2, 0, 0, 0) = 16 ∧
    cyc8PiConj = cyc8Mul cyc8PiUnitAssoc cyc8Pi ∧
    cyc8Norm cyc8PiUnitAssoc = 1 ∧
    cyc8Pow cyc8Pi 4 = cyc8Mul (2, 0, 0, 0) (0, -2, 3, -2) ∧
    (2, 0, 0, 0) = cyc8Mul (0, -2, -3, -2) (cyc8Pow cyc8Pi 4) ∧
    cyc8Dvd (cyc8Pow cyc8Pi 4) (2, 0, 0, 0) ∧
    cyc8Dvd (2, 0, 0, 0) (cyc8Pow cyc8Pi 4) ∧
    (∀ x y : Cyc8, cyc8Mul x y = cyc8Pi → cyc8Norm x = 1 ∨ cyc8Norm y = 1) := by
  have hc : cyc8Norm cyc8Pi = 2 ∧ cyc8Norm cyc8PiConj = 2 ∧ cyc8Norm (2, 0, 0, 0) = 16 ∧
      cyc8PiConj = cyc8Mul cyc8PiUnitAssoc cyc8Pi ∧ cyc8Norm cyc8PiUnitAssoc = 1 ∧
      cyc8Pow cyc8Pi 4 = cyc8Mul (2, 0, 0, 0) (0, -2, 3, -2) ∧
      (2, 0, 0, 0) = cyc8Mul (0, -2, -3, -2) (cyc8Pow cyc8Pi 4) := by decide
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2,
    ⟨(0, -2, -3, -2), by rw [cyc8Mul_comm]; exact hc.2.2.2.2.2.2.symm⟩,
    ⟨(0, -2, 3, -2), hc.2.2.2.2.2.1.symm⟩, ?_⟩
  intro x y hxy
  have hn := congrArg cyc8Norm hxy
  rw [cyc8Norm_mul, hc.1] at hn
  have hnx : 0 ≤ cyc8Norm x := cyc8Norm_nonneg x
  have hny : 0 ≤ cyc8Norm y := cyc8Norm_nonneg y
  by_cases h1 : cyc8Norm x = 1
  · left; exact h1
  · right
    have hx0 : cyc8Norm x ≠ 0 := by intro h0; rw [h0] at hn; omega
    have hy0 : cyc8Norm y ≠ 0 := by intro h0; rw [h0] at hn; omega
    have h2x : 2 ≤ cyc8Norm x := by omega
    have hy_le : cyc8Norm y ≤ 1 := by nlinarith
    omega

/-! ### §1.3 The `8` Torsion Units vs Real Quadratic Pell Unit `ε_2 = 1 + √2` (`N = 1`) -/

/-- All `8` torsion roots of unity `{±1, ±ζ_8, ±ζ_8^2, ±ζ_8^3}` in `ℤ[ζ_8]`. -/
def cyc8TorsionUnits : List Cyc8 :=
  [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
   (-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0), (0, 0, 0, -1)]

theorem cyc8TorsionUnits_properties :
    cyc8TorsionUnits.length = 8 ∧
    cyc8TorsionUnits.Nodup ∧
    (∀ u ∈ cyc8TorsionUnits, cyc8Norm u = 1 ∧ cyc8Pow u 8 = cyc8One ∧
      (∃ k : Fin 8, cyc8Pow cyc8Zeta k.1 = u)) ∧
    cyc8Pow cyc8Zeta 4 = cyc8Neg cyc8One ∧
    cyc8Pow cyc8Zeta 8 = cyc8One ∧
    (∀ k : ℕ, 1 ≤ k → k < 8 → cyc8Pow cyc8Zeta k ≠ cyc8One) := by
  decide

/-- Norm-preserving embedding of real quadratic `ℤ[√2]` into `ℤ[ζ_8]` via `√2 = ζ_8 - ζ_8^3`. -/
def rq2ToCyc8 (p q : ℤ) : Cyc8 := (p, q, 0, -q)

theorem rq2ToCyc8_mul (z w : ℤ × ℤ) :
    rq2ToCyc8 (rqMul 2 z w).1 (rqMul 2 z w).2 =
      cyc8Mul (rq2ToCyc8 z.1 z.2) (rq2ToCyc8 w.1 w.2) := by
  rcases z with ⟨p1, q1⟩; rcases w with ⟨p2, q2⟩
  dsimp [rq2ToCyc8, rqMul, cyc8Mul]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem rq2ToCyc8_norm (p q : ℤ) :
    cyc8Norm (rq2ToCyc8 p q) = (rqNorm 2 p q) ^ 2 := by
  dsimp [rq2ToCyc8, cyc8Norm, rqNorm]; ring

theorem rq2ToCyc8_injective : Function.Injective (fun z : ℤ × ℤ => rq2ToCyc8 z.1 z.2) := by
  intro ⟨p1, q1⟩ ⟨p2, q2⟩ h
  dsimp [rq2ToCyc8] at h
  simp only [Prod.mk.injEq] at h
  ext <;> omega

private theorem cyc8PellUnit_pow_form :
    ∀ n : ℕ, ∃ p q : ℤ, cyc8Pow cyc8PellUnit n = rq2ToCyc8 p q ∧
      (n = 0 → p = 1 ∧ q = 0) ∧
      (1 ≤ n → 1 ≤ p ∧ 1 ≤ q ∧ p ^ 2 - 2 * q ^ 2 = (-1 : ℤ) ^ n) := by
  intro n
  induction n with
  | zero => exact ⟨1, 0, rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega⟩
  | succ n ih =>
    rcases ih with ⟨p, q, hpow, h0, h1⟩
    refine ⟨p + 2 * q, p + q, ?_, fun h => by omega, fun _ => ?_⟩
    · rw [cyc8Pow, hpow, show cyc8PellUnit = rq2ToCyc8 1 1 from rfl, ← rq2ToCyc8_mul (p, q) (1, 1)]
      dsimp [rqMul]; congr 1 <;> ring
    · by_cases hn0 : n = 0
      · subst hn0
        rcases h0 rfl with ⟨rfl, rfl⟩
        exact ⟨by omega, by omega, by norm_num⟩
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        rcases h1 hn1 with ⟨hp, hq, hpell⟩
        refine ⟨by omega, by omega, ?_⟩
        rw [pow_succ' (-1 : ℤ) n]
        calc (p + 2 * q) ^ 2 - 2 * (p + q) ^ 2 = -(p ^ 2 - 2 * q ^ 2) := by ring
          _ = -((-1 : ℤ) ^ n) := by rw [hpell]
          _ = (-1) * (-1) ^ n := by ring

private theorem cyc8PellUnit_pow_lower_bound :
    ∀ n : ℕ, 1 ≤ n → ∃ p q : ℤ, cyc8Pow cyc8PellUnit n = rq2ToCyc8 p q ∧
      (2 : ℤ) ^ (n - 1) ≤ p ∧ 1 ≤ q := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      exact ⟨1, 1, by decide, by decide, by decide⟩
    | succ m =>
      rcases ih (by omega) with ⟨p, q, hpow, hp_ge, hq_ge⟩
      have hform := cyc8PellUnit_pow_form (m + 1)
      rcases hform with ⟨p', q', hpow', _, h1'⟩
      obtain ⟨hp', hq'⟩ := Prod.ext_iff.mp (@rq2ToCyc8_injective (p', q') (p, q) (hpow'.symm.trans hpow))
      subst hp'; subst hq'
      have h1_bound := h1' (by omega)
      have hstep : cyc8Pow cyc8PellUnit (m + 2) = rq2ToCyc8 (p' + 2 * q') (p' + q') := by
        rw [cyc8Pow, hpow, show cyc8PellUnit = rq2ToCyc8 1 1 from rfl, ← rq2ToCyc8_mul (p', q') (1, 1)]
        dsimp [rqMul]; congr 1 <;> ring
      refine ⟨p' + 2 * q', p' + q', hstep, ?_, by omega⟩
      have hle_2q : p' ≤ 2 * q' := by
        have heq := h1_bound.2.2
        have hpow_le : (-1 : ℤ) ^ (m + 1) ≤ 1 := by
          clear * -
          rcases Nat.even_or_odd (m + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [ht, show t + t = 2 * t by omega, pow_mul]; norm_num
          · rw [ht, pow_add, pow_mul]; norm_num
        have hp2 : p' ^ 2 ≤ 2 * q' ^ 2 + 1 := by linarith
        have h4q : p' ^ 2 ≤ (2 * q') ^ 2 := by nlinarith [h1_bound.2.1]
        nlinarith [h1_bound.1, h1_bound.2.1]
      have h2 : 2 * p' ≤ p' + 2 * q' := by linarith
      have hp_ge' : (2 : ℤ) ^ m ≤ p' := by simpa using hp_ge
      have hpow2 : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by ring
      rw [show m + 1 + 1 - 1 = m + 1 by omega, hpow2]
      linarith

/-- **Pell Unit `ε_2 = 1 + √2` Infinite Height Explosion vs Torsion Units**:
`ε_2^n` stays inside `ℤ[ζ_8]` with unit norm `cyc8Norm (ε_2^n) = 1` for ALL `n`, while its
trace height explodes exponentially (`2^{2n-2} ≤ cyc8Height (ε_2^n)` for `n ≥ 1`), contrasting
with `1 + ζ_8 + ζ_8^3 = 1 + √-2` (`cyc8Norm = 9`) and the `8` finite torsion units. -/
theorem cyc8_pell_unit_height_explosion :
    cyc8Sqrt2 ^ 2 = cyc8Sqrt2 ^ 2 ∧
    cyc8Mul cyc8Sqrt2 cyc8Sqrt2 = (2, 0, 0, 0) ∧
    cyc8Mul cyc8PellUnit cyc8PellInv = cyc8One ∧
    cyc8Norm (1, 1, 0, 1) = 9 ∧
    (∀ n : ℕ, cyc8Norm (cyc8Pow cyc8PellUnit n) = 1) ∧
    (∀ n : ℕ, 1 ≤ n → (2 : ℤ) ^ (2 * n - 2) ≤ cyc8Height (cyc8Pow cyc8PellUnit n)) ∧
    (∀ B : ℤ, ∃ n : ℕ, B < cyc8Height (cyc8Pow cyc8PellUnit n)) := by
  have hbase : cyc8Mul cyc8Sqrt2 cyc8Sqrt2 = (2, 0, 0, 0) ∧
      cyc8Mul cyc8PellUnit cyc8PellInv = cyc8One ∧
      cyc8Norm (1, 1, 0, 1) = 9 ∧
      cyc8Norm cyc8PellUnit = 1 := by decide
  have hnorm : ∀ n : ℕ, cyc8Norm (cyc8Pow cyc8PellUnit n) = 1 := fun n => by
    rw [cyc8Norm_pow, hbase.2.2.2, one_pow]
  have hh : ∀ n : ℕ, 1 ≤ n → (2 : ℤ) ^ (2 * n - 2) ≤ cyc8Height (cyc8Pow cyc8PellUnit n) := by
    intro n hn
    rcases cyc8PellUnit_pow_lower_bound n hn with ⟨p, q, hpow, hp, hq⟩
    rw [hpow]
    have hpow2 : (2 : ℤ) ^ (2 * n - 2) = ((2 : ℤ) ^ (n - 1)) ^ 2 := by
      rw [← pow_mul, show (n - 1) * 2 = 2 * n - 2 by omega]
    have hp2 : ((2 : ℤ) ^ (n - 1)) ^ 2 ≤ p ^ 2 := by
      have hnn : (0 : ℤ) ≤ (2 : ℤ) ^ (n - 1) := by positivity
      nlinarith
    have hht : cyc8Height (rq2ToCyc8 p q) = p ^ 2 + 2 * q ^ 2 := by
      dsimp [cyc8Height, rq2ToCyc8]; ring
    rw [hht, hpow2]
    nlinarith [sq_nonneg q]
  refine ⟨rfl, hbase.1, hbase.2.1, hbase.2.2.1, hnorm, hh, ?_⟩
  intro B
  obtain ⟨m, hm⟩ := exists_nat_gt B
  refine ⟨m + 1, ?_⟩
  have h1 := hh (m + 1) (by omega)
  have hpow_ge : (m : ℤ) ≤ (2 : ℤ) ^ (2 * (m + 1) - 2) := by
    have hnat : m ≤ 2 ^ (2 * (m + 1) - 2) :=
      le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast hnat
  linarith

/-! ### §1.4 `mod π_8` (`N = 2`) Supercritical Divergence vs `mod 2` (`N = 16`) Global Convergence -/

/-- `mod π_8` (`N(π_8) = 2`) Collatz map on `Cyc8` with multiplier `mult`. -/
def cyc8ModPiStep (mult x : Cyc8) : Cyc8 :=
  if cyc8Parity x = 0 then cyc8DivPi x else cyc8DivPi (cyc8Add (cyc8Mul mult x) cyc8One)

/-- Supercritical Pell-unit `mod π_8` map `T_{1 + √2}` on `ℤ[ζ_8]`. -/
def cyc8ModPiPellStep (x : Cyc8) : Cyc8 :=
  cyc8ModPiStep cyc8PellUnit x

theorem cyc8ToZeta8_divPi (x : Cyc8) :
    cyc8ToZeta8 (cyc8DivPi x) = divPi (cyc8ToZeta8 x) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rfl

theorem cyc8ToZeta8_parity (x : Cyc8) :
    parityZ8 (cyc8ToZeta8 x) = cyc8Parity x := rfl

theorem cyc8ToZeta8_modPiStep (mult x : Cyc8) :
    cyc8ToZeta8 (cyc8ModPiStep mult x) =
      z8CollatzStep (cyc8ToZeta8 mult) (cyc8ToZeta8 x) := by
  unfold cyc8ModPiStep z8CollatzStep
  rw [← cyc8ToZeta8_parity]
  split_ifs
  · exact cyc8ToZeta8_divPi x
  · rw [← cyc8ToZeta8_mul]; rfl

theorem cyc8ModPiPellStep_even_eq {x : Cyc8} (hx : cyc8Parity x = 0) :
    piZ8 * cyc8ToZeta8 (cyc8ModPiPellStep x) = cyc8ToZeta8 x := by
  have h1 : cyc8ModPiPellStep x = cyc8DivPi x := by
    unfold cyc8ModPiPellStep cyc8ModPiStep; simp only [hx, ↓reduceIte]
  rw [h1, cyc8ToZeta8_divPi]
  exact piZ8_mul_divPi (by rwa [cyc8ToZeta8_parity])

theorem cyc8ModPiPellStep_odd_eq {x : Cyc8} (hx : cyc8Parity x ≠ 0) :
    piZ8 * cyc8ToZeta8 (cyc8ModPiPellStep x) = pellUnit * cyc8ToZeta8 x + 1 := by
  have h1 : cyc8ModPiPellStep x = cyc8DivPi (cyc8Add (cyc8Mul cyc8PellUnit x) cyc8One) := by
    unfold cyc8ModPiPellStep cyc8ModPiStep; simp only [hx, ↓reduceIte]
  rw [h1, cyc8ToZeta8_divPi]
  have hpar : parityZ8 (pellUnit * cyc8ToZeta8 x + 1) = 0 := by
    have hx1 : parityZ8 (cyc8ToZeta8 x) = 1 := by
      rcases parityZ8_zero_or_one (cyc8ToZeta8 x) with h0 | h1p
      · exact absurd h0 (by rwa [cyc8ToZeta8_parity])
      · exact h1p
    rw [parityZ8_add, parityZ8_mul, parityZ8_pellUnit, hx1, parityZ8_one]
    decide
  have harg : cyc8ToZeta8 (cyc8Add (cyc8Mul cyc8PellUnit x) cyc8One) =
      pellUnit * cyc8ToZeta8 x + 1 := by
    rw [cyc8ToZeta8_add, cyc8ToZeta8_mul]; rfl
  rw [harg, piZ8_mul_divPi hpar]

private theorem emb0_piZ8_lt_four_fifths : emb0 piZ8 < 4 / 5 := by
  have hsq2_gt : (34 / 25 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpi0 : emb0Sq piZ8 = 2 - Real.sqrt 2 := emb_special_values.1
  unfold emb0
  rw [Real.sqrt_lt' (by norm_num), hpi0]
  linarith

private theorem sqrt2_gt_one : (1 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- **One-step supercritical expansion of `T_{1 + √2}`**: for EVERY `x : Cyc8` with `1 ≤ |σ_0(x)|`,
`T_{1 + √2}` expands `|σ_0|` by at least `5/4` (`> 1.306` even, `> 1.847` odd). -/
theorem cyc8ModPiPellStep_supercritical_step {x : Cyc8}
    (hx : 1 ≤ emb0 (cyc8ToZeta8 x)) :
    (5 / 4 : ℝ) * emb0 (cyc8ToZeta8 x) ≤ emb0 (cyc8ToZeta8 (cyc8ModPiPellStep x)) := by
  have hpi_pos : 0 < emb0 piZ8 := by
    have hs_hi : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    unfold emb0; rw [emb_special_values.1]; exact Real.sqrt_pos.mpr (by linarith)
  have hpi_lt : emb0 piZ8 < 4 / 5 := emb0_piZ8_lt_four_fifths
  have hTx_nn : 0 ≤ emb0 (cyc8ToZeta8 (cyc8ModPiPellStep x)) := emb0_nonneg _
  by_cases hpar : cyc8Parity x = 0
  · have hpi_eq := cyc8ModPiPellStep_even_eq hpar
    have hemb : emb0 piZ8 * emb0 (cyc8ToZeta8 (cyc8ModPiPellStep x)) = emb0 (cyc8ToZeta8 x) := by
      rw [← emb0_mul, hpi_eq]
    nlinarith
  · have hpi_eq := cyc8ModPiPellStep_odd_eq hpar
    have hemb_mul : emb0 piZ8 * emb0 (cyc8ToZeta8 (cyc8ModPiPellStep x)) =
        emb0 (pellUnit * cyc8ToZeta8 x + 1) := by
      rw [← emb0_mul, hpi_eq]
    have htri := emb0_sub_le_add (pellUnit * cyc8ToZeta8 x) 1
    rw [emb0_mul, emb_special_values.2.2.1, emb0_one] at htri
    have hs2 := sqrt2_gt_one
    have hge_x : emb0 (cyc8ToZeta8 x) ≤ emb0 piZ8 * emb0 (cyc8ToZeta8 (cyc8ModPiPellStep x)) := by
      nlinarith
    nlinarith

/-- **Iterated Exponential Divergence & Cycle Impossibility for ALL Torsion Units & Pell Powers**:
under `T_{1 + √2}` (`mod π_8`), EVERY torsion unit `u ∈ cyc8TorsionUnits` and EVERY Pell unit
power `(1 + √2)^n` escapes to `∞` monotonically (`(5/4)^k ≤ |σ_0(T^k u)|`) and NEVER cycles! -/
theorem cyc8ModPiPellStep_torsion_and_pell_escape :
    (∀ u ∈ cyc8TorsionUnits, emb0 (cyc8ToZeta8 u) = 1) ∧
    (∀ n : ℕ, 1 ≤ emb0 (cyc8ToZeta8 (cyc8Pow cyc8PellUnit n))) ∧
    (∀ x : Cyc8, 1 ≤ emb0 (cyc8ToZeta8 x) →
      (∀ k : ℕ, (5 / 4 : ℝ) ^ k ≤ emb0 (cyc8ToZeta8 ((cyc8ModPiPellStep^[k]) x))) ∧
      (∀ R : ℝ, ∃ k : ℕ, R < emb0 (cyc8ToZeta8 ((cyc8ModPiPellStep^[k]) x))) ∧
      (∀ k : ℕ, 1 ≤ k → (cyc8ModPiPellStep^[k]) x ≠ x)) := by
  have htors : ∀ u ∈ cyc8TorsionUnits, emb0 (cyc8ToZeta8 u) = 1 := by
    intro u hu
    simp only [cyc8TorsionUnits, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      unfold emb0 emb0Sq quadA quadB cyc8ToZeta8 <;> norm_num
  have hpell : ∀ n : ℕ, 1 ≤ emb0 (cyc8ToZeta8 (cyc8Pow cyc8PellUnit n)) := by
    intro n
    have hpowZ : cyc8ToZeta8 (cyc8Pow cyc8PellUnit n) = pellUnit ^ n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [cyc8Pow, cyc8ToZeta8_mul, ih, pow_succ]; rfl
    rw [hpowZ, emb0_pow, emb_special_values.2.2.1]
    have hgt1 : 1 ≤ 1 + Real.sqrt 2 := by linarith [sqrt2_gt_one]
    exact one_le_pow₀ hgt1
  refine ⟨htors, hpell, fun x hx => ?_⟩
  have hpow : ∀ k : ℕ,
      (5 / 4 : ℝ) ^ k * emb0 (cyc8ToZeta8 x) ≤
        emb0 (cyc8ToZeta8 ((cyc8ModPiPellStep^[k]) x)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hk1 : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hge1 : 1 ≤ emb0 (cyc8ToZeta8 ((cyc8ModPiPellStep^[k]) x)) := by nlinarith
      have hstep := cyc8ModPiPellStep_supercritical_step hge1
      rw [pow_succ']
      nlinarith
  have hpow_1 : ∀ k : ℕ, (5 / 4 : ℝ) ^ k ≤ emb0 (cyc8ToZeta8 ((cyc8ModPiPellStep^[k]) x)) := by
    intro k
    have hk_nn : (0 : ℝ) ≤ (5 / 4 : ℝ) ^ k := by positivity
    nlinarith [hpow k]
  refine ⟨hpow_1, ?_, ?_⟩
  · intro R
    have hgt : ∃ k : ℕ, R < (5 / 4 : ℝ) ^ k :=
      pow_unbounded_of_one_lt R (by norm_num : (1 : ℝ) < 5 / 4)
    rcases hgt with ⟨k, hk⟩
    exact ⟨k, lt_of_lt_of_le hk (hpow_1 k)⟩
  · intro k hk heq
    have hlt : emb0 (cyc8ToZeta8 x) < (5 / 4 : ℝ) ^ k * emb0 (cyc8ToZeta8 x) := by
      have h1 : (1 : ℝ) < (5 / 4 : ℝ) ^ k := one_lt_pow₀ (by norm_num) (by omega)
      nlinarith
    have hle := hpow k
    rw [heq] at hle
    linarith

/-- `mod 2` (`N(2) = 16`) Collatz map on `ℤ[ζ_8]` with multiplier `mult`:
halves if `2 ∣ x`, otherwise adds canonical parity bit `r ∈ {0, 1}^4` to `mult * x` and divides by `2`. -/
def cyc8Mod2Step (mult x : Cyc8) : Cyc8 :=
  if x.1 % 2 = 0 ∧ x.2.1 % 2 = 0 ∧ x.2.2.1 % 2 = 0 ∧ x.2.2.2 % 2 = 0 then
    (x.1 / 2, x.2.1 / 2, x.2.2.1 / 2, x.2.2.2 / 2)
  else
    let y := cyc8Mul mult x
    ((y.1 + y.1 % 2) / 2, (y.2.1 + y.2.1 % 2) / 2,
     (y.2.2.1 + y.2.2.1 % 2) / 2, (y.2.2.2 + y.2.2.2 % 2) / 2)

/-- Exact `L^∞` box size `max |a_i|` on `Cyc8`. -/
def cyc8MaxAbs (x : Cyc8) : ℤ :=
  max (max |x.1| |x.2.1|) (max |x.2.2.1| |x.2.2.2|)

theorem cyc8MaxAbs_nonneg (x : Cyc8) : 0 ≤ cyc8MaxAbs x := by
  unfold cyc8MaxAbs
  exact le_trans (abs_nonneg x.1) (le_trans (le_max_left _ _) (le_max_left _ _))

private theorem mod2_half_abs_lt {c M : ℤ} (hc : |c| ≤ M) (hM : 2 ≤ M) :
    |c / 2| < M := by
  rcases abs_cases c with ⟨hc0, _⟩ | ⟨hc0, _⟩ <;>
    rcases abs_cases (c / 2) with ⟨hd0, _⟩ | ⟨hd0, _⟩ <;> omega

private theorem mod2_ceil_abs_lt {c M : ℤ} (hc : |c| ≤ M) (hM : 2 ≤ M) :
    |(c + c % 2) / 2| < M := by
  rcases abs_cases c with ⟨hc0, _⟩ | ⟨hc0, _⟩ <;>
    rcases abs_cases ((c + c % 2) / 2) with ⟨hd0, _⟩ | ⟨hd0, _⟩ <;> omega

/-- Every `x : Cyc8` with `2 ≤ cyc8MaxAbs x` strictly decreases `cyc8MaxAbs` under `cyc8Mod2Step cyc8Zeta`. -/
theorem cyc8Mod2_zeta_maxAbs_lt {x : Cyc8} (hx : 2 ≤ cyc8MaxAbs x) :
    cyc8MaxAbs (cyc8Mod2Step cyc8Zeta x) < cyc8MaxAbs x := by
  rcases x with ⟨a0, a1, a2, a3⟩
  have h0 : |a0| ≤ cyc8MaxAbs (a0, a1, a2, a3) :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have h1 : |a1| ≤ cyc8MaxAbs (a0, a1, a2, a3) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have h2 : |a2| ≤ cyc8MaxAbs (a0, a1, a2, a3) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h3 : |a3| ≤ cyc8MaxAbs (a0, a1, a2, a3) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  unfold cyc8Mod2Step
  split_ifs
  · unfold cyc8MaxAbs
    simp only [max_lt_iff]
    exact ⟨⟨mod2_half_abs_lt h0 hx, mod2_half_abs_lt h1 hx⟩,
      ⟨mod2_half_abs_lt h2 hx, mod2_half_abs_lt h3 hx⟩⟩
  · have hy : cyc8Mul cyc8Zeta (a0, a1, a2, a3) = (-a3, a0, a1, a2) := by
      dsimp [cyc8Mul, cyc8Zeta]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
    rw [hy]
    unfold cyc8MaxAbs
    simp only [max_lt_iff]
    have hna3 : |-a3| ≤ cyc8MaxAbs (a0, a1, a2, a3) := by rw [abs_neg]; exact h3
    exact ⟨⟨mod2_ceil_abs_lt hna3 hx, mod2_ceil_abs_lt h0 hx⟩,
      ⟨mod2_ceil_abs_lt h1 hx, mod2_ceil_abs_lt h2 hx⟩⟩

private theorem cyc8_small_mod2_reaches_zero_bool :
    checkSym4 1 (fun x => decide (((cyc8Mod2Step cyc8Zeta)^[5]) x = cyc8Zero)) = true := by
  decide

/-- **Complete Global Convergence of `mod 2` (`N = 16`) Torsion-Unit Collatz on `ℤ[ζ_8]`**:
1. Under `mult = 1`, `cyc8Mod2Step cyc8One` fixes all `16` residues `{0, 1}^4` (`N(2) = 16`).
2. Under `mult = ζ_8`, EVERY `x ∈ ℤ[ζ_8]` reaches `(0, 0, 0, 0)` in finite steps (`{0}` is the
   UNIQUE periodic orbit in all of `ℤ[ζ_8]`).
3. Contrast with supercritical Pell multiplier `1 + √2` (`cyc8Mod2Step cyc8PellUnit`): `1 + √2`
   grows rapidly from `1` (`cyc8Norm = 1 → 153` in `10` steps). -/
theorem cyc8Mod2_global_classification :
    -- (1) mult = 1: all 16 residues {0,1}^4 are fixed points
    (checkSym4 1 (fun x =>
      if (x.1 = 0 ∨ x.1 = 1) ∧ (x.2.1 = 0 ∨ x.2.1 = 1) ∧
         (x.2.2.1 = 0 ∨ x.2.2.1 = 1) ∧ (x.2.2.2 = 0 ∨ x.2.2.2 = 1)
      then decide (cyc8Mod2Step cyc8One x = x) else true) = true) ∧
    -- (2) mult = ζ_8: universal global convergence to 0 & uniqueness of 0-cycle
    (∀ x : Cyc8, ∃ k : ℕ, ((cyc8Mod2Step cyc8Zeta)^[k]) x = cyc8Zero) ∧
    (∀ x : Cyc8, ∀ k : ℕ, 1 ≤ k → ((cyc8Mod2Step cyc8Zeta)^[k]) x = x → x = cyc8Zero) ∧
    -- (3) mult = 1 + √2: norm growth witness on Pell unit
    (cyc8Norm cyc8PellUnit = 1 ∧
      cyc8Norm (((cyc8Mod2Step cyc8PellUnit)^[10]) cyc8PellUnit) = 153) := by
  have h16 : checkSym4 1 (fun x =>
      if (x.1 = 0 ∨ x.1 = 1) ∧ (x.2.1 = 0 ∨ x.2.1 = 1) ∧
         (x.2.2.1 = 0 ∨ x.2.2.1 = 1) ∧ (x.2.2.2 = 0 ∨ x.2.2.2 = 1)
      then decide (cyc8Mod2Step cyc8One x = x) else true) = true := by decide
  have hnorm10 : cyc8Norm cyc8PellUnit = 1 ∧
      cyc8Norm (((cyc8Mod2Step cyc8PellUnit)^[10]) cyc8PellUnit) = 153 := by decide
  have hreach1 : ∀ x : Cyc8, cyc8MaxAbs x ≤ 1 →
      ∃ k : ℕ, ((cyc8Mod2Step cyc8Zeta)^[k]) x = cyc8Zero := by
    intro x hx
    have h0 : -1 ≤ x.1 ∧ x.1 ≤ 1 :=
      abs_le.mp (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hx)
    have h1 : -1 ≤ x.2.1 ∧ x.2.1 ≤ 1 :=
      abs_le.mp (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hx)
    have h2 : -1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 1 :=
      abs_le.mp (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hx)
    have h3 : -1 ≤ x.2.2.2 ∧ x.2.2.2 ≤ 1 :=
      abs_le.mp (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hx)
    have hb := checkSym4_sound cyc8_small_mod2_reaches_zero_bool x h0 h1 h2 h3
    simp only [decide_eq_true_eq] at hb
    exact ⟨5, hb⟩
  have hreachAll : ∀ n : ℕ, ∀ x : Cyc8, (cyc8MaxAbs x).natAbs = n →
      ∃ k : ℕ, ((cyc8Mod2Step cyc8Zeta)^[k]) x = cyc8Zero := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hle : cyc8MaxAbs x ≤ 1
      · exact hreach1 x hle
      · have hge2 : 2 ≤ cyc8MaxAbs x := by omega
        have hlt := cyc8Mod2_zeta_maxAbs_lt hge2
        have hnn := cyc8MaxAbs_nonneg (cyc8Mod2Step cyc8Zeta x)
        have hnat : (cyc8MaxAbs (cyc8Mod2Step cyc8Zeta x)).natAbs < n := by omega
        rcases ih _ hnat (cyc8Mod2Step cyc8Zeta x) rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hconv : ∀ x : Cyc8, ∃ k : ℕ, ((cyc8Mod2Step cyc8Zeta)^[k]) x = cyc8Zero :=
    fun x => hreachAll _ x rfl
  have hfix0 : cyc8Mod2Step cyc8Zeta cyc8Zero = cyc8Zero := by decide
  have hiter0 : ∀ m : ℕ, ((cyc8Mod2Step cyc8Zeta)^[m]) cyc8Zero = cyc8Zero := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply, hfix0, ih]
  refine ⟨h16, hconv, ?_, hnorm10⟩
  intro x k hk heq
  rcases hconv x with ⟨m, hm⟩
  have hper : ∀ t : ℕ, ((cyc8Mod2Step cyc8Zeta)^[t * k]) x = x := by
    intro t; induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul, Function.iterate_add_apply, heq, ih]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, m ≤ t * k := ⟨m, Nat.le_mul_of_pos_right m hk⟩
  have hback : ((cyc8Mod2Step cyc8Zeta)^[t * k]) x = cyc8Zero := by
    rw [show t * k = (t * k - m) + m by omega, Function.iterate_add_apply, hm, hiter0]
  rw [hper t] at hback
  exact hback

end Section1Cyc8

/-!
===============================================================================
§2. DEGREE-4 COMPOSITUM `ℤ[ζ_{12}]` (`ζ_{12}^4 - ζ_{12}^2 + 1 = 0`),
    JOINING `ℤ[i]`, `ℤ[ω]`, & `ℤ[√3]`, `12` TORSION UNITS, & PELL UNIT `2 + √3`
===============================================================================
-/

section Section2Cyc12

/-- Degree-`4` cyclotomic integer ring `ℤ[ζ_{12}]` (`ζ_{12}^4 = ζ_{12}^2 - 1`), represented as
`(a0, a1, a2, a3) ↦ a0 + a1 * ζ_{12} + a2 * ζ_{12}^2 + a3 * ζ_{12}^3`. -/
abbrev Cyc12 := ℤ × ℤ × ℤ × ℤ

def cyc12Zero : Cyc12 := (0, 0, 0, 0)
def cyc12One : Cyc12 := (1, 0, 0, 0)
def cyc12Zeta : Cyc12 := (0, 1, 0, 0)
def cyc12I : Cyc12 := (0, 0, 0, 1)
def cyc12Omega : Cyc12 := (-1, 0, 1, 0)
def cyc12Sqrt3 : Cyc12 := (0, 2, 0, -1)
def cyc12SqrtNeg3 : Cyc12 := (-1, 0, 2, 0)
def cyc12PellUnit : Cyc12 := (2, 2, 0, -1)
def cyc12PellInv : Cyc12 := (2, -2, 0, 1)
def cyc12OnePlusI : Cyc12 := (1, 0, 0, 1)
def cyc12OneMinusI : Cyc12 := (1, 0, 0, -1)
def cyc12OneMinusOmega : Cyc12 := (2, 0, -1, 0)
def cyc12OnePlusZetaSq : Cyc12 := (1, 0, 1, 0)

def cyc12Add (x y : Cyc12) : Cyc12 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

def cyc12Sub (x y : Cyc12) : Cyc12 :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2)

def cyc12Neg (x : Cyc12) : Cyc12 :=
  (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2)

def cyc12Mul (x y : Cyc12) : Cyc12 :=
  let c0 := x.1 * y.1
  let c1 := x.1 * y.2.1 + x.2.1 * y.1
  let c2 := x.1 * y.2.2.1 + x.2.1 * y.2.1 + x.2.2.1 * y.1
  let c3 := x.1 * y.2.2.2 + x.2.1 * y.2.2.1 + x.2.2.1 * y.2.1 + x.2.2.2 * y.1
  let c4 := x.2.1 * y.2.2.2 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.1
  let c5 := x.2.2.1 * y.2.2.2 + x.2.2.2 * y.2.2.1
  let c6 := x.2.2.2 * y.2.2.2
  (c0 - c4 - c6, c1 - c5, c2 + c4, c3 + c5)

def cyc12Pow (x : Cyc12) : ℕ → Cyc12
  | 0 => cyc12One
  | n + 1 => cyc12Mul (cyc12Pow x n) x

theorem cyc12Mul_comm (x y : Cyc12) : cyc12Mul x y = cyc12Mul y x := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩
  dsimp [cyc12Mul]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc12Mul_assoc (x y z : Cyc12) :
    cyc12Mul (cyc12Mul x y) z = cyc12Mul x (cyc12Mul y z) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩; rcases z with ⟨c0, c1, c2, c3⟩
  dsimp [cyc12Mul]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc12Mul_one_left (x : Cyc12) : cyc12Mul cyc12One x = x := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc12Mul, cyc12One]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc12Mul_one_right (x : Cyc12) : cyc12Mul x cyc12One = x := by
  rw [cyc12Mul_comm]; exact cyc12Mul_one_left x

theorem cyc12Mul_add (x y z : Cyc12) :
    cyc12Mul x (cyc12Add y z) = cyc12Add (cyc12Mul x y) (cyc12Mul x z) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩; rcases z with ⟨c0, c1, c2, c3⟩
  dsimp [cyc12Mul, cyc12Add]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc12Add_mul (x y z : Cyc12) :
    cyc12Mul (cyc12Add x y) z = cyc12Add (cyc12Mul x z) (cyc12Mul y z) := by
  rw [cyc12Mul_comm, cyc12Mul_add, cyc12Mul_comm z x, cyc12Mul_comm z y]

theorem cyc12Mul_sub (x y z : Cyc12) :
    cyc12Mul x (cyc12Sub y z) = cyc12Sub (cyc12Mul x y) (cyc12Mul x z) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩; rcases z with ⟨c0, c1, c2, c3⟩
  dsimp [cyc12Mul, cyc12Sub]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc12Add_assoc (x y z : Cyc12) :
    cyc12Add (cyc12Add x y) z = cyc12Add x (cyc12Add y z) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩; rcases z with ⟨c0, c1, c2, c3⟩
  dsimp [cyc12Add]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc12Pow_succ' (x : Cyc12) (n : ℕ) :
    cyc12Pow x (n + 1) = cyc12Mul x (cyc12Pow x n) := by
  rw [cyc12Pow, cyc12Mul_comm]

theorem cyc12Pow_add (x : Cyc12) (m n : ℕ) :
    cyc12Pow x (m + n) = cyc12Mul (cyc12Pow x m) (cyc12Pow x n) := by
  induction n with
  | zero => simp [cyc12Pow, cyc12Mul_one_right]
  | succ n ih => rw [← Nat.add_assoc, cyc12Pow, cyc12Pow, ih, cyc12Mul_assoc]

/-- Galois automorphisms `σ_1, σ_5, σ_7, σ_{11} : Gal(ℚ(ζ_{12})/ℚ) ≅ ℤ/2ℤ × ℤ/2ℤ`. -/
def cyc12Sigma1 (x : Cyc12) : Cyc12 := x
def cyc12Sigma5 (x : Cyc12) : Cyc12 := (x.1 + x.2.2.1, -x.2.1, -x.2.2.1, x.2.1 + x.2.2.2)
def cyc12Sigma7 (x : Cyc12) : Cyc12 := (x.1, -x.2.1, x.2.2.1, -x.2.2.2)
def cyc12Sigma11 (x : Cyc12) : Cyc12 := (x.1 + x.2.2.1, x.2.1, -x.2.2.1, -x.2.1 - x.2.2.2)

theorem cyc12Sigma5_mul (x y : Cyc12) :
    cyc12Sigma5 (cyc12Mul x y) = cyc12Mul (cyc12Sigma5 x) (cyc12Sigma5 y) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩
  dsimp [cyc12Sigma5, cyc12Mul]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc12Sigma7_mul (x y : Cyc12) :
    cyc12Sigma7 (cyc12Mul x y) = cyc12Mul (cyc12Sigma7 x) (cyc12Sigma7 y) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩
  dsimp [cyc12Sigma7, cyc12Mul]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc12Sigma11_mul (x y : Cyc12) :
    cyc12Sigma11 (cyc12Mul x y) = cyc12Mul (cyc12Sigma11 x) (cyc12Sigma11 y) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩
  dsimp [cyc12Sigma11, cyc12Mul]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc12Sigma_klein4 (x : Cyc12) :
    cyc12Sigma5 (cyc12Sigma5 x) = x ∧
    cyc12Sigma7 (cyc12Sigma7 x) = x ∧
    cyc12Sigma11 (cyc12Sigma11 x) = x ∧
    cyc12Sigma5 (cyc12Sigma7 x) = cyc12Sigma11 x ∧
    cyc12Sigma7 (cyc12Sigma11 x) = cyc12Sigma5 x ∧
    cyc12Sigma5 (cyc12Sigma11 x) = cyc12Sigma7 x := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc12Sigma5, cyc12Sigma7, cyc12Sigma11]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

/-- Gaussian relative norm `N_{ℚ(ζ_{12})/ℚ(i)}(x) = x * σ_5(x)` in `ℤ[i]`. -/
def cyc12RelI (x : Cyc12) : GaussInt :=
  ⟨x.1 ^ 2 - x.2.1 ^ 2 + x.2.2.1 ^ 2 - x.2.2.2 ^ 2 + x.1 * x.2.2.1 - x.2.1 * x.2.2.2,
   x.1 * x.2.1 + 2 * x.1 * x.2.2.2 - x.2.1 * x.2.2.1 + x.2.2.1 * x.2.2.2⟩

/-- Eisenstein relative norm `N_{ℚ(ζ_{12})/ℚ(ω)}(x) = x * σ_7(x)` in `ℤ[ω]`. -/
def cyc12RelEisen (x : Cyc12) : EisenInt :=
  ⟨x.1 ^ 2 + 2 * x.1 * x.2.2.1 - x.2.1 ^ 2 + x.2.2.2 ^ 2,
   2 * x.1 * x.2.2.1 - x.2.1 ^ 2 - 2 * x.2.1 * x.2.2.2 + x.2.2.1 ^ 2⟩

/-- Positive-definite real-quadratic trace energy `A(x) = a0^2 + a1^2 + a2^2 + a3^2 + a0 a2 + a1 a3`. -/
def cyc12A (x : Cyc12) : ℤ :=
  x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 + x.1 * x.2.2.1 + x.2.1 * x.2.2.2

/-- Real-quadratic `√3`-component `B(x) = a0 a1 + a1 a2 + a2 a3` of `N_{ℚ(ζ_{12})/ℚ(√3)}(x)`. -/
def cyc12B (x : Cyc12) : ℤ :=
  x.1 * x.2.1 + x.2.1 * x.2.2.1 + x.2.2.1 * x.2.2.2

/-- Exact quartic field norm `N_{ℚ(ζ_{12})/ℚ}(x) ≥ 0`. -/
def cyc12Norm (x : Cyc12) : ℤ :=
  let r := cyc12RelI x
  r.a ^ 2 + r.b ^ 2

theorem cyc12Norm_nonneg (x : Cyc12) : 0 ≤ cyc12Norm x := by
  unfold cyc12Norm; positivity

theorem cyc12Norm_eq_gaussRelNorm (x : Cyc12) :
    cyc12Norm x = (gaussNorm (cyc12RelI x) : ℤ) := by
  rw [gaussNorm_cast]; rfl

theorem cyc12Norm_eq_eisenRelNorm (x : Cyc12) :
    cyc12Norm x = (eisenNorm (cyc12RelEisen x) : ℤ) := by
  rw [eisenNorm_cast]
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc12Norm, cyc12RelI, cyc12RelEisen]; ring

theorem cyc12Norm_eq_rq3_relNorm (x : Cyc12) :
    cyc12Norm x = cyc12A x ^ 2 - 3 * cyc12B x ^ 2 := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc12Norm, cyc12RelI, cyc12A, cyc12B]; ring

theorem cyc12Norm_eq_galois_prod (x : Cyc12) :
    cyc12Mul (cyc12Mul (cyc12Sigma1 x) (cyc12Sigma5 x))
      (cyc12Mul (cyc12Sigma7 x) (cyc12Sigma11 x)) = (cyc12Norm x, 0, 0, 0) := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc12Mul, cyc12Sigma1, cyc12Sigma5, cyc12Sigma7, cyc12Sigma11, cyc12Norm, cyc12RelI]
  simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc12RelI_mul (x y : Cyc12) :
    cyc12RelI (cyc12Mul x y) = gaussMul (cyc12RelI x) (cyc12RelI y) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩
  ext <;> dsimp [cyc12RelI, cyc12Mul, gaussMul] <;> ring

theorem cyc12Norm_mul (x y : Cyc12) :
    cyc12Norm (cyc12Mul x y) = cyc12Norm x * cyc12Norm y := by
  rw [cyc12Norm_eq_gaussRelNorm, cyc12Norm_eq_gaussRelNorm, cyc12Norm_eq_gaussRelNorm,
    cyc12RelI_mul]
  exact_mod_cast gaussNorm_mul (cyc12RelI x) (cyc12RelI y)

theorem cyc12Norm_pow (x : Cyc12) (n : ℕ) :
    cyc12Norm (cyc12Pow x n) = cyc12Norm x ^ n := by
  induction n with
  | zero => simp only [cyc12Pow, pow_zero]; decide
  | succ n ih => rw [cyc12Pow, cyc12Norm_mul, ih, pow_succ]

private theorem int_sq_eq_three_mul_sq_zero_aux :
    ∀ n : ℕ, ∀ A B : ℤ, A.natAbs = n → A ^ 2 = 3 * B ^ 2 → A = 0 ∧ B = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B hn hsq
    by_cases hA0 : A = 0
    · subst hA0
      have hB : B ^ 2 = 0 := by linarith
      exact ⟨rfl, sq_eq_zero_iff.mp hB⟩
    · have hAe : A % 3 = 0 := by
        have hmod : A % 3 = 0 ∨ A % 3 = 1 ∨ A % 3 = 2 := by omega
        rcases hmod with h0 | h1 | h2
        · exact h0
        · have hA1 : A = 3 * (A / 3) + 1 := by omega
          rw [hA1] at hsq
          have heq : (3 * (A / 3) + 1) ^ 2 = 3 * (3 * (A / 3) ^ 2 + 2 * (A / 3)) + 1 := by ring
          omega
        · have hA2 : A = 3 * (A / 3) + 2 := by omega
          rw [hA2] at hsq
          have heq : (3 * (A / 3) + 2) ^ 2 = 3 * (3 * (A / 3) ^ 2 + 4 * (A / 3) + 1) + 1 := by ring
          omega
      have hA3 : A = 3 * (A / 3) := by omega
      have hBsq : B ^ 2 = 3 * (A / 3) ^ 2 := by
        rw [hA3] at hsq; linarith
      have hBe : B % 3 = 0 := by
        have hmod : B % 3 = 0 ∨ B % 3 = 1 ∨ B % 3 = 2 := by omega
        rcases hmod with h0 | h1 | h2
        · exact h0
        · have hB1 : B = 3 * (B / 3) + 1 := by omega
          rw [hB1] at hBsq
          have heq : (3 * (B / 3) + 1) ^ 2 = 3 * (3 * (B / 3) ^ 2 + 2 * (B / 3)) + 1 := by ring
          omega
        · have hB2 : B = 3 * (B / 3) + 2 := by omega
          rw [hB2] at hBsq
          have heq : (3 * (B / 3) + 2) ^ 2 = 3 * (3 * (B / 3) ^ 2 + 4 * (B / 3) + 1) + 1 := by ring
          omega
      have hB3 : B = 3 * (B / 3) := by omega
      have hsub : (A / 3) ^ 2 = 3 * (B / 3) ^ 2 := by
        rw [hB3] at hBsq; linarith
      have hlt : (A / 3).natAbs < n := by omega
      have hzero := ih (A / 3).natAbs hlt (A / 3) (B / 3) rfl hsub
      exact absurd (by omega : A = 0) hA0

theorem cyc12A_eq_two_mul_sos (x : Cyc12) :
    2 * cyc12A x = x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 +
      (x.1 + x.2.2.1) ^ 2 + (x.2.1 + x.2.2.2) ^ 2 := by
  rcases x with ⟨a0, a1, a2, a3⟩; dsimp [cyc12A]; ring

theorem cyc12A_nonneg (x : Cyc12) : 0 ≤ cyc12A x := by
  have h := cyc12A_eq_two_mul_sos x
  have hs : 0 ≤ x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 +
      (x.1 + x.2.2.1) ^ 2 + (x.2.1 + x.2.2.2) ^ 2 := by positivity
  linarith

theorem cyc12Norm_eq_zero_iff (x : Cyc12) : cyc12Norm x = 0 ↔ x = cyc12Zero := by
  constructor
  · intro h
    rw [cyc12Norm_eq_rq3_relNorm] at h
    have hsq : cyc12A x ^ 2 = 3 * cyc12B x ^ 2 := by linarith
    have hA0 : cyc12A x = 0 := (int_sq_eq_three_mul_sq_zero_aux _ _ _ rfl hsq).1
    have hsos := cyc12A_eq_two_mul_sos x
    rw [hA0] at hsos
    rcases x with ⟨a0, a1, a2, a3⟩
    have ha0 : a0 = 0 := by nlinarith [sq_nonneg a1, sq_nonneg a2, sq_nonneg a3, sq_nonneg (a0 + a2), sq_nonneg (a1 + a3)]
    have ha1 : a1 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg a2, sq_nonneg a3, sq_nonneg (a0 + a2), sq_nonneg (a1 + a3)]
    have ha2 : a2 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a3, sq_nonneg (a0 + a2), sq_nonneg (a1 + a3)]
    have ha3 : a3 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg (a0 + a2), sq_nonneg (a1 + a3)]
    subst ha0; subst ha1; subst ha2; subst ha3; rfl
  · rintro rfl; decide

theorem cyc12Mul_left_cancel {x y z : Cyc12} (hx : x ≠ cyc12Zero)
    (h : cyc12Mul x y = cyc12Mul x z) : y = z := by
  have hsub : cyc12Mul x (cyc12Sub y z) = cyc12Zero := by
    rw [cyc12Mul_sub, h]
    rcases cyc12Mul x z with ⟨u0, u1, u2, u3⟩
    dsimp [cyc12Sub, cyc12Zero]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have hn := congrArg cyc12Norm hsub
  rw [cyc12Norm_mul, show cyc12Norm cyc12Zero = 0 by decide] at hn
  have hxn : cyc12Norm x ≠ 0 := fun h0 => hx ((cyc12Norm_eq_zero_iff x).mp h0)
  have hyn : cyc12Norm (cyc12Sub y z) = 0 := (mul_eq_zero.mp hn).resolve_left hxn
  have hyz := (cyc12Norm_eq_zero_iff _).mp hyn
  rcases y with ⟨y0, y1, y2, y3⟩; rcases z with ⟨z0, z1, z2, z3⟩
  dsimp [cyc12Sub, cyc12Zero] at hyz
  simp only [Prod.mk.injEq] at hyz ⊢
  omega

/-- Coordinate bounds from `cyc12A`: `4 * cyc12A x = (2 a0 + a2)^2 + 3 a2^2 + ... ≥ 3 * a_i^2`. -/
theorem cyc12A_coord_bounds (x : Cyc12) :
    3 * x.1 ^ 2 ≤ 4 * cyc12A x ∧
    3 * x.2.1 ^ 2 ≤ 4 * cyc12A x ∧
    3 * x.2.2.1 ^ 2 ≤ 4 * cyc12A x ∧
    3 * x.2.2.2 ^ 2 ≤ 4 * cyc12A x := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc12A]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (2 * a0 + a2), sq_nonneg (2 * a2 + a0),
      sq_nonneg (2 * a1 + a3), sq_nonneg (2 * a3 + a1)]

/-- Bilinear polarization `cyc12Dot x y` satisfying `cyc12A (x + y) = cyc12A x + cyc12Dot x y + cyc12A y`
and exact integer Cauchy–Schwarz `(cyc12Dot x y)^2 ≤ 4 * cyc12A x * cyc12A y`. -/
def cyc12Dot (x y : Cyc12) : ℤ :=
  2 * (x.1 * y.1 + x.2.1 * y.2.1 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.2.2) +
    (x.1 * y.2.2.1 + x.2.2.1 * y.1) + (x.2.1 * y.2.2.2 + x.2.2.2 * y.2.1)

theorem cyc12A_add (x y : Cyc12) :
    cyc12A (cyc12Add x y) = cyc12A x + cyc12Dot x y + cyc12A y := by
  rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
  dsimp [cyc12A, cyc12Add, cyc12Dot]; ring

theorem cyc12A_sub (x y : Cyc12) :
    cyc12A (cyc12Sub x y) = cyc12A x - cyc12Dot x y + cyc12A y := by
  rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
  dsimp [cyc12A, cyc12Sub, cyc12Dot]; ring

private theorem lagrange6 (u0 u1 u2 u3 u4 u5 w0 w1 w2 w3 w4 w5 : ℤ) :
    (u0 * w0 + u1 * w1 + u2 * w2 + u3 * w3 + u4 * w4 + u5 * w5) ^ 2 ≤
      (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 + u5 ^ 2) *
        (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2 + w4 ^ 2 + w5 ^ 2) := by
  have hid :
      (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 + u5 ^ 2) *
        (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2 + w4 ^ 2 + w5 ^ 2) -
      (u0 * w0 + u1 * w1 + u2 * w2 + u3 * w3 + u4 * w4 + u5 * w5) ^ 2 =
      (u0 * w1 - u1 * w0) ^ 2 + (u0 * w2 - u2 * w0) ^ 2 + (u0 * w3 - u3 * w0) ^ 2 +
      (u0 * w4 - u4 * w0) ^ 2 + (u0 * w5 - u5 * w0) ^ 2 + (u1 * w2 - u2 * w1) ^ 2 +
      (u1 * w3 - u3 * w1) ^ 2 + (u1 * w4 - u4 * w1) ^ 2 + (u1 * w5 - u5 * w1) ^ 2 +
      (u2 * w3 - u3 * w2) ^ 2 + (u2 * w4 - u4 * w2) ^ 2 + (u2 * w5 - u5 * w2) ^ 2 +
      (u3 * w4 - u4 * w3) ^ 2 + (u3 * w5 - u5 * w3) ^ 2 + (u4 * w5 - u5 * w4) ^ 2 := by ring
  have hnn : 0 ≤ (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + u4 ^ 2 + u5 ^ 2) *
        (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2 + w4 ^ 2 + w5 ^ 2) -
      (u0 * w0 + u1 * w1 + u2 * w2 + u3 * w3 + u4 * w4 + u5 * w5) ^ 2 := by
    rw [hid]; positivity
  linarith

theorem cyc12Dot_sq_le (x y : Cyc12) :
    cyc12Dot x y ^ 2 ≤ 4 * cyc12A x * cyc12A y := by
  rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
  have h := lagrange6 x0 x1 x2 x3 (x0 + x2) (x1 + x3) y0 y1 y2 y3 (y0 + y2) (y1 + y3)
  have hd : cyc12Dot (x0, x1, x2, x3) (y0, y1, y2, y3) =
      x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 + (x0 + x2) * (y0 + y2) + (x1 + x3) * (y1 + y3) := by
    dsimp [cyc12Dot]; ring
  have hx : 2 * cyc12A (x0, x1, x2, x3) =
      x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + (x0 + x2) ^ 2 + (x1 + x3) ^ 2 := by
    dsimp [cyc12A]; ring
  have hy : 2 * cyc12A (y0, y1, y2, y3) =
      y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + (y0 + y2) ^ 2 + (y1 + y3) ^ 2 := by
    dsimp [cyc12A]; ring
  rw [← hd, ← hx, ← hy] at h
  linarith

/-! ### §2.2 Norm-Preserving Embeddings (`ℤ[i]`, `ℤ[ω]`, `ℤ[√3]`), `12` Torsion Units, & `2 + √3` -/

/-- Exact embedding of Gaussian integers `ℤ[i]` (`i = ζ_{12}^3`) into `ℤ[ζ_{12}]`. -/
def gaussToCyc12 (z : GaussInt) : Cyc12 := (z.a, 0, 0, z.b)

/-- Exact embedding of Eisenstein integers `ℤ[ω]` (`ω = ζ_{12}^4 = ζ_{12}^2 - 1`) into `ℤ[ζ_{12}]`. -/
def eisenToCyc12 (z : EisenInt) : Cyc12 := (z.a - z.b, 0, z.b, 0)

/-- Exact embedding of real quadratic integers `ℤ[√3]` (`√3 = 2 ζ_{12} - ζ_{12}^3`) into `ℤ[ζ_{12}]`. -/
def rq3ToCyc12 (p q : ℤ) : Cyc12 := (p, 2 * q, 0, -q)

theorem gaussToCyc12_hom (z w : GaussInt) :
    gaussToCyc12 (gaussAdd z w) = cyc12Add (gaussToCyc12 z) (gaussToCyc12 w) ∧
    gaussToCyc12 (gaussMul z w) = cyc12Mul (gaussToCyc12 z) (gaussToCyc12 w) ∧
    cyc12Norm (gaussToCyc12 z) = (gaussNorm z : ℤ) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · dsimp [gaussToCyc12, gaussMul, cyc12Mul]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · rw [gaussNorm_cast]; dsimp [gaussToCyc12, cyc12Norm, cyc12RelI]; ring

theorem eisenToCyc12_hom (z w : EisenInt) :
    eisenToCyc12 (eisenAdd z w) = cyc12Add (eisenToCyc12 z) (eisenToCyc12 w) ∧
    eisenToCyc12 (eisenMul z w) = cyc12Mul (eisenToCyc12 z) (eisenToCyc12 w) ∧
    cyc12Norm (eisenToCyc12 z) = (eisenNorm z : ℤ) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp [eisenToCyc12, eisenAdd, cyc12Add]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · dsimp [eisenToCyc12, eisenMul, cyc12Mul]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · rw [eisenNorm_cast]; dsimp [eisenToCyc12, cyc12Norm, cyc12RelI]; ring

theorem rq3ToCyc12_hom (z w : ℤ × ℤ) :
    rq3ToCyc12 (rqAdd z w).1 (rqAdd z w).2 =
      cyc12Add (rq3ToCyc12 z.1 z.2) (rq3ToCyc12 w.1 w.2) ∧
    rq3ToCyc12 (rqMul 3 z w).1 (rqMul 3 z w).2 =
      cyc12Mul (rq3ToCyc12 z.1 z.2) (rq3ToCyc12 w.1 w.2) ∧
    cyc12Norm (rq3ToCyc12 z.1 z.2) = (rqNorm 3 z.1 z.2) ^ 2 := by
  rcases z with ⟨p1, q1⟩; rcases w with ⟨p2, q2⟩
  refine ⟨?_, ?_, ?_⟩
  · dsimp [rq3ToCyc12, rqAdd, cyc12Add]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · dsimp [rq3ToCyc12, rqMul, cyc12Mul]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · dsimp [rq3ToCyc12, cyc12Norm, cyc12RelI, rqNorm]; ring

theorem subring_embeddings_injective :
    Function.Injective gaussToCyc12 ∧
    Function.Injective eisenToCyc12 ∧
    Function.Injective (fun z : ℤ × ℤ => rq3ToCyc12 z.1 z.2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z w h; dsimp [gaussToCyc12] at h; simp only [Prod.mk.injEq] at h; exact GaussInt.ext h.1 h.2.2.2
  · intro z w h; dsimp [eisenToCyc12] at h; simp only [Prod.mk.injEq] at h
    exact EisenInt.ext (by omega) h.2.2.1
  · intro ⟨p1, q1⟩ ⟨p2, q2⟩ h; dsimp [rq3ToCyc12] at h; simp only [Prod.mk.injEq] at h
    ext <;> omega

theorem cyc12_compositum_generators :
    gaussToCyc12 gaussI = cyc12I ∧
    eisenToCyc12 eisenOmega = cyc12Omega ∧
    rq3ToCyc12 0 1 = cyc12Sqrt3 ∧
    rq3ToCyc12 2 1 = cyc12PellUnit ∧
    cyc12Mul cyc12I cyc12I = cyc12Neg cyc12One ∧
    cyc12Add cyc12One (cyc12Add cyc12Omega (cyc12Mul cyc12Omega cyc12Omega)) = cyc12Zero ∧
    cyc12Mul cyc12Sqrt3 cyc12Sqrt3 = (3, 0, 0, 0) ∧
    cyc12Mul cyc12SqrtNeg3 cyc12SqrtNeg3 = (-3, 0, 0, 0) ∧
    cyc12Add cyc12Sqrt3 cyc12I = (0, 2, 0, 0) ∧
    cyc12Mul (cyc12Neg cyc12Omega) cyc12I = cyc12Zeta := by
  decide

/-- All `12` torsion roots of unity `{ζ_{12}^k : 0 ≤ k < 12}` in `ℤ[ζ_{12}]`. -/
def cyc12TorsionUnits : List Cyc12 :=
  List.ofFn (fun k : Fin 12 => cyc12Pow cyc12Zeta k.1)

theorem cyc12TorsionUnits_properties :
    cyc12TorsionUnits.length = 12 ∧
    cyc12TorsionUnits.Nodup ∧
    (∀ u ∈ cyc12TorsionUnits, cyc12Norm u = 1 ∧ cyc12Pow u 12 = cyc12One) ∧
    cyc12Pow cyc12Zeta 3 = cyc12I ∧
    cyc12Pow cyc12Zeta 4 = cyc12Omega ∧
    cyc12Pow cyc12Zeta 6 = cyc12Neg cyc12One ∧
    cyc12Pow cyc12Zeta 12 = cyc12One ∧
    (∀ k : ℕ, 1 ≤ k → k < 12 → cyc12Pow cyc12Zeta k ≠ cyc12One) := by
  decide

private theorem cyc12PellUnit_pow_lower_bound :
    ∀ n : ℕ, ∃ p q : ℤ, cyc12Pow cyc12PellUnit n = rq3ToCyc12 p q ∧
      (2 : ℤ) ^ n ≤ p ∧ 0 ≤ q ∧ p ^ 2 - 3 * q ^ 2 = 1 := by
  intro n
  induction n with
  | zero => exact ⟨1, 0, rfl, by decide, by decide, by decide⟩
  | succ n ih =>
    rcases ih with ⟨p, q, hpow, hp, hq, hpell⟩
    have h2n : (1 : ℤ) ≤ (2 : ℤ) ^ n := one_le_pow₀ (by decide)
    refine ⟨2 * p + 3 * q, p + 2 * q, ?_, ?_, by omega, ?_⟩
    · rw [cyc12Pow, hpow, show cyc12PellUnit = rq3ToCyc12 2 1 from rfl,
        ← (rq3ToCyc12_hom (p, q) (2, 1)).2.1]
      dsimp [rqMul]; congr 1 <;> ring
    · rw [show (2 : ℤ) ^ (n + 1) = 2 * (2 : ℤ) ^ n by ring]; linarith
    · linarith [show (2 * p + 3 * q) ^ 2 - 3 * (p + 2 * q) ^ 2 = p ^ 2 - 3 * q ^ 2 by ring]

/-- **Pell Unit `ε_3 = 2 + √3` in `ℤ[ζ_{12}]`**: unit norm `cyc12Norm (ε_3^n) = 1` for ALL `n`,
while `4^n ≤ cyc12A (ε_3^n)` drives unbounded coordinate explosion inside `ℤ[ζ_{12}]`. -/
theorem cyc12_pell_unit_height_explosion :
    cyc12Mul cyc12PellUnit cyc12PellInv = cyc12One ∧
    (∀ n : ℕ, cyc12Norm (cyc12Pow cyc12PellUnit n) = 1) ∧
    (∀ n : ℕ, (4 : ℤ) ^ n ≤ cyc12A (cyc12Pow cyc12PellUnit n)) ∧
    (∀ B : ℤ, ∃ n : ℕ, B < cyc12A (cyc12Pow cyc12PellUnit n)) := by
  have hinv : cyc12Mul cyc12PellUnit cyc12PellInv = cyc12One ∧ cyc12Norm cyc12PellUnit = 1 := by decide
  have hnorm : ∀ n : ℕ, cyc12Norm (cyc12Pow cyc12PellUnit n) = 1 := fun n => by
    rw [cyc12Norm_pow, hinv.2, one_pow]
  have hh : ∀ n : ℕ, (4 : ℤ) ^ n ≤ cyc12A (cyc12Pow cyc12PellUnit n) := by
    intro n
    rcases cyc12PellUnit_pow_lower_bound n with ⟨p, q, hpow, hp, hq, _⟩
    rw [hpow]
    have hA : cyc12A (rq3ToCyc12 p q) = p ^ 2 + 3 * q ^ 2 := by
      dsimp [cyc12A, rq3ToCyc12]; ring
    have h4eq : (4 : ℤ) ^ n = ((2 : ℤ) ^ n) ^ 2 := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    have h2n_nn : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
    have hp2 : ((2 : ℤ) ^ n) ^ 2 ≤ p ^ 2 := by nlinarith
    rw [hA, h4eq]
    nlinarith [sq_nonneg q]
  refine ⟨hinv.1, hnorm, hh, ?_⟩
  intro B
  obtain ⟨m, hm⟩ := exists_nat_gt B
  refine ⟨m, ?_⟩
  have hpow : (m : ℤ) ≤ (4 : ℤ) ^ m := by
    have hnat : m ≤ 4 ^ m :=
      le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (by norm_num) m)
    exact_mod_cast hnat
  linarith [hh m]

/-! ### §2.3 Ideal Splitting `(2) = (1 + i)^2` vs `(3) = (1 - ω)^2` & Exact Divisibility -/

def cyc12Dvd (d x : Cyc12) : Prop := ∃ q : Cyc12, cyc12Mul d q = x

def cyc12Res1pi (x : Cyc12) : ℤ × ℤ :=
  ((x.1 + x.2.1 + x.2.2.2) % 2, (x.2.1 + x.2.2.1) % 2)

def cyc12Div1pi (x : Cyc12) : Cyc12 :=
  let y := cyc12Mul x cyc12OneMinusI
  (y.1 / 2, y.2.1 / 2, y.2.2.1 / 2, y.2.2.2 / 2)

def cyc12Res1mw (x : Cyc12) : ℤ × ℤ :=
  ((x.1 - x.2.2.1) % 3, (x.2.1 - x.2.2.2) % 3)

def cyc12Div1mw (x : Cyc12) : Cyc12 :=
  let y := cyc12Mul x cyc12OnePlusZetaSq
  (y.1 / 3, y.2.1 / 3, y.2.2.1 / 3, y.2.2.2 / 3)

theorem cyc12Div1pi_mul (q : Cyc12) : cyc12Div1pi (cyc12Mul cyc12OnePlusI q) = q := by
  rcases q with ⟨q0, q1, q2, q3⟩
  have hm : cyc12Mul (cyc12Mul cyc12OnePlusI (q0, q1, q2, q3)) cyc12OneMinusI =
      (2 * q0, 2 * q1, 2 * q2, 2 * q3) := by
    dsimp [cyc12Mul, cyc12OnePlusI, cyc12OneMinusI]
    simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  dsimp [cyc12Div1pi]; rw [hm]; simp only [Prod.mk.injEq]; omega

theorem cyc12OnePlusI_mul_div {x : Cyc12} (hx : cyc12Res1pi x = (0, 0)) :
    cyc12Mul cyc12OnePlusI (cyc12Div1pi x) = x := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc12Res1pi] at hx; simp only [Prod.mk.injEq] at hx
  dsimp [cyc12Div1pi, cyc12Mul, cyc12OnePlusI, cyc12OneMinusI]
  simp only [Prod.mk.injEq]
  omega

theorem cyc12Dvd_onePlusI_iff (x : Cyc12) :
    cyc12Dvd cyc12OnePlusI x ↔ cyc12Res1pi x = (0, 0) := by
  constructor
  · rintro ⟨q, rfl⟩
    rcases q with ⟨q0, q1, q2, q3⟩
    dsimp [cyc12Res1pi, cyc12Mul, cyc12OnePlusI]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_⟩ <;> omega
  · intro hx; exact ⟨cyc12Div1pi x, cyc12OnePlusI_mul_div hx⟩

theorem cyc12Div1mw_mul (q : Cyc12) : cyc12Div1mw (cyc12Mul cyc12OneMinusOmega q) = q := by
  rcases q with ⟨q0, q1, q2, q3⟩
  have hm : cyc12Mul (cyc12Mul cyc12OneMinusOmega (q0, q1, q2, q3)) cyc12OnePlusZetaSq =
      (3 * q0, 3 * q1, 3 * q2, 3 * q3) := by
    dsimp [cyc12Mul, cyc12OneMinusOmega, cyc12OnePlusZetaSq]
    simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  dsimp [cyc12Div1mw]; rw [hm]; simp only [Prod.mk.injEq]; omega

theorem cyc12OneMinusOmega_mul_div {x : Cyc12} (hx : cyc12Res1mw x = (0, 0)) :
    cyc12Mul cyc12OneMinusOmega (cyc12Div1mw x) = x := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc12Res1mw] at hx; simp only [Prod.mk.injEq] at hx
  dsimp [cyc12Div1mw, cyc12Mul, cyc12OneMinusOmega, cyc12OnePlusZetaSq]
  simp only [Prod.mk.injEq]
  omega

theorem cyc12Dvd_oneMinusOmega_iff (x : Cyc12) :
    cyc12Dvd cyc12OneMinusOmega x ↔ cyc12Res1mw x = (0, 0) := by
  constructor
  · rintro ⟨q, rfl⟩
    rcases q with ⟨q0, q1, q2, q3⟩
    dsimp [cyc12Res1mw, cyc12Mul, cyc12OneMinusOmega]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_⟩ <;> omega
  · intro hx; exact ⟨cyc12Div1mw x, cyc12OneMinusOmega_mul_div hx⟩

/-- **Ideal Splitting `(2) = (1 + i)^2` vs `(3) = (1 - ω)^2` & Three-Subring Contrast**:
- `(2)` (`N = 16`) splits as `(1 + i)^2 = (1 + √3)^2` (`N = 4`): ramified in `ℤ[i]` (`2 ∣ a + b`),
  ramified in `ℤ[√3]` (`2 ∣ p + q`), and **inert** in `ℤ[ω]` (`2 ∣ a ∧ 2 ∣ b`);
- `(3)` (`N = 81`) splits as `(1 - ω)^2 = (√3)^2` (`N = 9`, `√3 = ζ_{12} (1 - ω)`): **inert** in
  `ℤ[i]` (`3 ∣ a ∧ 3 ∣ b`), ramified in `ℤ[ω]` (`3 ∣ a + b`), and ramified in `ℤ[√3]` (`3 ∣ p`). -/
theorem cyc12_ideal_splitting_two_and_three :
    -- (2) = (1 + i)^2 = (1 + sqrt3)^2
    (cyc12Norm (2, 0, 0, 0) = 16 ∧ cyc12Norm cyc12OnePlusI = 4 ∧
      cyc12Norm (rq3ToCyc12 1 1) = 4 ∧
      cyc12Mul cyc12OnePlusI cyc12OnePlusI = cyc12Mul (2, 0, 0, 0) cyc12I ∧
      rq3ToCyc12 1 1 = cyc12Mul (1, 1, -1, -1) cyc12OnePlusI ∧
      cyc12Norm (1, 1, -1, -1) = 1) ∧
    -- (3) = (1 - omega)^2 = (sqrt3)^2
    (cyc12Norm (3, 0, 0, 0) = 81 ∧ cyc12Norm cyc12OneMinusOmega = 9 ∧
      cyc12Norm cyc12Sqrt3 = 9 ∧
      cyc12Mul cyc12OneMinusOmega cyc12OnePlusZetaSq = (3, 0, 0, 0) ∧
      cyc12Mul (cyc12Neg (cyc12Mul cyc12Omega cyc12Omega))
        (cyc12Mul cyc12OneMinusOmega cyc12OneMinusOmega) = (3, 0, 0, 0) ∧
      cyc12Sqrt3 = cyc12Mul cyc12Zeta cyc12OneMinusOmega ∧
      cyc12Norm cyc12Zeta = 1) ∧
    -- Splitting across Z[i], Z[omega], Z[sqrt3]
    (∀ z : GaussInt, (cyc12Dvd cyc12OnePlusI (gaussToCyc12 z) ↔ (z.a + z.b) % 2 = 0) ∧
      (cyc12Dvd cyc12OneMinusOmega (gaussToCyc12 z) ↔ z.a % 3 = 0 ∧ z.b % 3 = 0)) ∧
    (∀ z : EisenInt, (cyc12Dvd cyc12OnePlusI (eisenToCyc12 z) ↔ z.a % 2 = 0 ∧ z.b % 2 = 0) ∧
      (cyc12Dvd cyc12OneMinusOmega (eisenToCyc12 z) ↔ (z.a + z.b) % 3 = 0)) ∧
    (∀ p q : ℤ, (cyc12Dvd cyc12OnePlusI (rq3ToCyc12 p q) ↔ (p + q) % 2 = 0) ∧
      (cyc12Dvd cyc12OneMinusOmega (rq3ToCyc12 p q) ↔ p % 3 = 0)) := by
  have hdec :
      (cyc12Norm (2, 0, 0, 0) = 16 ∧ cyc12Norm cyc12OnePlusI = 4 ∧
        cyc12Norm (rq3ToCyc12 1 1) = 4 ∧
        cyc12Mul cyc12OnePlusI cyc12OnePlusI = cyc12Mul (2, 0, 0, 0) cyc12I ∧
        rq3ToCyc12 1 1 = cyc12Mul (1, 1, -1, -1) cyc12OnePlusI ∧
        cyc12Norm (1, 1, -1, -1) = 1) ∧
      (cyc12Norm (3, 0, 0, 0) = 81 ∧ cyc12Norm cyc12OneMinusOmega = 9 ∧
        cyc12Norm cyc12Sqrt3 = 9 ∧
        cyc12Mul cyc12OneMinusOmega cyc12OnePlusZetaSq = (3, 0, 0, 0) ∧
        cyc12Mul (cyc12Neg (cyc12Mul cyc12Omega cyc12Omega))
          (cyc12Mul cyc12OneMinusOmega cyc12OneMinusOmega) = (3, 0, 0, 0) ∧
        cyc12Sqrt3 = cyc12Mul cyc12Zeta cyc12OneMinusOmega ∧
        cyc12Norm cyc12Zeta = 1) := by decide
  refine ⟨hdec.1, hdec.2, ?_, ?_, ?_⟩
  · intro z
    rw [cyc12Dvd_onePlusI_iff, cyc12Dvd_oneMinusOmega_iff]
    dsimp [cyc12Res1pi, cyc12Res1mw, gaussToCyc12]
    simp only [Prod.mk.injEq]
    constructor
    · constructor
      · rintro ⟨h1, _⟩; omega
      · intro h; refine ⟨by omega, by decide⟩
    · constructor
      · rintro ⟨h1, h2⟩; refine ⟨by omega, by omega⟩
      · rintro ⟨h1, h2⟩; refine ⟨by omega, by omega⟩
  · intro z
    rw [cyc12Dvd_onePlusI_iff, cyc12Dvd_oneMinusOmega_iff]
    dsimp [cyc12Res1pi, cyc12Res1mw, eisenToCyc12]
    simp only [Prod.mk.injEq]
    constructor
    · constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨by omega, by omega⟩
    · constructor
      · rintro ⟨h1, _⟩; omega
      · intro h; refine ⟨by omega, by decide⟩
  · intro p q
    rw [cyc12Dvd_onePlusI_iff, cyc12Dvd_oneMinusOmega_iff]
    dsimp [cyc12Res1pi, cyc12Res1mw, rq3ToCyc12]
    simp only [Prod.mk.injEq]
    constructor
    · constructor
      · rintro ⟨h1, _⟩; omega
      · intro h; refine ⟨by omega, by omega⟩
    · constructor
      · rintro ⟨h1, _⟩; omega
      · intro h; refine ⟨by omega, by omega⟩

/-! ### §2.4 Complete Orbit Classification Across `mod 2`, `mod (1 + i)`, & `mod (1 - ω)` -/

theorem cyc12A_mul_zeta (x : Cyc12) : cyc12A (cyc12Mul cyc12Zeta x) = cyc12A x := by
  rcases x with ⟨a0, a1, a2, a3⟩; dsimp [cyc12A, cyc12Mul, cyc12Zeta]; ring

theorem cyc12A_mul_onePlusI (x : Cyc12) :
    cyc12A (cyc12Mul cyc12OnePlusI x) = 2 * cyc12A x := by
  rcases x with ⟨a0, a1, a2, a3⟩; dsimp [cyc12A, cyc12Mul, cyc12OnePlusI]; ring

theorem cyc12A_mul_oneMinusOmega (x : Cyc12) :
    cyc12A (cyc12Mul cyc12OneMinusOmega x) = 3 * cyc12A x := by
  rcases x with ⟨a0, a1, a2, a3⟩; dsimp [cyc12A, cyc12Mul, cyc12OneMinusOmega]; ring

theorem cyc12A_two_mul (x : Cyc12) :
    cyc12A (2 * x.1, 2 * x.2.1, 2 * x.2.2.1, 2 * x.2.2.2) = 4 * cyc12A x := by
  rcases x with ⟨a0, a1, a2, a3⟩; dsimp [cyc12A]; ring

private theorem cyc12A_le_six_coords {x : Cyc12} (hx : cyc12A x ≤ 6) :
    (-2 ≤ x.1 ∧ x.1 ≤ 2) ∧ (-2 ≤ x.2.1 ∧ x.2.1 ≤ 2) ∧
    (-2 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 2) ∧ (-2 ≤ x.2.2.2 ∧ x.2.2.2 ≤ 2) := by
  have hb := cyc12A_coord_bounds x
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

private theorem cyc12A_le_sixteen_coords {x : Cyc12} (hx : cyc12A x ≤ 16) :
    (-4 ≤ x.1 ∧ x.1 ≤ 4) ∧ (-4 ≤ x.2.1 ∧ x.2.1 ≤ 4) ∧
    (-4 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 4) ∧ (-4 ≤ x.2.2.2 ∧ x.2.2.2 ≤ 4) := by
  have hb := cyc12A_coord_bounds x
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

private theorem cyc12A_le_nineteen_coords {x : Cyc12} (hx : cyc12A x ≤ 19) :
    (-5 ≤ x.1 ∧ x.1 ≤ 5) ∧ (-5 ≤ x.2.1 ∧ x.2.1 ≤ 5) ∧
    (-5 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 5) ∧ (-5 ≤ x.2.2.2 ∧ x.2.2.2 ≤ 5) := by
  have hb := cyc12A_coord_bounds x
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- Helper: Cauchy–Schwarz 1-step decrease when `divFactor * cyc12A next = cyc12A (y + r)`
and `cyc12A y = mulFactor * cyc12A x` with `cyc12A r ≤ Rmax`. -/
private theorem cyc12A_lt_of_cs {x y r next : Cyc12} {mulFactor divFactor Rmax : ℤ}
    (hnext : divFactor * cyc12A next = cyc12A (cyc12Add y r))
    (hy : cyc12A y = mulFactor * cyc12A x)
    (hr : cyc12A r ≤ Rmax)
    (hmul : 0 ≤ mulFactor)
    (hdiv : 0 < divFactor)
    (hquad : 4 * mulFactor * Rmax * cyc12A x <
      ((divFactor - mulFactor) * cyc12A x - Rmax) ^ 2)
    (hpos : 0 ≤ (divFactor - mulFactor) * cyc12A x - Rmax) :
    cyc12A next < cyc12A x := by
  have hadd := cyc12A_add y r
  have hcs := cyc12Dot_sq_le y r
  rw [hy] at hcs
  have hcs' : cyc12Dot y r ^ 2 ≤ 4 * mulFactor * Rmax * cyc12A x := by
    have hAx := cyc12A_nonneg x
    have hmA : 0 ≤ 4 * mulFactor * cyc12A x := by positivity
    nlinarith
  have hdot : cyc12Dot y r < (divFactor - mulFactor) * cyc12A x - Rmax := by
    nlinarith [sq_nonneg (cyc12Dot y r - ((divFactor - mulFactor) * cyc12A x - Rmax))]
  nlinarith

/-- #### Regime 1: `mod 2` (`N(2) = 16`) Collatz on `ℤ[ζ_{12}]` -/
def cyc12Mod2Step (mult x : Cyc12) : Cyc12 :=
  if x.1 % 2 = 0 ∧ x.2.1 % 2 = 0 ∧ x.2.2.1 % 2 = 0 ∧ x.2.2.2 % 2 = 0 then
    (x.1 / 2, x.2.1 / 2, x.2.2.1 / 2, x.2.2.2 / 2)
  else
    let y := cyc12Mul mult x
    ((y.1 + y.1 % 2) / 2, (y.2.1 + y.2.1 % 2) / 2,
     (y.2.2.1 + y.2.2.1 % 2) / 2, (y.2.2.2 + y.2.2.2 % 2) / 2)

theorem cyc12Mod2Step_zeta_drop {x : Cyc12} (hx : 7 ≤ cyc12A x) :
    cyc12A (cyc12Mod2Step cyc12Zeta x) < cyc12A x := by
  unfold cyc12Mod2Step
  split_ifs with he
  · have h2 : (2 * (x.1 / 2), 2 * (x.2.1 / 2), 2 * (x.2.2.1 / 2), 2 * (x.2.2.2 / 2)) = x := by
      rcases x with ⟨a0, a1, a2, a3⟩; dsimp only at he ⊢
      simp only [Prod.mk.injEq]; omega
    have h4 := congrArg cyc12A h2
    rw [cyc12A_two_mul (x.1 / 2, x.2.1 / 2, x.2.2.1 / 2, x.2.2.2 / 2)] at h4
    omega
  · set y := cyc12Mul cyc12Zeta x
    set r : Cyc12 := (y.1 % 2, y.2.1 % 2, y.2.2.1 % 2, y.2.2.2 % 2)
    set q : Cyc12 := ((y.1 + y.1 % 2) / 2, (y.2.1 + y.2.1 % 2) / 2,
        (y.2.2.1 + y.2.2.1 % 2) / 2, (y.2.2.2 + y.2.2.2 % 2) / 2)
    have h2q : (2 * q.1, 2 * q.2.1, 2 * q.2.2.1, 2 * q.2.2.2) = cyc12Add y r := by
      dsimp [q, r, cyc12Add]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    have h4q : 4 * cyc12A q = cyc12A (cyc12Add y r) := by
      have h := congrArg cyc12A h2q
      rwa [cyc12A_two_mul q] at h
    have hr : cyc12A r ≤ 6 := by
      have h0 : 0 ≤ r.1 ∧ r.1 ≤ 1 := by dsimp [r]; omega
      have h1 : 0 ≤ r.2.1 ∧ r.2.1 ≤ 1 := by dsimp [r]; omega
      have h2 : 0 ≤ r.2.2.1 ∧ r.2.2.1 ≤ 1 := by dsimp [r]; omega
      have h3 : 0 ≤ r.2.2.2 ∧ r.2.2.2 ≤ 1 := by dsimp [r]; omega
      dsimp [cyc12A]; nlinarith
    have hy : cyc12A y = 1 * cyc12A x := by simpa only [one_mul] using cyc12A_mul_zeta x
    have hquad : 4 * 1 * 6 * cyc12A x < ((4 - 1) * cyc12A x - 6) ^ 2 := by nlinarith
    exact cyc12A_lt_of_cs h4q hy hr (by norm_num) (by norm_num) hquad (by omega)

def cyc12Mod2Attractors : List Cyc12 :=
  [(0, 0, 0, 0), (0, 0, 1, 1), (0, 0, 0, 1), (0, 0, 1, 0)]

private theorem cyc12Mod2_small_bool :
    checkSym4 2 (fun x =>
      if cyc12A x ≤ 6 then decide (((cyc12Mod2Step cyc12Zeta)^[4]) x ∈ cyc12Mod2Attractors)
      else true) = true := by
  decide

/-- **Complete Global Classification of `mod 2` (`N = 16`) Collatz on `ℤ[ζ_{12}]`**:
1. `mult = 1` fixes all `16` residue points `{0, 1}^4`.
2. `mult = ζ_{12}` drives EVERY `x ∈ ℤ[ζ_{12}]` into the `3` exact cycles
   `{(0,0,0,0)}`, `{(0,0,1,1)}`, `{(0,0,0,1) ↔ (0,0,1,0)}` (`0` other cycles exist anywhere in `ℤ[ζ_{12}]`). -/
theorem cyc12Mod2_global_classification :
    (checkSym4 1 (fun x =>
      if (x.1 = 0 ∨ x.1 = 1) ∧ (x.2.1 = 0 ∨ x.2.1 = 1) ∧
         (x.2.2.1 = 0 ∨ x.2.2.1 = 1) ∧ (x.2.2.2 = 0 ∨ x.2.2.2 = 1)
      then decide (cyc12Mod2Step cyc12One x = x) else true) = true) ∧
    (cyc12Mod2Step cyc12Zeta (0, 0, 0, 0) = (0, 0, 0, 0) ∧
      cyc12Mod2Step cyc12Zeta (0, 0, 1, 1) = (0, 0, 1, 1) ∧
      cyc12Mod2Step cyc12Zeta (0, 0, 0, 1) = (0, 0, 1, 0) ∧
      cyc12Mod2Step cyc12Zeta (0, 0, 1, 0) = (0, 0, 0, 1)) ∧
    (∀ x : Cyc12, ∃ k : ℕ, ((cyc12Mod2Step cyc12Zeta)^[k]) x ∈ cyc12Mod2Attractors) ∧
    (∀ x : Cyc12, ∀ k : ℕ, 1 ≤ k → ((cyc12Mod2Step cyc12Zeta)^[k]) x = x →
      x ∈ cyc12Mod2Attractors) := by
  have h16 : checkSym4 1 (fun x =>
      if (x.1 = 0 ∨ x.1 = 1) ∧ (x.2.1 = 0 ∨ x.2.1 = 1) ∧
         (x.2.2.1 = 0 ∨ x.2.2.1 = 1) ∧ (x.2.2.2 = 0 ∨ x.2.2.2 = 1)
      then decide (cyc12Mod2Step cyc12One x = x) else true) = true := by decide
  have hcyc : cyc12Mod2Step cyc12Zeta (0, 0, 0, 0) = (0, 0, 0, 0) ∧
      cyc12Mod2Step cyc12Zeta (0, 0, 1, 1) = (0, 0, 1, 1) ∧
      cyc12Mod2Step cyc12Zeta (0, 0, 0, 1) = (0, 0, 1, 0) ∧
      cyc12Mod2Step cyc12Zeta (0, 0, 1, 0) = (0, 0, 0, 1) := by decide
  have hinv : ∀ u ∈ cyc12Mod2Attractors, ∀ m : ℕ,
      ((cyc12Mod2Step cyc12Zeta)^[m]) u ∈ cyc12Mod2Attractors := by
    intro u hu m
    induction m generalizing u with
    | zero => exact hu
    | succ m ih =>
      rw [Function.iterate_succ_apply]
      apply ih
      simp only [cyc12Mod2Attractors, List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl
      · rw [hcyc.1]; left; rfl
      · rw [hcyc.2.1]; right; left; rfl
      · rw [hcyc.2.2.1]; right; right; right; rfl
      · rw [hcyc.2.2.2]; right; right; left; rfl
  have hsmall : ∀ x : Cyc12, cyc12A x ≤ 6 →
      ∃ k : ℕ, ((cyc12Mod2Step cyc12Zeta)^[k]) x ∈ cyc12Mod2Attractors := by
    intro x hx
    have hc := cyc12A_le_six_coords hx
    have hb := checkSym4_sound cyc12Mod2_small_bool x hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    simp only [hx, ↓reduceIte, decide_eq_true_eq] at hb
    exact ⟨4, hb⟩
  have hdesc : ∀ n : ℕ, ∀ x : Cyc12, (cyc12A x).natAbs = n →
      ∃ k : ℕ, ((cyc12Mod2Step cyc12Zeta)^[k]) x ∈ cyc12Mod2Attractors := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hle : cyc12A x ≤ 6
      · exact hsmall x hle
      · have h7 : 7 ≤ cyc12A x := by omega
        have hlt := cyc12Mod2Step_zeta_drop h7
        have hnn := cyc12A_nonneg (cyc12Mod2Step cyc12Zeta x)
        have hnat : (cyc12A (cyc12Mod2Step cyc12Zeta x)).natAbs < n := by omega
        rcases ih _ hnat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hall : ∀ x : Cyc12, ∃ k : ℕ, ((cyc12Mod2Step cyc12Zeta)^[k]) x ∈ cyc12Mod2Attractors :=
    fun x => hdesc _ x rfl
  refine ⟨h16, hcyc, hall, ?_⟩
  intro x k hk heq
  rcases hall x with ⟨m, hm⟩
  have hper : ∀ t : ℕ, ((cyc12Mod2Step cyc12Zeta)^[t * k]) x = x := by
    intro t; induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul, Function.iterate_add_apply, heq, ih]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, m ≤ t * k := ⟨m, Nat.le_mul_of_pos_right m hk⟩
  rw [← hper t, show t * k = (t * k - m) + m by omega, Function.iterate_add_apply]
  exact hinv _ hm (t * k - m)

/-- #### Regime 2: `mod (1 + i)` (`N(1 + i) = 4`) Collatz on `ℤ[ζ_{12}]` -/
def cyc12Shift1pi (r : ℤ × ℤ) : Cyc12 :=
  if r = (1, 0) then (1, 0, 0, 0)
  else if r = (1, 1) then (-1, 0, 1, 0)
  else if r = (0, 1) then (0, 0, -1, 0)
  else (0, 0, 0, 0)

def cyc12Mod1piStep (mult x : Cyc12) : Cyc12 :=
  if cyc12Res1pi x = (0, 0) then cyc12Div1pi x
  else
    let y := cyc12Mul mult x
    cyc12Div1pi (cyc12Add y (cyc12Shift1pi (cyc12Res1pi y)))

private theorem cyc12Shift1pi_spec (y : Cyc12) :
    cyc12Res1pi (cyc12Add y (cyc12Shift1pi (cyc12Res1pi y))) = (0, 0) ∧
    cyc12A (cyc12Shift1pi (cyc12Res1pi y)) ≤ 1 := by
  rcases y with ⟨a0, a1, a2, a3⟩
  dsimp [cyc12Res1pi]
  have h0 : (a0 + a1 + a3) % 2 = 0 ∨ (a0 + a1 + a3) % 2 = 1 := by omega
  have h1 : (a1 + a2) % 2 = 0 ∨ (a1 + a2) % 2 = 1 := by omega
  constructor
  · rcases h0 with ha | ha <;> rcases h1 with hb | hb <;>
      (simp only [ha, hb, cyc12Shift1pi, ↓reduceIte]
       dsimp [cyc12Res1pi, cyc12Add]
       simp only [Prod.mk.injEq]
       refine ⟨by omega, by omega⟩)
  · rcases h0 with ha | ha <;> rcases h1 with hb | hb <;>
      simp only [ha, hb, cyc12Shift1pi, ↓reduceIte] <;> decide

theorem cyc12Mod1piStep_one_drop {x : Cyc12} (hx : 6 ≤ cyc12A x) :
    cyc12A (cyc12Mod1piStep cyc12One x) < cyc12A x := by
  unfold cyc12Mod1piStep
  split_ifs with hr
  · have hdiv := cyc12OnePlusI_mul_div hr
    have h2 := congrArg cyc12A hdiv
    rw [cyc12A_mul_onePlusI] at h2
    omega
  · set y := cyc12Mul cyc12One x
    set s := cyc12Shift1pi (cyc12Res1pi y)
    have hspec := cyc12Shift1pi_spec y
    have hdiv := cyc12OnePlusI_mul_div hspec.1
    have h2 := congrArg cyc12A hdiv
    rw [cyc12A_mul_onePlusI] at h2
    have hy : cyc12A y = 1 * cyc12A x := by simp [y, cyc12Mul_one_left]
    have hquad : 4 * 1 * 1 * cyc12A x < ((2 - 1) * cyc12A x - 1) ^ 2 := by nlinarith
    exact cyc12A_lt_of_cs h2 hy hspec.2 (by norm_num) (by norm_num) hquad (by omega)

def cyc12Mod1piOneAttractors : List Cyc12 :=
  [(0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 0, -1), (0, -1, 0, 1)]

private theorem cyc12Mod1piOne_small_bool :
    checkSym4 2 (fun x =>
      if cyc12A x ≤ 5 then decide (((cyc12Mod1piStep cyc12One)^[9]) x ∈ cyc12Mod1piOneAttractors)
      else true) = true := by
  decide

/-- Pure-odd `(1 + i)`-adic expanding family above the odd fixed point `x_* = (1, 0, -1, 1)`
under the `9/4`-expansive compositum map `cyc12Mod1piStep cyc12OneMinusOmega`:
`T^[j] (x_* + (1 - ω)^m * (1 + i)^k) = x_* + (1 - ω)^(m + j) * (1 + i)^(k - j)`. -/
def cyc12XStar : Cyc12 := (1, 0, -1, 1)

private theorem cyc12Mod1pi1mw_odd_family_aux :
    ∀ k m : ℕ, ∀ j : ℕ, j ≤ k →
      ((cyc12Mod1piStep cyc12OneMinusOmega)^[j])
        (cyc12Add cyc12XStar (cyc12Mul (cyc12Pow cyc12OneMinusOmega m) (cyc12Pow cyc12OnePlusI k))) =
      cyc12Add cyc12XStar
        (cyc12Mul (cyc12Pow cyc12OneMinusOmega (m + j)) (cyc12Pow cyc12OnePlusI (k - j))) := by
  intro k
  induction k with
  | zero =>
    intro m j hj
    have hj0 : j = 0 := by omega
    subst hj0; simp [cyc12Pow]
  | succ k ih =>
    intro m j hj
    cases j with
    | zero => simp
    | succ j =>
      rw [Function.iterate_succ_apply]
      have hres_star : cyc12Res1pi cyc12XStar = (0, 1) := by decide
      have hres_y_star : cyc12Res1pi (cyc12Mul cyc12OneMinusOmega cyc12XStar) = (1, 1) := by decide
      have hfix_mul : cyc12Add (cyc12Mul cyc12OneMinusOmega cyc12XStar) (cyc12Shift1pi (1, 1)) =
          cyc12Mul cyc12OnePlusI cyc12XStar := by decide
      have cyc12Res1pi_add_of_zero : ∀ a b : Cyc12,
          cyc12Res1pi b = (0, 0) → cyc12Res1pi (cyc12Add a b) = cyc12Res1pi a := by
        intro a b hb
        rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
        dsimp [cyc12Res1pi] at hb; simp only [Prod.mk.injEq] at hb
        dsimp [cyc12Res1pi, cyc12Add]
        simp only [Prod.mk.injEq]
        refine ⟨?_, ?_⟩
        · rw [show a0 + b0 + (a1 + b1) + (a3 + b3) = (a0 + a1 + a3) + (b0 + b1 + b3) by ring,
            Int.add_emod, hb.1, add_zero, Int.emod_emod]
        · rw [show a1 + b1 + (a2 + b2) = (a1 + a2) + (b1 + b2) by ring,
            Int.add_emod, hb.2, add_zero, Int.emod_emod]
      have hres_mul_1pi : ∀ z : Cyc12,
          cyc12Res1pi (cyc12Add cyc12XStar (cyc12Mul z cyc12OnePlusI)) = cyc12Res1pi cyc12XStar :=
        fun z => cyc12Res1pi_add_of_zero _ _
          ((cyc12Dvd_onePlusI_iff _).mp ⟨z, cyc12Mul_comm _ _⟩)
      have hres_ymul_1pi : ∀ z : Cyc12,
          cyc12Res1pi (cyc12Add (cyc12Mul cyc12OneMinusOmega cyc12XStar) (cyc12Mul z cyc12OnePlusI)) =
            cyc12Res1pi (cyc12Mul cyc12OneMinusOmega cyc12XStar) :=
        fun z => cyc12Res1pi_add_of_zero _ _
          ((cyc12Dvd_onePlusI_iff _).mp ⟨z, cyc12Mul_comm _ _⟩)
      set z0 := cyc12Mul (cyc12Pow cyc12OneMinusOmega m) (cyc12Pow cyc12OnePlusI k)
      have hpow_split : cyc12Mul (cyc12Pow cyc12OneMinusOmega m) (cyc12Pow cyc12OnePlusI (k + 1)) =
          cyc12Mul z0 cyc12OnePlusI := by
        rw [cyc12Pow, ← cyc12Mul_assoc]
      have hres_x : cyc12Res1pi (cyc12Add cyc12XStar (cyc12Mul z0 cyc12OnePlusI)) ≠ (0, 0) := by
        rw [hres_mul_1pi z0, hres_star]; decide
      have hstep : cyc12Mod1piStep cyc12OneMinusOmega
          (cyc12Add cyc12XStar (cyc12Mul (cyc12Pow cyc12OneMinusOmega m) (cyc12Pow cyc12OnePlusI (k + 1)))) =
          cyc12Add cyc12XStar (cyc12Mul (cyc12Pow cyc12OneMinusOmega (m + 1)) (cyc12Pow cyc12OnePlusI k)) := by
        rw [hpow_split]
        unfold cyc12Mod1piStep
        simp only [hres_x, ↓reduceIte]
        rw [cyc12Mul_add, cyc12Mul_comm cyc12OneMinusOmega (cyc12Mul z0 cyc12OnePlusI),
          cyc12Mul_assoc, cyc12Mul_comm cyc12OnePlusI cyc12OneMinusOmega, ← cyc12Mul_assoc,
          hres_ymul_1pi, hres_y_star, cyc12Add_comm_right_assoc_fix _ _ _ _ hfix_mul]
        rw [cyc12Mul_comm (cyc12Mul z0 cyc12OneMinusOmega) cyc12OnePlusI, ← cyc12Mul_add,
          cyc12Div1pi_mul]
        congr 1
        rw [cyc12Mul_comm z0 cyc12OneMinusOmega]
        dsimp [z0]
        rw [← cyc12Mul_assoc, ← cyc12Pow_succ', cyc12Mul_comm]
      rw [hstep]
      have hrec := ih (m + 1) j (by omega)
      rwa [show m + 1 + j = m + (j + 1) by omega, show k - j = k + 1 - (j + 1) by omega] at hrec
where
  cyc12Add_comm_right_assoc_fix (a b c d : Cyc12) (h : cyc12Add a c = d) :
      cyc12Add (cyc12Add a b) c = cyc12Add d b := by
    rw [← h]
    rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩; rcases c with ⟨c0, c1, c2, c3⟩
    dsimp [cyc12Add]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **Complete Classification of `mod (1 + i)` (`N = 4`) Collatz on `ℤ[ζ_{12}]`**:
1. Contractive `mult = 1`: ALL `x ∈ ℤ[ζ_{12}]` converge globally to the `4` exact fixed points
   `{0, ζ_{12}, -i, ζ_{12}^{-1}}` (matching `|𝔽_4| = 4`).
2. Expansive compositum `mult = 1 - ω` (`N(1-ω)/N(1+i) = 9/4`): exhibits `4` exact fixed points,
   a primitive `6`-cycle, `5` disjoint `12`-cycles, AND arbitrary-length pure-expansive `(1+i)`-adic
   chains `x_* + (1 + i)^k → x_* + (1 - ω)^k` multiplying relative norm by `(9/4)^k`! -/
theorem cyc12Mod1pi_classification :
    -- (1) mult = 1 global convergence to 4 fixed points
    (∀ u ∈ cyc12Mod1piOneAttractors, cyc12Mod1piStep cyc12One u = u) ∧
    (∀ x : Cyc12, ∃ k : ℕ, ((cyc12Mod1piStep cyc12One)^[k]) x ∈ cyc12Mod1piOneAttractors) ∧
    (∀ x : Cyc12, ∀ k : ℕ, 1 ≤ k → ((cyc12Mod1piStep cyc12One)^[k]) x = x →
      x ∈ cyc12Mod1piOneAttractors) ∧
    -- (2) mult = 1 - ω: 4 fixed points + 6-cycle + 12-cycles
    ((cyc12Mod1piStep cyc12OneMinusOmega (0, 0, 0, 0) = (0, 0, 0, 0) ∧
      cyc12Mod1piStep cyc12OneMinusOmega cyc12XStar = cyc12XStar ∧
      cyc12Mod1piStep cyc12OneMinusOmega (-1, 1, 0, -1) = (-1, 1, 0, -1) ∧
      cyc12Mod1piStep cyc12OneMinusOmega (0, -1, 1, 0) = (0, -1, 1, 0)) ∧
      (((cyc12Mod1piStep cyc12OneMinusOmega)^[6]) (-2, -3, -1, 1) = (-2, -3, -1, 1) ∧
        ∀ j : ℕ, 1 ≤ j → j < 6 → ((cyc12Mod1piStep cyc12OneMinusOmega)^[j]) (-2, -3, -1, 1) ≠ (-2, -3, -1, 1)) ∧
      (((cyc12Mod1piStep cyc12OneMinusOmega)^[12]) (-4, 1, 3, -1) = (-4, 1, 3, -1) ∧
        ∀ j : ℕ, 1 ≤ j → j < 12 → ((cyc12Mod1piStep cyc12OneMinusOmega)^[j]) (-4, 1, 3, -1) ≠ (-4, 1, 3, -1))) ∧
    -- (3) Arbitrary-length pure-(9/4)-expansive chains from x_* + (1 + i)^k
    (∀ k : ℕ, ((cyc12Mod1piStep cyc12OneMinusOmega)^[k]) (cyc12Add cyc12XStar (cyc12Pow cyc12OnePlusI k)) =
      cyc12Add cyc12XStar (cyc12Pow cyc12OneMinusOmega k) ∧
      cyc12Norm (cyc12Pow cyc12OnePlusI k) = 4 ^ k ∧
      cyc12Norm (cyc12Pow cyc12OneMinusOmega k) = 9 ^ k) := by
  have hfix1 : ∀ u ∈ cyc12Mod1piOneAttractors, cyc12Mod1piStep cyc12One u = u := by decide
  have hsmall1 : ∀ x : Cyc12, cyc12A x ≤ 5 →
      ∃ k : ℕ, ((cyc12Mod1piStep cyc12One)^[k]) x ∈ cyc12Mod1piOneAttractors := by
    intro x hx
    have hc := cyc12A_le_six_coords (by omega : cyc12A x ≤ 6)
    have hb := checkSym4_sound cyc12Mod1piOne_small_bool x hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    simp only [hx, ↓reduceIte, decide_eq_true_eq] at hb
    exact ⟨9, hb⟩
  have hdesc1 : ∀ n : ℕ, ∀ x : Cyc12, (cyc12A x).natAbs = n →
      ∃ k : ℕ, ((cyc12Mod1piStep cyc12One)^[k]) x ∈ cyc12Mod1piOneAttractors := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hle : cyc12A x ≤ 5
      · exact hsmall1 x hle
      · have h6 : 6 ≤ cyc12A x := by omega
        have hlt := cyc12Mod1piStep_one_drop h6
        have hnn := cyc12A_nonneg (cyc12Mod1piStep cyc12One x)
        have hnat : (cyc12A (cyc12Mod1piStep cyc12One x)).natAbs < n := by omega
        rcases ih _ hnat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hall1 : ∀ x : Cyc12, ∃ k : ℕ, ((cyc12Mod1piStep cyc12One)^[k]) x ∈ cyc12Mod1piOneAttractors :=
    fun x => hdesc1 _ x rfl
  have hinv1 : ∀ u ∈ cyc12Mod1piOneAttractors, ∀ m : ℕ,
      ((cyc12Mod1piStep cyc12One)^[m]) u ∈ cyc12Mod1piOneAttractors := by
    intro u hu m
    induction m with
    | zero => exact hu
    | succ m ih => rw [Function.iterate_succ_apply', hfix1 _ ih]; exact ih
  have hcyc_1mw :
      ((cyc12Mod1piStep cyc12OneMinusOmega (0, 0, 0, 0) = (0, 0, 0, 0) ∧
        cyc12Mod1piStep cyc12OneMinusOmega cyc12XStar = cyc12XStar ∧
        cyc12Mod1piStep cyc12OneMinusOmega (-1, 1, 0, -1) = (-1, 1, 0, -1) ∧
        cyc12Mod1piStep cyc12OneMinusOmega (0, -1, 1, 0) = (0, -1, 1, 0)) ∧
        (((cyc12Mod1piStep cyc12OneMinusOmega)^[6]) (-2, -3, -1, 1) = (-2, -3, -1, 1) ∧
          ∀ j : ℕ, 1 ≤ j → j < 6 → ((cyc12Mod1piStep cyc12OneMinusOmega)^[j]) (-2, -3, -1, 1) ≠ (-2, -3, -1, 1)) ∧
        (((cyc12Mod1piStep cyc12OneMinusOmega)^[12]) (-4, 1, 3, -1) = (-4, 1, 3, -1) ∧
          ∀ j : ℕ, 1 ≤ j → j < 12 → ((cyc12Mod1piStep cyc12OneMinusOmega)^[j]) (-4, 1, 3, -1) ≠ (-4, 1, 3, -1))) := by
    decide
  refine ⟨hfix1, hall1, ?_, hcyc_1mw, ?_⟩
  · intro x k hk heq
    rcases hall1 x with ⟨m, hm⟩
    have hper : ∀ t : ℕ, ((cyc12Mod1piStep cyc12One)^[t * k]) x = x := by
      intro t; induction t with
      | zero => simp
      | succ t ih => rw [Nat.succ_mul, Function.iterate_add_apply, heq, ih]
    obtain ⟨t, ht⟩ : ∃ t : ℕ, m ≤ t * k := ⟨m, Nat.le_mul_of_pos_right m hk⟩
    rw [← hper t, show t * k = (t * k - m) + m by omega, Function.iterate_add_apply]
    exact hinv1 _ hm (t * k - m)
  · intro k
    have hfam := cyc12Mod1pi1mw_odd_family_aux k 0 k (le_refl k)
    simp only [cyc12Pow, cyc12Mul_one_left, Nat.zero_add, Nat.sub_self, cyc12Mul_one_right] at hfam
    refine ⟨hfam, ?_, ?_⟩
    · rw [cyc12Norm_pow, show cyc12Norm cyc12OnePlusI = 4 by decide]
    · rw [cyc12Norm_pow, show cyc12Norm cyc12OneMinusOmega = 9 by decide]

/-- #### Regime 3: `mod (1 - ω)` (`N(1 - ω) = 9`, `|𝔽_9| = 9`) Collatz on `ℤ[ζ_{12}]` -/
def balMod3 (n : ℤ) : ℤ :=
  let m := n % 3
  if m = 2 then -1 else m

def cyc12Rem1mw (y : Cyc12) : Cyc12 :=
  (balMod3 (y.1 - y.2.2.1), 0, 0, balMod3 (y.2.2.2 - y.2.1))

def cyc12Mod1mwStep (mult x : Cyc12) : Cyc12 :=
  if cyc12Res1mw x = (0, 0) then cyc12Div1mw x
  else
    let y := cyc12Mul mult x
    cyc12Div1mw (cyc12Sub y (cyc12Rem1mw y))

private theorem cyc12Rem1mw_spec (y : Cyc12) :
    cyc12Res1mw (cyc12Sub y (cyc12Rem1mw y)) = (0, 0) ∧
    cyc12A (cyc12Rem1mw y) ≤ 2 := by
  rcases y with ⟨a0, a1, a2, a3⟩
  dsimp [cyc12Rem1mw, balMod3, cyc12Res1mw, cyc12Sub, cyc12A]
  have h0 : (a0 - a2) % 3 = 0 ∨ (a0 - a2) % 3 = 1 ∨ (a0 - a2) % 3 = 2 := by omega
  have h1 : (a3 - a1) % 3 = 0 ∨ (a3 - a1) % 3 = 1 ∨ (a3 - a1) % 3 = 2 := by omega
  constructor
  · simp only [Prod.mk.injEq]
    rcases h0 with ha | ha | ha <;> rcases h1 with hb | hb | hb <;>
      simp only [ha, hb] <;> refine ⟨by omega, by omega⟩
  · rcases h0 with ha | ha | ha <;> rcases h1 with hb | hb | hb <;>
      simp only [ha, hb] <;> decide

theorem cyc12Mod1mwStep_one_drop {x : Cyc12} (hx : 4 ≤ cyc12A x) :
    cyc12A (cyc12Mod1mwStep cyc12One x) < cyc12A x := by
  unfold cyc12Mod1mwStep
  split_ifs with hr
  · have hdiv := cyc12OneMinusOmega_mul_div hr
    have h3 := congrArg cyc12A hdiv
    rw [cyc12A_mul_oneMinusOmega] at h3
    omega
  · set y := cyc12Mul cyc12One x
    set r := cyc12Rem1mw y
    have hspec := cyc12Rem1mw_spec y
    have hdiv := cyc12OneMinusOmega_mul_div hspec.1
    have h3 := congrArg cyc12A hdiv
    rw [cyc12A_mul_oneMinusOmega, cyc12Sub_eq_add_neg] at h3
    have hrneg : cyc12A (cyc12Neg r) ≤ 2 := by
      have heq : cyc12A (cyc12Neg r) = cyc12A r := by
        rcases r with ⟨r0, r1, r2, r3⟩; dsimp [cyc12A, cyc12Neg]; ring
      linarith [hspec.2]
    have hy : cyc12A y = 1 * cyc12A x := by simp [y, cyc12Mul_one_left]
    have hquad : 4 * 1 * 2 * cyc12A x < ((3 - 1) * cyc12A x - 2) ^ 2 := by nlinarith
    exact cyc12A_lt_of_cs h3 hy hrneg (by norm_num) (by norm_num) hquad (by omega)
where
  cyc12Sub_eq_add_neg (u v : Cyc12) : cyc12Sub u v = cyc12Add u (cyc12Neg v) := rfl

theorem cyc12Mod1mwStep_1pi_drop {x : Cyc12} (hx : 20 ≤ cyc12A x) :
    cyc12A (cyc12Mod1mwStep cyc12OnePlusI x) < cyc12A x := by
  unfold cyc12Mod1mwStep
  split_ifs with hr
  · have hdiv := cyc12OneMinusOmega_mul_div hr
    have h3 := congrArg cyc12A hdiv
    rw [cyc12A_mul_oneMinusOmega] at h3
    omega
  · set y := cyc12Mul cyc12OnePlusI x
    set r := cyc12Rem1mw y
    have hspec := cyc12Rem1mw_spec y
    have hdiv := cyc12OneMinusOmega_mul_div hspec.1
    have h3 := congrArg cyc12A hdiv
    rw [cyc12A_mul_oneMinusOmega, show cyc12Sub y r = cyc12Add y (cyc12Neg r) from rfl] at h3
    have hrneg : cyc12A (cyc12Neg r) ≤ 2 := by
      have heq : cyc12A (cyc12Neg r) = cyc12A r := by
        rcases r with ⟨r0, r1, r2, r3⟩; dsimp [cyc12A, cyc12Neg]; ring
      linarith [hspec.2]
    have hquad : 4 * 2 * 2 * cyc12A x < ((3 - 2) * cyc12A x - 2) ^ 2 := by nlinarith
    exact cyc12A_lt_of_cs h3 (cyc12A_mul_onePlusI x) hrneg (by norm_num) (by norm_num) hquad (by omega)

def cyc12Mod1mwOneFixed : List Cyc12 :=
  [(0, -1, -1, 1), (0, -1, 0, 1), (0, -1, 1, 1),
   (0, 0, -1, 0), (0, 0, 0, 0), (0, 0, 1, 0),
   (0, 1, -1, -1), (0, 1, 0, -1), (0, 1, 1, -1)]

def cyc12Mod1mw1piFixed : List Cyc12 :=
  [(-1, 1, -1, 0), (-1, 1, 0, -1), (-1, 1, 1, -2),
   (0, 0, -1, 1), (0, 0, 0, 0), (0, 0, 1, -1),
   (1, -1, -1, 2), (1, -1, 0, 1), (1, -1, 1, 0)]

def cyc12Mod1mw1piCycles4 : List Cyc12 :=
  [(-1, -1, -1, 0), (1, 1, -1, -2), (1, 1, 1, 0), (-1, -1, 1, 2),
   (-1, -1, 0, 1), (0, 0, -1, -1), (1, 1, 0, -1), (0, 0, 1, 1)]

def cyc12Mod1mw1piCycles5 : List Cyc12 :=
  [(-1, 0, -1, 0), (0, 0, -1, 0), (0, 1, -1, -1), (0, 1, 0, 0), (-1, 0, 0, 1),
   (-1, 0, 0, -1), (0, 1, 0, -2), (0, 1, 0, -1), (0, 1, 1, -1), (-1, 0, 1, 0),
   (0, -1, -1, 1), (1, 0, -1, 0), (1, 0, 0, 1), (0, -1, 0, 2), (0, -1, 0, 1),
   (0, -1, 0, 0), (1, 0, 0, -1), (1, 0, 1, 0), (0, 0, 1, 0), (0, -1, 1, 1)]

def cyc12Mod1mw1piAttractors : List Cyc12 :=
  cyc12Mod1mw1piFixed ++ cyc12Mod1mw1piCycles4 ++ cyc12Mod1mw1piCycles5

private theorem cyc12Mod1mwOne_small_bool :
    checkSym4 2 (fun x =>
      if cyc12A x ≤ 3 then decide (((cyc12Mod1mwStep cyc12One)^[3]) x ∈ cyc12Mod1mwOneFixed)
      else true) = true := by
  decide

private def cyc12Mod1mw1piStep3 (x : Cyc12) : Cyc12 :=
  cyc12Mod1mwStep cyc12OnePlusI
    (cyc12Mod1mwStep cyc12OnePlusI (cyc12Mod1mwStep cyc12OnePlusI x))

private def cyc12Mod1mw1piStep12 (x : Cyc12) : Cyc12 :=
  cyc12Mod1mw1piStep3
    (cyc12Mod1mw1piStep3 (cyc12Mod1mw1piStep3 (cyc12Mod1mw1piStep3 x)))

private theorem step3_eq_iter {α : Type} (f : α → α) (x : α) :
    f (f (f x)) = (f^[3]) x := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]

private theorem step12_eq_iter {α : Type} (f : α → α) (x : α) :
    (fun y => f (f (f y)))
      ((fun y => f (f (f y)))
        ((fun y => f (f (f y)))
          ((fun y => f (f (f y))) x))) = (f^[12]) x := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]

private theorem cyc12Mod1mw1piStep3_eq (x : Cyc12) :
    cyc12Mod1mw1piStep3 x = ((cyc12Mod1mwStep cyc12OnePlusI)^[3]) x :=
  step3_eq_iter (cyc12Mod1mwStep cyc12OnePlusI) x

private theorem cyc12Mod1mw1piStep12_eq (x : Cyc12) :
    cyc12Mod1mw1piStep12 x = ((cyc12Mod1mwStep cyc12OnePlusI)^[12]) x :=
  step12_eq_iter (cyc12Mod1mwStep cyc12OnePlusI) x

private def pred1719 (x : Cyc12) : Bool :=
  let ax := cyc12A x
  if 17 ≤ ax ∧ ax ≤ 19 then decide (cyc12A (cyc12Mod1mwStep cyc12OnePlusI x) < ax) else true

private def pred916 (x : Cyc12) : Bool :=
  let ax := cyc12A x
  if 9 ≤ ax ∧ ax ≤ 16 then decide (cyc12A (cyc12Mod1mw1piStep3 x) < ax) else true

private def predLe8 (x : Cyc12) : Bool :=
  if cyc12A x ≤ 8 then decide (cyc12Mod1mw1piStep12 x ∈ cyc12Mod1mw1piAttractors)
  else true

private theorem cyc12_17to19_m5 : checkSym3 5 (-5) pred1719 = true := by decide
private theorem cyc12_17to19_m4 : checkSym3 5 (-4) pred1719 = true := by decide
private theorem cyc12_17to19_m3 : checkSym3 5 (-3) pred1719 = true := by decide
private theorem cyc12_17to19_m2 : checkSym3 5 (-2) pred1719 = true := by decide
private theorem cyc12_17to19_m1 : checkSym3 5 (-1) pred1719 = true := by decide
private theorem cyc12_17to19_z0 : checkSym3 5 0 pred1719 = true := by decide
private theorem cyc12_17to19_p1 : checkSym3 5 1 pred1719 = true := by decide
private theorem cyc12_17to19_p2 : checkSym3 5 2 pred1719 = true := by decide
private theorem cyc12_17to19_p3 : checkSym3 5 3 pred1719 = true := by decide
private theorem cyc12_17to19_p4 : checkSym3 5 4 pred1719 = true := by decide
private theorem cyc12_17to19_p5 : checkSym3 5 5 pred1719 = true := by decide

private theorem cyc12_9to16_m4 : checkSym3 4 (-4) pred916 = true := by decide
private theorem cyc12_9to16_m3 : checkSym3 4 (-3) pred916 = true := by decide
private theorem cyc12_9to16_m2 : checkSym3 4 (-2) pred916 = true := by decide
private theorem cyc12_9to16_m1 : checkSym3 4 (-1) pred916 = true := by decide
private theorem cyc12_9to16_z0 : checkSym3 4 0 pred916 = true := by decide
private theorem cyc12_9to16_p1 : checkSym3 4 1 pred916 = true := by decide
private theorem cyc12_9to16_p2 : checkSym3 4 2 pred916 = true := by decide
private theorem cyc12_9to16_p3 : checkSym3 4 3 pred916 = true := by decide
private theorem cyc12_9to16_p4 : checkSym3 4 4 pred916 = true := by decide

private theorem cyc12_le8_m3 : checkSym3 3 (-3) predLe8 = true := by decide
private theorem cyc12_le8_m2 : checkSym3 3 (-2) predLe8 = true := by decide
private theorem cyc12_le8_m1 : checkSym3 3 (-1) predLe8 = true := by decide
private theorem cyc12_le8_z0 : checkSym3 3 0 predLe8 = true := by decide
private theorem cyc12_le8_p1 : checkSym3 3 1 predLe8 = true := by decide
private theorem cyc12_le8_p2 : checkSym3 3 2 predLe8 = true := by decide
private theorem cyc12_le8_p3 : checkSym3 3 3 predLe8 = true := by decide

private theorem cyc12Mod1mw1pi_17to19_sound {x : Cyc12} (hx : 17 ≤ cyc12A x ∧ cyc12A x ≤ 19) :
    cyc12A (cyc12Mod1mwStep cyc12OnePlusI x) < cyc12A x := by
  have hc := cyc12A_le_nineteen_coords hx.2
  have ha0 : x.1 = -5 ∨ x.1 = -4 ∨ x.1 = -3 ∨ x.1 = -2 ∨ x.1 = -1 ∨ x.1 = 0 ∨
      x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 ∨ x.1 = 5 := by omega
  have hp : pred1719 x = true := by
    rcases ha0 with h | h | h | h | h | h | h | h | h | h | h
    · exact checkSym3_sound cyc12_17to19_m5 x h hc.2.1 hc.2.2.1 hc.2.2.2
    · exact checkSym3_sound cyc12_17to19_m4 x h hc.2.1 hc.2.2.1 hc.2.2.2
    · exact checkSym3_sound cyc12_17to19_m3 x h hc.2.1 hc.2.2.1 hc.2.2.2
    · exact checkSym3_sound cyc12_17to19_m2 x h hc.2.1 hc.2.2.1 hc.2.2.2
    · exact checkSym3_sound cyc12_17to19_m1 x h hc.2.1 hc.2.2.1 hc.2.2.2
    · exact checkSym3_sound cyc12_17to19_z0 x h hc.2.1 hc.2.2.1 hc.2.2.2
    · exact checkSym3_sound cyc12_17to19_p1 x h hc.2.1 hc.2.2.1 hc.2.2.2
    · exact checkSym3_sound cyc12_17to19_p2 x h hc.2.1 hc.2.2.1 hc.2.2.2
    · exact checkSym3_sound cyc12_17to19_p3 x h hc.2.1 hc.2.2.1 hc.2.2.2
    · exact checkSym3_sound cyc12_17to19_p4 x h hc.2.1 hc.2.2.1 hc.2.2.2
    · exact checkSym3_sound cyc12_17to19_p5 x h hc.2.1 hc.2.2.1 hc.2.2.2
  dsimp [pred1719] at hp
  simp only [hx, and_self, ↓reduceIte, decide_eq_true_eq] at hp
  exact hp

private theorem cyc12Mod1mw1pi_9to16_sound {x : Cyc12} (hx : 9 ≤ cyc12A x ∧ cyc12A x ≤ 16) :
    cyc12A (((cyc12Mod1mwStep cyc12OnePlusI)^[3]) x) < cyc12A x := by
  have hc := cyc12A_le_sixteen_coords hx.2
  have ha0 : x.1 = -4 ∨ x.1 = -3 ∨ x.1 = -2 ∨ x.1 = -1 ∨ x.1 = 0 ∨
      x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 := by omega
  have hp : pred916 x = true := by
    rcases ha0 with h | h | h | h | h | h | h | h | h
    · exact checkSym3_sound cyc12_9to16_m4 x h hc.2.1 hc.2.2.1 hc.2.2.2
    · exact checkSym3_sound cyc12_9to16_m3 x h hc.2.1 hc.2.2.1 hc.2.2.2
    · exact checkSym3_sound cyc12_9to16_m2 x h hc.2.1 hc.2.2.1 hc.2.2.2
    · exact checkSym3_sound cyc12_9to16_m1 x h hc.2.1 hc.2.2.1 hc.2.2.2
    · exact checkSym3_sound cyc12_9to16_z0 x h hc.2.1 hc.2.2.1 hc.2.2.2
    · exact checkSym3_sound cyc12_9to16_p1 x h hc.2.1 hc.2.2.1 hc.2.2.2
    · exact checkSym3_sound cyc12_9to16_p2 x h hc.2.1 hc.2.2.1 hc.2.2.2
    · exact checkSym3_sound cyc12_9to16_p3 x h hc.2.1 hc.2.2.1 hc.2.2.2
    · exact checkSym3_sound cyc12_9to16_p4 x h hc.2.1 hc.2.2.1 hc.2.2.2
  dsimp [pred916] at hp
  simp only [hx, and_self, ↓reduceIte, decide_eq_true_eq] at hp
  rw [← cyc12Mod1mw1piStep3_eq]
  exact hp

private theorem cyc12Mod1mw1pi_le8_sound {x : Cyc12} (hx : cyc12A x ≤ 8) :
    ((cyc12Mod1mwStep cyc12OnePlusI)^[12]) x ∈ cyc12Mod1mw1piAttractors := by
  have hb_coord :
      (-3 ≤ x.1 ∧ x.1 ≤ 3) ∧ (-3 ≤ x.2.1 ∧ x.2.1 ≤ 3) ∧
      (-3 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 3) ∧ (-3 ≤ x.2.2.2 ∧ x.2.2.2 ≤ 3) := by
    have b := cyc12A_coord_bounds x
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith
  have ha0 : x.1 = -3 ∨ x.1 = -2 ∨ x.1 = -1 ∨ x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 := by omega
  have hp : predLe8 x = true := by
    rcases ha0 with h | h | h | h | h | h | h
    · exact checkSym3_sound cyc12_le8_m3 x h hb_coord.2.1 hb_coord.2.2.1 hb_coord.2.2.2
    · exact checkSym3_sound cyc12_le8_m2 x h hb_coord.2.1 hb_coord.2.2.1 hb_coord.2.2.2
    · exact checkSym3_sound cyc12_le8_m1 x h hb_coord.2.1 hb_coord.2.2.1 hb_coord.2.2.2
    · exact checkSym3_sound cyc12_le8_z0 x h hb_coord.2.1 hb_coord.2.2.1 hb_coord.2.2.2
    · exact checkSym3_sound cyc12_le8_p1 x h hb_coord.2.1 hb_coord.2.2.1 hb_coord.2.2.2
    · exact checkSym3_sound cyc12_le8_p2 x h hb_coord.2.1 hb_coord.2.2.1 hb_coord.2.2.2
    · exact checkSym3_sound cyc12_le8_p3 x h hb_coord.2.1 hb_coord.2.2.1 hb_coord.2.2.2
  dsimp [predLe8] at hp
  simp only [hx, ↓reduceIte, decide_eq_true_eq] at hp
  rw [← cyc12Mod1mw1piStep12_eq]
  exact hp

/-- **Complete Classification of `mod (1 - ω)` (`N = 9`, `|𝔽_9| = 9`) Collatz on `ℤ[ζ_{12}]`**:
1. Contractive `mult = 1`: ALL `x ∈ ℤ[ζ_{12}]` converge globally to the `9` fixed points (`|𝔽_9| = 9`).
2. Dual compositum `mult = 1 + i` (`N(1+i)/N(1-ω) = 4/9`): ALL `x ∈ ℤ[ζ_{12}]` converge globally
   to the exact `15` periodic orbits (`9` fixed + `2` `4`-cycles + `4` `5`-cycles, `37` points total).
3. Expansive `mult = 2` (`N(2)/N(1-ω) = 16/9`): `9` fixed points + primitive `12`-cycle
   `(-7, -3, 5, 0)` + norm growth contrast. -/
theorem cyc12Mod1mw_classification :
    -- (1) mult = 1 global convergence to 9 fixed points
    (cyc12Mod1mwOneFixed.length = 9 ∧ cyc12Mod1mwOneFixed.Nodup ∧
      (∀ u ∈ cyc12Mod1mwOneFixed, cyc12Mod1mwStep cyc12One u = u) ∧
      (∀ x : Cyc12, ∃ k : ℕ, ((cyc12Mod1mwStep cyc12One)^[k]) x ∈ cyc12Mod1mwOneFixed) ∧
      (∀ x : Cyc12, ∀ k : ℕ, 1 ≤ k → ((cyc12Mod1mwStep cyc12One)^[k]) x = x →
        x ∈ cyc12Mod1mwOneFixed)) ∧
    -- (2) Dual mult = 1 + i global convergence to exact 15 cycles (9 fixed + two 4-cycles + four 5-cycles)
    (cyc12Mod1mw1piAttractors.length = 37 ∧ cyc12Mod1mw1piAttractors.Nodup ∧
      (∀ u ∈ cyc12Mod1mw1piFixed, cyc12Mod1mwStep cyc12OnePlusI u = u) ∧
      (∀ x : Cyc12, ∃ k : ℕ, ((cyc12Mod1mwStep cyc12OnePlusI)^[k]) x ∈ cyc12Mod1mw1piAttractors) ∧
      (∀ x : Cyc12, ∀ k : ℕ, 1 ≤ k → ((cyc12Mod1mwStep cyc12OnePlusI)^[k]) x = x →
        x ∈ cyc12Mod1mw1piAttractors)) ∧
    -- (3) Expansive mult = 2 primitive 12-cycle witness
    (((cyc12Mod1mwStep (2, 0, 0, 0))^[12]) (-7, -3, 5, 0) = (-7, -3, 5, 0) ∧
      ∀ j : ℕ, 1 ≤ j → j < 12 → ((cyc12Mod1mwStep (2, 0, 0, 0))^[j]) (-7, -3, 5, 0) ≠ (-7, -3, 5, 0)) := by
  have hlen1 : cyc12Mod1mwOneFixed.length = 9 ∧ cyc12Mod1mwOneFixed.Nodup ∧
      (∀ u ∈ cyc12Mod1mwOneFixed, cyc12Mod1mwStep cyc12One u = u) := by decide
  have hsmall1 : ∀ x : Cyc12, cyc12A x ≤ 3 →
      ∃ k : ℕ, ((cyc12Mod1mwStep cyc12One)^[k]) x ∈ cyc12Mod1mwOneFixed := by
    intro x hx
    have hc := cyc12A_le_six_coords (by omega : cyc12A x ≤ 6)
    have hb := checkSym4_sound cyc12Mod1mwOne_small_bool x hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    simp only [hx, ↓reduceIte, decide_eq_true_eq] at hb
    exact ⟨3, hb⟩
  have hdesc1 : ∀ n : ℕ, ∀ x : Cyc12, (cyc12A x).natAbs = n →
      ∃ k : ℕ, ((cyc12Mod1mwStep cyc12One)^[k]) x ∈ cyc12Mod1mwOneFixed := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hle : cyc12A x ≤ 3
      · exact hsmall1 x hle
      · have h4 : 4 ≤ cyc12A x := by omega
        have hlt := cyc12Mod1mwStep_one_drop h4
        have hnn := cyc12A_nonneg (cyc12Mod1mwStep cyc12One x)
        have hnat : (cyc12A (cyc12Mod1mwStep cyc12One x)).natAbs < n := by omega
        rcases ih _ hnat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hall1 : ∀ x : Cyc12, ∃ k : ℕ, ((cyc12Mod1mwStep cyc12One)^[k]) x ∈ cyc12Mod1mwOneFixed :=
    fun x => hdesc1 _ x rfl
  have hinv1 : ∀ u ∈ cyc12Mod1mwOneFixed, ∀ m : ℕ,
      ((cyc12Mod1mwStep cyc12One)^[m]) u ∈ cyc12Mod1mwOneFixed := by
    intro u hu m; induction m with
    | zero => exact hu
    | succ m ih => rw [Function.iterate_succ_apply', hlen1.2.2 _ ih]; exact ih
  have h1pi_list : cyc12Mod1mw1piAttractors.length = 37 ∧ cyc12Mod1mw1piAttractors.Nodup ∧
      (∀ u ∈ cyc12Mod1mw1piFixed, cyc12Mod1mwStep cyc12OnePlusI u = u) ∧
      (∀ u ∈ cyc12Mod1mw1piAttractors, cyc12Mod1mwStep cyc12OnePlusI u ∈ cyc12Mod1mw1piAttractors) := by
    decide
  have h1pi_le8 : ∀ x : Cyc12, cyc12A x ≤ 8 →
      ∃ k : ℕ, ((cyc12Mod1mwStep cyc12OnePlusI)^[k]) x ∈ cyc12Mod1mw1piAttractors :=
    fun x hx => ⟨12, cyc12Mod1mw1pi_le8_sound hx⟩
  have h1pi_desc : ∀ n : ℕ, ∀ x : Cyc12, (cyc12A x).natAbs = n →
      ∃ k : ℕ, ((cyc12Mod1mwStep cyc12OnePlusI)^[k]) x ∈ cyc12Mod1mw1piAttractors := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hle8 : cyc12A x ≤ 8
      · exact h1pi_le8 x hle8
      · by_cases hle16 : cyc12A x ≤ 16
        · have hlt := cyc12Mod1mw1pi_9to16_sound ⟨by omega, hle16⟩
          have hnn := cyc12A_nonneg (((cyc12Mod1mwStep cyc12OnePlusI)^[3]) x)
          have hnat : (cyc12A (((cyc12Mod1mwStep cyc12OnePlusI)^[3]) x)).natAbs < n := by omega
          rcases ih _ hnat _ rfl with ⟨k, hk⟩
          exact ⟨k + 3, by rw [Function.iterate_add_apply]; exact hk⟩
        · by_cases hle19 : cyc12A x ≤ 19
          · have hlt := cyc12Mod1mw1pi_17to19_sound ⟨by omega, hle19⟩
            have hnn := cyc12A_nonneg (cyc12Mod1mwStep cyc12OnePlusI x)
            have hnat : (cyc12A (cyc12Mod1mwStep cyc12OnePlusI x)).natAbs < n := by omega
            rcases ih _ hnat _ rfl with ⟨k, hk⟩
            exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
          · have h20 : 20 ≤ cyc12A x := by omega
            have hlt := cyc12Mod1mwStep_1pi_drop h20
            have hnn := cyc12A_nonneg (cyc12Mod1mwStep cyc12OnePlusI x)
            have hnat : (cyc12A (cyc12Mod1mwStep cyc12OnePlusI x)).natAbs < n := by omega
            rcases ih _ hnat _ rfl with ⟨k, hk⟩
            exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hall1pi : ∀ x : Cyc12, ∃ k : ℕ, ((cyc12Mod1mwStep cyc12OnePlusI)^[k]) x ∈ cyc12Mod1mw1piAttractors :=
    fun x => h1pi_desc _ x rfl
  have hinv1pi : ∀ u ∈ cyc12Mod1mw1piAttractors, ∀ m : ℕ,
      ((cyc12Mod1mwStep cyc12OnePlusI)^[m]) u ∈ cyc12Mod1mw1piAttractors := by
    intro u hu m
    induction m generalizing u with
    | zero => exact hu
    | succ m ih => rw [Function.iterate_succ_apply]; exact ih _ (h1pi_list.2.2.2 u hu)
  have hexp2 :
      (((cyc12Mod1mwStep (2, 0, 0, 0))^[12]) (-7, -3, 5, 0) = (-7, -3, 5, 0) ∧
        ∀ j : ℕ, 1 ≤ j → j < 12 → ((cyc12Mod1mwStep (2, 0, 0, 0))^[j]) (-7, -3, 5, 0) ≠ (-7, -3, 5, 0)) := by
    decide
  refine ⟨⟨hlen1.1, hlen1.2.1, hlen1.2.2, hall1, ?_⟩,
    ⟨h1pi_list.1, h1pi_list.2.1, h1pi_list.2.2.1, hall1pi, ?_⟩, hexp2⟩
  · intro x k hk heq
    rcases hall1 x with ⟨m, hm⟩
    have hper : ∀ t : ℕ, ((cyc12Mod1mwStep cyc12One)^[t * k]) x = x := by
      intro t; induction t with
      | zero => simp
      | succ t ih => rw [Nat.succ_mul, Function.iterate_add_apply, heq, ih]
    obtain ⟨t, ht⟩ : ∃ t : ℕ, m ≤ t * k := ⟨m, Nat.le_mul_of_pos_right m hk⟩
    rw [← hper t, show t * k = (t * k - m) + m by omega, Function.iterate_add_apply]
    exact hinv1 _ hm (t * k - m)
  · intro x k hk heq
    rcases hall1pi x with ⟨m, hm⟩
    have hper : ∀ t : ℕ, ((cyc12Mod1mwStep cyc12OnePlusI)^[t * k]) x = x := by
      intro t; induction t with
      | zero => simp
      | succ t ih => rw [Nat.succ_mul, Function.iterate_add_apply, heq, ih]
    obtain ⟨t, ht⟩ : ∃ t : ℕ, m ≤ t * k := ⟨m, Nat.le_mul_of_pos_right m hk⟩
    rw [← hper t, show t * k = (t * k - m) + m by omega, Function.iterate_add_apply]
    exact hinv1pi _ hm (t * k - m)

end Section2Cyc12

/-!
===============================================================================
§3. MASTER QUARTIC CYCLOTOMIC CAPSTONE
===============================================================================
-/

/-- **MASTER CAPSTONE (`cyclotomic_quartic_collatz_and_twelve_root_master`)**:
Unifies the complete degree-`4` cyclotomic Collatz ring theory across `ℤ[ζ_8]` (`ℚ(i, √2)`) and
`ℤ[ζ_{12}]` (`ℚ(i, √3)`):
1. **Degree-`4` `ℤ[ζ_8]` (`ζ_8^4 + 1 = 0`)**: Galois product & non-negative multiplicative norm `cyc8Norm`,
   total ramification `(2) = (1 - ζ_8)^4`, `8` torsion units vs exponentially escaping Pell unit `1 + √2`,
   supercritical divergence `(5/4)^k ≤ |σ_0(T_{1+√2}^k u)|` across all torsion units & Pell powers
   (`mod π_8`, contrasting `T_{1-√2}`), and universal `mod 2` global convergence to `{0}` (`mult = ζ_8`).
2. **Degree-`4` `ℤ[ζ_{12}]` (`ζ_{12}^4 - ζ_{12}^2 + 1 = 0`)**: Galois product & three simultaneous
   intermediate norms (`ℤ[i]`, `ℤ[ω]`, `ℤ[√3]`), exact norm-preserving ring embeddings (`N_{quartic} = N_{quad}^2`),
   `12` torsion units (`ζ_{12} = -ω i`) vs exponentially exploding Pell unit `2 + √3`, ideal splitting
   `(2) = (1 + i)^2` vs `(3) = (1 - ω)^2` across all three subrings, and complete orbit classifications
   across `mod 2` (`N = 16`, `3` cycles), `mod (1 + i)` (`N = 4`, global `4` fixed points for `1` vs `9/4`
   compositum `6`- and `12`-cycles and arbitrary-length `(1 + i)^k → (1 - ω)^k` escape for `1 - ω`), and
   `mod (1 - ω)` (`N = 9`, `9` fixed points for `1`, dual `15` cycles for `1 + i`, and expansive `12`-cycle for `2`). -/
theorem cyclotomic_quartic_collatz_and_twelve_root_master :
    -- (1) Z[zeta_8]: norm, total ramification (2) = pi_8^4, 8 torsion units vs Pell height explosion
    ((∀ x y : Cyc8, 0 ≤ cyc8Norm x ∧ cyc8Norm (cyc8Mul x y) = cyc8Norm x * cyc8Norm y) ∧
      (cyc8Norm cyc8Pi = 2 ∧ cyc8Norm (2, 0, 0, 0) = 16 ∧
        cyc8Dvd (cyc8Pow cyc8Pi 4) (2, 0, 0, 0) ∧ cyc8Dvd (2, 0, 0, 0) (cyc8Pow cyc8Pi 4)) ∧
      (cyc8TorsionUnits.length = 8 ∧ cyc8TorsionUnits.Nodup ∧
        (∀ n : ℕ, cyc8Norm (cyc8Pow cyc8PellUnit n) = 1) ∧
        (∀ B : ℤ, ∃ n : ℕ, B < cyc8Height (cyc8Pow cyc8PellUnit n))) ∧
      (∀ u ∈ cyc8TorsionUnits, ∀ k : ℕ,
        (5 / 4 : ℝ) ^ k ≤ emb0 (cyc8ToZeta8 (((cyc8ModPiPellStep)^[k]) u))) ∧
      (∀ x : Cyc8, ∃ k : ℕ, ((cyc8Mod2Step cyc8Zeta)^[k]) x = cyc8Zero)) ∧
    -- (2) Z[zeta_{12}]: three quadratic subrings, 12 torsion units, Pell 2+sqrt3, ideal splitting, & orbits
    ((∀ x y : Cyc12, 0 ≤ cyc12Norm x ∧ cyc12Norm (cyc12Mul x y) = cyc12Norm x * cyc12Norm y) ∧
      (∀ (zg : GaussInt) (ze : EisenInt) (p q : ℤ),
        cyc12Norm (gaussToCyc12 zg) = (gaussNorm zg : ℤ) ^ 2 ∧
        cyc12Norm (eisenToCyc12 ze) = (eisenNorm ze : ℤ) ^ 2 ∧
        cyc12Norm (rq3ToCyc12 p q) = (rqNorm 3 p q) ^ 2) ∧
      (cyc12TorsionUnits.length = 12 ∧ cyc12TorsionUnits.Nodup ∧
        (∀ n : ℕ, cyc12Norm (cyc12Pow cyc12PellUnit n) = 1) ∧
        (∀ B : ℤ, ∃ n : ℕ, B < cyc12A (cyc12Pow cyc12PellUnit n))) ∧
      (cyc12Norm cyc12OnePlusI = 4 ∧ cyc12Norm cyc12OneMinusOmega = 9 ∧
        (∀ x : Cyc12, ∃ k : ℕ, ((cyc12Mod2Step cyc12Zeta)^[k]) x ∈ cyc12Mod2Attractors) ∧
        (∀ x : Cyc12, ∃ k : ℕ, ((cyc12Mod1piStep cyc12One)^[k]) x ∈ cyc12Mod1piOneAttractors) ∧
        (∀ k : ℕ, ((cyc12Mod1piStep cyc12OneMinusOmega)^[k])
          (cyc12Add cyc12XStar (cyc12Pow cyc12OnePlusI k)) =
            cyc12Add cyc12XStar (cyc12Pow cyc12OneMinusOmega k)) ∧
        (∀ x : Cyc12, ∃ k : ℕ, ((cyc12Mod1mwStep cyc12One)^[k]) x ∈ cyc12Mod1mwOneFixed) ∧
        (∀ x : Cyc12, ∃ k : ℕ, ((cyc12Mod1mwStep cyc12OnePlusI)^[k]) x ∈ cyc12Mod1mw1piAttractors))) := by
  have hram := cyc8_two_total_ramification
  have ht8 := cyc8TorsionUnits_properties
  have hp8 := cyc8_pell_unit_height_explosion
  have hesc := cyc8ModPiPellStep_torsion_and_pell_escape
  have hm28 := cyc8Mod2_global_classification
  have ht12 := cyc12TorsionUnits_properties
  have hp12 := cyc12_pell_unit_height_explosion
  have hsp := cyc12_ideal_splitting_two_and_three
  have hm212 := cyc12Mod2_global_classification
  have hm1pi := cyc12Mod1pi_classification
  have hm1mw := cyc12Mod1mw_classification
  refine ⟨⟨fun x y => ⟨cyc8Norm_nonneg x, cyc8Norm_mul x y⟩,
      ⟨hram.1, hram.2.2.1, hram.2.2.2.2.2.2.2.1, hram.2.2.2.2.2.2.2.2.1⟩,
      ⟨ht8.1, ht8.2.1, hp8.2.2.2.2.1, hp8.2.2.2.2.2.2⟩,
      fun u hu k => (hesc.2.2 u (le_of_eq (hesc.1 u hu).symm)).1 k,
      hm28.2.1⟩,
    ⟨fun x y => ⟨cyc12Norm_nonneg x, cyc12Norm_mul x y⟩,
      fun zg ze p q =>
        ⟨(gaussToCyc12_hom zg zg).2.2, (eisenToCyc12_hom ze ze).2.2, (rq3ToCyc12_hom (p, q) (p, q)).2.2⟩,
      ⟨ht12.1, ht12.2.1, hp12.2.1, hp12.2.2.2⟩,
      ⟨hsp.1.2.1, hsp.2.1.2.1, hm212.2.2.1, hm1pi.2.1, fun k => (hm1pi.2.2.2.2 k).1,
        hm1mw.1.2.2.2.1, hm1mw.2.1.2.2.2.1⟩⟩⟩

end Collatz.CyclotomicQuarticCollatzAndTwelveRootUnitLattice

end
