module

public import Collatz.RealQuadraticPellUnitNormIndefinitenessAndConductorDuality
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Degree-4 Cyclic Quintic Cyclotomic Collatz on `ℤ[ζ_5]` (`Gal = ℤ/4ℤ`) & Golden Ramification

This standalone module develops the ring arithmetic, Galois structure, ideal decomposition, unit
explosion, and Collatz orbit classifications for the quintic cyclotomic ring `ℤ[ζ_5]`
(`Φ_5(X) = X^4 + X^3 + X^2 + X + 1`), using strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`), zero overrides, and purely elementary integer and
quadratic-root algebra:

1. **§1. `ℤ[ζ_5]` Ring, Cyclic `ℤ/4ℤ` Galois Group, & Golden Intermediate Norm**:
   - Concrete `Cyc5 := ℤ × ℤ × ℤ × ℤ` (`a_0 + a_1 ζ + a_2 ζ^2 + a_3 ζ^3`, `ζ^4 = -1 - ζ - ζ^2 - ζ^3`),
     multiplication `cyc5Mul`, powers `cyc5Pow`, and full commutative-ring laws.
   - Cyclic Galois generator `σ_2 : ζ ↦ ζ^2` (`cyc5Sigma2`), order `4` (`σ_2^4 = id`, `σ_2^2 = σ_4`
     complex conjugation, `σ_2^3 = σ_3`, `σ_2^2(ζ) ≠ ζ`), explicitly contrasting the exponent-`2`
     Klein-four group `ℤ/2ℤ × ℤ/2ℤ` of `ℤ[ζ_8]` and `ℤ[ζ_{12}]`.
   - Relative golden-subfield norm `cyc5RelGolden` into `ℤ[φ]` (`u_φ = 1 + ζ^2 + ζ^3 = -(ζ + ζ^4)`
     satisfying `u_φ^2 = u_φ + 1`, `φ = -ζ^2 - ζ^3` satisfying `φ^2 = φ + 1`), embedding `goldenToCyc5`
     connected directly to `RealQuadraticPellUnitNormIndefinitenessAndConductorDuality.rqNorm 5`,
     non-negative multiplicative quartic norm `cyc5Norm ≥ 0` (via pure `Real.sqrt 5` embeddings),
     exact zero-iff `cyc5Norm x = 0 ↔ x = cyc5Zero`, integral-domain cancellation, and positive-definite
     trace form `cyc5TrPos x = 2 A + B` with Cauchy–Schwarz and tight coordinate bounds.

2. **§2. Inert `(2)` (`𝔽_{16}`), Inert `(3)` (`𝔽_{81}`), & Totally Ramified `(5) = (π_5)^4`**:
   - **`(2)` is inert**: `2 ∣ cyc5Norm x ↔ 16 ∣ cyc5Norm x ↔ (2,0,0,0) ∣ x`, and `ℤ[ζ_5]/(2) ≅ 𝔽_{16}`
     has `15` nonzero invertible residue classes (every nonzero `{0, 1}^4` element has odd norm and
     an explicit mod-`2` multiplicative inverse!).
   - **`(3)` is inert**: `3 ∣ cyc5Norm x ↔ 81 ∣ cyc5Norm x ↔ (3,0,0,0) ∣ x`, giving `𝔽_{81}` (`80`
     nonzero unit cosets).
   - **`(5)` totally ramifies**: `π_5 = 1 - ζ_5` has exact `cyc5Norm cyc5Pi = 5`, `(5) = (π_5)^4`
     (`cyc5Norm (5,0,0,0) = 625`), `π_5 ∣ x ↔ 5 ∣ (a_0 + a_1 + a_2 + a_3)`, together with all `10`
     torsion units `±ζ_5^k` vs the infinite-order real circular unit `1 + ζ_5 = -ζ_5^3 φ` whose
     powers preserve `cyc5Norm ((1+ζ_5)^n) = 1` while exploding along the even Lucas numbers
     `cyc5TrPos ((1+ζ_5)^n) = L_{2n} ≥ 2^n → ∞`!

3. **§3. Cyclic `mod π_5` (`N = 5`) vs Inert `mod 2` (`N = 16`) & `mod 3` (`N = 81`) Collatz Orbits**:
   - **`mod π_5` (`N = 5`)**: global convergence to explicit periodic attractors for torsion multipliers
     `1` (`7` cycles / `17` pts) and `ζ_5` (`5` cycles / `13` pts), contrasting BOTH:
     - **Circular-unit drift `1 + ζ_5` (`N = 1 < 5`!)**: even though `N(1+ζ_5) = 1 < 5`, Archimedean
       imbalance `|σ_1(1+ζ_5)| > |σ_1(π_5)|` produces an explicit infinite escaping trajectory
       `(0,-1,-1,0) + π_5^k ↦ cycle_{k mod 4} + (1+ζ_5)^k` (`cyc5Norm ((1+ζ_5)^k) = 1`, height `→ ∞`)!
     - **Supercritical integer `u = 2` (`N = 16 > 5`)**: `1 + π_5^k ↦ 1 + 2^k` (`N = 5^k → 16^k`).
   - **`mod 2` (`𝔽_{16}`, `N = 16`)**: complete global classifications for `1` (`16` fixed pts), `-1`
     (`{0}`), `ζ_5` (`{0}`), circular unit `1 + ζ_5` (`{0}`!), golden unit `φ` (`18` pts / `17` cycles),
     exact bounded-ball contraction `{cyc5TrPos x ≤ 325}` + `16` fixed points for `π_5 = 1 - ζ_5`
     (`N = 5 < 16`), and supercritical `u = 3` (`N = 81 > 16`) escape `1 + 2^k ↦ 1 + 3^k`!
   - **`mod 3` (`𝔽_{81}`, `N = 81`)**: complete global classifications for `1`, `ζ_5`, `1 + ζ_5` (`{0}`),
     `π_5` (`7` fixed pts), `2` (`81` fixed pts `{-1,0,1}^4`), vs supercritical `4` (`N = 256 > 81`)
     escape `1 + 3^k ↦ 1 + 4^k`!

4. **§4. Master Capstone (`cyclotomic_quintic_cyclic_galois_and_golden_ramification_master`)**.
-/

@[expose] public section

namespace Collatz.CyclotomicQuinticCyclicGaloisAndGoldenRamification

open _root_.RealQuadraticPellUnitNormIndefinitenessAndConductorDuality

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

theorem checkNatLt_sound {n : ℕ} {f : ℕ → Bool}
    (h : checkNatLt n f = true) : ∀ k : ℕ, k < n → f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    dsimp [checkNatLt] at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 k hlt
    · exact h.1

/-- Check `pred x = true` on `[-b..b]^4`. -/
def checkSym4 (b : ℕ) (pred : ℤ × ℤ × ℤ × ℤ → Bool) : Bool :=
  let d := 2 * b + 1
  checkNatLt d (fun i0 =>
    checkNatLt d (fun i1 =>
      checkNatLt d (fun i2 =>
        checkNatLt d (fun i3 =>
          pred ((i0 : ℤ) - b, (i1 : ℤ) - b, (i2 : ℤ) - b, (i3 : ℤ) - b)))))

theorem checkSym4_sound {b : ℕ} {pred : ℤ × ℤ × ℤ × ℤ → Bool}
    (h : checkSym4 b pred = true) (x : ℤ × ℤ × ℤ × ℤ)
    (h0 : -(b : ℤ) ≤ x.1 ∧ x.1 ≤ b)
    (h1 : -(b : ℤ) ≤ x.2.1 ∧ x.2.1 ≤ b)
    (h2 : -(b : ℤ) ≤ x.2.2.1 ∧ x.2.2.1 ≤ b)
    (h3 : -(b : ℤ) ≤ x.2.2.2 ∧ x.2.2.2 ≤ b) :
    pred x = true := by
  have d0 : (x.1 + b).toNat < 2 * b + 1 := by omega
  have d1 : (x.2.1 + b).toNat < 2 * b + 1 := by omega
  have d2 : (x.2.2.1 + b).toNat < 2 * b + 1 := by omega
  have d3 : (x.2.2.2 + b).toNat < 2 * b + 1 := by omega
  have s0 := checkNatLt_sound h _ d0
  have s1 := checkNatLt_sound s0 _ d1
  have s2 := checkNatLt_sound s1 _ d2
  have s3 := checkNatLt_sound s2 _ d3
  have ex :
      (((x.1 + b).toNat : ℤ) - b, ((x.2.1 + b).toNat : ℤ) - b,
        ((x.2.2.1 + b).toNat : ℤ) - b, ((x.2.2.2 + b).toNat : ℤ) - b) = x :=
    Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
  rw [ex] at s3
  exact s3

/-- Check `pred (a0, a1, a2, a3) = true` for fixed `a0` and `(a1, a2, a3) ∈ [-b..b]^3`. -/
def checkSym3 (b : ℕ) (a0 : ℤ) (pred : ℤ × ℤ × ℤ × ℤ → Bool) : Bool :=
  let d := 2 * b + 1
  checkNatLt d (fun i1 =>
    checkNatLt d (fun i2 =>
      checkNatLt d (fun i3 =>
        pred (a0, (i1 : ℤ) - b, (i2 : ℤ) - b, (i3 : ℤ) - b))))

theorem checkSym3_sound {b : ℕ} {a0 : ℤ} {pred : ℤ × ℤ × ℤ × ℤ → Bool}
    (h : checkSym3 b a0 pred = true) (x : ℤ × ℤ × ℤ × ℤ)
    (h0 : x.1 = a0)
    (h1 : -(b : ℤ) ≤ x.2.1 ∧ x.2.1 ≤ b)
    (h2 : -(b : ℤ) ≤ x.2.2.1 ∧ x.2.2.1 ≤ b)
    (h3 : -(b : ℤ) ≤ x.2.2.2 ∧ x.2.2.2 ≤ b) :
    pred x = true := by
  have d1 : (x.2.1 + b).toNat < 2 * b + 1 := by omega
  have d2 : (x.2.2.1 + b).toNat < 2 * b + 1 := by omega
  have d3 : (x.2.2.2 + b).toNat < 2 * b + 1 := by omega
  have s1 := checkNatLt_sound h _ d1
  have s2 := checkNatLt_sound s1 _ d2
  have s3 := checkNatLt_sound s2 _ d3
  have ex :
      (a0, ((x.2.1 + b).toNat : ℤ) - b, ((x.2.2.1 + b).toNat : ℤ) - b,
        ((x.2.2.2 + b).toNat : ℤ) - b) = x :=
    Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
  rw [ex] at s3
  exact s3

/-- Tight rectangular 3D slice checker for `a1 ∈ [a1lo..a1lo+w1-1]` and `a2, a3 ∈ [lo23..lo23+w23-1]`. -/
def checkBandTight (a0 a1lo : ℤ) (w1 : ℕ) (lo23 : ℤ) (w23 : ℕ)
    (pred : ℤ × ℤ × ℤ × ℤ → Bool) : Bool :=
  checkNatLt w1 (fun i1 =>
    checkNatLt w23 (fun i2 =>
      checkNatLt w23 (fun i3 =>
        pred (a0, a1lo + i1, lo23 + i2, lo23 + i3))))

theorem checkBandTight_sound {a0 a1lo : ℤ} {w1 : ℕ} {lo23 : ℤ} {w23 : ℕ}
    {pred : ℤ × ℤ × ℤ × ℤ → Bool}
    (h : checkBandTight a0 a1lo w1 lo23 w23 pred = true) (x : ℤ × ℤ × ℤ × ℤ)
    (h0 : x.1 = a0)
    (h1 : a1lo ≤ x.2.1 ∧ x.2.1 < a1lo + w1)
    (h2 : lo23 ≤ x.2.2.1 ∧ x.2.2.1 < lo23 + w23)
    (h3 : lo23 ≤ x.2.2.2 ∧ x.2.2.2 < lo23 + w23) :
    pred x = true := by
  have d1 : (x.2.1 - a1lo).toNat < w1 := by omega
  have d2 : (x.2.2.1 - lo23).toNat < w23 := by omega
  have d3 : (x.2.2.2 - lo23).toNat < w23 := by omega
  have s1 := checkNatLt_sound h _ d1
  have s2 := checkNatLt_sound s1 _ d2
  have s3 := checkNatLt_sound s2 _ d3
  have ex :
      (a0, a1lo + ((x.2.1 - a1lo).toNat : ℤ), lo23 + ((x.2.2.1 - lo23).toNat : ℤ),
        lo23 + ((x.2.2.2 - lo23).toNat : ℤ)) = x :=
    Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
  rw [ex] at s3
  exact s3

/-- Check `pred (a0, a1, a2, a3) = true` over `{0..b-1}^4`. -/
def checkNatBox4 (b : ℕ) (pred : ℤ × ℤ × ℤ × ℤ → Bool) : Bool :=
  checkNatLt b (fun i0 =>
    checkNatLt b (fun i1 =>
      checkNatLt b (fun i2 =>
        checkNatLt b (fun i3 =>
          pred (i0, i1, i2, i3)))))

theorem checkNatBox4_sound {b : ℕ} {pred : ℤ × ℤ × ℤ × ℤ → Bool}
    (h : checkNatBox4 b pred = true) (x : ℤ × ℤ × ℤ × ℤ)
    (h0 : 0 ≤ x.1 ∧ x.1 < b)
    (h1 : 0 ≤ x.2.1 ∧ x.2.1 < b)
    (h2 : 0 ≤ x.2.2.1 ∧ x.2.2.1 < b)
    (h3 : 0 ≤ x.2.2.2 ∧ x.2.2.2 < b) :
    pred x = true := by
  have d0 : x.1.toNat < b := by omega
  have d1 : x.2.1.toNat < b := by omega
  have d2 : x.2.2.1.toNat < b := by omega
  have d3 : x.2.2.2.toNat < b := by omega
  have s0 := checkNatLt_sound h _ d0
  have s1 := checkNatLt_sound s0 _ d1
  have s2 := checkNatLt_sound s1 _ d2
  have s3 := checkNatLt_sound s2 _ d3
  have ex : ((x.1.toNat : ℤ), (x.2.1.toNat : ℤ), (x.2.2.1.toNat : ℤ), (x.2.2.2.toNat : ℤ)) = x :=
    Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
  rw [ex] at s3
  exact s3

end FiniteBoxHelpers

/-!
===============================================================================
§1. `ℤ[ζ_5]` RING, CYCLIC `ℤ/4ℤ` GALOIS GROUP, GOLDEN RELATIVE NORM & POSITIVITY
===============================================================================
-/

section Cyc5RingAndGalois

/-- Degree-`4` quintic cyclotomic ring `ℤ[ζ_5]` (`ζ_5^4 + ζ_5^3 + ζ_5^2 + ζ_5 + 1 = 0`),
represented as `a_0 + a_1 ζ_5 + a_2 ζ_5^2 + a_3 ζ_5^3`. -/
abbrev Cyc5 := ℤ × ℤ × ℤ × ℤ

def cyc5Zero : Cyc5 := (0, 0, 0, 0)
def cyc5One : Cyc5 := (1, 0, 0, 0)
def cyc5Zeta : Cyc5 := (0, 1, 0, 0)
def cyc5ZetaSq : Cyc5 := (0, 0, 1, 0)
def cyc5ZetaCu : Cyc5 := (0, 0, 0, 1)
def cyc5Zeta4 : Cyc5 := (-1, -1, -1, -1)
def cyc5Pi : Cyc5 := (1, -1, 0, 0)
def cyc5OnePlusZeta : Cyc5 := (1, 1, 0, 0)
def cyc5Phi : Cyc5 := (0, 0, -1, -1)
def cyc5UPhi : Cyc5 := (1, 0, 1, 1)

def cyc5Add (x y : Cyc5) : Cyc5 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

def cyc5Sub (x y : Cyc5) : Cyc5 :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2)

def cyc5Neg (x : Cyc5) : Cyc5 :=
  (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2)

def cyc5Scale (k : ℤ) (x : Cyc5) : Cyc5 :=
  (k * x.1, k * x.2.1, k * x.2.2.1, k * x.2.2.2)

/-- Exact multiplication in `ℤ[ζ_5]` using `ζ^6 = ζ`, `ζ^5 = 1`, `ζ^4 = -1 - ζ - ζ^2 - ζ^3`. -/
def cyc5Mul (x y : Cyc5) : Cyc5 :=
  let a0 := x.1; let a1 := x.2.1; let a2 := x.2.2.1; let a3 := x.2.2.2
  let b0 := y.1; let b1 := y.2.1; let b2 := y.2.2.1; let b3 := y.2.2.2
  let c0 := a0 * b0
  let c1 := a0 * b1 + a1 * b0
  let c2 := a0 * b2 + a1 * b1 + a2 * b0
  let c3 := a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0
  let c4 := a1 * b3 + a2 * b2 + a3 * b1
  let c5 := a2 * b3 + a3 * b2
  let c6 := a3 * b3
  (c0 + c5 - c4, c1 + c6 - c4, c2 - c4, c3 - c4)

def cyc5Pow (x : Cyc5) : ℕ → Cyc5
  | 0 => cyc5One
  | n + 1 => cyc5Mul (cyc5Pow x n) x

theorem cyc5Mul_comm (x y : Cyc5) : cyc5Mul x y = cyc5Mul y x := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩
  dsimp [cyc5Mul]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc5Mul_assoc (x y z : Cyc5) :
    cyc5Mul (cyc5Mul x y) z = cyc5Mul x (cyc5Mul y z) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩; rcases z with ⟨c0, c1, c2, c3⟩
  dsimp [cyc5Mul]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc5Mul_one_left (x : Cyc5) : cyc5Mul cyc5One x = x := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc5Mul, cyc5One]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc5Mul_one_right (x : Cyc5) : cyc5Mul x cyc5One = x := by
  rw [cyc5Mul_comm, cyc5Mul_one_left]

theorem cyc5Mul_zero_left (x : Cyc5) : cyc5Mul cyc5Zero x = cyc5Zero := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc5Mul, cyc5Zero]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc5Mul_zero_right (x : Cyc5) : cyc5Mul x cyc5Zero = cyc5Zero := by
  rw [cyc5Mul_comm, cyc5Mul_zero_left]

theorem cyc5Mul_add (x y z : Cyc5) :
    cyc5Mul x (cyc5Add y z) = cyc5Add (cyc5Mul x y) (cyc5Mul x z) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩; rcases z with ⟨c0, c1, c2, c3⟩
  dsimp [cyc5Mul, cyc5Add]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc5Add_mul (x y z : Cyc5) :
    cyc5Mul (cyc5Add x y) z = cyc5Add (cyc5Mul x z) (cyc5Mul y z) := by
  rw [cyc5Mul_comm, cyc5Mul_add, cyc5Mul_comm z x, cyc5Mul_comm z y]

theorem cyc5Mul_sub (x y z : Cyc5) :
    cyc5Mul x (cyc5Sub y z) = cyc5Sub (cyc5Mul x y) (cyc5Mul x z) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩; rcases z with ⟨c0, c1, c2, c3⟩
  dsimp [cyc5Mul, cyc5Sub]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc5Add_assoc (x y z : Cyc5) :
    cyc5Add (cyc5Add x y) z = cyc5Add x (cyc5Add y z) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩; rcases z with ⟨c0, c1, c2, c3⟩
  dsimp [cyc5Add]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc5Pow_succ' (x : Cyc5) (n : ℕ) :
    cyc5Pow x (n + 1) = cyc5Mul x (cyc5Pow x n) := by
  rw [cyc5Pow, cyc5Mul_comm]

theorem cyc5Pow_add (x : Cyc5) (m n : ℕ) :
    cyc5Pow x (m + n) = cyc5Mul (cyc5Pow x m) (cyc5Pow x n) := by
  induction n with
  | zero => simp [cyc5Pow, cyc5Mul_one_right]
  | succ n ih => rw [← Nat.add_assoc, cyc5Pow, cyc5Pow, ih, cyc5Mul_assoc]

theorem cyc5_cyclotomic_relations :
    cyc5Pow cyc5Zeta 5 = cyc5One ∧
    cyc5Add (cyc5Pow cyc5Zeta 4)
      (cyc5Add (cyc5Pow cyc5Zeta 3)
        (cyc5Add (cyc5Pow cyc5Zeta 2) (cyc5Add cyc5Zeta cyc5One))) = cyc5Zero ∧
    cyc5Mul cyc5Phi cyc5Phi = cyc5Add cyc5Phi cyc5One ∧
    cyc5Mul cyc5UPhi cyc5UPhi = cyc5Add cyc5UPhi cyc5One ∧
    cyc5Add cyc5Phi cyc5UPhi = cyc5One ∧
    cyc5Mul cyc5Phi cyc5UPhi = cyc5Neg cyc5One ∧
    cyc5OnePlusZeta = cyc5Mul (cyc5Neg cyc5ZetaCu) cyc5Phi := by
  decide

/-- Cyclic Galois group `Gal(ℚ(ζ_5)/ℚ) ≅ ℤ/4ℤ` generated by `σ_2 : ζ ↦ ζ^2`. -/
def cyc5Sigma1 (x : Cyc5) : Cyc5 := x

def cyc5Sigma2 (x : Cyc5) : Cyc5 :=
  (x.1 - x.2.2.1, x.2.2.2 - x.2.2.1, x.2.1 - x.2.2.1, -x.2.2.1)

def cyc5Sigma4 (x : Cyc5) : Cyc5 := cyc5Sigma2 (cyc5Sigma2 x)

def cyc5Sigma3 (x : Cyc5) : Cyc5 := cyc5Sigma2 (cyc5Sigma4 x)

theorem cyc5Sigma2_add (x y : Cyc5) :
    cyc5Sigma2 (cyc5Add x y) = cyc5Add (cyc5Sigma2 x) (cyc5Sigma2 y) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩
  dsimp [cyc5Sigma2, cyc5Add]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc5Sigma2_mul (x y : Cyc5) :
    cyc5Sigma2 (cyc5Mul x y) = cyc5Mul (cyc5Sigma2 x) (cyc5Sigma2 y) := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩
  dsimp [cyc5Sigma2, cyc5Mul]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

theorem cyc5Sigma4_mul (x y : Cyc5) :
    cyc5Sigma4 (cyc5Mul x y) = cyc5Mul (cyc5Sigma4 x) (cyc5Sigma4 y) := by
  rw [cyc5Sigma4, cyc5Sigma2_mul, cyc5Sigma2_mul]; rfl

theorem cyc5Sigma3_mul (x y : Cyc5) :
    cyc5Sigma3 (cyc5Mul x y) = cyc5Mul (cyc5Sigma3 x) (cyc5Sigma3 y) := by
  change cyc5Sigma2 (cyc5Sigma4 (cyc5Mul x y)) =
    cyc5Mul (cyc5Sigma2 (cyc5Sigma4 x)) (cyc5Sigma2 (cyc5Sigma4 y))
  rw [cyc5Sigma4_mul, cyc5Sigma2_mul]

/-- **Cyclic `ℤ/4ℤ` Galois Order-4 Structure**: `σ_2^4 = id`, `σ_2^2 = σ_4` (complex
conjugation `ζ ↦ ζ^4`), `σ_2^3 = σ_3`, `σ_2(u_φ) = φ`, and `σ_2^2(ζ) ≠ ζ` (strictly
non-involutive generator, contrasting the exponent-`2` Klein-four group `ℤ/2ℤ × ℤ/2ℤ` of
`ℤ[ζ_8]` and `ℤ[ζ_{12}]`). -/
theorem cyc5Sigma_cyclic_order4 (x : Cyc5) :
    ((cyc5Sigma2^[4]) x = x) ∧
    (cyc5Sigma2 (cyc5Sigma2 x) = cyc5Sigma4 x) ∧
    (cyc5Sigma2 (cyc5Sigma4 x) = cyc5Sigma3 x) ∧
    (cyc5Sigma2 (cyc5Sigma3 x) = x) ∧
    (cyc5Sigma4 (cyc5Sigma4 x) = x) ∧
    (cyc5Sigma2 cyc5Zeta = cyc5ZetaSq ∧ cyc5Sigma4 cyc5Zeta = cyc5Zeta4 ∧
      cyc5Sigma3 cyc5Zeta = cyc5ZetaCu ∧ cyc5Sigma4 cyc5Zeta ≠ cyc5Zeta ∧
      cyc5Sigma2 cyc5UPhi = cyc5Phi ∧ cyc5Sigma4 cyc5UPhi = cyc5UPhi) := by
  have hgen :
      cyc5Sigma2 cyc5Zeta = cyc5ZetaSq ∧ cyc5Sigma4 cyc5Zeta = cyc5Zeta4 ∧
      cyc5Sigma3 cyc5Zeta = cyc5ZetaCu ∧ cyc5Sigma4 cyc5Zeta ≠ cyc5Zeta ∧
      cyc5Sigma2 cyc5UPhi = cyc5Phi ∧ cyc5Sigma4 cyc5UPhi = cyc5UPhi := by decide
  refine ⟨?_, rfl, rfl, ?_, ?_, hgen⟩ <;>
    · rcases x with ⟨a0, a1, a2, a3⟩
      dsimp [cyc5Sigma4, cyc5Sigma3, cyc5Sigma2]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

/-- Intermediate golden-subfield relative norm `N_{ℤ[ζ_5]/ℤ[φ]}(x) = x * σ_4(x) = A + B u_φ`,
returned as `(A, B) : ℤ × ℤ` where `u_φ = 1 + ζ^2 + ζ^3` (`u_φ^2 = u_φ + 1`). -/
def cyc5RelGolden (x : Cyc5) : ℤ × ℤ :=
  let p := cyc5Mul x (cyc5Sigma4 x)
  (p.1 - p.2.2.1, p.2.2.1)

/-- Ring embedding `ℤ[φ] → ℤ[ζ_5]` via `(A, B) ↦ A + B u_φ` (`u_φ = 1 + ζ^2 + ζ^3`). -/
def goldenToCyc5 (A B : ℤ) : Cyc5 := (A + B, 0, B, B)

theorem cyc5Mul_sigma4_eq_goldenToCyc5 (x : Cyc5) :
    cyc5Mul x (cyc5Sigma4 x) = goldenToCyc5 (cyc5RelGolden x).1 (cyc5RelGolden x).2 := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc5RelGolden, goldenToCyc5, cyc5Mul, cyc5Sigma4, cyc5Sigma2]
  exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

theorem goldenToCyc5_hom (A1 B1 A2 B2 : ℤ) :
    goldenToCyc5 (A1 + A2) (B1 + B2) = cyc5Add (goldenToCyc5 A1 B1) (goldenToCyc5 A2 B2) ∧
    goldenToCyc5 (A1 * A2 + B1 * B2) (A1 * B2 + B1 * A2 + B1 * B2) =
      cyc5Mul (goldenToCyc5 A1 B1) (goldenToCyc5 A2 B2) ∧
    4 * (A1 ^ 2 + A1 * B1 - B1 ^ 2) = rqNorm 5 (2 * A1 + B1) B1 ∧
    (goldenToCyc5 A1 B1 = cyc5Zero ↔ A1 = 0 ∧ B1 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [goldenToCyc5, cyc5Add]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · dsimp [goldenToCyc5, cyc5Mul]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  · dsimp [rqNorm]; ring
  · dsimp [goldenToCyc5, cyc5Zero]
    refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · simp only [Prod.mk.injEq] at h
      exact ⟨by omega, h.2.2.1⟩
    · simp only [Prod.mk.injEq]
      exact ⟨by omega, trivial, h2, h2⟩

/-- Quartic field norm `N_{ℚ(ζ_5)/ℚ}(x) = A^2 + A B - B^2` on `Cyc5`. -/
def cyc5Norm (x : Cyc5) : ℤ :=
  let g := cyc5RelGolden x
  g.1 ^ 2 + g.1 * g.2 - g.2 ^ 2

/-- Positive-definite trace form `cyc5TrPos x = Tr_{ℚ(√5)/ℚ}(x * σ_4(x)) = 2 A + B`. -/
def cyc5TrPos (x : Cyc5) : ℤ :=
  let a0 := x.1; let a1 := x.2.1; let a2 := x.2.2.1; let a3 := x.2.2.2
  2 * (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) -
    (a0 * a1 + a0 * a2 + a0 * a3 + a1 * a2 + a1 * a3 + a2 * a3)

theorem cyc5TrPos_eq_two_A_add_B (x : Cyc5) :
    cyc5TrPos x = 2 * (cyc5RelGolden x).1 + (cyc5RelGolden x).2 := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc5TrPos, cyc5RelGolden, cyc5Mul, cyc5Sigma4, cyc5Sigma2]
  ring

theorem cyc5Norm_eq_rqNorm (x : Cyc5) :
    4 * cyc5Norm x = rqNorm 5 (cyc5TrPos x) (cyc5RelGolden x).2 := by
  rw [cyc5TrPos_eq_two_A_add_B]
  dsimp [cyc5Norm, rqNorm]
  ring

theorem cyc5RelGolden_mul (x y : Cyc5) :
    let gx := cyc5RelGolden x
    let gy := cyc5RelGolden y
    cyc5RelGolden (cyc5Mul x y) =
      (gx.1 * gy.1 + gx.2 * gy.2, gx.1 * gy.2 + gx.2 * gy.1 + gx.2 * gy.2) := by
  have hxy :
      cyc5Mul (cyc5Mul x y) (cyc5Sigma4 (cyc5Mul x y)) =
        cyc5Mul (cyc5Mul x (cyc5Sigma4 x)) (cyc5Mul y (cyc5Sigma4 y)) := by
    rw [cyc5Sigma4_mul]
    calc cyc5Mul (cyc5Mul x y) (cyc5Mul (cyc5Sigma4 x) (cyc5Sigma4 y))
        = cyc5Mul x (cyc5Mul y (cyc5Mul (cyc5Sigma4 x) (cyc5Sigma4 y))) := cyc5Mul_assoc _ _ _
      _ = cyc5Mul x (cyc5Mul (cyc5Sigma4 x) (cyc5Mul y (cyc5Sigma4 y))) := by
          rw [← cyc5Mul_assoc y, cyc5Mul_comm y (cyc5Sigma4 x), cyc5Mul_assoc]
      _ = cyc5Mul (cyc5Mul x (cyc5Sigma4 x)) (cyc5Mul y (cyc5Sigma4 y)) := (cyc5Mul_assoc _ _ _).symm
  rw [cyc5Mul_sigma4_eq_goldenToCyc5, cyc5Mul_sigma4_eq_goldenToCyc5,
    cyc5Mul_sigma4_eq_goldenToCyc5] at hxy
  rw [← (goldenToCyc5_hom _ _ _ _).2.1] at hxy
  dsimp [goldenToCyc5] at hxy
  simp only [Prod.mk.injEq] at hxy
  exact Prod.ext (by omega) hxy.2.2.1

theorem cyc5Norm_mul (x y : Cyc5) :
    cyc5Norm (cyc5Mul x y) = cyc5Norm x * cyc5Norm y := by
  dsimp [cyc5Norm]
  rw [cyc5RelGolden_mul]
  dsimp only
  ring

theorem cyc5Norm_pow (x : Cyc5) (n : ℕ) :
    cyc5Norm (cyc5Pow x n) = cyc5Norm x ^ n := by
  induction n with
  | zero => simp only [cyc5Pow, pow_zero]; decide
  | succ n ih => rw [cyc5Pow, cyc5Norm_mul, ih, pow_succ]

theorem cyc5Norm_eq_galois_prod (x : Cyc5) :
    cyc5Mul (cyc5Mul x (cyc5Sigma2 x)) (cyc5Mul (cyc5Sigma4 x) (cyc5Sigma3 x)) =
      (cyc5Norm x, 0, 0, 0) := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc5Norm, cyc5RelGolden, cyc5Mul, cyc5Sigma4, cyc5Sigma3, cyc5Sigma2]
  exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private noncomputable def rSqrt5 : ℝ := Real.sqrt 5
private noncomputable def rD1 : ℝ := Real.sqrt (10 + 2 * rSqrt5)
private noncomputable def rD2 : ℝ := Real.sqrt (10 - 2 * rSqrt5)

private theorem rSqrt5_sq : rSqrt5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private theorem rD1_rD2_rels :
    rD1 ^ 2 = 10 + 2 * rSqrt5 ∧ rD2 ^ 2 = 10 - 2 * rSqrt5 ∧ rD1 * rD2 = 4 * rSqrt5 := by
  have hs5 : 0 ≤ rSqrt5 := Real.sqrt_nonneg 5
  have h10_ge : 2 * rSqrt5 ≤ 10 := by nlinarith [rSqrt5_sq]
  have hd1_sq : rD1 ^ 2 = 10 + 2 * rSqrt5 := Real.sq_sqrt (by linarith)
  have hd2_sq : rD2 ^ 2 = 10 - 2 * rSqrt5 := Real.sq_sqrt (by linarith)
  have hprod_sq : (rD1 * rD2) ^ 2 = (4 * rSqrt5) ^ 2 := by
    calc (rD1 * rD2) ^ 2 = rD1 ^ 2 * rD2 ^ 2 := by ring
      _ = (10 + 2 * rSqrt5) * (10 - 2 * rSqrt5) := by rw [hd1_sq, hd2_sq]
      _ = 100 - 4 * rSqrt5 ^ 2 := by ring
      _ = 16 * 5 := by rw [rSqrt5_sq]; norm_num
      _ = 16 * rSqrt5 ^ 2 := by rw [rSqrt5_sq]
      _ = (4 * rSqrt5) ^ 2 := by ring
  have hd12_nn : 0 ≤ rD1 * rD2 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h4s_nn : 0 ≤ 4 * rSqrt5 := by linarith
  have heq : rD1 * rD2 = 4 * rSqrt5 := by nlinarith
  exact ⟨hd1_sq, hd2_sq, heq⟩

private noncomputable def emb1Sq (x : Cyc5) : ℝ :=
  let a0 := (x.1 : ℝ); let a1 := (x.2.1 : ℝ); let a2 := (x.2.2.1 : ℝ); let a3 := (x.2.2.2 : ℝ)
  ((a0 + (a1 * (rSqrt5 - 1) - (a2 + a3) * (1 + rSqrt5)) / 4) ^ 2) +
    (((a1 * rD1 + (a2 - a3) * rD2) / 4) ^ 2)

private noncomputable def emb2Sq (x : Cyc5) : ℝ :=
  let a0 := (x.1 : ℝ); let a1 := (x.2.1 : ℝ); let a2 := (x.2.2.1 : ℝ); let a3 := (x.2.2.2 : ℝ)
  ((a0 + (a1 * (-1 - rSqrt5) + (a2 + a3) * (rSqrt5 - 1)) / 4) ^ 2) +
    (((a1 * rD2 + (a3 - a2) * rD1) / 4) ^ 2)

private theorem emb1Sq_eq_rel (x : Cyc5) :
    emb1Sq x = (cyc5RelGolden x).1 + (cyc5RelGolden x).2 * ((1 - rSqrt5) / 2) := by
  obtain ⟨hd1, hd2, h12⟩ := rD1_rD2_rels
  have hs := rSqrt5_sq
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [emb1Sq, cyc5RelGolden, cyc5Mul, cyc5Sigma4, cyc5Sigma2]
  push_cast
  linear_combination
    (((a1 : ℝ) ^ 2) / 16) * hd1 + (((a2 : ℝ) - a3) ^ 2 / 16) * hd2 +
    ((a1 * (a2 - a3)) / 8) * h12 +
    (((a1 : ℝ) ^ 2 + (a2 + a3) ^ 2 - 2 * a1 * (a2 + a3)) / 16) * hs

private theorem emb2Sq_eq_rel (x : Cyc5) :
    emb2Sq x = (cyc5RelGolden x).1 + (cyc5RelGolden x).2 * ((1 + rSqrt5) / 2) := by
  obtain ⟨hd1, hd2, h12⟩ := rD1_rD2_rels
  have hs := rSqrt5_sq
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [emb2Sq, cyc5RelGolden, cyc5Mul, cyc5Sigma4, cyc5Sigma2]
  push_cast
  linear_combination
    (((a1 : ℝ) ^ 2) / 16) * hd2 + (((a3 : ℝ) - a2) ^ 2 / 16) * hd1 +
    ((a1 * (a3 - a2)) / 8) * h12 +
    (((a1 : ℝ) ^ 2 + (a2 + a3) ^ 2 - 2 * a1 * (a2 + a3)) / 16) * hs

/-- **Exact Non-Negativity of Quintic Cyclotomic Norm (`0 ≤ cyc5Norm x`)**. -/
theorem cyc5Norm_nonneg (x : Cyc5) : 0 ≤ cyc5Norm x := by
  have h1 : 0 ≤ emb1Sq x := by dsimp [emb1Sq]; positivity
  have h2 : 0 ≤ emb2Sq x := by dsimp [emb2Sq]; positivity
  have hmul : (cyc5Norm x : ℝ) = emb1Sq x * emb2Sq x := by
    rw [emb1Sq_eq_rel, emb2Sq_eq_rel]
    dsimp [cyc5Norm]
    push_cast
    have hs := rSqrt5_sq
    ring_nf
    rw [hs]
    ring
  have hr : (0 : ℝ) ≤ (cyc5Norm x : ℤ) := hmul.symm ▸ mul_nonneg h1 h2
  exact_mod_cast hr

theorem cyc5TrPos_sos (x : Cyc5) :
    2 * cyc5TrPos x =
      (x.1 - x.2.1) ^ 2 + (x.1 - x.2.2.1) ^ 2 + (x.1 - x.2.2.2) ^ 2 + x.1 ^ 2 +
      (x.2.1 - x.2.2.1) ^ 2 + (x.2.1 - x.2.2.2) ^ 2 + x.2.1 ^ 2 +
      (x.2.2.1 - x.2.2.2) ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 := by
  rcases x with ⟨a0, a1, a2, a3⟩; dsimp [cyc5TrPos]; ring

theorem cyc5TrPos_nonneg (x : Cyc5) : 0 ≤ cyc5TrPos x := by
  have h := cyc5TrPos_sos x
  nlinarith [sq_nonneg (x.1 - x.2.1), sq_nonneg (x.1 - x.2.2.1), sq_nonneg (x.1 - x.2.2.2),
    sq_nonneg x.1, sq_nonneg (x.2.1 - x.2.2.1), sq_nonneg (x.2.1 - x.2.2.2), sq_nonneg x.2.1,
    sq_nonneg (x.2.2.1 - x.2.2.2), sq_nonneg x.2.2.1, sq_nonneg x.2.2.2]

private theorem int_sq_eq_five_mul_sq_zero_aux :
    ∀ n : ℕ, ∀ A B : ℤ, A.natAbs = n → A ^ 2 = 5 * B ^ 2 → A = 0 ∧ B = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B hn hsq
    by_cases hA : A = 0
    · subst hA
      have hB : B = 0 := by nlinarith
      exact ⟨rfl, hB⟩
    · have hm5 : A ^ 2 % 5 = 0 := by omega
      have hdivA : A % 5 = 0 := by
        have hr : A % 5 = 0 ∨ A % 5 = 1 ∨ A % 5 = 2 ∨ A % 5 = 3 ∨ A % 5 = 4 := by omega
        rcases hr with h | h | h | h | h
        · exact h
        · have heq : (5 * (A / 5) + 1) ^ 2 = 5 * (5 * (A / 5) ^ 2 + 2 * (A / 5)) + 1 := by ring
          have ha : A = 5 * (A / 5) + 1 := by omega
          rw [ha, heq] at hsq; omega
        · have heq : (5 * (A / 5) + 2) ^ 2 = 5 * (5 * (A / 5) ^ 2 + 4 * (A / 5)) + 4 := by ring
          have ha : A = 5 * (A / 5) + 2 := by omega
          rw [ha, heq] at hsq; omega
        · have heq : (5 * (A / 5) + 3) ^ 2 = 5 * (5 * (A / 5) ^ 2 + 6 * (A / 5) + 1) + 4 := by ring
          have ha : A = 5 * (A / 5) + 3 := by omega
          rw [ha, heq] at hsq; omega
        · have heq : (5 * (A / 5) + 4) ^ 2 = 5 * (5 * (A / 5) ^ 2 + 8 * (A / 5) + 3) + 1 := by ring
          have ha : A = 5 * (A / 5) + 4 := by omega
          rw [ha, heq] at hsq; omega
      have hsqB : B ^ 2 = 5 * (A / 5) ^ 2 := by
        have ha : A = 5 * (A / 5) := by omega
        rw [ha] at hsq; nlinarith
      have hdivB : B % 5 = 0 := by
        have hr : B % 5 = 0 ∨ B % 5 = 1 ∨ B % 5 = 2 ∨ B % 5 = 3 ∨ B % 5 = 4 := by omega
        rcases hr with h | h | h | h | h
        · exact h
        · have heq : (5 * (B / 5) + 1) ^ 2 = 5 * (5 * (B / 5) ^ 2 + 2 * (B / 5)) + 1 := by ring
          have hb : B = 5 * (B / 5) + 1 := by omega
          rw [hb, heq] at hsqB; omega
        · have heq : (5 * (B / 5) + 2) ^ 2 = 5 * (5 * (B / 5) ^ 2 + 4 * (B / 5)) + 4 := by ring
          have hb : B = 5 * (B / 5) + 2 := by omega
          rw [hb, heq] at hsqB; omega
        · have heq : (5 * (B / 5) + 3) ^ 2 = 5 * (5 * (B / 5) ^ 2 + 6 * (B / 5) + 1) + 4 := by ring
          have hb : B = 5 * (B / 5) + 3 := by omega
          rw [hb, heq] at hsqB; omega
        · have heq : (5 * (B / 5) + 4) ^ 2 = 5 * (5 * (B / 5) ^ 2 + 8 * (B / 5) + 3) + 1 := by ring
          have hb : B = 5 * (B / 5) + 4 := by omega
          rw [hb, heq] at hsqB; omega
      have hsq2 : (A / 5) ^ 2 = 5 * (B / 5) ^ 2 := by
        have hb : B = 5 * (B / 5) := by omega
        rw [hb] at hsqB; nlinarith
      have hlt : (A / 5).natAbs < n := by omega
      have hrec := ih _ hlt (A / 5) (B / 5) rfl hsq2
      exact ⟨by omega, by omega⟩

theorem cyc5TrPos_eq_zero_iff (x : Cyc5) : cyc5TrPos x = 0 ↔ x = cyc5Zero := by
  constructor
  · intro h
    rcases x with ⟨a0, a1, a2, a3⟩
    have hs := cyc5TrPos_sos (a0, a1, a2, a3)
    rw [h] at hs
    dsimp only at hs
    have h0 : a0 = 0 := by
      nlinarith [sq_nonneg (a0 - a1), sq_nonneg (a0 - a2), sq_nonneg (a0 - a3),
        sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg a1,
        sq_nonneg (a2 - a3), sq_nonneg a2, sq_nonneg a3]
    have h1 : a1 = 0 := by
      nlinarith [sq_nonneg (a0 - a1), sq_nonneg (a0 - a2), sq_nonneg (a0 - a3),
        sq_nonneg a0, sq_nonneg (a1 - a2), sq_nonneg (a1 - a3),
        sq_nonneg (a2 - a3), sq_nonneg a2, sq_nonneg a3]
    have h2 : a2 = 0 := by
      nlinarith [sq_nonneg (a0 - a1), sq_nonneg (a0 - a2), sq_nonneg (a0 - a3),
        sq_nonneg a0, sq_nonneg (a1 - a2), sq_nonneg (a1 - a3),
        sq_nonneg a1, sq_nonneg (a2 - a3), sq_nonneg a3]
    have h3 : a3 = 0 := by
      nlinarith [sq_nonneg (a0 - a1), sq_nonneg (a0 - a2), sq_nonneg (a0 - a3),
        sq_nonneg a0, sq_nonneg (a1 - a2), sq_nonneg (a1 - a3),
        sq_nonneg a1, sq_nonneg (a2 - a3), sq_nonneg a2]
    subst h0; subst h1; subst h2; subst h3; rfl
  · rintro rfl; decide

theorem cyc5Norm_eq_zero_iff (x : Cyc5) : cyc5Norm x = 0 ↔ x = cyc5Zero := by
  constructor
  · intro h
    have hr := cyc5Norm_eq_rqNorm x
    rw [h] at hr
    dsimp [rqNorm] at hr
    have htr0 : cyc5TrPos x = 0 := (int_sq_eq_five_mul_sq_zero_aux _ _ _ rfl (by linarith)).1
    exact (cyc5TrPos_eq_zero_iff x).mp htr0
  · rintro rfl; decide

theorem cyc5Mul_left_cancel {x y z : Cyc5} (hx : x ≠ cyc5Zero)
    (h : cyc5Mul x y = cyc5Mul x z) : y = z := by
  have hsub : cyc5Mul x (cyc5Sub y z) = cyc5Zero := by
    rw [cyc5Mul_sub, h]
    rcases cyc5Mul x z with ⟨u0, u1, u2, u3⟩
    dsimp [cyc5Sub, cyc5Zero]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have hn := congrArg cyc5Norm hsub
  rw [cyc5Norm_mul, show cyc5Norm cyc5Zero = 0 by decide] at hn
  have hxn : cyc5Norm x ≠ 0 := fun h0 => hx ((cyc5Norm_eq_zero_iff x).mp h0)
  have hyn : cyc5Norm (cyc5Sub y z) = 0 := (mul_eq_zero.mp hn).resolve_left hxn
  have hyz := (cyc5Norm_eq_zero_iff _).mp hyn
  rcases y with ⟨y0, y1, y2, y3⟩; rcases z with ⟨z0, z1, z2, z3⟩
  dsimp [cyc5Sub, cyc5Zero] at hyz
  simp only [Prod.mk.injEq] at hyz ⊢
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Sharp coordinate bound `5 a_i^2 ≤ 4 * cyc5TrPos x` (`a_i^2 ≤ 4/5 * tr`). -/
theorem cyc5TrPos_coord_bounds (x : Cyc5) :
    5 * x.1 ^ 2 ≤ 4 * cyc5TrPos x ∧
    5 * x.2.1 ^ 2 ≤ 4 * cyc5TrPos x ∧
    5 * x.2.2.1 ^ 2 ≤ 4 * cyc5TrPos x ∧
    5 * x.2.2.2 ^ 2 ≤ 4 * cyc5TrPos x := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc5TrPos]
  have h0 : 3 * (4 * (2 * (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) -
      (a0 * a1 + a0 * a2 + a0 * a3 + a1 * a2 + a1 * a3 + a2 * a3)) - 5 * a0 ^ 2) =
      (3 * a0 - 2 * (a1 + a2 + a3)) ^ 2 + 10 * ((a1 - a2) ^ 2 + (a1 - a3) ^ 2 + (a2 - a3) ^ 2) := by ring
  have h1 : 3 * (4 * (2 * (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) -
      (a0 * a1 + a0 * a2 + a0 * a3 + a1 * a2 + a1 * a3 + a2 * a3)) - 5 * a1 ^ 2) =
      (3 * a1 - 2 * (a0 + a2 + a3)) ^ 2 + 10 * ((a0 - a2) ^ 2 + (a0 - a3) ^ 2 + (a2 - a3) ^ 2) := by ring
  have h2 : 3 * (4 * (2 * (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) -
      (a0 * a1 + a0 * a2 + a0 * a3 + a1 * a2 + a1 * a3 + a2 * a3)) - 5 * a2 ^ 2) =
      (3 * a2 - 2 * (a0 + a1 + a3)) ^ 2 + 10 * ((a0 - a1) ^ 2 + (a0 - a3) ^ 2 + (a1 - a3) ^ 2) := by ring
  have h3 : 3 * (4 * (2 * (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) -
      (a0 * a1 + a0 * a2 + a0 * a3 + a1 * a2 + a1 * a3 + a2 * a3)) - 5 * a3 ^ 2) =
      (3 * a3 - 2 * (a0 + a1 + a2)) ^ 2 + 10 * ((a0 - a1) ^ 2 + (a0 - a2) ^ 2 + (a1 - a2) ^ 2) := by ring
  refine ⟨by nlinarith [sq_nonneg (3 * a0 - 2 * (a1 + a2 + a3)), sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a2 - a3)],
    by nlinarith [sq_nonneg (3 * a1 - 2 * (a0 + a2 + a3)), sq_nonneg (a0 - a2), sq_nonneg (a0 - a3), sq_nonneg (a2 - a3)],
    by nlinarith [sq_nonneg (3 * a2 - 2 * (a0 + a1 + a3)), sq_nonneg (a0 - a1), sq_nonneg (a0 - a3), sq_nonneg (a1 - a3)],
    by nlinarith [sq_nonneg (3 * a3 - 2 * (a0 + a1 + a2)), sq_nonneg (a0 - a1), sq_nonneg (a0 - a2), sq_nonneg (a1 - a2)]⟩

/-- Tight `a0`-slice bound for `(a1, a2, a3)` inside `cyc5TrPos x ≤ 98`. -/
theorem cyc5TrPos_tight_slice {x : Cyc5} (h : cyc5TrPos x ≤ 98) :
    5 * (2 * x.2.1 - x.1) ^ 2 + 15 * x.1 ^ 2 ≤ 1176 ∧
    5 * (2 * x.2.2.1 - x.1) ^ 2 + 15 * x.1 ^ 2 ≤ 1176 ∧
    5 * (2 * x.2.2.2 - x.1) ^ 2 + 15 * x.1 ^ 2 ≤ 1176 := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc5TrPos] at h ⊢
  have s1 : 12 * (2 * (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) -
      (a0 * a1 + a0 * a2 + a0 * a3 + a1 * a2 + a1 * a3 + a2 * a3)) =
      5 * (2 * a1 - a0) ^ 2 + 15 * a0 ^ 2 + (3 * (a2 + a3) - 2 * (a0 + a1)) ^ 2 + 15 * (a2 - a3) ^ 2 := by ring
  have s2 : 12 * (2 * (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) -
      (a0 * a1 + a0 * a2 + a0 * a3 + a1 * a2 + a1 * a3 + a2 * a3)) =
      5 * (2 * a2 - a0) ^ 2 + 15 * a0 ^ 2 + (3 * (a1 + a3) - 2 * (a0 + a2)) ^ 2 + 15 * (a1 - a3) ^ 2 := by ring
  have s3 : 12 * (2 * (a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3) -
      (a0 * a1 + a0 * a2 + a0 * a3 + a1 * a2 + a1 * a3 + a2 * a3)) =
      5 * (2 * a3 - a0) ^ 2 + 15 * a0 ^ 2 + (3 * (a1 + a2) - 2 * (a0 + a3)) ^ 2 + 15 * (a1 - a2) ^ 2 := by ring
  refine ⟨by nlinarith [sq_nonneg (3 * (a2 + a3) - 2 * (a0 + a1)), sq_nonneg (a2 - a3)],
    by nlinarith [sq_nonneg (3 * (a1 + a3) - 2 * (a0 + a2)), sq_nonneg (a1 - a3)],
    by nlinarith [sq_nonneg (3 * (a1 + a2) - 2 * (a0 + a3)), sq_nonneg (a1 - a2)]⟩

/-- Associated bilinear form `cyc5Dot` for `cyc5TrPos` and its 5-line discriminant Cauchy–Schwarz. -/
def cyc5Dot (x y : Cyc5) : ℤ :=
  let a0 := x.1; let a1 := x.2.1; let a2 := x.2.2.1; let a3 := x.2.2.2
  let b0 := y.1; let b1 := y.2.1; let b2 := y.2.2.1; let b3 := y.2.2.2
  2 * (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) -
    ((a0 * b1 + a1 * b0 + a0 * b2 + a2 * b0 + a0 * b3 + a3 * b0 +
      a1 * b2 + a2 * b1 + a1 * b3 + a3 * b1 + a2 * b3 + a3 * b2) / 2)

-- Exact denominator-free bilinear form (equal to `2 * cyc5Dot` mathematically, avoiding `/ 2`)
def cyc5Bilin2 (x y : Cyc5) : ℤ :=
  let a0 := x.1; let a1 := x.2.1; let a2 := x.2.2.1; let a3 := x.2.2.2
  let b0 := y.1; let b1 := y.2.1; let b2 := y.2.2.1; let b3 := y.2.2.2
  4 * (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) -
    (a0 * b1 + a1 * b0 + a0 * b2 + a2 * b0 + a0 * b3 + a3 * b0 +
      a1 * b2 + a2 * b1 + a1 * b3 + a3 * b1 + a2 * b3 + a3 * b2)

theorem cyc5TrPos_add (x y : Cyc5) :
    cyc5TrPos (cyc5Add x y) = cyc5TrPos x + cyc5Bilin2 x y + cyc5TrPos y := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩
  dsimp [cyc5TrPos, cyc5Add, cyc5Bilin2]; ring

theorem cyc5Bilin2_symm (x y : Cyc5) : cyc5Bilin2 x y = cyc5Bilin2 y x := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩
  dsimp [cyc5Bilin2]; ring

theorem cyc5TrPos_scale (c : ℤ) (x : Cyc5) :
    cyc5TrPos (cyc5Scale c x) = c ^ 2 * cyc5TrPos x := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc5TrPos, cyc5Scale]; ring

theorem cyc5Bilin2_scale_left (c : ℤ) (x y : Cyc5) :
    cyc5Bilin2 (cyc5Scale c x) y = c * cyc5Bilin2 x y := by
  rcases x with ⟨a0, a1, a2, a3⟩; rcases y with ⟨b0, b1, b2, b3⟩
  dsimp [cyc5Bilin2, cyc5Scale]; ring

theorem cyc5Bilin2_scale_right (c : ℤ) (x y : Cyc5) :
    cyc5Bilin2 x (cyc5Scale c y) = c * cyc5Bilin2 x y := by
  rw [cyc5Bilin2_symm, cyc5Bilin2_scale_left, cyc5Bilin2_symm]

theorem cyc5Bilin2_sq_le (x y : Cyc5) :
    cyc5Bilin2 x y ^ 2 ≤ 4 * cyc5TrPos x * cyc5TrPos y := by
  by_cases hy0 : cyc5TrPos y = 0
  · have hyz := (cyc5TrPos_eq_zero_iff y).mp hy0
    subst hyz
    have hb0 : cyc5Bilin2 x cyc5Zero = 0 := by
      rcases x with ⟨a0, a1, a2, a3⟩; dsimp [cyc5Bilin2, cyc5Zero]; ring
    rw [hb0, hy0]; norm_num
  · have hy_pos : 0 < cyc5TrPos y :=
      lt_of_le_of_ne (cyc5TrPos_nonneg y) (Ne.symm hy0)
    have hnn := cyc5TrPos_nonneg
      (cyc5Add (cyc5Scale (2 * cyc5TrPos y) x) (cyc5Scale (-cyc5Bilin2 x y) y))
    rw [cyc5TrPos_add, cyc5TrPos_scale, cyc5TrPos_scale,
      cyc5Bilin2_scale_left, cyc5Bilin2_scale_right] at hnn
    have hfact :
        (2 * cyc5TrPos y) ^ 2 * cyc5TrPos x +
          (2 * cyc5TrPos y) * (-cyc5Bilin2 x y * cyc5Bilin2 x y) +
          (-cyc5Bilin2 x y) ^ 2 * cyc5TrPos y =
        cyc5TrPos y * (4 * cyc5TrPos x * cyc5TrPos y - cyc5Bilin2 x y ^ 2) := by ring
    rw [hfact] at hnn
    nlinarith

/-- Generic Cauchy–Schwarz descent step shared across `mod π_5`, `mod 2`, and `mod 3`. -/
theorem cyc5TrPos_drop_of_bounds {q y s x : Cyc5}
    {d_num d_den m_num m_den R : ℤ}
    (hq : d_den * cyc5TrPos q ≤ d_num * cyc5TrPos (cyc5Add y s))
    (hm : m_den * cyc5TrPos y ≤ m_num * cyc5TrPos x)
    (hs : cyc5TrPos s ≤ R)
    (hd_pos : 0 < d_den) (hd_nn : 0 ≤ d_num)
    (hm_pos : 0 < m_den) (hm_nn : 0 ≤ m_num)
    (_hr_nn : 0 ≤ R) (hx_nn : 0 ≤ cyc5TrPos x)
    (hnonneg : d_num * m_den * R ≤ (d_den * m_den - d_num * m_num) * cyc5TrPos x)
    (hquad : 4 * d_num ^ 2 * m_num * m_den * R * cyc5TrPos x <
      ((d_den * m_den - d_num * m_num) * cyc5TrPos x - d_num * m_den * R) ^ 2) :
    cyc5TrPos q < cyc5TrPos x := by
  have hcs : cyc5Bilin2 y s ^ 2 ≤ 4 * cyc5TrPos y * cyc5TrPos s := cyc5Bilin2_sq_le y s
  have hy_nn := cyc5TrPos_nonneg y
  have hs_nn := cyc5TrPos_nonneg s
  have hcs_m : (m_den * cyc5Bilin2 y s) ^ 2 ≤ 4 * m_num * m_den * R * cyc5TrPos x := by
    have h1 : (m_den * cyc5Bilin2 y s) ^ 2 = m_den ^ 2 * cyc5Bilin2 y s ^ 2 := by ring
    have h2 : m_den ^ 2 * cyc5Bilin2 y s ^ 2 ≤ 4 * (m_den * cyc5TrPos y) * (m_den * cyc5TrPos s) := by
      nlinarith [sq_nonneg m_den]
    have h3 : (m_den * cyc5TrPos y) * (m_den * cyc5TrPos s) ≤ (m_num * cyc5TrPos x) * (m_den * R) := by
      exact mul_le_mul hm (by nlinarith) (by positivity) (by positivity)
    nlinarith
  have hadd := cyc5TrPos_add y s
  have hupper : d_num * m_den * cyc5TrPos (cyc5Add y s) ≤
      d_num * m_num * cyc5TrPos x + d_num * (m_den * cyc5Bilin2 y s) + d_num * m_den * R := by
    rw [hadd]
    nlinarith [mul_le_mul_of_nonneg_left hm hd_nn, mul_le_mul_of_nonneg_left hs (mul_nonneg hd_nn (le_of_lt hm_pos))]
  have hlin : d_num * (m_den * cyc5Bilin2 y s) <
      (d_den * m_den - d_num * m_num) * cyc5TrPos x - d_num * m_den * R := by
    have hsq : (d_num * (m_den * cyc5Bilin2 y s)) ^ 2 <
        ((d_den * m_den - d_num * m_num) * cyc5TrPos x - d_num * m_den * R) ^ 2 := by
      have h1 : (d_num * (m_den * cyc5Bilin2 y s)) ^ 2 = d_num ^ 2 * (m_den * cyc5Bilin2 y s) ^ 2 := by ring
      nlinarith [sq_nonneg d_num]
    nlinarith
  have hmul_den : d_den * m_den * cyc5TrPos q < d_den * m_den * cyc5TrPos x := by
    have hq_m : d_den * m_den * cyc5TrPos q ≤ d_num * m_den * cyc5TrPos (cyc5Add y s) := by
      have := mul_le_mul_of_nonneg_left hq (le_of_lt hm_pos)
      linarith
    linarith
  exact lt_of_mul_lt_mul_left hmul_den (le_of_lt (mul_pos hd_pos hm_pos))

end Cyc5RingAndGalois

/-!
===============================================================================
§2. INERT `(2)` (`𝔽_{16}`), INERT `(3)` (`𝔽_{81}`), TOTALLY RAMIFIED `(5) = π_5^4`,
    AND CIRCULAR UNIT `1 + ζ_5` LUCAS HEIGHT EXPLOSION
===============================================================================
-/

section InertnessAndRamification

def cyc5Dvd (d x : Cyc5) : Prop := ∃ q : Cyc5, cyc5Mul d q = x

theorem cyc5TrPos_mul_torsion (x : Cyc5) :
    cyc5TrPos (cyc5Neg x) = cyc5TrPos x ∧
    cyc5TrPos (cyc5Mul cyc5Zeta x) = cyc5TrPos x := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc5TrPos, cyc5Neg, cyc5Mul, cyc5Zeta]
  exact ⟨by ring, by ring⟩

theorem cyc5RelGolden_bound_B (x : Cyc5) :
    20 * |(cyc5RelGolden x).2| ≤ 9 * cyc5TrPos x := by
  have hnn := cyc5Norm_nonneg x
  have hr := cyc5Norm_eq_rqNorm x
  have htr := cyc5TrPos_nonneg x
  dsimp [rqNorm] at hr
  have h5b : 5 * (cyc5RelGolden x).2 ^ 2 ≤ cyc5TrPos x ^ 2 := by linarith
  rcases abs_cases (cyc5RelGolden x).2 with ⟨hpos, _⟩ | ⟨hneg, _⟩ <;> nlinarith

theorem cyc5TrPos_mul_pi_bound (x : Cyc5) :
    8 * cyc5TrPos (cyc5Mul cyc5Pi x) ≤ 29 * cyc5TrPos x := by
  have htr_pi : cyc5TrPos (cyc5Mul cyc5Pi x) =
      5 * (cyc5RelGolden x).1 + 5 * (cyc5RelGolden x).2 := by
    rw [cyc5TrPos_eq_two_A_add_B, cyc5RelGolden_mul]
    have hgp : cyc5RelGolden cyc5Pi = (2, 1) := by decide
    rw [hgp]; ring
  have htr_x := cyc5TrPos_eq_two_A_add_B x
  have hB := cyc5RelGolden_bound_B x
  rcases abs_cases (cyc5RelGolden x).2 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

theorem cyc5TrPos_mul_onePlusZeta_and_phi_bound (x : Cyc5) :
    4 * cyc5TrPos (cyc5Mul cyc5OnePlusZeta x) ≤ 11 * cyc5TrPos x ∧
    4 * cyc5TrPos (cyc5Mul cyc5Phi x) ≤ 11 * cyc5TrPos x := by
  have h1z : cyc5TrPos (cyc5Mul cyc5OnePlusZeta x) =
      3 * (cyc5RelGolden x).1 - (cyc5RelGolden x).2 := by
    rw [cyc5TrPos_eq_two_A_add_B, cyc5RelGolden_mul]
    have hg : cyc5RelGolden cyc5OnePlusZeta = (2, -1) := by decide
    rw [hg]; ring
  have hphi : cyc5TrPos (cyc5Mul cyc5Phi x) =
      3 * (cyc5RelGolden x).1 - (cyc5RelGolden x).2 := by
    rw [cyc5TrPos_eq_two_A_add_B, cyc5RelGolden_mul]
    have hg : cyc5RelGolden cyc5Phi = (2, -1) := by decide
    rw [hg]; ring
  have htr_x := cyc5TrPos_eq_two_A_add_B x
  have hB := cyc5RelGolden_bound_B x
  rcases abs_cases (cyc5RelGolden x).2 with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by omega, by omega⟩

theorem cyc5TrPos_mul_two_and_three (x : Cyc5) :
    cyc5TrPos (cyc5Mul (2, 0, 0, 0) x) = 4 * cyc5TrPos x ∧
    cyc5TrPos (cyc5Mul (3, 0, 0, 0) x) = 9 * cyc5TrPos x := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc5TrPos, cyc5Mul]
  exact ⟨by ring, by ring⟩

private theorem cyc5Sigma4_add_scale (r q : Cyc5) (m : ℤ) :
    cyc5Sigma4 (cyc5Add r (cyc5Scale m q)) =
      cyc5Add (cyc5Sigma4 r) (cyc5Scale m (cyc5Sigma4 q)) := by
  rcases r with ⟨r0, r1, r2, r3⟩; rcases q with ⟨q0, q1, q2, q3⟩
  dsimp [cyc5Sigma4, cyc5Sigma2, cyc5Add, cyc5Scale]
  exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private theorem cyc5Mul_add_scale (r r' q q' : Cyc5) (m : ℤ) :
    cyc5Mul (cyc5Add r (cyc5Scale m q)) (cyc5Add r' (cyc5Scale m q')) =
      cyc5Add (cyc5Mul r r') (cyc5Scale m
        (cyc5Add (cyc5Mul q r') (cyc5Add (cyc5Mul r q') (cyc5Scale m (cyc5Mul q q'))))) := by
  rcases r with ⟨r0, r1, r2, r3⟩; rcases r' with ⟨s0, s1, s2, s3⟩
  rcases q with ⟨q0, q1, q2, q3⟩; rcases q' with ⟨p0, p1, p2, p3⟩
  dsimp [cyc5Mul, cyc5Add, cyc5Scale]
  exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private theorem cyc5Norm_add_scale (r q : Cyc5) (m : ℤ) :
    ∃ k : ℤ, cyc5Norm (cyc5Add r (cyc5Scale m q)) = cyc5Norm r + m * k := by
  have hm := cyc5Mul_add_scale r (cyc5Sigma4 r) q (cyc5Sigma4 q) m
  rw [← cyc5Sigma4_add_scale] at hm
  set w := cyc5Add (cyc5Mul q (cyc5Sigma4 r))
    (cyc5Add (cyc5Mul r (cyc5Sigma4 q)) (cyc5Scale m (cyc5Mul q (cyc5Sigma4 q))))
  have hg1 : (cyc5RelGolden (cyc5Add r (cyc5Scale m q))).1 =
      (cyc5RelGolden r).1 + m * (w.1 - w.2.2.1) := by
    dsimp [cyc5RelGolden]; rw [hm]; dsimp [cyc5Add, cyc5Scale]; ring
  have hg2 : (cyc5RelGolden (cyc5Add r (cyc5Scale m q))).2 =
      (cyc5RelGolden r).2 + m * w.2.2.1 := by
    dsimp [cyc5RelGolden]; rw [hm]; dsimp [cyc5Add, cyc5Scale]
  refine ⟨2 * (cyc5RelGolden r).1 * (w.1 - w.2.2.1) + m * (w.1 - w.2.2.1) ^ 2 +
      (cyc5RelGolden r).1 * w.2.2.1 + (cyc5RelGolden r).2 * (w.1 - w.2.2.1) +
      m * (w.1 - w.2.2.1) * w.2.2.1 - 2 * (cyc5RelGolden r).2 * w.2.2.1 - m * w.2.2.1 ^ 2, ?_⟩
  dsimp [cyc5Norm]; rw [hg1, hg2]; ring

private theorem cyc5Norm_emod2 (x : Cyc5) :
    cyc5Norm x % 2 = cyc5Norm (x.1 % 2, x.2.1 % 2, x.2.2.1 % 2, x.2.2.2 % 2) % 2 := by
  let r : Cyc5 := (x.1 % 2, x.2.1 % 2, x.2.2.1 % 2, x.2.2.2 % 2)
  let q : Cyc5 := (x.1 / 2, x.2.1 / 2, x.2.2.1 / 2, x.2.2.2 / 2)
  have hx : x = cyc5Add r (cyc5Scale 2 q) := by
    dsimp [r, q, cyc5Add, cyc5Scale]
    exact Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
  obtain ⟨k, hk⟩ := cyc5Norm_add_scale r q 2
  conv_lhs => rw [hx, hk]
  dsimp only [r]
  omega

private theorem cyc5Norm_emod3 (x : Cyc5) :
    cyc5Norm x % 3 = cyc5Norm (x.1 % 3, x.2.1 % 3, x.2.2.1 % 3, x.2.2.2 % 3) % 3 := by
  let r : Cyc5 := (x.1 % 3, x.2.1 % 3, x.2.2.1 % 3, x.2.2.2 % 3)
  let q : Cyc5 := (x.1 / 3, x.2.1 / 3, x.2.2.1 / 3, x.2.2.2 / 3)
  have hx : x = cyc5Add r (cyc5Scale 3 q) := by
    dsimp [r, q, cyc5Add, cyc5Scale]
    exact Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
  obtain ⟨k, hk⟩ := cyc5Norm_add_scale r q 3
  conv_lhs => rw [hx, hk]
  dsimp only [r]
  omega

private theorem checkNatBox4_cyc5_two_inert_bool :
    checkNatBox4 2 (fun r => decide (cyc5Norm r % 2 = 0) == decide (r = cyc5Zero)) = true := by
  decide

def existsNatBox4 (b : ℕ) (pred : Cyc5 → Bool) : Bool :=
  !(checkNatBox4 b (fun y => !(pred y)))

private theorem existsNatBox4_sound {b : ℕ} {pred : Cyc5 → Bool}
    (h : existsNatBox4 b pred = true) :
    ∃ y : Cyc5, (0 ≤ y.1 ∧ y.1 < b) ∧ (0 ≤ y.2.1 ∧ y.2.1 < b) ∧
      (0 ≤ y.2.2.1 ∧ y.2.2.1 < b) ∧ (0 ≤ y.2.2.2 ∧ y.2.2.2 < b) ∧ pred y = true := by
  by_contra hno
  have hall : checkNatBox4 b (fun y => !(pred y)) = true := by
    by_contra hnot
    have hnb : checkNatBox4 b (fun y => !(pred y)) = false := Bool.eq_false_iff.mpr hnot
    -- Unfold recursive checker directly via contrapositive over Nat grid
    clear h
    revert hnb
    suffices ∀ m0 m1 m2 m3 : ℕ,
        (∀ y : Cyc5, (0 ≤ y.1 ∧ y.1 < m0) → (0 ≤ y.2.1 ∧ y.2.1 < m1) →
          (0 ≤ y.2.2.1 ∧ y.2.2.1 < m2) → (0 ≤ y.2.2.2 ∧ y.2.2.2 < m3) → !(pred y) = true) →
        checkNatLt m0 (fun i0 => checkNatLt m1 (fun i1 => checkNatLt m2 (fun i2 =>
          checkNatLt m3 (fun i3 => !(pred (i0, i1, i2, i3)))))) = true by
      intro hnb
      have ht := this b b b b (fun y h0 h1 h2 h3 => by
        by_contra hpf
        have hpt : pred y = true := by cases hp : pred y <;> simp_all
        exact hno ⟨y, h0, h1, h2, h3, hpt⟩)
      dsimp [checkNatBox4] at hnb
      exact absurd ht (by rw [hnb]; decide)
    intro m0 m1 m2 m3 hcond
    have haux : ∀ (n : ℕ) (g : ℕ → Bool), (∀ k < n, g k = true) → checkNatLt n g = true := by
      intro n g hg
      induction n with
      | zero => rfl
      | succ n ih =>
        dsimp [checkNatLt]
        rw [Bool.and_eq_true]
        exact ⟨hg n (Nat.lt_succ_self n), ih (fun k hk => hg k (Nat.lt_succ_of_lt hk))⟩
    refine haux m0 _ fun i0 hi0 => haux m1 _ fun i1 hi1 =>
      haux m2 _ fun i2 hi2 => haux m3 _ fun i3 hi3 => ?_
    have hc := hcond ((i0 : ℤ), (i1 : ℤ), (i2 : ℤ), (i3 : ℤ))
      ⟨by dsimp only; omega, by dsimp only; omega⟩
      ⟨by dsimp only; omega, by dsimp only; omega⟩
      ⟨by dsimp only; omega, by dsimp only; omega⟩
      ⟨by dsimp only; omega, by dsimp only; omega⟩
    exact hc
  dsimp [existsNatBox4] at h
  rw [hall] at h
  contradiction

private theorem checkNatBox4_f16_invertible_bool :
    checkNatBox4 2 (fun x =>
      if x = cyc5Zero then true
      else existsNatBox4 2 (fun y =>
        let p := cyc5Mul x y
        decide (p.1 % 2 = 1 ∧ p.2.1 % 2 = 0 ∧ p.2.2.1 % 2 = 0 ∧ p.2.2.2 % 2 = 0))) = true := by
  decide

private theorem checkNatBox4_cyc5_three_inert_bool :
    checkNatBox4 3 (fun r => decide (cyc5Norm r % 3 = 0) == decide (r = cyc5Zero)) = true := by
  decide

private theorem cyc5_f81_invertible_i0 :
    checkNatBox4 3 (fun x =>
      if x = cyc5Zero then true
      else existsNatBox4 3 (fun y =>
        let p := cyc5Mul x y
        decide (p.1 % 3 = 1 ∧ p.2.1 % 3 = 0 ∧ p.2.2.1 % 3 = 0 ∧ p.2.2.2 % 3 = 0))) = true := by
  decide

/-- **`(2)` Is Inert in `ℤ[ζ_5]` (`ℤ[ζ_5]/(2) ≅ 𝔽_{16}`)**:
`2 ∣ N(x) ↔ 16 ∣ N(x) ↔ (2,0,0,0) ∣ x`, and ALL `15` nonzero `{0, 1}^4` residue classes have odd
norm and explicit multiplicative inverses modulo `(2)`. -/
theorem cyc5_two_inert :
    (∀ x : Cyc5, (2 ∣ cyc5Norm x ↔ 16 ∣ cyc5Norm x) ∧
      (2 ∣ cyc5Norm x ↔ cyc5Dvd (2, 0, 0, 0) x)) ∧
    (∀ r : Cyc5, (0 ≤ r.1 ∧ r.1 < 2) → (0 ≤ r.2.1 ∧ r.2.1 < 2) →
      (0 ≤ r.2.2.1 ∧ r.2.2.1 < 2) → (0 ≤ r.2.2.2 ∧ r.2.2.2 < 2) →
      r ≠ cyc5Zero →
      cyc5Norm r % 2 = 1 ∧ ∃ y : Cyc5,
        (0 ≤ y.1 ∧ y.1 < 2) ∧ (0 ≤ y.2.1 ∧ y.2.1 < 2) ∧
        (0 ≤ y.2.2.1 ∧ y.2.2.1 < 2) ∧ (0 ≤ y.2.2.2 ∧ y.2.2.2 < 2) ∧
        (cyc5Mul r y).1 % 2 = 1 ∧ (cyc5Mul r y).2.1 % 2 = 0 ∧
        (cyc5Mul r y).2.2.1 % 2 = 0 ∧ (cyc5Mul r y).2.2.2 % 2 = 0) := by
  have hdiv : ∀ x : Cyc5, 2 ∣ cyc5Norm x ↔ cyc5Dvd (2, 0, 0, 0) x := by
    intro x
    let r : Cyc5 := (x.1 % 2, x.2.1 % 2, x.2.2.1 % 2, x.2.2.2 % 2)
    have hr0 : 0 ≤ r.1 ∧ r.1 < 2 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hr1 : 0 ≤ r.2.1 ∧ r.2.1 < 2 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hr2 : 0 ≤ r.2.2.1 ∧ r.2.2.1 < 2 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hr3 : 0 ≤ r.2.2.2 ∧ r.2.2.2 < 2 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hb := checkNatBox4_sound checkNatBox4_cyc5_two_inert_bool r hr0 hr1 hr2 hr3
    have hem := cyc5Norm_emod2 x
    constructor
    · rintro ⟨k, hk⟩
      change cyc5Norm x % 2 = cyc5Norm r % 2 at hem
      have hmod0 : cyc5Norm r % 2 = 0 := by omega
      have hdeq : decide (cyc5Norm r % 2 = 0) = true := decide_eq_true hmod0
      rw [hdeq] at hb
      have hrzero : r = cyc5Zero := by simpa using hb
      refine ⟨(x.1 / 2, x.2.1 / 2, x.2.2.1 / 2, x.2.2.2 / 2), ?_⟩
      dsimp [r, cyc5Zero] at hrzero
      simp only [Prod.mk.injEq] at hrzero
      dsimp [cyc5Mul]
      simp only [zero_mul, add_zero, sub_zero]
      exact Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
    · rintro ⟨q, hq⟩
      have hn : cyc5Norm x = 16 * cyc5Norm q := by
        rw [← hq, cyc5Norm_mul, show cyc5Norm (2, 0, 0, 0) = 16 by decide]
      exact ⟨8 * cyc5Norm q, by omega⟩
  refine ⟨fun x => ⟨?_, hdiv x⟩, ?_⟩
  · constructor
    · intro h
      obtain ⟨q, hq⟩ := (hdiv x).mp h
      rw [← hq, cyc5Norm_mul, show cyc5Norm (2, 0, 0, 0) = 16 by decide]
      exact ⟨cyc5Norm q, rfl⟩
    · rintro ⟨k, hk⟩; exact ⟨8 * k, by omega⟩
  · intro r h0 h1 h2 h3 hne
    have hb := checkNatBox4_sound checkNatBox4_cyc5_two_inert_bool r h0 h1 h2 h3
    have hneq : decide (r = cyc5Zero) = false := decide_eq_false hne
    have hn0 : cyc5Norm r % 2 ≠ 0 := by
      intro hz
      rw [decide_eq_true hz, hneq] at hb
      contradiction
    have hnorm1 : cyc5Norm r % 2 = 1 := by omega
    have hinv_b := checkNatBox4_sound checkNatBox4_f16_invertible_bool r h0 h1 h2 h3
    have hinv_e : existsNatBox4 2 (fun y =>
        let p := cyc5Mul r y
        decide (p.1 % 2 = 1 ∧ p.2.1 % 2 = 0 ∧ p.2.2.1 % 2 = 0 ∧ p.2.2.2 % 2 = 0)) = true := by
      simpa [hne] using hinv_b
    obtain ⟨y, y0, y1, y2, y3, hp⟩ := existsNatBox4_sound hinv_e
    have hp' : (cyc5Mul r y).1 % 2 = 1 ∧ (cyc5Mul r y).2.1 % 2 = 0 ∧
        (cyc5Mul r y).2.2.1 % 2 = 0 ∧ (cyc5Mul r y).2.2.2 % 2 = 0 := by
      simpa [decide_eq_true_eq] using hp
    exact ⟨hnorm1, y, y0, y1, y2, y3, hp'⟩

/-- **`(3)` Is Inert in `ℤ[ζ_5]` (`ℤ[ζ_5]/(3) ≅ 𝔽_{81}`)**:
`3 ∣ N(x) ↔ 81 ∣ N(x) ↔ (3,0,0,0) ∣ x`, and ALL `80` nonzero `{0, 1, 2}^4` residue classes have
nonzero norm mod `3` and explicit multiplicative inverses modulo `(3)`. -/
theorem cyc5_three_inert :
    (∀ x : Cyc5, (3 ∣ cyc5Norm x ↔ 81 ∣ cyc5Norm x) ∧
      (3 ∣ cyc5Norm x ↔ cyc5Dvd (3, 0, 0, 0) x)) ∧
    (∀ r : Cyc5, (0 ≤ r.1 ∧ r.1 < 3) → (0 ≤ r.2.1 ∧ r.2.1 < 3) →
      (0 ≤ r.2.2.1 ∧ r.2.2.1 < 3) → (0 ≤ r.2.2.2 ∧ r.2.2.2 < 3) →
      r ≠ cyc5Zero →
      cyc5Norm r % 3 ≠ 0 ∧ ∃ y : Cyc5,
        (0 ≤ y.1 ∧ y.1 < 3) ∧ (0 ≤ y.2.1 ∧ y.2.1 < 3) ∧
        (0 ≤ y.2.2.1 ∧ y.2.2.1 < 3) ∧ (0 ≤ y.2.2.2 ∧ y.2.2.2 < 3) ∧
        (cyc5Mul r y).1 % 3 = 1 ∧ (cyc5Mul r y).2.1 % 3 = 0 ∧
        (cyc5Mul r y).2.2.1 % 3 = 0 ∧ (cyc5Mul r y).2.2.2 % 3 = 0) := by
  have hdiv : ∀ x : Cyc5, 3 ∣ cyc5Norm x ↔ cyc5Dvd (3, 0, 0, 0) x := by
    intro x
    let r : Cyc5 := (x.1 % 3, x.2.1 % 3, x.2.2.1 % 3, x.2.2.2 % 3)
    have hr0 : 0 ≤ r.1 ∧ r.1 < 3 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hr1 : 0 ≤ r.2.1 ∧ r.2.1 < 3 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hr2 : 0 ≤ r.2.2.1 ∧ r.2.2.1 < 3 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hr3 : 0 ≤ r.2.2.2 ∧ r.2.2.2 < 3 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hb := checkNatBox4_sound checkNatBox4_cyc5_three_inert_bool r hr0 hr1 hr2 hr3
    have hem := cyc5Norm_emod3 x
    constructor
    · rintro ⟨k, hk⟩
      change cyc5Norm x % 3 = cyc5Norm r % 3 at hem
      have hmod0 : cyc5Norm r % 3 = 0 := by omega
      have hdeq : decide (cyc5Norm r % 3 = 0) = true := decide_eq_true hmod0
      rw [hdeq] at hb
      have hrzero : r = cyc5Zero := by simpa using hb
      refine ⟨(x.1 / 3, x.2.1 / 3, x.2.2.1 / 3, x.2.2.2 / 3), ?_⟩
      dsimp [r, cyc5Zero] at hrzero
      simp only [Prod.mk.injEq] at hrzero
      dsimp [cyc5Mul]
      simp only [zero_mul, add_zero, sub_zero]
      exact Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
    · rintro ⟨q, hq⟩
      have hn : cyc5Norm x = 81 * cyc5Norm q := by
        rw [← hq, cyc5Norm_mul, show cyc5Norm (3, 0, 0, 0) = 81 by decide]
      exact ⟨27 * cyc5Norm q, by omega⟩
  refine ⟨fun x => ⟨?_, hdiv x⟩, ?_⟩
  · constructor
    · intro h
      obtain ⟨q, hq⟩ := (hdiv x).mp h
      rw [← hq, cyc5Norm_mul, show cyc5Norm (3, 0, 0, 0) = 81 by decide]
      exact ⟨cyc5Norm q, rfl⟩
    · rintro ⟨k, hk⟩; exact ⟨27 * k, by omega⟩
  · intro r h0 h1 h2 h3 hne
    have hb := checkNatBox4_sound checkNatBox4_cyc5_three_inert_bool r h0 h1 h2 h3
    have hneq : decide (r = cyc5Zero) = false := decide_eq_false hne
    have hn0 : cyc5Norm r % 3 ≠ 0 := by
      intro hz
      rw [decide_eq_true hz, hneq] at hb
      contradiction
    have hinv_b := checkNatBox4_sound cyc5_f81_invertible_i0 r h0 h1 h2 h3
    have hinv_e : existsNatBox4 3 (fun y =>
        let p := cyc5Mul r y
        decide (p.1 % 3 = 1 ∧ p.2.1 % 3 = 0 ∧ p.2.2.1 % 3 = 0 ∧ p.2.2.2 % 3 = 0)) = true := by
      simpa [hne] using hinv_b
    obtain ⟨y, y0, y1, y2, y3, hp⟩ := existsNatBox4_sound hinv_e
    have hp' : (cyc5Mul r y).1 % 3 = 1 ∧ (cyc5Mul r y).2.1 % 3 = 0 ∧
        (cyc5Mul r y).2.2.1 % 3 = 0 ∧ (cyc5Mul r y).2.2.2 % 3 = 0 := by
      simpa [decide_eq_true_eq] using hp
    exact ⟨hn0, y, y0, y1, y2, y3, hp'⟩

/-- Exact division by `π_5 = 1 - ζ_5` when `5 ∣ (a_0 + a_1 + a_2 + a_3)`. -/
def cyc5DivPi (x : Cyc5) : Cyc5 :=
  let q3 := (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) / 5
  let q2 := 2 * q3 - x.2.2.2
  let q1 := q2 + q3 - x.2.2.1
  let q0 := q1 + q3 - x.2.1
  (q0, q1, q2, q3)

theorem cyc5DivPi_pi_mul (q : Cyc5) :
    cyc5DivPi (cyc5Mul cyc5Pi q) = q := by
  rcases q with ⟨q0, q1, q2, q3⟩
  dsimp [cyc5DivPi, cyc5Mul, cyc5Pi]
  have hsum : (q0 + q3) + (q1 - q0 + q3) + (q2 - q1 + q3) + (q3 - q2 + q3) = 5 * q3 := by ring
  have h5 : (5 * q3) / 5 = q3 := by omega
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem cyc5Pi_mul_divPi {x : Cyc5} (hx : (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) % 5 = 0) :
    cyc5Mul cyc5Pi (cyc5DivPi x) = x := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc5Pi, cyc5DivPi, cyc5Mul] at hx ⊢
  simp only [Prod.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem cyc5Dvd_pi_iff (x : Cyc5) :
    cyc5Dvd cyc5Pi x ↔ (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) % 5 = 0 := by
  constructor
  · rintro ⟨⟨q0, q1, q2, q3⟩, rfl⟩
    dsimp [cyc5Mul, cyc5Pi]; omega
  · intro hx; exact ⟨cyc5DivPi x, cyc5Pi_mul_divPi hx⟩

/-- **Total Ramification `(5) = (1 - ζ_5)^4` (`N = 5`)**:
`cyc5Norm π_5 = 5`, `cyc5Norm 5 = 625`, mutual divisibility `π_5^4 ∣ 5` and `5 ∣ π_5^4` with
unit cofactor `(-1, -1, 0, 1)` of norm `1`. -/
theorem cyc5_five_total_ramification :
    cyc5Norm cyc5Pi = 5 ∧ cyc5Norm (5, 0, 0, 0) = 625 ∧
    cyc5Dvd (cyc5Pow cyc5Pi 4) (5, 0, 0, 0) ∧
    cyc5Dvd (5, 0, 0, 0) (cyc5Pow cyc5Pi 4) ∧
    cyc5Mul (-1, -1, 0, 1) (cyc5Pow cyc5Pi 4) = (5, 0, 0, 0) ∧
    cyc5Norm (-1, -1, 0, 1) = 1 ∧
    (∀ x : Cyc5, cyc5Dvd cyc5Pi x ↔ (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) % 5 = 0) := by
  have hdec :
      cyc5Norm cyc5Pi = 5 ∧ cyc5Norm (5, 0, 0, 0) = 625 ∧
      cyc5Mul (cyc5Pow cyc5Pi 4) (-1, -1, 0, 1) = (5, 0, 0, 0) ∧
      cyc5Mul (5, 0, 0, 0) (0, -1, 1, -1) = cyc5Pow cyc5Pi 4 ∧
      cyc5Mul (-1, -1, 0, 1) (cyc5Pow cyc5Pi 4) = (5, 0, 0, 0) ∧
      cyc5Norm (-1, -1, 0, 1) = 1 := by decide
  exact ⟨hdec.1, hdec.2.1, ⟨(-1, -1, 0, 1), hdec.2.2.1⟩, ⟨(0, -1, 1, -1), hdec.2.2.2.1⟩,
    hdec.2.2.2.2.1, hdec.2.2.2.2.2, cyc5Dvd_pi_iff⟩

def cyc5TorsionUnits : List Cyc5 :=
  [cyc5One, cyc5Zeta, cyc5ZetaSq, cyc5ZetaCu, cyc5Zeta4,
   cyc5Neg cyc5One, cyc5Neg cyc5Zeta, cyc5Neg cyc5ZetaSq, cyc5Neg cyc5ZetaCu, cyc5Neg cyc5Zeta4]

theorem cyc5TorsionUnits_properties :
    cyc5TorsionUnits.length = 10 ∧ cyc5TorsionUnits.Nodup ∧
    (∀ u ∈ cyc5TorsionUnits, cyc5Norm u = 1 ∧ cyc5Pow u 10 = cyc5One) := by
  decide

private def fibPair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => let p := fibPair n; (p.2, p.1 + p.2)

private theorem fibPair_bounds : ∀ n : ℕ,
    0 ≤ (fibPair n).1 ∧ 0 ≤ (fibPair n).2 ∧ (1 ≤ n → (fibPair n).1 ≤ (fibPair n).2) := by
  intro n
  induction n with
  | zero => exact ⟨by decide, by decide, fun h => by omega⟩
  | succ n ih =>
    rcases ih with ⟨h1, h2, hle⟩
    dsimp [fibPair]
    exact ⟨h2, by omega, fun _ => by omega⟩

private theorem cyc5Pow_phi_form : ∀ n : ℕ,
    cyc5Pow cyc5Phi n = ((fibPair n).1, 0, -(fibPair n).2, -(fibPair n).2) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cyc5Pow, ih]
    dsimp [fibPair, cyc5Mul, cyc5Phi]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

private theorem cyc5TrPos_mul_negZeta3 (x : Cyc5) :
    cyc5TrPos (cyc5Mul (0, 0, 0, -1) x) = cyc5TrPos x := by
  rcases x with ⟨a0, a1, a2, a3⟩
  dsimp [cyc5TrPos, cyc5Mul]
  ring

private theorem cyc5Pow_onePlusZeta_eq (n : ℕ) :
    cyc5Pow cyc5OnePlusZeta n = cyc5Mul (cyc5Pow (0, 0, 0, -1) n) (cyc5Pow cyc5Phi n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cyc5Pow, cyc5Pow, cyc5Pow, ih, show cyc5OnePlusZeta = cyc5Mul (0, 0, 0, -1) cyc5Phi by decide]
    calc cyc5Mul (cyc5Mul (cyc5Pow (0, 0, 0, -1) n) (cyc5Pow cyc5Phi n)) (cyc5Mul (0, 0, 0, -1) cyc5Phi)
        = cyc5Mul (cyc5Pow (0, 0, 0, -1) n)
            (cyc5Mul (cyc5Pow cyc5Phi n) (cyc5Mul (0, 0, 0, -1) cyc5Phi)) := cyc5Mul_assoc _ _ _
      _ = cyc5Mul (cyc5Pow (0, 0, 0, -1) n)
            (cyc5Mul (0, 0, 0, -1) (cyc5Mul (cyc5Pow cyc5Phi n) cyc5Phi)) := by
          rw [← cyc5Mul_assoc (cyc5Pow cyc5Phi n), cyc5Mul_comm (cyc5Pow cyc5Phi n) (0, 0, 0, -1), cyc5Mul_assoc]
      _ = cyc5Mul (cyc5Mul (cyc5Pow (0, 0, 0, -1) n) (0, 0, 0, -1)) (cyc5Mul (cyc5Pow cyc5Phi n) cyc5Phi) :=
          (cyc5Mul_assoc _ _ _).symm

private theorem cyc5TrPos_pow_negZeta3_mul (n : ℕ) (x : Cyc5) :
    cyc5TrPos (cyc5Mul (cyc5Pow (0, 0, 0, -1) n) x) = cyc5TrPos x := by
  induction n generalizing x with
  | zero => rw [cyc5Pow, cyc5Mul_one_left]
  | succ n ih =>
    rw [cyc5Pow, cyc5Mul_assoc, ih, cyc5TrPos_mul_negZeta3]

/-- **Circular Unit `1 + ζ_5` Lucas Height Explosion**:
`(1 + ζ_5) = -ζ_5^3 φ` has `cyc5Norm ((1 + ζ_5)^n) = 1` for ALL `n : ℕ`, while its trace form
explodes along the even Lucas numbers `cyc5TrPos ((1 + ζ_5)^n) = L_{2n} ≥ 2^n → ∞`. -/
theorem cyc5_circular_unit_height_explosion :
    (∀ n : ℕ, cyc5Norm (cyc5Pow cyc5OnePlusZeta n) = 1) ∧
    (∀ n : ℕ, 1 ≤ n → (2 : ℤ) ^ n ≤ cyc5TrPos (cyc5Pow cyc5OnePlusZeta n)) ∧
    (∀ B : ℤ, ∃ n : ℕ, B < cyc5TrPos (cyc5Pow cyc5OnePlusZeta n)) := by
  have hnorm : ∀ n : ℕ, cyc5Norm (cyc5Pow cyc5OnePlusZeta n) = 1 := fun n => by
    rw [cyc5Norm_pow, show cyc5Norm cyc5OnePlusZeta = 1 by decide, one_pow]
  have htr_fib : ∀ n : ℕ,
      cyc5TrPos (cyc5Pow cyc5OnePlusZeta n) =
        2 * (fibPair n).1 ^ 2 + 2 * (fibPair n).1 * (fibPair n).2 + 3 * (fibPair n).2 ^ 2 := by
    intro n
    rw [cyc5Pow_onePlusZeta_eq, cyc5TrPos_pow_negZeta3_mul, cyc5Pow_phi_form]
    dsimp [cyc5TrPos]
    ring
  have hpow2 : ∀ n : ℕ, 1 ≤ n → (2 : ℤ) ^ n ≤ cyc5TrPos (cyc5Pow cyc5OnePlusZeta n) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rw [htr_fib]
      cases m with
      | zero => decide
      | succ k =>
        have hk := ih (by omega)
        rw [htr_fib] at hk
        obtain ⟨h1, h2, hle⟩ := fibPair_bounds (k + 1)
        have hle' := hle (by omega)
        have hfp : fibPair (k + 1 + 1) =
            ((fibPair (k + 1)).2, (fibPair (k + 1)).1 + (fibPair (k + 1)).2) := rfl
        rw [hfp]
        dsimp only
        have hstep : 2 * (2 * (fibPair (k + 1)).1 ^ 2 +
            2 * (fibPair (k + 1)).1 * (fibPair (k + 1)).2 + 3 * (fibPair (k + 1)).2 ^ 2) ≤
            2 * (fibPair (k + 1)).2 ^ 2 + 2 * (fibPair (k + 1)).2 * ((fibPair (k + 1)).1 + (fibPair (k + 1)).2) +
            3 * ((fibPair (k + 1)).1 + (fibPair (k + 1)).2) ^ 2 := by nlinarith
        rw [pow_succ' (2 : ℤ)]
        linarith
  have hdiv : ∀ B : ℤ, ∃ n : ℕ, B < cyc5TrPos (cyc5Pow cyc5OnePlusZeta n) := by
    intro B
    refine ⟨B.toNat + 1, ?_⟩
    have h2 : (2 : ℤ) ^ (B.toNat + 1) ≤ cyc5TrPos (cyc5Pow cyc5OnePlusZeta (B.toNat + 1)) :=
      hpow2 _ (by omega)
    have hlt : ∀ m : ℕ, (m : ℤ) < (2 : ℤ) ^ m := by
      intro m
      induction m with
      | zero => decide
      | succ m ihm =>
        have hm1 : (1 : ℤ) ≤ (2 : ℤ) ^ m := one_le_pow₀ (by decide)
        rw [pow_succ']; omega
    have hb := hlt (B.toNat + 1)
    omega
  exact ⟨hnorm, hpow2, hdiv⟩

end InertnessAndRamification

/-!
===============================================================================
§3. CYCLIC `mod π_5` (`N = 5`) VS INERT `mod 2` (`N = 16`) & `mod 3` (`N = 81`)
===============================================================================
-/

section CyclotomicQuinticCollatzDynamics

/-- Minimal-trace coset representative modulo `π_5 = 1 - ζ_5`: `{0, ±1, ±(1 + ζ_5)}`. -/
def cyc5RemPi (x : Cyc5) : Cyc5 :=
  let r := (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) % 5
  if r = 0 then (0, 0, 0, 0)
  else if r = 1 then (1, 0, 0, 0)
  else if r = 4 then (-1, 0, 0, 0)
  else if r = 2 then (1, 1, 0, 0)
  else (-1, -1, 0, 0)

def cyc5ModPiStep (m x : Cyc5) : Cyc5 :=
  if (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) % 5 = 0 then cyc5DivPi x
  else
    let y := cyc5Mul m x
    cyc5DivPi (cyc5Sub y (cyc5RemPi y))

theorem cyc5RemPi_spec (x : Cyc5) :
    (cyc5Sub x (cyc5RemPi x)).1 + (cyc5Sub x (cyc5RemPi x)).2.1 +
      (cyc5Sub x (cyc5RemPi x)).2.2.1 + (cyc5Sub x (cyc5RemPi x)).2.2.2 ≡ 0 [ZMOD 5] ∧
    cyc5TrPos (cyc5RemPi x) ≤ 3 := by
  have hr : (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) % 5 = 0 ∨
      (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) % 5 = 1 ∨
      (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) % 5 = 2 ∨
      (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) % 5 = 3 ∨
      (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) % 5 = 4 := by omega
  rcases hr with h | h | h | h | h
  · dsimp [cyc5RemPi, cyc5Sub, Int.ModEq]; rw [h]; norm_num; exact ⟨by omega, by decide⟩
  · dsimp [cyc5RemPi, cyc5Sub, Int.ModEq]; rw [h]; norm_num; exact ⟨by omega, by decide⟩
  · dsimp [cyc5RemPi, cyc5Sub, Int.ModEq]; rw [h]; norm_num; exact ⟨by omega, by decide⟩
  · dsimp [cyc5RemPi, cyc5Sub, Int.ModEq]; rw [h]; norm_num; exact ⟨by omega, by decide⟩
  · dsimp [cyc5RemPi, cyc5Sub, Int.ModEq]; rw [h]; norm_num; exact ⟨by omega, by decide⟩

theorem cyc5RemPi_div5 (x : Cyc5) :
    ((cyc5Sub x (cyc5RemPi x)).1 + (cyc5Sub x (cyc5RemPi x)).2.1 +
      (cyc5Sub x (cyc5RemPi x)).2.2.1 + (cyc5Sub x (cyc5RemPi x)).2.2.2) % 5 = 0 := by
  have h := (cyc5RemPi_spec x).1
  dsimp [Int.ModEq] at h
  omega

theorem cyc5ModPiStep_neg (m x : Cyc5) :
    cyc5ModPiStep m (cyc5Neg x) = cyc5Neg (cyc5ModPiStep m x) := by
  have hneg_mul : cyc5Mul m (cyc5Neg x) = cyc5Neg (cyc5Mul m x) := by
    rcases m with ⟨m0, m1, m2, m3⟩; rcases x with ⟨a0, a1, a2, a3⟩
    dsimp [cyc5Mul, cyc5Neg]; exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  have hneg_div : ∀ z : Cyc5, (z.1 + z.2.1 + z.2.2.1 + z.2.2.2) % 5 = 0 →
      cyc5DivPi (cyc5Neg z) = cyc5Neg (cyc5DivPi z) := by
    rintro ⟨z0, z1, z2, z3⟩ hz
    dsimp [cyc5DivPi, cyc5Neg] at hz ⊢
    have hsum : (-z0 + -z1 + -z2 + -z3) / 5 = -((z0 + z1 + z2 + z3) / 5) := by omega
    rw [hsum]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  have hneg_rem : ∀ y : Cyc5, cyc5RemPi (cyc5Neg y) = cyc5Neg (cyc5RemPi y) := by
    intro y
    have hs : (y.1 + y.2.1 + y.2.2.1 + y.2.2.2) % 5 = 0 ∨
        (y.1 + y.2.1 + y.2.2.1 + y.2.2.2) % 5 = 1 ∨
        (y.1 + y.2.1 + y.2.2.1 + y.2.2.2) % 5 = 2 ∨
        (y.1 + y.2.1 + y.2.2.1 + y.2.2.2) % 5 = 3 ∨
        (y.1 + y.2.1 + y.2.2.1 + y.2.2.2) % 5 = 4 := by omega
    rcases hs with h | h | h | h | h
    · have h' : ((-y.1) + (-y.2.1) + (-y.2.2.1) + (-y.2.2.2)) % 5 = 0 := by omega
      dsimp [cyc5RemPi, cyc5Neg]; simp [h, h']
    · have h' : ((-y.1) + (-y.2.1) + (-y.2.2.1) + (-y.2.2.2)) % 5 = 4 := by omega
      dsimp [cyc5RemPi, cyc5Neg]; simp [h, h']
    · have h' : ((-y.1) + (-y.2.1) + (-y.2.2.1) + (-y.2.2.2)) % 5 = 3 := by omega
      dsimp [cyc5RemPi, cyc5Neg]; simp [h, h']
    · have h' : ((-y.1) + (-y.2.1) + (-y.2.2.1) + (-y.2.2.2)) % 5 = 2 := by omega
      dsimp [cyc5RemPi, cyc5Neg]; simp [h, h']
    · have h' : ((-y.1) + (-y.2.1) + (-y.2.2.1) + (-y.2.2.2)) % 5 = 1 := by omega
      dsimp [cyc5RemPi, cyc5Neg]; simp [h, h']
  unfold cyc5ModPiStep
  by_cases hx : (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) % 5 = 0
  · have hnx : ((cyc5Neg x).1 + (cyc5Neg x).2.1 + (cyc5Neg x).2.2.1 + (cyc5Neg x).2.2.2) % 5 = 0 := by
      dsimp [cyc5Neg]; omega
    simp only [hx, hnx, ↓reduceIte]
    exact hneg_div x hx
  · have hnx : ¬(((cyc5Neg x).1 + (cyc5Neg x).2.1 + (cyc5Neg x).2.2.1 + (cyc5Neg x).2.2.2) % 5 = 0) := by
      dsimp [cyc5Neg]; omega
    simp only [hx, hnx, ↓reduceIte]
    rw [hneg_mul, hneg_rem]
    have hsub : cyc5Sub (cyc5Neg (cyc5Mul m x)) (cyc5Neg (cyc5RemPi (cyc5Mul m x))) =
        cyc5Neg (cyc5Sub (cyc5Mul m x) (cyc5RemPi (cyc5Mul m x))) := by
      dsimp [cyc5Sub, cyc5Neg]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
    rw [hsub]
    exact hneg_div _ (cyc5RemPi_div5 (cyc5Mul m x))

theorem cyc5TrPos_divPi_le {y : Cyc5}
    (hy : (y.1 + y.2.1 + y.2.2.1 + y.2.2.2) % 5 = 0) :
    40 * cyc5TrPos (cyc5DivPi y) ≤ 29 * cyc5TrPos y := by
  have hpi := cyc5Pi_mul_divPi hy
  set q := cyc5DivPi y
  have htr_q : cyc5TrPos q = (cyc5RelGolden y).1 := by
    have hgy : cyc5RelGolden y =
        (2 * (cyc5RelGolden q).1 + (cyc5RelGolden q).2,
          (cyc5RelGolden q).1 + 3 * (cyc5RelGolden q).2) := by
      rw [← hpi, cyc5RelGolden_mul, show cyc5RelGolden cyc5Pi = (2, 1) by decide]
      exact Prod.ext (by ring) (by ring)
    rw [cyc5TrPos_eq_two_A_add_B q, hgy]
  have hB := cyc5RelGolden_bound_B y
  have htr_y := cyc5TrPos_eq_two_A_add_B y
  rcases abs_cases (cyc5RelGolden y).2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem cyc5ModPiStep_torsion_drop {m x : Cyc5}
    (hm : m = cyc5One ∨ m = cyc5Zeta) (hx : 99 ≤ cyc5TrPos x) :
    cyc5TrPos (cyc5ModPiStep m x) < cyc5TrPos x := by
  unfold cyc5ModPiStep
  split_ifs with hdiv
  · have h40 := cyc5TrPos_divPi_le hdiv
    omega
  · set y := cyc5Mul m x
    set r := cyc5RemPi y
    have hy_tr : cyc5TrPos y = cyc5TrPos x := by
      rcases hm with rfl | rfl
      · rw [show y = cyc5Mul cyc5One x from rfl, cyc5Mul_one_left]
      · exact (cyc5TrPos_mul_torsion x).2
    have hsub_div := cyc5RemPi_div5 y
    have h40 := cyc5TrPos_divPi_le hsub_div
    have hr_tr : cyc5TrPos (cyc5Neg r) ≤ 3 := by
      rw [(cyc5TrPos_mul_torsion r).1]
      exact (cyc5RemPi_spec y).2
    have hsub_add : cyc5Sub y r = cyc5Add y (cyc5Neg r) := by
      rcases y with ⟨y0, y1, y2, y3⟩; rcases r with ⟨r0, r1, r2, r3⟩
      dsimp [cyc5Sub, cyc5Add, cyc5Neg]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
    rw [hsub_add] at h40
    exact @cyc5TrPos_drop_of_bounds _ _ _ _ 29 40 1 1 3 h40 (by omega) hr_tr (by decide) (by decide)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by nlinarith)

private theorem step2_eq_iter {α : Type} (f : α → α) (x : α) :
    f (f x) = (f^[2]) x := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]

private theorem step3_eq_iter {α : Type} (f : α → α) (x : α) :
    f (f (f x)) = (f^[3]) x := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]

private theorem step5_eq_iter {α : Type} (f : α → α) (x : α) :
    f (f (f (f (f x)))) = (f^[5]) x := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]

private theorem step6_eq_iter {α : Type} (f : α → α) (x : α) :
    (fun y => f (f (f y))) (f (f (f x))) = (f^[6]) x := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]

private theorem step10_eq_iter {α : Type} (f : α → α) (x : α) :
    (fun y => f (f (f (f (f y))))) (f (f (f (f (f x))))) = (f^[10]) x := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]

private theorem step11_eq_iter {α : Type} (f : α → α) (x : α) :
    f ((fun y => f (f (f (f (f y))))) (f (f (f (f (f x)))))) = (f^[11]) x := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]

private def cyc5Pi2 (m x : Cyc5) : Cyc5 :=
  cyc5ModPiStep m (cyc5ModPiStep m x)

private def cyc5Pi3 (m x : Cyc5) : Cyc5 :=
  cyc5ModPiStep m (cyc5ModPiStep m (cyc5ModPiStep m x))

private def cyc5Pi5 (m x : Cyc5) : Cyc5 :=
  cyc5ModPiStep m (cyc5ModPiStep m (cyc5ModPiStep m (cyc5ModPiStep m (cyc5ModPiStep m x))))

private def cyc5Pi6 (m x : Cyc5) : Cyc5 :=
  cyc5Pi3 m (cyc5Pi3 m x)

private def cyc5Pi10 (m x : Cyc5) : Cyc5 :=
  cyc5Pi5 m (cyc5Pi5 m x)

private theorem cyc5Pi2_eq (m x : Cyc5) :
    cyc5Pi2 m x = ((cyc5ModPiStep m)^[2]) x :=
  step2_eq_iter (cyc5ModPiStep m) x

private theorem cyc5Pi3_eq (m x : Cyc5) :
    cyc5Pi3 m x = ((cyc5ModPiStep m)^[3]) x :=
  step3_eq_iter (cyc5ModPiStep m) x

private theorem cyc5Pi6_eq (m x : Cyc5) :
    cyc5Pi6 m x = ((cyc5ModPiStep m)^[6]) x :=
  step6_eq_iter (cyc5ModPiStep m) x

private theorem cyc5Pi10_eq (m x : Cyc5) :
    cyc5Pi10 m x = ((cyc5ModPiStep m)^[10]) x :=
  step10_eq_iter (cyc5ModPiStep m) x

def cyc5Pi1Attractors : List Cyc5 :=
  [(-1, -1, -1, -1), (0, -1, -1, -1), (0, 0, 0, 0), (0, 1, 1, 1), (1, 1, 1, 1),
   (-2, -4, -3, -1), (0, -2, -3, -2), (2, 2, 0, -1), (2, 4, 3, 1), (0, 2, 3, 2), (-2, -2, 0, 1),
   (-2, -2, -1, 0), (-1, -2, -2, -1), (1, 0, -1, -1), (2, 2, 1, 0), (1, 2, 2, 1), (-1, 0, 1, 1)]

def cyc5PiZAttractors : List Cyc5 :=
  [(0, 0, 0, 0),
   (-1, -1, 0, 0), (1, 1, 0, 0),
   (-1, 0, 0, 0), (1, 0, 0, 0),
   (-2, -4, -3, -1), (0, -2, -3, -2), (2, 4, 3, 1), (0, 2, 3, 2),
   (-2, -2, -1, 0), (-1, -2, -2, -1), (2, 2, 1, 0), (1, 2, 2, 1)]

private def predPi44_98 (x : Cyc5) : Bool :=
  let t := cyc5TrPos x
  if 84 ≤ t ∧ t ≤ 98 then
    decide (cyc5TrPos (cyc5ModPiStep cyc5One x) < t) &&
    decide (cyc5TrPos (cyc5ModPiStep cyc5Zeta x) < t)
  else if 69 ≤ t ∧ t ≤ 83 then
    decide (cyc5TrPos (cyc5Pi2 cyc5One x) < t) &&
    decide (cyc5TrPos (cyc5Pi2 cyc5Zeta x) < t)
  else if 44 ≤ t ∧ t ≤ 68 then
    decide (cyc5TrPos (cyc5Pi3 cyc5One x) < t) &&
    decide (cyc5TrPos (cyc5Pi3 cyc5Zeta x) < t)
  else true

private def predPi26_43 (x : Cyc5) : Bool :=
  let t := cyc5TrPos x
  if 26 ≤ t ∧ t ≤ 43 then
    decide (cyc5TrPos (cyc5Pi6 cyc5One x) < t) &&
    decide (cyc5TrPos (cyc5Pi6 cyc5Zeta x) < t)
  else true

private def predPiLe25 (x : Cyc5) : Bool :=
  if cyc5TrPos x ≤ 25 then
    decide (cyc5Pi10 cyc5One x ∈ cyc5Pi1Attractors) &&
    decide (cyc5Pi10 cyc5Zeta x ∈ cyc5PiZAttractors)
  else true

private theorem pi_b0a : checkBandTight 0 (-7) 5 (-7) 15 predPi44_98 = true := by decide
private theorem pi_b0b : checkBandTight 0 (-2) 5 (-7) 15 predPi44_98 = true := by decide
private theorem pi_b0c : checkBandTight 0 3 5 (-7) 15 predPi44_98 = true := by decide
private theorem pi_b1a : checkBandTight 1 (-7) 4 (-7) 16 predPi44_98 = true := by decide
private theorem pi_b1b : checkBandTight 1 (-3) 4 (-7) 16 predPi44_98 = true := by decide
private theorem pi_b1c : checkBandTight 1 1 4 (-7) 16 predPi44_98 = true := by decide
private theorem pi_b1d : checkBandTight 1 5 4 (-7) 16 predPi44_98 = true := by decide
private theorem pi_b2a : checkBandTight 2 (-6) 5 (-6) 15 predPi44_98 = true := by decide
private theorem pi_b2b : checkBandTight 2 (-1) 5 (-6) 15 predPi44_98 = true := by decide
private theorem pi_b2c : checkBandTight 2 4 5 (-6) 15 predPi44_98 = true := by decide
private theorem pi_b3a : checkBandTight 3 (-5) 7 (-5) 14 predPi44_98 = true := by decide
private theorem pi_b3b : checkBandTight 3 2 7 (-5) 14 predPi44_98 = true := by decide
private theorem pi_b4a : checkBandTight 4 (-4) 6 (-4) 13 predPi44_98 = true := by decide
private theorem pi_b4b : checkBandTight 4 2 7 (-4) 13 predPi44_98 = true := by decide
private theorem pi_b5a : checkBandTight 5 (-3) 6 (-3) 12 predPi44_98 = true := by decide
private theorem pi_b5b : checkBandTight 5 3 6 (-3) 12 predPi44_98 = true := by decide
private theorem pi_b6 : checkBandTight 6 (-2) 11 (-2) 11 predPi44_98 = true := by decide
private theorem pi_b7 : checkBandTight 7 (-1) 10 (-1) 10 predPi44_98 = true := by decide
private theorem pi_b8 : checkBandTight 8 1 7 1 7 predPi44_98 = true := by decide

private theorem pi26_b0a : checkBandTight 0 (-5) 6 (-5) 11 predPi26_43 = true := by decide
private theorem pi26_b0b : checkBandTight 0 1 5 (-5) 11 predPi26_43 = true := by decide
private theorem pi26_b1a : checkBandTight 1 (-5) 6 (-5) 11 predPi26_43 = true := by decide
private theorem pi26_b1b : checkBandTight 1 1 5 (-5) 11 predPi26_43 = true := by decide
private theorem pi26_b2a : checkBandTight 2 (-5) 6 (-5) 11 predPi26_43 = true := by decide
private theorem pi26_b2b : checkBandTight 2 1 5 (-5) 11 predPi26_43 = true := by decide
private theorem pi26_b3 : checkBandTight 3 (-5) 11 (-5) 11 predPi26_43 = true := by decide
private theorem pi26_b4 : checkBandTight 4 (-5) 11 (-5) 11 predPi26_43 = true := by decide
private theorem pi26_b5 : checkBandTight 5 (-5) 11 (-5) 11 predPi26_43 = true := by decide

private theorem pi_le25_0 : checkSym3 4 0 predPiLe25 = true := by decide
private theorem pi_le25_1 : checkSym3 4 1 predPiLe25 = true := by decide
private theorem pi_le25_2 : checkSym3 4 2 predPiLe25 = true := by decide
private theorem pi_le25_3 : checkSym3 4 3 predPiLe25 = true := by decide
private theorem pi_le25_4 : checkSym3 4 4 predPiLe25 = true := by decide

private theorem cyc5Pi_iter_neg {m : Cyc5} (k : ℕ) (x : Cyc5) :
    ((cyc5ModPiStep m)^[k]) (cyc5Neg x) = cyc5Neg (((cyc5ModPiStep m)^[k]) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, cyc5ModPiStep_neg, ih]

private theorem predPi44_98_all {x : Cyc5} (hx : 44 ≤ cyc5TrPos x ∧ cyc5TrPos x ≤ 98) :
    ∃ s ∈ [1, 2, 3],
      cyc5TrPos (((cyc5ModPiStep cyc5One)^[s]) x) < cyc5TrPos x ∧
      cyc5TrPos (((cyc5ModPiStep cyc5Zeta)^[s]) x) < cyc5TrPos x := by
  suffices hpos : ∀ y : Cyc5, 0 ≤ y.1 → 44 ≤ cyc5TrPos y ∧ cyc5TrPos y ≤ 98 →
      ∃ s ∈ [1, 2, 3],
        cyc5TrPos (((cyc5ModPiStep cyc5One)^[s]) y) < cyc5TrPos y ∧
        cyc5TrPos (((cyc5ModPiStep cyc5Zeta)^[s]) y) < cyc5TrPos y by
    by_cases hx0 : 0 ≤ x.1
    · exact hpos x hx0 hx
    · have hnx0 : 0 ≤ (cyc5Neg x).1 := by dsimp [cyc5Neg]; omega
      have hnt : 44 ≤ cyc5TrPos (cyc5Neg x) ∧ cyc5TrPos (cyc5Neg x) ≤ 98 := by
        rw [(cyc5TrPos_mul_torsion x).1]; exact hx
      obtain ⟨s, hs, h1, h2⟩ := hpos (cyc5Neg x) hnx0 hnt
      refine ⟨s, hs, ?_, ?_⟩
      · rwa [cyc5Pi_iter_neg, (cyc5TrPos_mul_torsion _).1, (cyc5TrPos_mul_torsion _).1] at h1
      · rwa [cyc5Pi_iter_neg, (cyc5TrPos_mul_torsion _).1, (cyc5TrPos_mul_torsion _).1] at h2
  intro y hy0 hy
  have hts := cyc5TrPos_tight_slice hy.2
  have ha0_le : y.1 ≤ 8 := by nlinarith [sq_nonneg (2 * y.2.1 - y.1)]
  have ha0 : y.1 = 0 ∨ y.1 = 1 ∨ y.1 = 2 ∨ y.1 = 3 ∨ y.1 = 4 ∨
      y.1 = 5 ∨ y.1 = 6 ∨ y.1 = 7 ∨ y.1 = 8 := by omega
  have hp : predPi44_98 y = true := by
    rcases ha0 with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
    · rw [h0] at hts
      have b1 : -7 ≤ y.2.1 ∧ y.2.1 ≤ 7 := ⟨by nlinarith, by nlinarith⟩
      have b2 : -7 ≤ y.2.2.1 ∧ y.2.2.1 ≤ 7 := ⟨by nlinarith, by nlinarith⟩
      have b3 : -7 ≤ y.2.2.2 ∧ y.2.2.2 ≤ 7 := ⟨by nlinarith, by nlinarith⟩
      have w2 : -7 ≤ y.2.2.1 ∧ y.2.2.1 < -7 + ((15 : ℕ) : ℤ) := ⟨b2.1, by omega⟩
      have w3 : -7 ≤ y.2.2.2 ∧ y.2.2.2 < -7 + ((15 : ℕ) : ℤ) := ⟨b3.1, by omega⟩
      by_cases h1 : y.2.1 < -7 + ((5 : ℕ) : ℤ)
      · exact checkBandTight_sound pi_b0a y h0 ⟨b1.1, h1⟩ w2 w3
      · by_cases h2 : y.2.1 < -2 + ((5 : ℕ) : ℤ)
        · exact checkBandTight_sound pi_b0b y h0 ⟨by omega, h2⟩ w2 w3
        · exact checkBandTight_sound pi_b0c y h0 ⟨by omega, by omega⟩ w2 w3
    · rw [h0] at hts
      have b1 : -7 ≤ y.2.1 ∧ y.2.1 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      have b2 : -7 ≤ y.2.2.1 ∧ y.2.2.1 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      have b3 : -7 ≤ y.2.2.2 ∧ y.2.2.2 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      have w2 : -7 ≤ y.2.2.1 ∧ y.2.2.1 < -7 + ((16 : ℕ) : ℤ) := ⟨b2.1, by omega⟩
      have w3 : -7 ≤ y.2.2.2 ∧ y.2.2.2 < -7 + ((16 : ℕ) : ℤ) := ⟨b3.1, by omega⟩
      by_cases h1 : y.2.1 < -7 + ((4 : ℕ) : ℤ)
      · exact checkBandTight_sound pi_b1a y h0 ⟨b1.1, h1⟩ w2 w3
      · by_cases h2 : y.2.1 < -3 + ((4 : ℕ) : ℤ)
        · exact checkBandTight_sound pi_b1b y h0 ⟨by omega, h2⟩ w2 w3
        · by_cases h3 : y.2.1 < 1 + ((4 : ℕ) : ℤ)
          · exact checkBandTight_sound pi_b1c y h0 ⟨by omega, h3⟩ w2 w3
          · exact checkBandTight_sound pi_b1d y h0 ⟨by omega, by omega⟩ w2 w3
    · rw [h0] at hts
      have b1 : -6 ≤ y.2.1 ∧ y.2.1 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      have b2 : -6 ≤ y.2.2.1 ∧ y.2.2.1 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      have b3 : -6 ≤ y.2.2.2 ∧ y.2.2.2 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      have w2 : -6 ≤ y.2.2.1 ∧ y.2.2.1 < -6 + ((15 : ℕ) : ℤ) := ⟨b2.1, by omega⟩
      have w3 : -6 ≤ y.2.2.2 ∧ y.2.2.2 < -6 + ((15 : ℕ) : ℤ) := ⟨b3.1, by omega⟩
      by_cases h1 : y.2.1 < -6 + ((5 : ℕ) : ℤ)
      · exact checkBandTight_sound pi_b2a y h0 ⟨b1.1, h1⟩ w2 w3
      · by_cases h2 : y.2.1 < -1 + ((5 : ℕ) : ℤ)
        · exact checkBandTight_sound pi_b2b y h0 ⟨by omega, h2⟩ w2 w3
        · exact checkBandTight_sound pi_b2c y h0 ⟨by omega, by omega⟩ w2 w3
    · rw [h0] at hts
      have b1 : -5 ≤ y.2.1 ∧ y.2.1 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      have b2 : -5 ≤ y.2.2.1 ∧ y.2.2.1 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      have b3 : -5 ≤ y.2.2.2 ∧ y.2.2.2 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      have w2 : -5 ≤ y.2.2.1 ∧ y.2.2.1 < -5 + ((14 : ℕ) : ℤ) := ⟨b2.1, by omega⟩
      have w3 : -5 ≤ y.2.2.2 ∧ y.2.2.2 < -5 + ((14 : ℕ) : ℤ) := ⟨b3.1, by omega⟩
      by_cases h1 : y.2.1 < -5 + ((7 : ℕ) : ℤ)
      · exact checkBandTight_sound pi_b3a y h0 ⟨b1.1, h1⟩ w2 w3
      · exact checkBandTight_sound pi_b3b y h0 ⟨by omega, by omega⟩ w2 w3
    · rw [h0] at hts
      have b1 : -4 ≤ y.2.1 ∧ y.2.1 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      have b2 : -4 ≤ y.2.2.1 ∧ y.2.2.1 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      have b3 : -4 ≤ y.2.2.2 ∧ y.2.2.2 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      have w2 : -4 ≤ y.2.2.1 ∧ y.2.2.1 < -4 + ((13 : ℕ) : ℤ) := ⟨b2.1, by omega⟩
      have w3 : -4 ≤ y.2.2.2 ∧ y.2.2.2 < -4 + ((13 : ℕ) : ℤ) := ⟨b3.1, by omega⟩
      by_cases h1 : y.2.1 < -4 + ((6 : ℕ) : ℤ)
      · exact checkBandTight_sound pi_b4a y h0 ⟨b1.1, h1⟩ w2 w3
      · exact checkBandTight_sound pi_b4b y h0 ⟨by omega, by omega⟩ w2 w3
    · rw [h0] at hts
      have b1 : -3 ≤ y.2.1 ∧ y.2.1 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      have b2 : -3 ≤ y.2.2.1 ∧ y.2.2.1 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      have b3 : -3 ≤ y.2.2.2 ∧ y.2.2.2 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      have w2 : -3 ≤ y.2.2.1 ∧ y.2.2.1 < -3 + ((12 : ℕ) : ℤ) := ⟨b2.1, by omega⟩
      have w3 : -3 ≤ y.2.2.2 ∧ y.2.2.2 < -3 + ((12 : ℕ) : ℤ) := ⟨b3.1, by omega⟩
      by_cases h1 : y.2.1 < -3 + ((6 : ℕ) : ℤ)
      · exact checkBandTight_sound pi_b5a y h0 ⟨b1.1, h1⟩ w2 w3
      · exact checkBandTight_sound pi_b5b y h0 ⟨by omega, by omega⟩ w2 w3
    · rw [h0] at hts
      have b1 : -2 ≤ y.2.1 ∧ y.2.1 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      have b2 : -2 ≤ y.2.2.1 ∧ y.2.2.1 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      have b3 : -2 ≤ y.2.2.2 ∧ y.2.2.2 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      exact checkBandTight_sound pi_b6 y h0 ⟨b1.1, by omega⟩ ⟨b2.1, by omega⟩ ⟨b3.1, by omega⟩
    · rw [h0] at hts
      have b1 : -1 ≤ y.2.1 ∧ y.2.1 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      have b2 : -1 ≤ y.2.2.1 ∧ y.2.2.1 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      have b3 : -1 ≤ y.2.2.2 ∧ y.2.2.2 ≤ 8 := ⟨by nlinarith, by nlinarith⟩
      exact checkBandTight_sound pi_b7 y h0 ⟨b1.1, by omega⟩ ⟨b2.1, by omega⟩ ⟨b3.1, by omega⟩
    · rw [h0] at hts
      have b1 : 1 ≤ y.2.1 ∧ y.2.1 ≤ 7 := ⟨by nlinarith, by nlinarith⟩
      have b2 : 1 ≤ y.2.2.1 ∧ y.2.2.1 ≤ 7 := ⟨by nlinarith, by nlinarith⟩
      have b3 : 1 ≤ y.2.2.2 ∧ y.2.2.2 ≤ 7 := ⟨by nlinarith, by nlinarith⟩
      exact checkBandTight_sound pi_b8 y h0 ⟨b1.1, by omega⟩ ⟨b2.1, by omega⟩ ⟨b3.1, by omega⟩
  by_cases h84 : 84 ≤ cyc5TrPos y
  · dsimp [predPi44_98] at hp
    simp only [h84, hy.2, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨1, by decide, hp.1, hp.2⟩
  · by_cases h69 : 69 ≤ cyc5TrPos y
    · have hlt84 : ¬(84 ≤ cyc5TrPos y ∧ cyc5TrPos y ≤ 98) := by omega
      have hle83 : cyc5TrPos y ≤ 83 := by omega
      dsimp [predPi44_98] at hp
      simp only [hlt84, ↓reduceIte, h69, hle83, and_self, Bool.and_eq_true, decide_eq_true_eq] at hp
      rw [cyc5Pi2_eq, cyc5Pi2_eq] at hp
      exact ⟨2, by decide, hp.1, hp.2⟩
    · have hlt84 : ¬(84 ≤ cyc5TrPos y ∧ cyc5TrPos y ≤ 98) := by omega
      have hlt69 : ¬(69 ≤ cyc5TrPos y ∧ cyc5TrPos y ≤ 83) := by omega
      have hle68 : cyc5TrPos y ≤ 68 := by omega
      dsimp [predPi44_98] at hp
      simp only [hlt84, hlt69, ↓reduceIte, hy.1, hle68, and_self, Bool.and_eq_true, decide_eq_true_eq] at hp
      rw [cyc5Pi3_eq, cyc5Pi3_eq] at hp
      exact ⟨3, by decide, hp.1, hp.2⟩

private theorem predPi26_43_all {x : Cyc5} (hx : 26 ≤ cyc5TrPos x ∧ cyc5TrPos x ≤ 43) :
    cyc5TrPos (((cyc5ModPiStep cyc5One)^[6]) x) < cyc5TrPos x ∧
    cyc5TrPos (((cyc5ModPiStep cyc5Zeta)^[6]) x) < cyc5TrPos x := by
  suffices hpos : ∀ y : Cyc5, 0 ≤ y.1 → 26 ≤ cyc5TrPos y ∧ cyc5TrPos y ≤ 43 →
      cyc5TrPos (((cyc5ModPiStep cyc5One)^[6]) y) < cyc5TrPos y ∧
      cyc5TrPos (((cyc5ModPiStep cyc5Zeta)^[6]) y) < cyc5TrPos y by
    by_cases hx0 : 0 ≤ x.1
    · exact hpos x hx0 hx
    · have hnx0 : 0 ≤ (cyc5Neg x).1 := by dsimp [cyc5Neg]; omega
      have hnt : 26 ≤ cyc5TrPos (cyc5Neg x) ∧ cyc5TrPos (cyc5Neg x) ≤ 43 := by
        rw [(cyc5TrPos_mul_torsion x).1]; exact hx
      obtain ⟨h1, h2⟩ := hpos (cyc5Neg x) hnx0 hnt
      rw [cyc5Pi_iter_neg, (cyc5TrPos_mul_torsion _).1, (cyc5TrPos_mul_torsion _).1] at h1 h2
      exact ⟨h1, h2⟩
  intro y hy0 hy
  have hb := cyc5TrPos_coord_bounds y
  have hc1 : -5 ≤ y.2.1 ∧ y.2.1 ≤ 5 := ⟨by nlinarith, by nlinarith⟩
  have hc2 : -5 ≤ y.2.2.1 ∧ y.2.2.1 ≤ 5 := ⟨by nlinarith, by nlinarith⟩
  have hc3 : -5 ≤ y.2.2.2 ∧ y.2.2.2 ≤ 5 := ⟨by nlinarith, by nlinarith⟩
  have w2 : -5 ≤ y.2.2.1 ∧ y.2.2.1 < -5 + ((11 : ℕ) : ℤ) := ⟨hc2.1, by omega⟩
  have w3 : -5 ≤ y.2.2.2 ∧ y.2.2.2 < -5 + ((11 : ℕ) : ℤ) := ⟨hc3.1, by omega⟩
  have ha0 : y.1 = 0 ∨ y.1 = 1 ∨ y.1 = 2 ∨ y.1 = 3 ∨ y.1 = 4 ∨ y.1 = 5 := by
    have h0b : y.1 ≤ 5 := by nlinarith
    omega
  have hp : predPi26_43 y = true := by
    rcases ha0 with h0 | h0 | h0 | h0 | h0 | h0
    · by_cases h1 : y.2.1 < -5 + ((6 : ℕ) : ℤ)
      · exact checkBandTight_sound pi26_b0a y h0 ⟨hc1.1, h1⟩ w2 w3
      · exact checkBandTight_sound pi26_b0b y h0 ⟨by omega, by omega⟩ w2 w3
    · by_cases h1 : y.2.1 < -5 + ((6 : ℕ) : ℤ)
      · exact checkBandTight_sound pi26_b1a y h0 ⟨hc1.1, h1⟩ w2 w3
      · exact checkBandTight_sound pi26_b1b y h0 ⟨by omega, by omega⟩ w2 w3
    · by_cases h1 : y.2.1 < -5 + ((6 : ℕ) : ℤ)
      · exact checkBandTight_sound pi26_b2a y h0 ⟨hc1.1, h1⟩ w2 w3
      · exact checkBandTight_sound pi26_b2b y h0 ⟨by omega, by omega⟩ w2 w3
    · exact checkBandTight_sound pi26_b3 y h0 ⟨hc1.1, by omega⟩ w2 w3
    · exact checkBandTight_sound pi26_b4 y h0 ⟨hc1.1, by omega⟩ w2 w3
    · exact checkBandTight_sound pi26_b5 y h0 ⟨hc1.1, by omega⟩ w2 w3
  dsimp [predPi26_43] at hp
  simp only [hy.1, hy.2, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp
  rw [← cyc5Pi6_eq, ← cyc5Pi6_eq]
  exact hp

private theorem predPiLe25_all {x : Cyc5} (hx : cyc5TrPos x ≤ 25) :
    ((cyc5ModPiStep cyc5One)^[10]) x ∈ cyc5Pi1Attractors ∧
    ((cyc5ModPiStep cyc5Zeta)^[10]) x ∈ cyc5PiZAttractors := by
  have hneg_att1 : ∀ u : Cyc5, u ∈ cyc5Pi1Attractors → cyc5Neg u ∈ cyc5Pi1Attractors := by decide
  have hneg_attz : ∀ u : Cyc5, u ∈ cyc5PiZAttractors → cyc5Neg u ∈ cyc5PiZAttractors := by decide
  suffices hpos : ∀ y : Cyc5, 0 ≤ y.1 → cyc5TrPos y ≤ 25 →
      ((cyc5ModPiStep cyc5One)^[10]) y ∈ cyc5Pi1Attractors ∧
      ((cyc5ModPiStep cyc5Zeta)^[10]) y ∈ cyc5PiZAttractors by
    by_cases hx0 : 0 ≤ x.1
    · exact hpos x hx0 hx
    · have hnx0 : 0 ≤ (cyc5Neg x).1 := by dsimp [cyc5Neg]; omega
      have hnt : cyc5TrPos (cyc5Neg x) ≤ 25 := by rw [(cyc5TrPos_mul_torsion x).1]; exact hx
      obtain ⟨h1, h2⟩ := hpos (cyc5Neg x) hnx0 hnt
      rw [cyc5Pi_iter_neg] at h1 h2
      have h1' := hneg_att1 _ h1
      have h2' := hneg_attz _ h2
      have hnn : ∀ z : Cyc5, cyc5Neg (cyc5Neg z) = z := fun ⟨a0, a1, a2, a3⟩ => by
        dsimp [cyc5Neg]; exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
      rw [hnn] at h1' h2'
      exact ⟨h1', h2'⟩
  intro y hy0 hy
  have hb := cyc5TrPos_coord_bounds y
  have hc1 : -4 ≤ y.2.1 ∧ y.2.1 ≤ 4 := ⟨by nlinarith, by nlinarith⟩
  have hc2 : -4 ≤ y.2.2.1 ∧ y.2.2.1 ≤ 4 := ⟨by nlinarith, by nlinarith⟩
  have hc3 : -4 ≤ y.2.2.2 ∧ y.2.2.2 ≤ 4 := ⟨by nlinarith, by nlinarith⟩
  have ha0 : y.1 = 0 ∨ y.1 = 1 ∨ y.1 = 2 ∨ y.1 = 3 ∨ y.1 = 4 := by
    have h0b : y.1 ≤ 4 := by nlinarith
    omega
  have hp : predPiLe25 y = true := by
    rcases ha0 with h0 | h0 | h0 | h0 | h0
    · exact checkSym3_sound pi_le25_0 y h0 hc1 hc2 hc3
    · exact checkSym3_sound pi_le25_1 y h0 hc1 hc2 hc3
    · exact checkSym3_sound pi_le25_2 y h0 hc1 hc2 hc3
    · exact checkSym3_sound pi_le25_3 y h0 hc1 hc2 hc3
    · exact checkSym3_sound pi_le25_4 y h0 hc1 hc2 hc3
  dsimp [predPiLe25] at hp
  simp only [hy, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp
  rw [← cyc5Pi10_eq, ← cyc5Pi10_eq]
  exact hp

theorem cyc5ModPiStep_shift_pi {m x q : Cyc5}
    (hx : (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) % 5 ≠ 0) :
    cyc5ModPiStep m (cyc5Add x (cyc5Mul cyc5Pi q)) =
      cyc5Add (cyc5ModPiStep m x) (cyc5Mul m q) := by
  have hpi_sum : ∀ z : Cyc5,
      ((cyc5Mul cyc5Pi z).1 + (cyc5Mul cyc5Pi z).2.1 +
        (cyc5Mul cyc5Pi z).2.2.1 + (cyc5Mul cyc5Pi z).2.2.2) % 5 = 0 := by
    intro ⟨z0, z1, z2, z3⟩; dsimp [cyc5Mul, cyc5Pi]; omega
  have hsum_add :
      ((cyc5Add x (cyc5Mul cyc5Pi q)).1 + (cyc5Add x (cyc5Mul cyc5Pi q)).2.1 +
        (cyc5Add x (cyc5Mul cyc5Pi q)).2.2.1 + (cyc5Add x (cyc5Mul cyc5Pi q)).2.2.2) % 5 ≠ 0 := by
    have hq := hpi_sum q
    dsimp [cyc5Add]
    omega
  unfold cyc5ModPiStep
  simp only [hx, hsum_add, ↓reduceIte]
  rw [cyc5Mul_add]
  have hcomm : cyc5Mul m (cyc5Mul cyc5Pi q) = cyc5Mul cyc5Pi (cyc5Mul m q) := by
    rw [← cyc5Mul_assoc, cyc5Mul_comm m cyc5Pi, cyc5Mul_assoc]
  rw [hcomm]
  have hrem : cyc5RemPi (cyc5Add (cyc5Mul m x) (cyc5Mul cyc5Pi (cyc5Mul m q))) =
      cyc5RemPi (cyc5Mul m x) := by
    have hq := hpi_sum (cyc5Mul m q)
    dsimp [cyc5RemPi, cyc5Add]
    have hmod : ((cyc5Mul m x).1 + (cyc5Mul cyc5Pi (cyc5Mul m q)).1 +
        ((cyc5Mul m x).2.1 + (cyc5Mul cyc5Pi (cyc5Mul m q)).2.1) +
        ((cyc5Mul m x).2.2.1 + (cyc5Mul cyc5Pi (cyc5Mul m q)).2.2.1) +
        ((cyc5Mul m x).2.2.2 + (cyc5Mul cyc5Pi (cyc5Mul m q)).2.2.2)) % 5 =
        ((cyc5Mul m x).1 + (cyc5Mul m x).2.1 + (cyc5Mul m x).2.2.1 + (cyc5Mul m x).2.2.2) % 5 := by omega
    rw [hmod]
  rw [hrem]
  have hsub : cyc5Sub (cyc5Add (cyc5Mul m x) (cyc5Mul cyc5Pi (cyc5Mul m q))) (cyc5RemPi (cyc5Mul m x)) =
      cyc5Add (cyc5Sub (cyc5Mul m x) (cyc5RemPi (cyc5Mul m x))) (cyc5Mul cyc5Pi (cyc5Mul m q)) := by
    dsimp [cyc5Sub, cyc5Add]; exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  rw [hsub]
  have hdiv_add : ∀ u v : Cyc5,
      (u.1 + u.2.1 + u.2.2.1 + u.2.2.2) % 5 = 0 →
      (v.1 + v.2.1 + v.2.2.1 + v.2.2.2) % 5 = 0 →
      cyc5DivPi (cyc5Add u v) = cyc5Add (cyc5DivPi u) (cyc5DivPi v) := by
    rintro ⟨u0, u1, u2, u3⟩ ⟨v0, v1, v2, v3⟩ hu hv
    dsimp [cyc5DivPi, cyc5Add] at hu hv ⊢
    have hsum : ((u0 + v0) + (u1 + v1) + (u2 + v2) + (u3 + v3)) / 5 =
        (u0 + u1 + u2 + u3) / 5 + (v0 + v1 + v2 + v3) / 5 := by omega
    rw [hsum]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  rw [hdiv_add _ _ (cyc5RemPi_div5 (cyc5Mul m x)) (hpi_sum (cyc5Mul m q)), cyc5DivPi_pi_mul]

def cyc5Pi1zCycle : ℕ → Cyc5
  | k =>
    if k % 4 = 0 then (0, -1, -1, 0)
    else if k % 4 = 1 then (0, 0, -1, -1)
    else if k % 4 = 2 then (0, 1, 1, 0)
    else (0, 0, 1, 1)

private theorem cyc5Pi1zCycle_step (k : ℕ) :
    cyc5ModPiStep cyc5OnePlusZeta (cyc5Pi1zCycle k) = cyc5Pi1zCycle (k + 1) ∧
    ((cyc5Pi1zCycle k).1 + (cyc5Pi1zCycle k).2.1 +
      (cyc5Pi1zCycle k).2.2.1 + (cyc5Pi1zCycle k).2.2.2) % 5 ≠ 0 ∧
    cyc5TrPos (cyc5Pi1zCycle k) = 3 := by
  have hk4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hk4 with h | h | h | h
  · have h1 : (k + 1) % 4 = 1 := by omega
    dsimp [cyc5Pi1zCycle]; simp only [h, h1, ↓reduceIte]; decide
  · have h1 : (k + 1) % 4 = 2 := by omega
    dsimp [cyc5Pi1zCycle]; simp only [h, h1, ↓reduceIte]; decide
  · have h1 : (k + 1) % 4 = 3 := by omega
    dsimp [cyc5Pi1zCycle]; simp only [h, h1, ↓reduceIte]; decide
  · have h1 : (k + 1) % 4 = 0 := by omega
    dsimp [cyc5Pi1zCycle]; simp only [h, h1, ↓reduceIte]; decide

/-- **Complete Classification of `mod π_5` (`N = 5`) Collatz on `ℤ[ζ_5]`**:
1. Torsion `mult = 1`: ALL `x : Cyc5` converge globally to exact `7` cycles (`17` pts: `5` fixed + two `6`-cycles).
2. Torsion `mult = ζ_5`: ALL `x : Cyc5` converge globally to exact `5` cycles (`13` pts: `1` fixed + two `2`-cycles + two `4`-cycles).
3. **Infinite-Order Circular Unit `1 + ζ_5` (`N = 1 < 5`!)**: explicit escaping sequence
   `c_0 + π_5^k ↦ c_k + (1 + ζ_5)^k` (`N((1+ζ_5)^k) = 1` yet `cyc5TrPos → ∞`, showing `N < 5`
   fails once Archimedean height grows!).
4. **Supercritical `u = 2` (`N = 16 > 5`)**: `1 + π_5^k ↦ 1 + 2^k` (`N = 5^k → 16^k`). -/
theorem cyc5ModPi_classification :
    -- (1) mult = 1 global convergence
    (cyc5Pi1Attractors.length = 17 ∧ cyc5Pi1Attractors.Nodup ∧
      (∀ u ∈ cyc5Pi1Attractors, cyc5ModPiStep cyc5One u ∈ cyc5Pi1Attractors) ∧
      (∀ x : Cyc5, ∃ k : ℕ, ((cyc5ModPiStep cyc5One)^[k]) x ∈ cyc5Pi1Attractors) ∧
      (∀ x : Cyc5, ∀ k : ℕ, 1 ≤ k → ((cyc5ModPiStep cyc5One)^[k]) x = x →
        x ∈ cyc5Pi1Attractors)) ∧
    -- (2) mult = zeta_5 global convergence
    (cyc5PiZAttractors.length = 13 ∧ cyc5PiZAttractors.Nodup ∧
      (∀ u ∈ cyc5PiZAttractors, cyc5ModPiStep cyc5Zeta u ∈ cyc5PiZAttractors) ∧
      (∀ x : Cyc5, ∃ k : ℕ, ((cyc5ModPiStep cyc5Zeta)^[k]) x ∈ cyc5PiZAttractors) ∧
      (∀ x : Cyc5, ∀ k : ℕ, 1 ≤ k → ((cyc5ModPiStep cyc5Zeta)^[k]) x = x →
        x ∈ cyc5PiZAttractors)) ∧
    -- (3) Infinite-order unit mult = 1 + zeta_5 unbounded escape (N = 1 < 5 yet tr -> infty)
    ((∀ k : ℕ, ((cyc5ModPiStep cyc5OnePlusZeta)^[k])
        (cyc5Add (0, -1, -1, 0) (cyc5Pow cyc5Pi k)) =
        cyc5Add (cyc5Pi1zCycle k) (cyc5Pow cyc5OnePlusZeta k) ∧
        cyc5Norm (cyc5Pow cyc5OnePlusZeta k) = 1) ∧
      (∀ B : ℤ, ∃ k : ℕ, B < cyc5TrPos (((cyc5ModPiStep cyc5OnePlusZeta)^[k])
        (cyc5Add (0, -1, -1, 0) (cyc5Pow cyc5Pi k))))) ∧
    -- (4) Supercritical mult = 2 (N = 16 > 5) escape
    (∀ k : ℕ, ((cyc5ModPiStep (2, 0, 0, 0))^[k])
        (cyc5Add cyc5One (cyc5Pow cyc5Pi k)) =
        cyc5Add cyc5One (cyc5Pow (2, 0, 0, 0) k) ∧
      cyc5Norm (cyc5Pow cyc5Pi k) = 5 ^ k ∧
      cyc5Norm (cyc5Pow (2, 0, 0, 0) k) = 16 ^ k) := by
  have hlist1 : cyc5Pi1Attractors.length = 17 ∧ cyc5Pi1Attractors.Nodup ∧
      (∀ u ∈ cyc5Pi1Attractors, cyc5ModPiStep cyc5One u ∈ cyc5Pi1Attractors) := by decide
  have hlistz : cyc5PiZAttractors.length = 13 ∧ cyc5PiZAttractors.Nodup ∧
      (∀ u ∈ cyc5PiZAttractors, cyc5ModPiStep cyc5Zeta u ∈ cyc5PiZAttractors) := by decide
  have hdesc1 : ∀ n : ℕ, ∀ x : Cyc5, (cyc5TrPos x).natAbs = n →
      ∃ k : ℕ, ((cyc5ModPiStep cyc5One)^[k]) x ∈ cyc5Pi1Attractors := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hle25 : cyc5TrPos x ≤ 25
      · exact ⟨10, (predPiLe25_all hle25).1⟩
      · by_cases hle43 : cyc5TrPos x ≤ 43
        · have hlt := (predPi26_43_all ⟨by omega, hle43⟩).1
          have hnn := cyc5TrPos_nonneg (((cyc5ModPiStep cyc5One)^[6]) x)
          have hlt_nat : (cyc5TrPos (((cyc5ModPiStep cyc5One)^[6]) x)).natAbs < n := by omega
          rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
          exact ⟨k + 6, by rw [Function.iterate_add_apply]; exact hk⟩
        · by_cases hle98 : cyc5TrPos x ≤ 98
          · obtain ⟨s, hs, hlt, _⟩ := predPi44_98_all ⟨by omega, hle98⟩
            have hnn := cyc5TrPos_nonneg (((cyc5ModPiStep cyc5One)^[s]) x)
            have hlt_nat : (cyc5TrPos (((cyc5ModPiStep cyc5One)^[s]) x)).natAbs < n := by omega
            rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
            exact ⟨k + s, by rw [Function.iterate_add_apply]; exact hk⟩
          · have hlt := cyc5ModPiStep_torsion_drop (x := x) (Or.inl rfl) (by omega)
            have hnn := cyc5TrPos_nonneg (cyc5ModPiStep cyc5One x)
            have hlt_nat : (cyc5TrPos (cyc5ModPiStep cyc5One x)).natAbs < n := by omega
            rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
            exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdescz : ∀ n : ℕ, ∀ x : Cyc5, (cyc5TrPos x).natAbs = n →
      ∃ k : ℕ, ((cyc5ModPiStep cyc5Zeta)^[k]) x ∈ cyc5PiZAttractors := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hle25 : cyc5TrPos x ≤ 25
      · exact ⟨10, (predPiLe25_all hle25).2⟩
      · by_cases hle43 : cyc5TrPos x ≤ 43
        · have hlt := (predPi26_43_all ⟨by omega, hle43⟩).2
          have hnn := cyc5TrPos_nonneg (((cyc5ModPiStep cyc5Zeta)^[6]) x)
          have hlt_nat : (cyc5TrPos (((cyc5ModPiStep cyc5Zeta)^[6]) x)).natAbs < n := by omega
          rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
          exact ⟨k + 6, by rw [Function.iterate_add_apply]; exact hk⟩
        · by_cases hle98 : cyc5TrPos x ≤ 98
          · obtain ⟨s, hs, _, hlt⟩ := predPi44_98_all ⟨by omega, hle98⟩
            have hnn := cyc5TrPos_nonneg (((cyc5ModPiStep cyc5Zeta)^[s]) x)
            have hlt_nat : (cyc5TrPos (((cyc5ModPiStep cyc5Zeta)^[s]) x)).natAbs < n := by omega
            rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
            exact ⟨k + s, by rw [Function.iterate_add_apply]; exact hk⟩
          · have hlt := cyc5ModPiStep_torsion_drop (x := x) (Or.inr rfl) (by omega)
            have hnn := cyc5TrPos_nonneg (cyc5ModPiStep cyc5Zeta x)
            have hlt_nat : (cyc5TrPos (cyc5ModPiStep cyc5Zeta x)).natAbs < n := by omega
            rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
            exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hall1 : ∀ x : Cyc5, ∃ k : ℕ, ((cyc5ModPiStep cyc5One)^[k]) x ∈ cyc5Pi1Attractors :=
    fun x => hdesc1 _ x rfl
  have hallz : ∀ x : Cyc5, ∃ k : ℕ, ((cyc5ModPiStep cyc5Zeta)^[k]) x ∈ cyc5PiZAttractors :=
    fun x => hdescz _ x rfl
  have hinv1 : ∀ u ∈ cyc5Pi1Attractors, ∀ m : ℕ,
      ((cyc5ModPiStep cyc5One)^[m]) u ∈ cyc5Pi1Attractors := by
    intro u hu m; induction m generalizing u with
    | zero => exact hu
    | succ m ih => rw [Function.iterate_succ_apply]; exact ih _ (hlist1.2.2 u hu)
  have hinvz : ∀ u ∈ cyc5PiZAttractors, ∀ m : ℕ,
      ((cyc5ModPiStep cyc5Zeta)^[m]) u ∈ cyc5PiZAttractors := by
    intro u hu m; induction m generalizing u with
    | zero => exact hu
    | succ m ih => rw [Function.iterate_succ_apply]; exact ih _ (hlistz.2.2 u hu)
  have h1z_gen : ∀ j k : ℕ,
      ((cyc5ModPiStep cyc5OnePlusZeta)^[j])
        (cyc5Add (cyc5Pi1zCycle 0) (cyc5Mul (cyc5Pow cyc5OnePlusZeta 0) (cyc5Pow cyc5Pi (j + k)))) =
        cyc5Add (cyc5Pi1zCycle j) (cyc5Mul (cyc5Pow cyc5OnePlusZeta j) (cyc5Pow cyc5Pi k)) := by
    intro j k
    induction j generalizing k with
    | zero => simp [cyc5Pow, cyc5Mul_one_left]
    | succ j ih =>
      have hprev := ih (k + 1)
      rw [show j + (k + 1) = j + 1 + k by omega] at hprev
      rw [Function.iterate_succ_apply', hprev]
      have hst := cyc5Pi1zCycle_step j
      have hpow_pi : cyc5Pow cyc5Pi (k + 1) = cyc5Mul cyc5Pi (cyc5Pow cyc5Pi k) := cyc5Pow_succ' _ k
      rw [hpow_pi]
      have hassoc : cyc5Mul (cyc5Pow cyc5OnePlusZeta j) (cyc5Mul cyc5Pi (cyc5Pow cyc5Pi k)) =
          cyc5Mul cyc5Pi (cyc5Mul (cyc5Pow cyc5OnePlusZeta j) (cyc5Pow cyc5Pi k)) := by
        rw [← cyc5Mul_assoc, cyc5Mul_comm _ cyc5Pi, cyc5Mul_assoc]
      rw [hassoc, cyc5ModPiStep_shift_pi hst.2.1, hst.1]
      have hassoc2 : cyc5Mul cyc5OnePlusZeta (cyc5Mul (cyc5Pow cyc5OnePlusZeta j) (cyc5Pow cyc5Pi k)) =
          cyc5Mul (cyc5Pow cyc5OnePlusZeta (j + 1)) (cyc5Pow cyc5Pi k) := by
        rw [← cyc5Mul_assoc, ← cyc5Pow_succ']
      rw [hassoc2]
  have h1z_orb : ∀ k : ℕ, ((cyc5ModPiStep cyc5OnePlusZeta)^[k])
      (cyc5Add (0, -1, -1, 0) (cyc5Pow cyc5Pi k)) =
      cyc5Add (cyc5Pi1zCycle k) (cyc5Pow cyc5OnePlusZeta k) ∧
      cyc5Norm (cyc5Pow cyc5OnePlusZeta k) = 1 := by
    intro k
    have h := h1z_gen k 0
    simp only [Nat.add_zero, cyc5Pow, cyc5Mul_one_left, cyc5Mul_one_right] at h
    exact ⟨h, cyc5_circular_unit_height_explosion.1 k⟩
  have h1z_div : ∀ B : ℤ, ∃ k : ℕ, B < cyc5TrPos (((cyc5ModPiStep cyc5OnePlusZeta)^[k])
      (cyc5Add (0, -1, -1, 0) (cyc5Pow cyc5Pi k))) := by
    intro B
    obtain ⟨k0, hk0⟩ := cyc5_circular_unit_height_explosion.2.2 (max (4 * B + 1) 25)
    refine ⟨k0, ?_⟩
    have hc_tr := (cyc5Pi1zCycle_step k0).2.2
    rw [(h1z_orb k0).1, cyc5TrPos_add, cyc5Bilin2_symm (cyc5Pi1zCycle k0), hc_tr]
    have hcs := cyc5Bilin2_sq_le (cyc5Pow cyc5OnePlusZeta k0) (cyc5Pi1zCycle k0)
    rw [hc_tr] at hcs
    have hw : 25 < cyc5TrPos (cyc5Pow cyc5OnePlusZeta k0) := lt_of_le_of_lt (le_max_right _ _) hk0
    have h4B : 4 * B + 1 < cyc5TrPos (cyc5Pow cyc5OnePlusZeta k0) := lt_of_le_of_lt (le_max_left _ _) hk0
    have hbi : -3 * cyc5TrPos (cyc5Pow cyc5OnePlusZeta k0) ≤
        4 * cyc5Bilin2 (cyc5Pow cyc5OnePlusZeta k0) (cyc5Pi1zCycle k0) := by
      by_contra hlt
      have hneg : 4 * cyc5Bilin2 (cyc5Pow cyc5OnePlusZeta k0) (cyc5Pi1zCycle k0) +
          3 * cyc5TrPos (cyc5Pow cyc5OnePlusZeta k0) < 0 := by omega
      have hpos : 0 < 3 * cyc5TrPos (cyc5Pow cyc5OnePlusZeta k0) -
          4 * cyc5Bilin2 (cyc5Pow cyc5OnePlusZeta k0) (cyc5Pi1zCycle k0) := by omega
      nlinarith
    omega
  have h2_gen : ∀ j k : ℕ,
      ((cyc5ModPiStep (2, 0, 0, 0))^[j])
        (cyc5Add cyc5One (cyc5Mul (cyc5Pow (2, 0, 0, 0) 0) (cyc5Pow cyc5Pi (j + k)))) =
        cyc5Add cyc5One (cyc5Mul (cyc5Pow (2, 0, 0, 0) j) (cyc5Pow cyc5Pi k)) := by
    intro j k
    induction j generalizing k with
    | zero => simp [cyc5Pow, cyc5Mul_one_left]
    | succ j ih =>
      have hprev := ih (k + 1)
      rw [show j + (k + 1) = j + 1 + k by omega] at hprev
      rw [Function.iterate_succ_apply', hprev]
      have hfix : cyc5ModPiStep (2, 0, 0, 0) cyc5One = cyc5One := by decide
      have hsum1 : ((cyc5One.1 + cyc5One.2.1 + cyc5One.2.2.1 + cyc5One.2.2.2) : ℤ) % 5 ≠ 0 := by decide
      have hpow_pi : cyc5Pow cyc5Pi (k + 1) = cyc5Mul cyc5Pi (cyc5Pow cyc5Pi k) := cyc5Pow_succ' _ k
      rw [hpow_pi]
      have hassoc : cyc5Mul (cyc5Pow (2, 0, 0, 0) j) (cyc5Mul cyc5Pi (cyc5Pow cyc5Pi k)) =
          cyc5Mul cyc5Pi (cyc5Mul (cyc5Pow (2, 0, 0, 0) j) (cyc5Pow cyc5Pi k)) := by
        rw [← cyc5Mul_assoc, cyc5Mul_comm _ cyc5Pi, cyc5Mul_assoc]
      rw [hassoc, cyc5ModPiStep_shift_pi hsum1, hfix]
      have hassoc2 : cyc5Mul (2, 0, 0, 0) (cyc5Mul (cyc5Pow (2, 0, 0, 0) j) (cyc5Pow cyc5Pi k)) =
          cyc5Mul (cyc5Pow (2, 0, 0, 0) (j + 1)) (cyc5Pow cyc5Pi k) := by
        rw [← cyc5Mul_assoc, ← cyc5Pow_succ']
      rw [hassoc2]
  have h2_orb : ∀ k : ℕ, ((cyc5ModPiStep (2, 0, 0, 0))^[k])
      (cyc5Add cyc5One (cyc5Pow cyc5Pi k)) =
      cyc5Add cyc5One (cyc5Pow (2, 0, 0, 0) k) ∧
      cyc5Norm (cyc5Pow cyc5Pi k) = 5 ^ k ∧
      cyc5Norm (cyc5Pow (2, 0, 0, 0) k) = 16 ^ k := by
    intro k
    have h := h2_gen k 0
    simp only [Nat.add_zero, cyc5Pow, cyc5Mul_one_left, cyc5Mul_one_right] at h
    refine ⟨h, ?_, ?_⟩
    · rw [cyc5Norm_pow, show cyc5Norm cyc5Pi = 5 by decide]
    · rw [cyc5Norm_pow, show cyc5Norm (2, 0, 0, 0) = 16 by decide]
  refine ⟨⟨hlist1.1, hlist1.2.1, hlist1.2.2, hall1, ?_⟩,
    ⟨hlistz.1, hlistz.2.1, hlistz.2.2, hallz, ?_⟩,
    ⟨h1z_orb, h1z_div⟩, h2_orb⟩
  · intro x k hk heq
    rcases hall1 x with ⟨m, hm⟩
    have hper : ∀ t : ℕ, ((cyc5ModPiStep cyc5One)^[t * k]) x = x := by
      intro t; induction t with
      | zero => simp
      | succ t ih => rw [Nat.succ_mul, Function.iterate_add_apply, heq, ih]
    obtain ⟨t, ht⟩ : ∃ t : ℕ, m ≤ t * k := ⟨m, Nat.le_mul_of_pos_right m hk⟩
    rw [← hper t, show t * k = (t * k - m) + m by omega, Function.iterate_add_apply]
    exact hinv1 _ hm (t * k - m)
  · intro x k hk heq
    rcases hallz x with ⟨m, hm⟩
    have hper : ∀ t : ℕ, ((cyc5ModPiStep cyc5Zeta)^[t * k]) x = x := by
      intro t; induction t with
      | zero => simp
      | succ t ih => rw [Nat.succ_mul, Function.iterate_add_apply, heq, ih]
    obtain ⟨t, ht⟩ : ∃ t : ℕ, m ≤ t * k := ⟨m, Nat.le_mul_of_pos_right m hk⟩
    rw [← hper t, show t * k = (t * k - m) + m by omega, Function.iterate_add_apply]
    exact hinvz _ hm (t * k - m)

/-!
### Inert `mod 2` (`𝔽_{16}`, `N = 16`) & Inert `mod 3` (`𝔽_{81}`, `N = 81`) Collatz Dynamics
-/

def cyc5Div2 (x : Cyc5) : Cyc5 := (x.1 / 2, x.2.1 / 2, x.2.2.1 / 2, x.2.2.2 / 2)
def cyc5Rem2 (x : Cyc5) : Cyc5 := (x.1 % 2, x.2.1 % 2, x.2.2.1 % 2, x.2.2.2 % 2)

def cyc5Mod2Step (m x : Cyc5) : Cyc5 :=
  if x.1 % 2 = 0 ∧ x.2.1 % 2 = 0 ∧ x.2.2.1 % 2 = 0 ∧ x.2.2.2 % 2 = 0 then cyc5Div2 x
  else cyc5Div2 (cyc5Mul m x)

theorem cyc5TrPos_div2_eq (y : Cyc5) :
    4 * cyc5TrPos (cyc5Div2 y) = cyc5TrPos (cyc5Add y (cyc5Neg (cyc5Rem2 y))) := by
  have heq : cyc5Add y (cyc5Neg (cyc5Rem2 y)) = cyc5Scale 2 (cyc5Div2 y) := by
    dsimp [cyc5Add, cyc5Neg, cyc5Rem2, cyc5Scale, cyc5Div2]
    simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega⟩
  rw [heq]
  rcases cyc5Div2 y with ⟨q0, q1, q2, q3⟩
  dsimp [cyc5TrPos, cyc5Scale]; ring

private theorem cyc5Rem2_trPos_le (y : Cyc5) : cyc5TrPos (cyc5Neg (cyc5Rem2 y)) ≤ 3 := by
  rw [(cyc5TrPos_mul_torsion (cyc5Rem2 y)).1]
  have h0 : y.1 % 2 = 0 ∨ y.1 % 2 = 1 := by omega
  have h1 : y.2.1 % 2 = 0 ∨ y.2.1 % 2 = 1 := by omega
  have h2 : y.2.2.1 % 2 = 0 ∨ y.2.2.1 % 2 = 1 := by omega
  have h3 : y.2.2.2 % 2 = 0 ∨ y.2.2.2 % 2 = 1 := by omega
  rcases h0 with a | a <;> rcases h1 with b | b <;>
    rcases h2 with c | c <;> rcases h3 with d | d <;>
    · dsimp [cyc5Rem2]; rw [a, b, c, d]; decide

theorem cyc5Mod2_torsion_drop {m x : Cyc5}
    (hm : m = cyc5One ∨ m = cyc5Neg cyc5One ∨ m = cyc5Zeta) (hx : 4 ≤ cyc5TrPos x) :
    cyc5TrPos (cyc5Mod2Step m x) < cyc5TrPos x := by
  unfold cyc5Mod2Step
  split_ifs with hdiv
  · have heq : x = cyc5Scale 2 (cyc5Div2 x) := by
      dsimp [cyc5Scale, cyc5Div2]
      exact Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
    have h4 : 4 * cyc5TrPos (cyc5Div2 x) = cyc5TrPos x := by
      conv_rhs => rw [heq]
      rcases cyc5Div2 x with ⟨q0, q1, q2, q3⟩
      dsimp [cyc5TrPos, cyc5Scale]; ring
    omega
  · set y := cyc5Mul m x
    have hy : cyc5TrPos y = cyc5TrPos x := by
      rcases hm with rfl | rfl | rfl
      · rw [show y = cyc5Mul cyc5One x from rfl, cyc5Mul_one_left]
      · have hneg : cyc5Mul (cyc5Neg cyc5One) x = cyc5Neg x := by
          rcases x with ⟨a0, a1, a2, a3⟩
          dsimp [cyc5Mul, cyc5Neg, cyc5One]
          exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
        rw [show y = cyc5Mul (cyc5Neg cyc5One) x from rfl, hneg]
        exact (cyc5TrPos_mul_torsion x).1
      · exact (cyc5TrPos_mul_torsion x).2
    have h4d := cyc5TrPos_div2_eq y
    exact @cyc5TrPos_drop_of_bounds (cyc5Div2 y) y (cyc5Neg (cyc5Rem2 y)) x 1 4 1 1 3
      (by omega) (by omega)
      (cyc5Rem2_trPos_le y) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by nlinarith)

theorem cyc5Mod2_golden_unit_drop {m x : Cyc5}
    (hm : m = cyc5OnePlusZeta ∨ m = cyc5Phi) (hx : 26 ≤ cyc5TrPos x) :
    cyc5TrPos (cyc5Mod2Step m x) < cyc5TrPos x := by
  unfold cyc5Mod2Step
  split_ifs with hdiv
  · have heq : x = cyc5Scale 2 (cyc5Div2 x) := by
      dsimp [cyc5Scale, cyc5Div2]
      exact Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
    have h4 : 4 * cyc5TrPos (cyc5Div2 x) = cyc5TrPos x := by
      conv_rhs => rw [heq]
      rcases cyc5Div2 x with ⟨q0, q1, q2, q3⟩
      dsimp [cyc5TrPos, cyc5Scale]; ring
    omega
  · set y := cyc5Mul m x
    have hm_bd : 4 * cyc5TrPos y ≤ 11 * cyc5TrPos x := by
      rcases hm with rfl | rfl
      · exact (cyc5TrPos_mul_onePlusZeta_and_phi_bound x).1
      · exact (cyc5TrPos_mul_onePlusZeta_and_phi_bound x).2
    have h4d := cyc5TrPos_div2_eq y
    exact @cyc5TrPos_drop_of_bounds (cyc5Div2 y) y (cyc5Neg (cyc5Rem2 y)) x 1 4 11 4 3
      (by omega) hm_bd
      (cyc5Rem2_trPos_le y) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by nlinarith)

/-- **Bounded-Ball Contraction of `mod 2` (`N = 16`) Collatz for Ramified Multiplier `π_5` (`N = 5`)**:
every `x` with `326 ≤ cyc5TrPos x` drops strictly into `{x | cyc5TrPos x ≤ 325}`! -/
theorem cyc5Mod2_pi_bounded_ball_drop {x : Cyc5} (hx : 326 ≤ cyc5TrPos x) :
    cyc5TrPos (cyc5Mod2Step cyc5Pi x) < cyc5TrPos x := by
  unfold cyc5Mod2Step
  split_ifs with hdiv
  · have heq : x = cyc5Scale 2 (cyc5Div2 x) := by
      dsimp [cyc5Scale, cyc5Div2]
      exact Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
    have h4 : 4 * cyc5TrPos (cyc5Div2 x) = cyc5TrPos x := by
      conv_rhs => rw [heq]
      rcases cyc5Div2 x with ⟨q0, q1, q2, q3⟩
      dsimp [cyc5TrPos, cyc5Scale]; ring
    omega
  · set y := cyc5Mul cyc5Pi x
    have h4d := cyc5TrPos_div2_eq y
    exact @cyc5TrPos_drop_of_bounds (cyc5Div2 y) y (cyc5Neg (cyc5Rem2 y)) x 1 4 29 8 3
      (by omega)
      (cyc5TrPos_mul_pi_bound x) (cyc5Rem2_trPos_le y)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by nlinarith)

def cyc5Mod2OneFixed : List Cyc5 :=
  [(-1, -1, -1, -1), (-1, -1, -1, 0), (-1, -1, 0, -1), (-1, -1, 0, 0),
   (-1, 0, -1, -1), (-1, 0, -1, 0), (-1, 0, 0, -1), (-1, 0, 0, 0),
   (0, -1, -1, -1), (0, -1, -1, 0), (0, -1, 0, -1), (0, -1, 0, 0),
   (0, 0, -1, -1), (0, 0, -1, 0), (0, 0, 0, -1), (0, 0, 0, 0)]

def cyc5Mod2PhiAttractors : List Cyc5 :=
  [(-2, -3, -2, 0), (-2, -2, 0, 1), (-1, -3, -3, -1), (-1, -2, -2, -1),
   (-1, -2, -1, 0), (-1, -1, -1, 0), (-1, -1, 0, 0), (-1, 0, 1, 1),
   (0, -2, -3, -2), (0, -1, -2, -1), (0, -1, -1, -1), (0, 0, -1, -1),
   (0, 0, 0, 0), (0, 1, 1, 0), (1, 0, -2, -2), (1, 1, 0, -1),
   (-1, -1, -1, -1), (0, -1, -1, 0)]

def cyc5Mod2PiFixed : List Cyc5 :=
  [(-2, -1, -1, -2), (-2, 0, -1, -1), (-1, -1, -1, -1), (-1, -1, 0, -1),
   (-1, 0, -1, -1), (-1, 0, -1, 0), (-1, 0, 0, 0), (-1, 1, -1, 0),
   (0, -1, 0, 0), (0, 0, -1, 0), (0, 0, 0, 0), (0, 0, 0, 1),
   (0, 1, -1, 1), (0, 1, 0, 1), (1, 0, 0, 1), (1, 1, 0, 2)]

private def cyc5Mod2Step2 (m x : Cyc5) : Cyc5 :=
  cyc5Mod2Step m (cyc5Mod2Step m x)

private def cyc5Mod2Step5 (m x : Cyc5) : Cyc5 :=
  cyc5Mod2Step m (cyc5Mod2Step m (cyc5Mod2Step m (cyc5Mod2Step m (cyc5Mod2Step m x))))

private def cyc5Mod2Step11 (m x : Cyc5) : Cyc5 :=
  cyc5Mod2Step m (cyc5Mod2Step5 m (cyc5Mod2Step5 m x))

private theorem cyc5Mod2Step2_eq (m x : Cyc5) :
    cyc5Mod2Step2 m x = ((cyc5Mod2Step m)^[2]) x :=
  step2_eq_iter (cyc5Mod2Step m) x

private theorem cyc5Mod2Step5_eq (m x : Cyc5) :
    cyc5Mod2Step5 m x = ((cyc5Mod2Step m)^[5]) x :=
  step5_eq_iter (cyc5Mod2Step m) x

private theorem cyc5Mod2Step11_eq (m x : Cyc5) :
    cyc5Mod2Step11 m x = ((cyc5Mod2Step m)^[11]) x :=
  step11_eq_iter (cyc5Mod2Step m) x

private theorem mod2_torsion_small_bool :
    checkSym4 1 (fun x =>
      if cyc5TrPos x ≤ 3 then
        decide (cyc5Mod2Step cyc5One x ∈ cyc5Mod2OneFixed) &&
        decide (cyc5Mod2Step2 (cyc5Neg cyc5One) x = cyc5Zero) &&
        decide (cyc5Mod2Step5 cyc5Zeta x = cyc5Zero)
      else true) = true := by
  decide

private def predMod2Golden19_25 (x : Cyc5) : Bool :=
  let t := cyc5TrPos x
  if 19 ≤ t ∧ t ≤ 25 then
    decide (cyc5TrPos (cyc5Mod2Step cyc5OnePlusZeta x) < t) &&
    decide (cyc5TrPos (cyc5Mod2Step cyc5Phi x) < t)
  else true

private def predMod2GoldenLe18 (x : Cyc5) : Bool :=
  if cyc5TrPos x ≤ 18 then
    decide (cyc5Mod2Step11 cyc5OnePlusZeta x = cyc5Zero) &&
    decide (cyc5Mod2Step5 cyc5Phi x ∈ cyc5Mod2PhiAttractors)
  else true

private theorem m2_19_m4 : checkSym3 4 (-4) predMod2Golden19_25 = true := by decide
private theorem m2_19_m3 : checkSym3 4 (-3) predMod2Golden19_25 = true := by decide
private theorem m2_19_m2 : checkSym3 4 (-2) predMod2Golden19_25 = true := by decide
private theorem m2_19_m1 : checkSym3 4 (-1) predMod2Golden19_25 = true := by decide
private theorem m2_19_z0 : checkSym3 4 0 predMod2Golden19_25 = true := by decide
private theorem m2_19_p1 : checkSym3 4 1 predMod2Golden19_25 = true := by decide
private theorem m2_19_p2 : checkSym3 4 2 predMod2Golden19_25 = true := by decide
private theorem m2_19_p3 : checkSym3 4 3 predMod2Golden19_25 = true := by decide
private theorem m2_19_p4 : checkSym3 4 4 predMod2Golden19_25 = true := by decide

private theorem m2_le18_m3 : checkSym3 3 (-3) predMod2GoldenLe18 = true := by decide
private theorem m2_le18_m2 : checkSym3 3 (-2) predMod2GoldenLe18 = true := by decide
private theorem m2_le18_m1 : checkSym3 3 (-1) predMod2GoldenLe18 = true := by decide
private theorem m2_le18_z0 : checkSym3 3 0 predMod2GoldenLe18 = true := by decide
private theorem m2_le18_p1 : checkSym3 3 1 predMod2GoldenLe18 = true := by decide
private theorem m2_le18_p2 : checkSym3 3 2 predMod2GoldenLe18 = true := by decide
private theorem m2_le18_p3 : checkSym3 3 3 predMod2GoldenLe18 = true := by decide

private theorem predMod2Golden19_25_all {x : Cyc5} (hx : 19 ≤ cyc5TrPos x ∧ cyc5TrPos x ≤ 25) :
    cyc5TrPos (cyc5Mod2Step cyc5OnePlusZeta x) < cyc5TrPos x ∧
    cyc5TrPos (cyc5Mod2Step cyc5Phi x) < cyc5TrPos x := by
  have hb := cyc5TrPos_coord_bounds x
  have hc0 : -4 ≤ x.1 ∧ x.1 ≤ 4 := ⟨by nlinarith, by nlinarith⟩
  have hc1 : -4 ≤ x.2.1 ∧ x.2.1 ≤ 4 := ⟨by nlinarith, by nlinarith⟩
  have hc2 : -4 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 4 := ⟨by nlinarith, by nlinarith⟩
  have hc3 : -4 ≤ x.2.2.2 ∧ x.2.2.2 ≤ 4 := ⟨by nlinarith, by nlinarith⟩
  have ha0 : x.1 = -4 ∨ x.1 = -3 ∨ x.1 = -2 ∨ x.1 = -1 ∨ x.1 = 0 ∨
      x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 := by omega
  have hp : predMod2Golden19_25 x = true := by
    rcases ha0 with h | h | h | h | h | h | h | h | h
    · exact checkSym3_sound m2_19_m4 x h hc1 hc2 hc3
    · exact checkSym3_sound m2_19_m3 x h hc1 hc2 hc3
    · exact checkSym3_sound m2_19_m2 x h hc1 hc2 hc3
    · exact checkSym3_sound m2_19_m1 x h hc1 hc2 hc3
    · exact checkSym3_sound m2_19_z0 x h hc1 hc2 hc3
    · exact checkSym3_sound m2_19_p1 x h hc1 hc2 hc3
    · exact checkSym3_sound m2_19_p2 x h hc1 hc2 hc3
    · exact checkSym3_sound m2_19_p3 x h hc1 hc2 hc3
    · exact checkSym3_sound m2_19_p4 x h hc1 hc2 hc3
  dsimp [predMod2Golden19_25] at hp
  simp only [hx.1, hx.2, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact hp

private theorem predMod2GoldenLe18_all {x : Cyc5} (hx : cyc5TrPos x ≤ 18) :
    ((cyc5Mod2Step cyc5OnePlusZeta)^[11]) x = cyc5Zero ∧
    ((cyc5Mod2Step cyc5Phi)^[5]) x ∈ cyc5Mod2PhiAttractors := by
  have hb := cyc5TrPos_coord_bounds x
  have hc1 : -3 ≤ x.2.1 ∧ x.2.1 ≤ 3 := ⟨by nlinarith, by nlinarith⟩
  have hc2 : -3 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 3 := ⟨by nlinarith, by nlinarith⟩
  have hc3 : -3 ≤ x.2.2.2 ∧ x.2.2.2 ≤ 3 := ⟨by nlinarith, by nlinarith⟩
  have ha0 : x.1 = -3 ∨ x.1 = -2 ∨ x.1 = -1 ∨ x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 := by
    have hc0 : -3 ≤ x.1 ∧ x.1 ≤ 3 := ⟨by nlinarith, by nlinarith⟩
    omega
  have hp : predMod2GoldenLe18 x = true := by
    rcases ha0 with h | h | h | h | h | h | h
    · exact checkSym3_sound m2_le18_m3 x h hc1 hc2 hc3
    · exact checkSym3_sound m2_le18_m2 x h hc1 hc2 hc3
    · exact checkSym3_sound m2_le18_m1 x h hc1 hc2 hc3
    · exact checkSym3_sound m2_le18_z0 x h hc1 hc2 hc3
    · exact checkSym3_sound m2_le18_p1 x h hc1 hc2 hc3
    · exact checkSym3_sound m2_le18_p2 x h hc1 hc2 hc3
    · exact checkSym3_sound m2_le18_p3 x h hc1 hc2 hc3
  dsimp [predMod2GoldenLe18] at hp
  simp only [hx, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp
  rw [← cyc5Mod2Step11_eq, ← cyc5Mod2Step5_eq]
  exact hp

theorem cyc5Mod2Step_shift_two {m x q : Cyc5}
    (hx : ¬(x.1 % 2 = 0 ∧ x.2.1 % 2 = 0 ∧ x.2.2.1 % 2 = 0 ∧ x.2.2.2 % 2 = 0)) :
    cyc5Mod2Step m (cyc5Add x (cyc5Scale 2 q)) =
      cyc5Add (cyc5Mod2Step m x) (cyc5Mul m q) := by
  have hodd : ¬((cyc5Add x (cyc5Scale 2 q)).1 % 2 = 0 ∧
      (cyc5Add x (cyc5Scale 2 q)).2.1 % 2 = 0 ∧
      (cyc5Add x (cyc5Scale 2 q)).2.2.1 % 2 = 0 ∧
      (cyc5Add x (cyc5Scale 2 q)).2.2.2 % 2 = 0) := by
    dsimp [cyc5Add, cyc5Scale]; omega
  unfold cyc5Mod2Step
  simp only [hx, hodd, ↓reduceIte]
  have hmul : cyc5Mul m (cyc5Add x (cyc5Scale 2 q)) =
      cyc5Add (cyc5Mul m x) (cyc5Scale 2 (cyc5Mul m q)) := by
    rcases m with ⟨m0, m1, m2, m3⟩; rcases x with ⟨a0, a1, a2, a3⟩; rcases q with ⟨q0, q1, q2, q3⟩
    dsimp [cyc5Mul, cyc5Add, cyc5Scale]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  rw [hmul]
  dsimp [cyc5Div2, cyc5Add, cyc5Scale]
  simp only [Prod.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem int_sq_le_bound {a : ℤ} (b : ℕ) (h : a ^ 2 < ((b : ℤ) + 1) ^ 2) :
    -(b : ℤ) ≤ a ∧ a ≤ (b : ℤ) := by
  by_contra hnot
  rcases not_and_or.mp hnot with hlo | hhi
  · have ha : a ≤ -((b : ℤ) + 1) := by omega
    have : ((b : ℤ) + 1) ^ 2 ≤ a ^ 2 := by nlinarith
    omega
  · have ha : (b : ℤ) + 1 ≤ a := by omega
    have : ((b : ℤ) + 1) ^ 2 ≤ a ^ 2 := by nlinarith
    omega

/-- **Complete Classification of Inert `mod 2` (`𝔽_{16}`, `N = 16`) Collatz on `ℤ[ζ_5]`**:
- Torsion `1` (`16` fixed pts), `-1` (`{0}`), `ζ_5` (`{0}`), circular unit `1 + ζ_5` (`{0}`!), golden
  unit `φ` (`18` pts / `17` cycles): ALL converge globally across `ℤ[ζ_5]`.
- Ramified `π_5` (`N = 5 < 16`): global bounded-ball contraction into `{cyc5TrPos x ≤ 325}`, `0`
  cycles with `326 ≤ cyc5TrPos x`, plus `16` fixed points.
- Supercritical `3` (`N = 81 > 16`): `1 + 2^k ↦ 1 + 3^k` (`N = 16^k → 81^k`). -/
theorem cyc5Mod2_classification :
    -- (1) Torsion 1, -1, zeta_5 global convergence
    (cyc5Mod2OneFixed.length = 16 ∧ cyc5Mod2OneFixed.Nodup ∧
      (∀ u ∈ cyc5Mod2OneFixed, cyc5Mod2Step cyc5One u = u) ∧
      (∀ x : Cyc5, ∃ k : ℕ, ((cyc5Mod2Step cyc5One)^[k]) x ∈ cyc5Mod2OneFixed) ∧
      (∀ x : Cyc5, ∃ k : ℕ, ((cyc5Mod2Step (cyc5Neg cyc5One))^[k]) x = cyc5Zero) ∧
      (∀ x : Cyc5, ∃ k : ℕ, ((cyc5Mod2Step cyc5Zeta)^[k]) x = cyc5Zero)) ∧
    -- (2) Circular unit 1 + zeta_5 & golden unit phi global convergence (|sig_j|^2 < 4)
    ((∀ x : Cyc5, ∃ k : ℕ, ((cyc5Mod2Step cyc5OnePlusZeta)^[k]) x = cyc5Zero) ∧
      cyc5Mod2PhiAttractors.length = 18 ∧ cyc5Mod2PhiAttractors.Nodup ∧
      (∀ u ∈ cyc5Mod2PhiAttractors, cyc5Mod2Step cyc5Phi u ∈ cyc5Mod2PhiAttractors) ∧
      (∀ x : Cyc5, ∃ k : ℕ, ((cyc5Mod2Step cyc5Phi)^[k]) x ∈ cyc5Mod2PhiAttractors)) ∧
    -- (3) Ramified pi_5 bounded-ball contraction (N=5 < 16) + 16 fixed points
    (cyc5Mod2PiFixed.length = 16 ∧ cyc5Mod2PiFixed.Nodup ∧
      (∀ u ∈ cyc5Mod2PiFixed, cyc5Mod2Step cyc5Pi u = u) ∧
      (∀ x : Cyc5, ∃ k : ℕ, cyc5TrPos (((cyc5Mod2Step cyc5Pi)^[k]) x) ≤ 325)) ∧
    -- (4) Supercritical mult = 3 (N=81 > 16) escape
    (∀ k : ℕ, ((cyc5Mod2Step (3, 0, 0, 0))^[k])
        (cyc5Add cyc5One (cyc5Pow (2, 0, 0, 0) k)) =
        cyc5Add cyc5One (cyc5Pow (3, 0, 0, 0) k) ∧
      cyc5Norm (cyc5Pow (2, 0, 0, 0) k) = 16 ^ k ∧
      cyc5Norm (cyc5Pow (3, 0, 0, 0) k) = 81 ^ k) := by
  have hsmall_tor : ∀ x : Cyc5, cyc5TrPos x ≤ 3 →
      cyc5Mod2Step cyc5One x ∈ cyc5Mod2OneFixed ∧
      ((cyc5Mod2Step (cyc5Neg cyc5One))^[2]) x = cyc5Zero ∧
      ((cyc5Mod2Step cyc5Zeta)^[5]) x = cyc5Zero := by
    intro x hx
    have hb := cyc5TrPos_coord_bounds x
    have hbox := checkSym4_sound mod2_torsion_small_bool x
      (int_sq_le_bound 1 (by norm_num; linarith [hb.1]))
      (int_sq_le_bound 1 (by norm_num; linarith [hb.2.1]))
      (int_sq_le_bound 1 (by norm_num; linarith [hb.2.2.1]))
      (int_sq_le_bound 1 (by norm_num; linarith [hb.2.2.2]))
    simp only [hx, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbox
    rw [← cyc5Mod2Step2_eq, ← cyc5Mod2Step5_eq]
    exact ⟨hbox.1.1, hbox.1.2, hbox.2⟩
  have hdesc1 : ∀ n : ℕ, ∀ x : Cyc5, (cyc5TrPos x).natAbs = n →
      ∃ k : ℕ, ((cyc5Mod2Step cyc5One)^[k]) x ∈ cyc5Mod2OneFixed := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases h3 : cyc5TrPos x ≤ 3
      · exact ⟨1, (hsmall_tor x h3).1⟩
      · have hlt := cyc5Mod2_torsion_drop (x := x) (Or.inl rfl) (by omega)
        have hnn := cyc5TrPos_nonneg (cyc5Mod2Step cyc5One x)
        have hlt_nat : (cyc5TrPos (cyc5Mod2Step cyc5One x)).natAbs < n := by omega
        rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdescn : ∀ n : ℕ, ∀ x : Cyc5, (cyc5TrPos x).natAbs = n →
      ∃ k : ℕ, ((cyc5Mod2Step (cyc5Neg cyc5One))^[k]) x = cyc5Zero := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases h3 : cyc5TrPos x ≤ 3
      · exact ⟨2, (hsmall_tor x h3).2.1⟩
      · have hlt := cyc5Mod2_torsion_drop (x := x) (Or.inr (Or.inl rfl)) (by omega)
        have hnn := cyc5TrPos_nonneg (cyc5Mod2Step (cyc5Neg cyc5One) x)
        have hlt_nat : (cyc5TrPos (cyc5Mod2Step (cyc5Neg cyc5One) x)).natAbs < n := by omega
        rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdescz : ∀ n : ℕ, ∀ x : Cyc5, (cyc5TrPos x).natAbs = n →
      ∃ k : ℕ, ((cyc5Mod2Step cyc5Zeta)^[k]) x = cyc5Zero := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases h3 : cyc5TrPos x ≤ 3
      · exact ⟨5, (hsmall_tor x h3).2.2⟩
      · have hlt := cyc5Mod2_torsion_drop (x := x) (Or.inr (Or.inr rfl)) (by omega)
        have hnn := cyc5TrPos_nonneg (cyc5Mod2Step cyc5Zeta x)
        have hlt_nat : (cyc5TrPos (cyc5Mod2Step cyc5Zeta x)).natAbs < n := by omega
        rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdesc1z : ∀ n : ℕ, ∀ x : Cyc5, (cyc5TrPos x).natAbs = n →
      ∃ k : ℕ, ((cyc5Mod2Step cyc5OnePlusZeta)^[k]) x = cyc5Zero := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases h18 : cyc5TrPos x ≤ 18
      · exact ⟨11, (predMod2GoldenLe18_all h18).1⟩
      · have hlt : cyc5TrPos (cyc5Mod2Step cyc5OnePlusZeta x) < cyc5TrPos x := by
          by_cases h25 : cyc5TrPos x ≤ 25
          · exact (predMod2Golden19_25_all ⟨by omega, h25⟩).1
          · exact cyc5Mod2_golden_unit_drop (x := x) (Or.inl rfl) (by omega)
        have hnn := cyc5TrPos_nonneg (cyc5Mod2Step cyc5OnePlusZeta x)
        have hlt_nat : (cyc5TrPos (cyc5Mod2Step cyc5OnePlusZeta x)).natAbs < n := by omega
        rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdescphi : ∀ n : ℕ, ∀ x : Cyc5, (cyc5TrPos x).natAbs = n →
      ∃ k : ℕ, ((cyc5Mod2Step cyc5Phi)^[k]) x ∈ cyc5Mod2PhiAttractors := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases h18 : cyc5TrPos x ≤ 18
      · exact ⟨5, (predMod2GoldenLe18_all h18).2⟩
      · have hlt : cyc5TrPos (cyc5Mod2Step cyc5Phi x) < cyc5TrPos x := by
          by_cases h25 : cyc5TrPos x ≤ 25
          · exact (predMod2Golden19_25_all ⟨by omega, h25⟩).2
          · exact cyc5Mod2_golden_unit_drop (x := x) (Or.inr rfl) (by omega)
        have hnn := cyc5TrPos_nonneg (cyc5Mod2Step cyc5Phi x)
        have hlt_nat : (cyc5TrPos (cyc5Mod2Step cyc5Phi x)).natAbs < n := by omega
        rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdescpi : ∀ n : ℕ, ∀ x : Cyc5, (cyc5TrPos x).natAbs = n →
      ∃ k : ℕ, cyc5TrPos (((cyc5Mod2Step cyc5Pi)^[k]) x) ≤ 325 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hle : cyc5TrPos x ≤ 325
      · exact ⟨0, hle⟩
      · have hlt := cyc5Mod2_pi_bounded_ball_drop (x := x) (by omega)
        have hnn := cyc5TrPos_nonneg (cyc5Mod2Step cyc5Pi x)
        have hlt_nat : (cyc5TrPos (cyc5Mod2Step cyc5Pi x)).natAbs < n := by omega
        rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hlist_one : cyc5Mod2OneFixed.length = 16 ∧ cyc5Mod2OneFixed.Nodup ∧
      (∀ u ∈ cyc5Mod2OneFixed, cyc5Mod2Step cyc5One u = u) := by decide
  have hlist_phi : cyc5Mod2PhiAttractors.length = 18 ∧ cyc5Mod2PhiAttractors.Nodup ∧
      (∀ u ∈ cyc5Mod2PhiAttractors, cyc5Mod2Step cyc5Phi u ∈ cyc5Mod2PhiAttractors) := by decide
  have hlist_pi : cyc5Mod2PiFixed.length = 16 ∧ cyc5Mod2PiFixed.Nodup ∧
      (∀ u ∈ cyc5Mod2PiFixed, cyc5Mod2Step cyc5Pi u = u) := by decide
  have hpow2_eq : ∀ k : ℕ, cyc5Pow (2, 0, 0, 0) k = cyc5Scale ((2 : ℤ) ^ k) cyc5One := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [cyc5Pow, ih]
      dsimp [cyc5Mul, cyc5Scale, cyc5One]
      rw [pow_succ]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  have h3_gen : ∀ j k : ℕ,
      ((cyc5Mod2Step (3, 0, 0, 0))^[j])
        (cyc5Add cyc5One (cyc5Mul (cyc5Pow (3, 0, 0, 0) 0) (cyc5Pow (2, 0, 0, 0) (j + k)))) =
        cyc5Add cyc5One (cyc5Mul (cyc5Pow (3, 0, 0, 0) j) (cyc5Pow (2, 0, 0, 0) k)) := by
    intro j k
    induction j generalizing k with
    | zero => simp [cyc5Pow, cyc5Mul_one_left]
    | succ j ih =>
      have hprev := ih (k + 1)
      rw [show j + (k + 1) = j + 1 + k by omega] at hprev
      rw [Function.iterate_succ_apply', hprev]
      have hfix : cyc5Mod2Step (3, 0, 0, 0) cyc5One = cyc5One := by decide
      have hodd1 : ¬(cyc5One.1 % 2 = 0 ∧ cyc5One.2.1 % 2 = 0 ∧
          cyc5One.2.2.1 % 2 = 0 ∧ cyc5One.2.2.2 % 2 = 0) := by decide
      have hmul_two : ∀ z : Cyc5, cyc5Mul (2, 0, 0, 0) z = cyc5Scale 2 z := by
        intro ⟨z0, z1, z2, z3⟩; dsimp [cyc5Mul, cyc5Scale]
        exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
      rw [cyc5Pow_succ']
      have hassoc : cyc5Mul (cyc5Pow (3, 0, 0, 0) j) (cyc5Mul (2, 0, 0, 0) (cyc5Pow (2, 0, 0, 0) k)) =
          cyc5Scale 2 (cyc5Mul (cyc5Pow (3, 0, 0, 0) j) (cyc5Pow (2, 0, 0, 0) k)) := by
        rw [← cyc5Mul_assoc, cyc5Mul_comm _ (2, 0, 0, 0), cyc5Mul_assoc, hmul_two]
      rw [hassoc, cyc5Mod2Step_shift_two hodd1, hfix]
      have hassoc2 : cyc5Mul (3, 0, 0, 0) (cyc5Mul (cyc5Pow (3, 0, 0, 0) j) (cyc5Pow (2, 0, 0, 0) k)) =
          cyc5Mul (cyc5Pow (3, 0, 0, 0) (j + 1)) (cyc5Pow (2, 0, 0, 0) k) := by
        rw [← cyc5Mul_assoc, ← cyc5Pow_succ']
      rw [hassoc2]
  have h3_orb : ∀ k : ℕ, ((cyc5Mod2Step (3, 0, 0, 0))^[k])
      (cyc5Add cyc5One (cyc5Pow (2, 0, 0, 0) k)) =
      cyc5Add cyc5One (cyc5Pow (3, 0, 0, 0) k) ∧
      cyc5Norm (cyc5Pow (2, 0, 0, 0) k) = 16 ^ k ∧
      cyc5Norm (cyc5Pow (3, 0, 0, 0) k) = 81 ^ k := by
    intro k
    have h := h3_gen k 0
    simp only [Nat.add_zero, cyc5Pow, cyc5Mul_one_left, cyc5Mul_one_right] at h
    refine ⟨h, ?_, ?_⟩
    · rw [cyc5Norm_pow, show cyc5Norm (2, 0, 0, 0) = 16 by decide]
    · rw [cyc5Norm_pow, show cyc5Norm (3, 0, 0, 0) = 81 by decide]
  exact ⟨⟨hlist_one.1, hlist_one.2.1, hlist_one.2.2, fun x => hdesc1 _ x rfl,
      fun x => hdescn _ x rfl, fun x => hdescz _ x rfl⟩,
    ⟨fun x => hdesc1z _ x rfl, hlist_phi.1, hlist_phi.2.1, hlist_phi.2.2,
      fun x => hdescphi _ x rfl⟩,
    ⟨hlist_pi.1, hlist_pi.2.1, hlist_pi.2.2,
      fun x => hdescpi _ x rfl⟩, h3_orb⟩

def balMod3 (a : ℤ) : ℤ := ((a + 1) % 3) - 1
def cyc5Rem3 (x : Cyc5) : Cyc5 := (balMod3 x.1, balMod3 x.2.1, balMod3 x.2.2.1, balMod3 x.2.2.2)
def cyc5Div3 (x : Cyc5) : Cyc5 := (x.1 / 3, x.2.1 / 3, x.2.2.1 / 3, x.2.2.2 / 3)

def cyc5Mod3Step (m x : Cyc5) : Cyc5 :=
  if x.1 % 3 = 0 ∧ x.2.1 % 3 = 0 ∧ x.2.2.1 % 3 = 0 ∧ x.2.2.2 % 3 = 0 then cyc5Div3 x
  else
    let y := cyc5Mul m x
    cyc5Div3 (cyc5Sub y (cyc5Rem3 y))

private theorem cyc5Rem3_div_tr (y : Cyc5) :
    9 * cyc5TrPos (cyc5Div3 (cyc5Sub y (cyc5Rem3 y))) =
      cyc5TrPos (cyc5Add y (cyc5Neg (cyc5Rem3 y))) ∧
    cyc5TrPos (cyc5Neg (cyc5Rem3 y)) ≤ 10 := by
  have heq : cyc5Add y (cyc5Neg (cyc5Rem3 y)) =
      cyc5Scale 3 (cyc5Div3 (cyc5Sub y (cyc5Rem3 y))) := by
    dsimp [cyc5Add, cyc5Neg, cyc5Rem3, cyc5Scale, cyc5Div3, cyc5Sub, balMod3]
    simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega⟩
  have h9 : 9 * cyc5TrPos (cyc5Div3 (cyc5Sub y (cyc5Rem3 y))) =
      cyc5TrPos (cyc5Add y (cyc5Neg (cyc5Rem3 y))) := by
    rw [heq]
    rcases cyc5Div3 (cyc5Sub y (cyc5Rem3 y)) with ⟨q0, q1, q2, q3⟩
    dsimp [cyc5TrPos, cyc5Scale]; ring
  have hr : cyc5TrPos (cyc5Neg (cyc5Rem3 y)) ≤ 10 := by
    rw [(cyc5TrPos_mul_torsion (cyc5Rem3 y)).1]
    have hb : ∀ a : ℤ, balMod3 a = -1 ∨ balMod3 a = 0 ∨ balMod3 a = 1 := fun a => by
      dsimp [balMod3]; omega
    rcases hb y.1 with h0 | h0 | h0 <;> rcases hb y.2.1 with h1 | h1 | h1 <;>
      rcases hb y.2.2.1 with h2 | h2 | h2 <;> rcases hb y.2.2.2 with h3 | h3 | h3 <;>
      · dsimp [cyc5Rem3]; rw [h0, h1, h2, h3]; decide
  exact ⟨h9, hr⟩

theorem cyc5Mod3_drop_thresholds {m x : Cyc5} :
    ((m = cyc5One ∨ m = cyc5Zeta) → 3 ≤ cyc5TrPos x → cyc5TrPos (cyc5Mod3Step m x) < cyc5TrPos x) ∧
    (m = cyc5OnePlusZeta → 6 ≤ cyc5TrPos x → cyc5TrPos (cyc5Mod3Step m x) < cyc5TrPos x) ∧
    (m = cyc5Pi → 9 ≤ cyc5TrPos x → cyc5TrPos (cyc5Mod3Step m x) < cyc5TrPos x) ∧
    (m = (2, 0, 0, 0) → 11 ≤ cyc5TrPos x → cyc5TrPos (cyc5Mod3Step m x) < cyc5TrPos x) := by
  have hdiv3 : ∀ z : Cyc5, z.1 % 3 = 0 ∧ z.2.1 % 3 = 0 ∧ z.2.2.1 % 3 = 0 ∧ z.2.2.2 % 3 = 0 →
      1 ≤ cyc5TrPos z → cyc5TrPos (cyc5Div3 z) < cyc5TrPos z := by
    intro z hz hzp
    have heq : z = cyc5Scale 3 (cyc5Div3 z) := by
      dsimp [cyc5Scale, cyc5Div3]
      exact Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))
    have h9 : 9 * cyc5TrPos (cyc5Div3 z) = cyc5TrPos z := by
      conv_rhs => rw [heq]
      rcases cyc5Div3 z with ⟨q0, q1, q2, q3⟩; dsimp [cyc5TrPos, cyc5Scale]; ring
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (rfl | rfl) hx
    · unfold cyc5Mod3Step; split_ifs with hd
      · exact hdiv3 x hd (by omega)
      · set y := cyc5Mul cyc5One x
        have hr := cyc5Rem3_div_tr y
        have hy_tr : cyc5TrPos y = cyc5TrPos x := by
          rw [show y = cyc5Mul cyc5One x from rfl, cyc5Mul_one_left]
        exact @cyc5TrPos_drop_of_bounds (cyc5Div3 (cyc5Sub y (cyc5Rem3 y))) y (cyc5Neg (cyc5Rem3 y)) x
          1 9 1 1 10 (by have h := hr.1; omega) (by omega)
          hr.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by nlinarith)
    · unfold cyc5Mod3Step; split_ifs with hd
      · exact hdiv3 x hd (by omega)
      · set y := cyc5Mul cyc5Zeta x
        have hr := cyc5Rem3_div_tr y
        have hy_tr : cyc5TrPos y = cyc5TrPos x := (cyc5TrPos_mul_torsion x).2
        exact @cyc5TrPos_drop_of_bounds (cyc5Div3 (cyc5Sub y (cyc5Rem3 y))) y (cyc5Neg (cyc5Rem3 y)) x
          1 9 1 1 10 (by have h := hr.1; omega) (by omega)
          hr.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by nlinarith)
  · rintro rfl hx
    unfold cyc5Mod3Step; split_ifs with hd
    · exact hdiv3 x hd (by omega)
    · set y := cyc5Mul cyc5OnePlusZeta x
      have hr := cyc5Rem3_div_tr y
      exact @cyc5TrPos_drop_of_bounds (cyc5Div3 (cyc5Sub y (cyc5Rem3 y))) y (cyc5Neg (cyc5Rem3 y)) x
        1 9 11 4 10 (by have h := hr.1; omega)
        (cyc5TrPos_mul_onePlusZeta_and_phi_bound x).1
        hr.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by nlinarith)
  · rintro rfl hx
    unfold cyc5Mod3Step; split_ifs with hd
    · exact hdiv3 x hd (by omega)
    · set y := cyc5Mul cyc5Pi x
      have hr := cyc5Rem3_div_tr y
      exact @cyc5TrPos_drop_of_bounds (cyc5Div3 (cyc5Sub y (cyc5Rem3 y))) y (cyc5Neg (cyc5Rem3 y)) x
        1 9 29 8 10 (by have h := hr.1; omega)
        (cyc5TrPos_mul_pi_bound x)
        hr.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by nlinarith)
  · rintro rfl hx
    unfold cyc5Mod3Step; split_ifs with hd
    · exact hdiv3 x hd (by omega)
    · set y := cyc5Mul (2, 0, 0, 0) x
      have hr := cyc5Rem3_div_tr y
      have hy_tr : cyc5TrPos y = 4 * cyc5TrPos x := (cyc5TrPos_mul_two_and_three x).1
      exact @cyc5TrPos_drop_of_bounds (cyc5Div3 (cyc5Sub y (cyc5Rem3 y))) y (cyc5Neg (cyc5Rem3 y)) x
        1 9 4 1 10 (by have h := hr.1; omega) (by omega)
        hr.2 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by nlinarith)

def cyc5Mod3PiFixed : List Cyc5 :=
  [(-1, 0, 0, -1), (0, -1, 0, -1), (0, 0, 0, -1), (0, 0, 0, 0),
   (0, 0, 0, 1), (0, 1, 0, 1), (1, 0, 0, 1)]

private def cyc5Mod3Step3 (m x : Cyc5) : Cyc5 :=
  cyc5Mod3Step m (cyc5Mod3Step m (cyc5Mod3Step m x))

private theorem cyc5Mod3Step3_eq (m x : Cyc5) :
    cyc5Mod3Step3 m x = ((cyc5Mod3Step m)^[3]) x :=
  step3_eq_iter (cyc5Mod3Step m) x

private theorem mod3_small_bool :
    checkSym4 2 (fun x =>
      (if cyc5TrPos x ≤ 2 then
        decide (cyc5Mod3Step cyc5One x = cyc5Zero) &&
        decide (cyc5Mod3Step cyc5Zeta x = cyc5Zero)
      else true) &&
      (if cyc5TrPos x ≤ 5 then decide (cyc5Mod3Step3 cyc5OnePlusZeta x = cyc5Zero) else true) &&
      (if cyc5TrPos x ≤ 8 then decide (cyc5Mod3Step3 cyc5Pi x ∈ cyc5Mod3PiFixed) else true) &&
      (if cyc5TrPos x ≤ 10 then
        let q := cyc5Mod3Step (2, 0, 0, 0) x
        decide (-1 ≤ q.1 ∧ q.1 ≤ 1 ∧ -1 ≤ q.2.1 ∧ q.2.1 ≤ 1 ∧
          -1 ≤ q.2.2.1 ∧ q.2.2.1 ≤ 1 ∧ -1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ 1)
      else true)) = true := by
  decide

theorem cyc5Mod3Step_shift_three {m x q : Cyc5}
    (hx : ¬(x.1 % 3 = 0 ∧ x.2.1 % 3 = 0 ∧ x.2.2.1 % 3 = 0 ∧ x.2.2.2 % 3 = 0)) :
    cyc5Mod3Step m (cyc5Add x (cyc5Scale 3 q)) =
      cyc5Add (cyc5Mod3Step m x) (cyc5Mul m q) := by
  have hodd : ¬((cyc5Add x (cyc5Scale 3 q)).1 % 3 = 0 ∧
      (cyc5Add x (cyc5Scale 3 q)).2.1 % 3 = 0 ∧
      (cyc5Add x (cyc5Scale 3 q)).2.2.1 % 3 = 0 ∧
      (cyc5Add x (cyc5Scale 3 q)).2.2.2 % 3 = 0) := by
    dsimp [cyc5Add, cyc5Scale]; omega
  unfold cyc5Mod3Step
  simp only [hx, hodd, ↓reduceIte]
  have hmul : cyc5Mul m (cyc5Add x (cyc5Scale 3 q)) =
      cyc5Add (cyc5Mul m x) (cyc5Scale 3 (cyc5Mul m q)) := by
    rcases m with ⟨m0, m1, m2, m3⟩; rcases x with ⟨a0, a1, a2, a3⟩; rcases q with ⟨q0, q1, q2, q3⟩
    dsimp [cyc5Mul, cyc5Add, cyc5Scale]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
  rw [hmul]
  dsimp [cyc5Div3, cyc5Sub, cyc5Rem3, cyc5Add, cyc5Scale, balMod3]
  simp only [Prod.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **Complete Classification of Inert `mod 3` (`𝔽_{81}`, `N = 81`) Collatz on `ℤ[ζ_5]`**:
- `1, ζ_5, 1 + ζ_5`: ALL `x` converge globally to `{0}`!
- `π_5`: ALL `x` converge globally to `7` fixed points!
- `2` (`N = 16 < 81`): ALL `x` converge globally to `81` fixed points `{-1, 0, 1}^4`!
- Supercritical `4` (`N = 256 > 81`): `1 + 3^k ↦ 1 + 4^k` (`N = 81^k → 256^k`). -/
theorem cyc5Mod3_classification :
    ((∀ x : Cyc5, ∃ k : ℕ, ((cyc5Mod3Step cyc5One)^[k]) x = cyc5Zero) ∧
      (∀ x : Cyc5, ∃ k : ℕ, ((cyc5Mod3Step cyc5Zeta)^[k]) x = cyc5Zero) ∧
      (∀ x : Cyc5, ∃ k : ℕ, ((cyc5Mod3Step cyc5OnePlusZeta)^[k]) x = cyc5Zero)) ∧
    (cyc5Mod3PiFixed.length = 7 ∧ cyc5Mod3PiFixed.Nodup ∧
      (∀ u ∈ cyc5Mod3PiFixed, cyc5Mod3Step cyc5Pi u = u) ∧
      (∀ x : Cyc5, ∃ k : ℕ, ((cyc5Mod3Step cyc5Pi)^[k]) x ∈ cyc5Mod3PiFixed)) ∧
    ((∀ x : Cyc5, -1 ≤ x.1 ∧ x.1 ≤ 1 → -1 ≤ x.2.1 ∧ x.2.1 ≤ 1 →
        -1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 1 → -1 ≤ x.2.2.2 ∧ x.2.2.2 ≤ 1 →
        cyc5Mod3Step (2, 0, 0, 0) x = x) ∧
      (∀ x : Cyc5, ∃ k : ℕ, let y := ((cyc5Mod3Step (2, 0, 0, 0))^[k]) x;
        -1 ≤ y.1 ∧ y.1 ≤ 1 ∧ -1 ≤ y.2.1 ∧ y.2.1 ≤ 1 ∧
        -1 ≤ y.2.2.1 ∧ y.2.2.1 ≤ 1 ∧ -1 ≤ y.2.2.2 ∧ y.2.2.2 ≤ 1)) ∧
    (∀ k : ℕ, ((cyc5Mod3Step (4, 0, 0, 0))^[k])
        (cyc5Add cyc5One (cyc5Pow (3, 0, 0, 0) k)) =
        cyc5Add cyc5One (cyc5Pow (4, 0, 0, 0) k) ∧
      cyc5Norm (cyc5Pow (3, 0, 0, 0) k) = 81 ^ k ∧
      cyc5Norm (cyc5Pow (4, 0, 0, 0) k) = 256 ^ k) := by
  have hsmall : ∀ x : Cyc5,
      (cyc5TrPos x ≤ 2 → cyc5Mod3Step cyc5One x = cyc5Zero ∧ cyc5Mod3Step cyc5Zeta x = cyc5Zero) ∧
      (cyc5TrPos x ≤ 5 → ((cyc5Mod3Step cyc5OnePlusZeta)^[3]) x = cyc5Zero) ∧
      (cyc5TrPos x ≤ 8 → ((cyc5Mod3Step cyc5Pi)^[3]) x ∈ cyc5Mod3PiFixed) ∧
      (cyc5TrPos x ≤ 10 →
        let q := cyc5Mod3Step (2, 0, 0, 0) x;
        -1 ≤ q.1 ∧ q.1 ≤ 1 ∧ -1 ≤ q.2.1 ∧ q.2.1 ≤ 1 ∧
        -1 ≤ q.2.2.1 ∧ q.2.2.1 ≤ 1 ∧ -1 ≤ q.2.2.2 ∧ q.2.2.2 ≤ 1) := by
    intro x
    have hb := cyc5TrPos_coord_bounds x
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have hbox := checkSym4_sound mod3_small_bool x
        (int_sq_le_bound 2 (by norm_num; linarith [hb.1]))
        (int_sq_le_bound 2 (by norm_num; linarith [hb.2.1]))
        (int_sq_le_bound 2 (by norm_num; linarith [hb.2.2.1]))
        (int_sq_le_bound 2 (by norm_num; linarith [hb.2.2.2]))
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hbox
      have h1 := hbox.1.1.1
      simp only [h, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1
      exact h1
    · have hbox := checkSym4_sound mod3_small_bool x
        (int_sq_le_bound 2 (by norm_num; linarith [hb.1]))
        (int_sq_le_bound 2 (by norm_num; linarith [hb.2.1]))
        (int_sq_le_bound 2 (by norm_num; linarith [hb.2.2.1]))
        (int_sq_le_bound 2 (by norm_num; linarith [hb.2.2.2]))
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hbox
      have h2 := hbox.1.1.2
      simp only [h, ↓reduceIte, decide_eq_true_eq] at h2
      rw [← cyc5Mod3Step3_eq]
      exact h2
    · have hbox := checkSym4_sound mod3_small_bool x
        (int_sq_le_bound 2 (by norm_num; linarith [hb.1]))
        (int_sq_le_bound 2 (by norm_num; linarith [hb.2.1]))
        (int_sq_le_bound 2 (by norm_num; linarith [hb.2.2.1]))
        (int_sq_le_bound 2 (by norm_num; linarith [hb.2.2.2]))
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hbox
      have h3 := hbox.1.2
      simp only [h, ↓reduceIte, decide_eq_true_eq] at h3
      rw [← cyc5Mod3Step3_eq]
      exact h3
    · have hbox := checkSym4_sound mod3_small_bool x
        (int_sq_le_bound 2 (by norm_num; linarith [hb.1]))
        (int_sq_le_bound 2 (by norm_num; linarith [hb.2.1]))
        (int_sq_le_bound 2 (by norm_num; linarith [hb.2.2.1]))
        (int_sq_le_bound 2 (by norm_num; linarith [hb.2.2.2]))
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hbox
      have h4 := hbox.2
      simp only [h, ↓reduceIte, decide_eq_true_eq] at h4
      exact h4
  have hdesc1 : ∀ n : ℕ, ∀ x : Cyc5, (cyc5TrPos x).natAbs = n →
      ∃ k : ℕ, ((cyc5Mod3Step cyc5One)^[k]) x = cyc5Zero := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases h2 : cyc5TrPos x ≤ 2
      · exact ⟨1, ((hsmall x).1 h2).1⟩
      · have hlt := (cyc5Mod3_drop_thresholds (x := x)).1 (Or.inl rfl) (by omega)
        have hnn := cyc5TrPos_nonneg (cyc5Mod3Step cyc5One x)
        have hlt_nat : (cyc5TrPos (cyc5Mod3Step cyc5One x)).natAbs < n := by omega
        rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdescz : ∀ n : ℕ, ∀ x : Cyc5, (cyc5TrPos x).natAbs = n →
      ∃ k : ℕ, ((cyc5Mod3Step cyc5Zeta)^[k]) x = cyc5Zero := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases h2 : cyc5TrPos x ≤ 2
      · exact ⟨1, ((hsmall x).1 h2).2⟩
      · have hlt := (cyc5Mod3_drop_thresholds (x := x)).1 (Or.inr rfl) (by omega)
        have hnn := cyc5TrPos_nonneg (cyc5Mod3Step cyc5Zeta x)
        have hlt_nat : (cyc5TrPos (cyc5Mod3Step cyc5Zeta x)).natAbs < n := by omega
        rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdesc1z : ∀ n : ℕ, ∀ x : Cyc5, (cyc5TrPos x).natAbs = n →
      ∃ k : ℕ, ((cyc5Mod3Step cyc5OnePlusZeta)^[k]) x = cyc5Zero := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases h5 : cyc5TrPos x ≤ 5
      · exact ⟨3, (hsmall x).2.1 h5⟩
      · have hlt := (cyc5Mod3_drop_thresholds (x := x)).2.1 rfl (by omega)
        have hnn := cyc5TrPos_nonneg (cyc5Mod3Step cyc5OnePlusZeta x)
        have hlt_nat : (cyc5TrPos (cyc5Mod3Step cyc5OnePlusZeta x)).natAbs < n := by omega
        rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdescpi : ∀ n : ℕ, ∀ x : Cyc5, (cyc5TrPos x).natAbs = n →
      ∃ k : ℕ, ((cyc5Mod3Step cyc5Pi)^[k]) x ∈ cyc5Mod3PiFixed := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases h8 : cyc5TrPos x ≤ 8
      · exact ⟨3, (hsmall x).2.2.1 h8⟩
      · have hlt := (cyc5Mod3_drop_thresholds (x := x)).2.2.1 rfl (by omega)
        have hnn := cyc5TrPos_nonneg (cyc5Mod3Step cyc5Pi x)
        have hlt_nat : (cyc5TrPos (cyc5Mod3Step cyc5Pi x)).natAbs < n := by omega
        rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdesc2 : ∀ n : ℕ, ∀ x : Cyc5, (cyc5TrPos x).natAbs = n →
      ∃ k : ℕ, let y := ((cyc5Mod3Step (2, 0, 0, 0))^[k]) x;
        -1 ≤ y.1 ∧ y.1 ≤ 1 ∧ -1 ≤ y.2.1 ∧ y.2.1 ≤ 1 ∧
        -1 ≤ y.2.2.1 ∧ y.2.2.1 ≤ 1 ∧ -1 ≤ y.2.2.2 ∧ y.2.2.2 ≤ 1 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases h10 : cyc5TrPos x ≤ 10
      · exact ⟨1, (hsmall x).2.2.2 h10⟩
      · have hlt := (cyc5Mod3_drop_thresholds (x := x)).2.2.2 rfl (by omega)
        have hnn := cyc5TrPos_nonneg (cyc5Mod3Step (2, 0, 0, 0) x)
        have hlt_nat : (cyc5TrPos (cyc5Mod3Step (2, 0, 0, 0) x)).natAbs < n := by omega
        rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hpifix : cyc5Mod3PiFixed.length = 7 ∧ cyc5Mod3PiFixed.Nodup ∧
      (∀ u ∈ cyc5Mod3PiFixed, cyc5Mod3Step cyc5Pi u = u) := by decide
  have h2fix_bool : checkSym4 1 (fun x => decide (cyc5Mod3Step (2, 0, 0, 0) x = x)) = true := by decide
  have h2fix : ∀ x : Cyc5, -1 ≤ x.1 ∧ x.1 ≤ 1 → -1 ≤ x.2.1 ∧ x.2.1 ≤ 1 →
      -1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 1 → -1 ≤ x.2.2.2 ∧ x.2.2.2 ≤ 1 →
      cyc5Mod3Step (2, 0, 0, 0) x = x := by
    intro x h0 h1 h2 h3
    have hb := checkSym4_sound h2fix_bool x h0 h1 h2 h3
    simpa [decide_eq_true_eq] using hb
  have h4_gen : ∀ j k : ℕ,
      ((cyc5Mod3Step (4, 0, 0, 0))^[j])
        (cyc5Add cyc5One (cyc5Mul (cyc5Pow (4, 0, 0, 0) 0) (cyc5Pow (3, 0, 0, 0) (j + k)))) =
        cyc5Add cyc5One (cyc5Mul (cyc5Pow (4, 0, 0, 0) j) (cyc5Pow (3, 0, 0, 0) k)) := by
    intro j k
    induction j generalizing k with
    | zero => simp [cyc5Pow, cyc5Mul_one_left]
    | succ j ih =>
      have hprev := ih (k + 1)
      rw [show j + (k + 1) = j + 1 + k by omega] at hprev
      rw [Function.iterate_succ_apply', hprev]
      have hfix : cyc5Mod3Step (4, 0, 0, 0) cyc5One = cyc5One := by decide
      have hodd1 : ¬(cyc5One.1 % 3 = 0 ∧ cyc5One.2.1 % 3 = 0 ∧
          cyc5One.2.2.1 % 3 = 0 ∧ cyc5One.2.2.2 % 3 = 0) := by decide
      have hmul_three : ∀ z : Cyc5, cyc5Mul (3, 0, 0, 0) z = cyc5Scale 3 z := by
        intro ⟨z0, z1, z2, z3⟩; dsimp [cyc5Mul, cyc5Scale]
        exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
      rw [cyc5Pow_succ']
      have hassoc : cyc5Mul (cyc5Pow (4, 0, 0, 0) j) (cyc5Mul (3, 0, 0, 0) (cyc5Pow (3, 0, 0, 0) k)) =
          cyc5Scale 3 (cyc5Mul (cyc5Pow (4, 0, 0, 0) j) (cyc5Pow (3, 0, 0, 0) k)) := by
        rw [← cyc5Mul_assoc, cyc5Mul_comm _ (3, 0, 0, 0), cyc5Mul_assoc, hmul_three]
      rw [hassoc, cyc5Mod3Step_shift_three hodd1, hfix]
      have hassoc2 : cyc5Mul (4, 0, 0, 0) (cyc5Mul (cyc5Pow (4, 0, 0, 0) j) (cyc5Pow (3, 0, 0, 0) k)) =
          cyc5Mul (cyc5Pow (4, 0, 0, 0) (j + 1)) (cyc5Pow (3, 0, 0, 0) k) := by
        rw [← cyc5Mul_assoc, ← cyc5Pow_succ']
      rw [hassoc2]
  have h4_orb : ∀ k : ℕ, ((cyc5Mod3Step (4, 0, 0, 0))^[k])
      (cyc5Add cyc5One (cyc5Pow (3, 0, 0, 0) k)) =
      cyc5Add cyc5One (cyc5Pow (4, 0, 0, 0) k) ∧
      cyc5Norm (cyc5Pow (3, 0, 0, 0) k) = 81 ^ k ∧
      cyc5Norm (cyc5Pow (4, 0, 0, 0) k) = 256 ^ k := by
    intro k
    have h := h4_gen k 0
    simp only [Nat.add_zero, cyc5Pow, cyc5Mul_one_left, cyc5Mul_one_right] at h
    refine ⟨h, ?_, ?_⟩
    · rw [cyc5Norm_pow, show cyc5Norm (3, 0, 0, 0) = 81 by decide]
    · rw [cyc5Norm_pow, show cyc5Norm (4, 0, 0, 0) = 256 by decide]
  exact ⟨⟨fun x => hdesc1 _ x rfl, fun x => hdescz _ x rfl, fun x => hdesc1z _ x rfl⟩,
    ⟨hpifix.1, hpifix.2.1, hpifix.2.2, fun x => hdescpi _ x rfl⟩,
    ⟨h2fix, fun x => hdesc2 _ x rfl⟩, h4_orb⟩

end CyclotomicQuinticCollatzDynamics

/-!
===============================================================================
§4. MASTER QUINTIC CYCLOTOMIC CAPSTONE
===============================================================================
-/

/-- **Master Capstone: Cyclic `Gal = ℤ/4ℤ` Quintic Cyclotomic Collatz on `ℤ[ζ_5]`**:
Unifies the cyclic Galois order-`4` structure (`σ_2^4 = id`, `σ_2^2 ≠ id`, contrasting Klein-4
`ℤ/2ℤ × ℤ/2ℤ` automorphisms where every element has order `≤ 2`), golden intermediate norm
`ℤ[φ]` (`4 N = rqNorm 5 (2A+B) B`, non-negative multiplicative quartic norm `cyc5Norm ≥ 0`), inert
primes `(2)` (`𝔽_{16}`) and `(3)` (`𝔽_{81}`), totally ramified `(5) = (1 - ζ_5)^4`, `10` torsion
units vs infinite circular unit `1 + ζ_5` (`N = 1`, Lucas height explosion `L_{2n} ≥ 2^n → ∞`),
and complete Collatz orbit trichotomies across `mod π_5` (`N = 5`, including `N = 1 < 5` circular-unit
escape), `mod 2` (`N = 16`, `1, -1, ζ_5, 1+ζ_5, φ`, bounded-ball `π_5`, supercritical `3`), and
`mod 3` (`N = 81`, `1, ζ_5, 1+ζ_5, π_5, 2`, supercritical `4`). -/
theorem cyclotomic_quintic_cyclic_galois_and_golden_ramification_master :
    -- (1) Cyclic Z/4Z Galois group, golden norm >= 0 & multiplicativity
    ((∀ x : Cyc5, (cyc5Sigma2^[4]) x = x) ∧
      cyc5Sigma4 cyc5Zeta ≠ cyc5Zeta ∧
      (∀ x y : Cyc5, 0 ≤ cyc5Norm x ∧ cyc5Norm (cyc5Mul x y) = cyc5Norm x * cyc5Norm y)) ∧
    -- (2) Inert (2) -> F_16, inert (3) -> F_81, totally ramified (5) = pi_5^4, circular unit 1 + zeta_5
    ((∀ x : Cyc5, (2 ∣ cyc5Norm x ↔ 16 ∣ cyc5Norm x) ∧ (2 ∣ cyc5Norm x ↔ cyc5Dvd (2, 0, 0, 0) x)) ∧
      (∀ x : Cyc5, (3 ∣ cyc5Norm x ↔ 81 ∣ cyc5Norm x) ∧ (3 ∣ cyc5Norm x ↔ cyc5Dvd (3, 0, 0, 0) x)) ∧
      (cyc5Norm cyc5Pi = 5 ∧ cyc5Norm (5, 0, 0, 0) = 625 ∧
        cyc5Dvd (cyc5Pow cyc5Pi 4) (5, 0, 0, 0) ∧ cyc5Dvd (5, 0, 0, 0) (cyc5Pow cyc5Pi 4)) ∧
      (cyc5TorsionUnits.length = 10 ∧ cyc5TorsionUnits.Nodup ∧
        (∀ n : ℕ, cyc5Norm (cyc5Pow cyc5OnePlusZeta n) = 1) ∧
        (∀ B : ℤ, ∃ n : ℕ, B < cyc5TrPos (cyc5Pow cyc5OnePlusZeta n)))) ∧
    -- (3) Complete Collatz dynamics: mod pi_5 (N=5), mod 2 (N=16), mod 3 (N=81)
    ((∀ x : Cyc5, ∃ k : ℕ, ((cyc5ModPiStep cyc5One)^[k]) x ∈ cyc5Pi1Attractors) ∧
      (∀ x : Cyc5, ∃ k : ℕ, ((cyc5ModPiStep cyc5Zeta)^[k]) x ∈ cyc5PiZAttractors) ∧
      (∀ B : ℤ, ∃ k : ℕ, B < cyc5TrPos (((cyc5ModPiStep cyc5OnePlusZeta)^[k])
        (cyc5Add (0, -1, -1, 0) (cyc5Pow cyc5Pi k)))) ∧
      (∀ k : ℕ, ((cyc5ModPiStep (2, 0, 0, 0))^[k]) (cyc5Add cyc5One (cyc5Pow cyc5Pi k)) =
        cyc5Add cyc5One (cyc5Pow (2, 0, 0, 0) k)) ∧
      (∀ x : Cyc5, ∃ k : ℕ, ((cyc5Mod2Step cyc5OnePlusZeta)^[k]) x = cyc5Zero) ∧
      (∀ x : Cyc5, ∃ k : ℕ, ((cyc5Mod2Step cyc5Phi)^[k]) x ∈ cyc5Mod2PhiAttractors) ∧
      (∀ x : Cyc5, ∃ k : ℕ, cyc5TrPos (((cyc5Mod2Step cyc5Pi)^[k]) x) ≤ 325) ∧
      (∀ k : ℕ, ((cyc5Mod2Step (3, 0, 0, 0))^[k]) (cyc5Add cyc5One (cyc5Pow (2, 0, 0, 0) k)) =
        cyc5Add cyc5One (cyc5Pow (3, 0, 0, 0) k)) ∧
      (∀ x : Cyc5, ∃ k : ℕ, ((cyc5Mod3Step cyc5Pi)^[k]) x ∈ cyc5Mod3PiFixed) ∧
      (∀ k : ℕ, ((cyc5Mod3Step (4, 0, 0, 0))^[k]) (cyc5Add cyc5One (cyc5Pow (3, 0, 0, 0) k)) =
        cyc5Add cyc5One (cyc5Pow (4, 0, 0, 0) k))) := by
  have hcyc := cyc5Sigma_cyclic_order4
  have h2 := cyc5_two_inert
  have h3 := cyc5_three_inert
  have h5 := cyc5_five_total_ramification
  have ht := cyc5TorsionUnits_properties
  have hcu := cyc5_circular_unit_height_explosion
  have hpi := cyc5ModPi_classification
  have hm2 := cyc5Mod2_classification
  have hm3 := cyc5Mod3_classification
  refine ⟨⟨fun x => (hcyc x).1, (hcyc cyc5Zeta).2.2.2.2.2.2.2.2.1,
      fun x y => ⟨cyc5Norm_nonneg x, cyc5Norm_mul x y⟩⟩,
    ⟨h2.1, h3.1, ⟨h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1⟩,
      ⟨ht.1, ht.2.1, hcu.1, hcu.2.2⟩⟩,
    ⟨hpi.1.2.2.2.1, hpi.2.1.2.2.2.1, hpi.2.2.1.2, fun k => (hpi.2.2.2 k).1,
      hm2.2.1.1, hm2.2.1.2.2.2.2, hm2.2.2.1.2.2.2, fun k => (hm2.2.2.2 k).1,
      hm3.2.1.2.2.2, fun k => (hm3.2.2.2 k).1⟩⟩

end Collatz.CyclotomicQuinticCyclicGaloisAndGoldenRamification

end
