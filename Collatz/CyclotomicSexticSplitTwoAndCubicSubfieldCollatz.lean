module

public import Collatz.StarkHeegnerCompleteLatticeAndPrimeSplittingDuality
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Degree-6 Sextic Cyclotomic Collatz on `ℤ[ζ_7]` (`Gal = ℤ/6ℤ`), Split `(2) = 𝔭_2 · 𝔭_2'`, & Ramified Escape

This standalone module develops the ring arithmetic, Galois structure, subfield lattice, ideal
factorization, rank-`2` circular units, and Collatz orbit trichotomies for the sextic cyclotomic
ring `ℤ[ζ_7]` (`Φ_7(X) = X^6 + X^5 + X^4 + X^3 + X^2 + X + 1`), the **smallest cyclotomic field
in which `2` splits** (`(2) = 𝔭_2 · 𝔭_2'`, `N(𝔭_2) = 8`, `ℤ[ζ_7]/𝔭_2 ≅ 𝔽_8`) AND the **smallest
odd-prime cyclotomic field whose ramified prime `π_7 = 1 - ζ_7` violates `|σ_k(π_p)| > 1`**:

1. **§1. `ℤ[ζ_7]` Ring, Cyclic `ℤ/6ℤ` Galois Group, & Subfield Lattice (`ℤ[w] ⊔ ℤ[η]`)**:
   - Concrete `Cyc7 := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ` (`a_0 + a_1 ζ + ... + a_5 ζ^5`), ring laws, and
     order-`6` cyclic generator `cyc7Sigma3 : ζ ↦ ζ^3` (`σ_3^2 = σ_2` fixing quadratic subfield
     `ℤ[w]` where `w = 1 + ζ + ζ^2 + ζ^4` satisfies `w^2 = w - 2`; `σ_3^3 = σ_6` conjugation
     fixing totally real cubic subfield `ℤ[η]` where `η = ζ + ζ^6` satisfies `η^3 + η^2 - 2η - 1 = 0`).
   - Exact quadratic norm `cyc7Norm x = heegNorm 7 (cyc7RelQuad x).1 (cyc7RelQuad x).2 ≥ 0` linked
     to `StarkHeegnerCompleteLatticeAndPrimeSplittingDuality`, multiplicativity, integral-domain
     cancellation via `(3)`-inert infinite descent, and positive-definite trace `cyc7TrPos` with
     sharp coordinate bounds `7 a_i^2 ≤ 4 cyc7TrPos x` and `7(2a_k - a_0)^2 + 21 a_0^2 ≤ 12 cyc7TrPos x`.

2. **§2. Split `(2) = 𝔭_2 · 𝔭_2'` (`𝔽_8 × 𝔽_8`), Inert `(3)` (`𝔽_{729}`), Ramified `(7) = π_7^6`, & Rank-2 Units**:
   - **`(2)` splits**: `(2) = π_2 · π_2'` with `π_2 = ζ + ζ^2 + ζ^4`, `π_2' = -1 - π_2`,
     `cyc7Norm π_2 = cyc7Norm π_2' = 8`, `2 ∣ N(x) ↔ (π_2 ∣ x ∨ π_2' ∣ x)`, `(2) ∣ x ↔ (π_2 ∣ x ∧ π_2' ∣ x)`,
     exact `8 + 8 - 1 = 15` non-unit cosets and `49` odd-norm invertible classes mod `(2)`.
   - **`(3)` is inert**: `3 ∣ N(x) ↔ 729 ∣ N(x) ↔ (3) ∣ x` (`𝔽_{729}` units).
   - **`(7)` totally ramifies**: `(7) = (1 - ζ_7)^6`, `N(π_7) = 7`, `14` torsion units, and rank-`2`
     circular units `u_1 = 1 + ζ_7`, `u_2 = 1 + ζ_7 + ζ_7^2` (`N = 1`, `cyc7TrPos((1+ζ_7)^n) ≥ 2^n → ∞`).

3. **§3. Split `mod π_2` (`N=8`), Ramified `mod π_7` (`N=7`), & Split-Ideal `mod 2` (`N=64`) Collatz**:
   - **`mod π_2` (`𝔽_8`, `N = 8`)**: global convergence for torsion `1, -1, ζ_7`, contrasting real
     unit `1 + ζ_7` (`N = 1 < 8` yet exponential escape along `(-1,0,0,0,0,0) + π_2^k`) and
     supercritical `2` / `π_2'`.
   - **`mod π_7` (`N = 7`, `π_7 = 1 - ζ_7`)**: because `|σ_1(1 - ζ_7)|^2 = 2 - η < 1`, even
     `mult = 1, ζ_7` escape exponentially to `∞` along `σ_1` (`1 + ζ_7` and `2` too!).
   - **`mod 2` (`N = 64`)**: global convergence for `1` (`64` fixed), `-1`, `ζ_7`, `π_2`, `π_2'`,
     bounded-ball contraction `{cyc7TrPos ≤ 154}` for `1 + ζ_7`, exact split-ideal collapse
     `cyc7Mod2Step π_2' x = cyc7DivPi2 x` on `𝔭_2 \ (2)` (and dual on `𝔭_2' \ (2)`), vs supercritical `3`.

4. **§4. Master Capstone (`cyclotomic_sextic_split_two_and_cubic_subfield_master`)**.
-/

@[expose] public section

namespace Collatz.CyclotomicSexticSplitTwoAndCubicSubfieldCollatz

open _root_.StarkHeegnerCompleteLatticeAndPrimeSplittingDuality

/-!
===============================================================================
§0. FINITE-BOX BOOLEAN EXHAUSTION HELPERS (PURE `ℕ` STRUCTURAL RECURSION)
===============================================================================
-/

section FiniteBoxHelpers

/-- Pure `ℕ` checker over `0 .. n - 1` (no `List.range` allocation). -/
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

/-- Check `pred (a0..a5) = true` over symmetric box `[-b..b]^6`. -/
def checkSym6 (b : ℕ) (pred : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → Bool) : Bool :=
  let d := 2 * b + 1
  checkNatLt d fun i0 => checkNatLt d fun i1 => checkNatLt d fun i2 =>
    checkNatLt d fun i3 => checkNatLt d fun i4 => checkNatLt d fun i5 =>
      pred ((i0 : ℤ) - b, (i1 : ℤ) - b, (i2 : ℤ) - b,
        (i3 : ℤ) - b, (i4 : ℤ) - b, (i5 : ℤ) - b)

theorem checkSym6_sound {b : ℕ} {pred : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → Bool}
    (h : checkSym6 b pred = true) (x : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)
    (h0 : -(b : ℤ) ≤ x.1 ∧ x.1 ≤ b)
    (h1 : -(b : ℤ) ≤ x.2.1 ∧ x.2.1 ≤ b)
    (h2 : -(b : ℤ) ≤ x.2.2.1 ∧ x.2.2.1 ≤ b)
    (h3 : -(b : ℤ) ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ b)
    (h4 : -(b : ℤ) ≤ x.2.2.2.2.1 ∧ x.2.2.2.2.1 ≤ b)
    (h5 : -(b : ℤ) ≤ x.2.2.2.2.2 ∧ x.2.2.2.2.2 ≤ b) :
    pred x = true := by
  have d0 : (x.1 + b).toNat < 2 * b + 1 := by omega
  have d1 : (x.2.1 + b).toNat < 2 * b + 1 := by omega
  have d2 : (x.2.2.1 + b).toNat < 2 * b + 1 := by omega
  have d3 : (x.2.2.2.1 + b).toNat < 2 * b + 1 := by omega
  have d4 : (x.2.2.2.2.1 + b).toNat < 2 * b + 1 := by omega
  have d5 : (x.2.2.2.2.2 + b).toNat < 2 * b + 1 := by omega
  have s0 := checkNatLt_sound h _ d0
  have s1 := checkNatLt_sound s0 _ d1
  have s2 := checkNatLt_sound s1 _ d2
  have s3 := checkNatLt_sound s2 _ d3
  have s4 := checkNatLt_sound s3 _ d4
  have s5 := checkNatLt_sound s4 _ d5
  have ex :
      (((x.1 + b).toNat : ℤ) - b, ((x.2.1 + b).toNat : ℤ) - b,
        ((x.2.2.1 + b).toNat : ℤ) - b, ((x.2.2.2.1 + b).toNat : ℤ) - b,
        ((x.2.2.2.2.1 + b).toNat : ℤ) - b, ((x.2.2.2.2.2 + b).toNat : ℤ) - b) = x :=
    Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))
  rw [ex] at s5
  exact s5

/-- Tight 5D slice checker for fixed `a0`, `a1 ∈ [lo1..lo1 + w1 - 1]`, and `a2..a5 ∈ [lo..lo + w - 1]`. -/
def checkBand5Slice (a0 lo1 : ℤ) (w1 : ℕ) (lo : ℤ) (w : ℕ)
    (pred : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → Bool) : Bool :=
  checkNatLt w1 fun i1 => checkNatLt w fun i2 => checkNatLt w fun i3 =>
    checkNatLt w fun i4 => checkNatLt w fun i5 =>
      pred (a0, lo1 + i1, lo + i2, lo + i3, lo + i4, lo + i5)

theorem checkBand5Slice_sound {a0 lo1 : ℤ} {w1 : ℕ} {lo : ℤ} {w : ℕ}
    {pred : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → Bool}
    (h : checkBand5Slice a0 lo1 w1 lo w pred = true) (x : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)
    (h0 : x.1 = a0)
    (h1 : lo1 ≤ x.2.1 ∧ x.2.1 < lo1 + w1)
    (h2 : lo ≤ x.2.2.1 ∧ x.2.2.1 < lo + w)
    (h3 : lo ≤ x.2.2.2.1 ∧ x.2.2.2.1 < lo + w)
    (h4 : lo ≤ x.2.2.2.2.1 ∧ x.2.2.2.2.1 < lo + w)
    (h5 : lo ≤ x.2.2.2.2.2 ∧ x.2.2.2.2.2 < lo + w) :
    pred x = true := by
  have d1 : (x.2.1 - lo1).toNat < w1 := by omega
  have d2 : (x.2.2.1 - lo).toNat < w := by omega
  have d3 : (x.2.2.2.1 - lo).toNat < w := by omega
  have d4 : (x.2.2.2.2.1 - lo).toNat < w := by omega
  have d5 : (x.2.2.2.2.2 - lo).toNat < w := by omega
  have s1 := checkNatLt_sound h _ d1
  have s2 := checkNatLt_sound s1 _ d2
  have s3 := checkNatLt_sound s2 _ d3
  have s4 := checkNatLt_sound s3 _ d4
  have s5 := checkNatLt_sound s4 _ d5
  have ex :
      (a0, lo1 + ((x.2.1 - lo1).toNat : ℤ), lo + ((x.2.2.1 - lo).toNat : ℤ),
        lo + ((x.2.2.2.1 - lo).toNat : ℤ), lo + ((x.2.2.2.2.1 - lo).toNat : ℤ),
        lo + ((x.2.2.2.2.2 - lo).toNat : ℤ)) = x :=
    Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))
  rw [ex] at s5
  exact s5

/-- Tight 5D slice checker for fixed `a0` and `a1..a5 ∈ [lo..lo + w - 1]`. -/
def checkBand5 (a0 lo : ℤ) (w : ℕ) (pred : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → Bool) : Bool :=
  checkBand5Slice a0 lo w lo w pred

theorem checkBand5_sound {a0 lo : ℤ} {w : ℕ} {pred : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → Bool}
    (h : checkBand5 a0 lo w pred = true) (x : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)
    (h0 : x.1 = a0)
    (h1 : lo ≤ x.2.1 ∧ x.2.1 < lo + w)
    (h2 : lo ≤ x.2.2.1 ∧ x.2.2.1 < lo + w)
    (h3 : lo ≤ x.2.2.2.1 ∧ x.2.2.2.1 < lo + w)
    (h4 : lo ≤ x.2.2.2.2.1 ∧ x.2.2.2.2.1 < lo + w)
    (h5 : lo ≤ x.2.2.2.2.2 ∧ x.2.2.2.2.2 < lo + w) :
    pred x = true :=
  checkBand5Slice_sound h x h0 h1 h2 h3 h4 h5

/-- Check `pred` over `{0..b - 1}^6`. -/
def checkNatBox6 (b : ℕ) (pred : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → Bool) : Bool :=
  checkNatLt b fun i0 => checkNatLt b fun i1 => checkNatLt b fun i2 =>
    checkNatLt b fun i3 => checkNatLt b fun i4 => checkNatLt b fun i5 =>
      pred (i0, i1, i2, i3, i4, i5)

theorem checkNatBox6_sound {b : ℕ} {pred : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → Bool}
    (h : checkNatBox6 b pred = true) (x : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)
    (h0 : 0 ≤ x.1 ∧ x.1 < b)
    (h1 : 0 ≤ x.2.1 ∧ x.2.1 < b)
    (h2 : 0 ≤ x.2.2.1 ∧ x.2.2.1 < b)
    (h3 : 0 ≤ x.2.2.2.1 ∧ x.2.2.2.1 < b)
    (h4 : 0 ≤ x.2.2.2.2.1 ∧ x.2.2.2.2.1 < b)
    (h5 : 0 ≤ x.2.2.2.2.2 ∧ x.2.2.2.2.2 < b) :
    pred x = true := by
  have d0 : x.1.toNat < b := by omega
  have d1 : x.2.1.toNat < b := by omega
  have d2 : x.2.2.1.toNat < b := by omega
  have d3 : x.2.2.2.1.toNat < b := by omega
  have d4 : x.2.2.2.2.1.toNat < b := by omega
  have d5 : x.2.2.2.2.2.toNat < b := by omega
  have s0 := checkNatLt_sound h _ d0
  have s1 := checkNatLt_sound s0 _ d1
  have s2 := checkNatLt_sound s1 _ d2
  have s3 := checkNatLt_sound s2 _ d3
  have s4 := checkNatLt_sound s3 _ d4
  have s5 := checkNatLt_sound s4 _ d5
  have ex :
      ((x.1.toNat : ℤ), (x.2.1.toNat : ℤ), (x.2.2.1.toNat : ℤ),
        (x.2.2.2.1.toNat : ℤ), (x.2.2.2.2.1.toNat : ℤ), (x.2.2.2.2.2.toNat : ℤ)) = x :=
    Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))
  rw [ex] at s5
  exact s5

private theorem int_sq_le_bound (a : ℤ) (b : ℕ) (h : a ^ 2 < ((b : ℤ) + 1) ^ 2) :
    -(b : ℤ) ≤ a ∧ a ≤ (b : ℤ) := by
  by_contra hnot
  rcases not_and_or.mp hnot with hlo | hhi
  · have ha : a ≤ -((b : ℤ) + 1) := by omega
    have : ((b : ℤ) + 1) ^ 2 ≤ a ^ 2 := by nlinarith
    omega
  · have ha : (b : ℤ) + 1 ≤ a := by omega
    have : ((b : ℤ) + 1) ^ 2 ≤ a ^ 2 := by nlinarith
    omega

end FiniteBoxHelpers

/-!
===============================================================================
§1. `ℤ[ζ_7]` RING, CYCLIC `ℤ/6ℤ` GALOIS GROUP, SUBFIELD LATTICE, & TRACE FORM
===============================================================================
-/

section CyclotomicSexticRingAndGalois

/-- Elements of `ℤ[ζ_7]` represented in `{1, ζ, ζ^2, ζ^3, ζ^4, ζ^5}` (`ζ^6 = -1 - ζ - ... - ζ^5`). -/
abbrev Cyc7 := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

def cyc7Zero : Cyc7 := (0, 0, 0, 0, 0, 0)
def cyc7One : Cyc7 := (1, 0, 0, 0, 0, 0)
def cyc7Zeta : Cyc7 := (0, 1, 0, 0, 0, 0)
def cyc7ZetaSq : Cyc7 := (0, 0, 1, 0, 0, 0)
def cyc7ZetaCu : Cyc7 := (0, 0, 0, 1, 0, 0)
def cyc7Zeta4 : Cyc7 := (0, 0, 0, 0, 1, 0)
def cyc7Zeta5 : Cyc7 := (0, 0, 0, 0, 0, 1)
def cyc7Zeta6 : Cyc7 := (-1, -1, -1, -1, -1, -1)

/-- Half of split `(2)`: `π_2 = ω_7 = ζ + ζ^2 + ζ^4` (`ω_7^2 + ω_7 + 2 = 0`). -/
def cyc7Pi2 : Cyc7 := (0, 1, 1, 0, 1, 0)
/-- Galois conjugate split prime `π_2' = σ_6(ω_7) = -1 - ω_7` (`π_2 * π_2' = 2`). -/
def cyc7Pi2Conj : Cyc7 := (-1, -1, -1, 0, -1, 0)
/-- Heegner quadratic generator `w = 1 + ω_7 = (1 + √(-7))/2` (`w^2 = w - 2`). -/
def cyc7W : Cyc7 := (1, 1, 1, 0, 1, 0)
/-- Totally ramified prime `π_7 = 1 - ζ_7` (`(7) = π_7^6`). -/
def cyc7Pi7 : Cyc7 := (1, -1, 0, 0, 0, 0)
/-- Infinite-order real circular unit `1 + ζ_7` (`N = 1`). -/
def cyc7OnePlusZeta : Cyc7 := (1, 1, 0, 0, 0, 0)
/-- Second independent rank-`2` circular unit `1 + ζ_7 + ζ_7^2` (`N = 1`). -/
def cyc7U2 : Cyc7 := (1, 1, 1, 0, 0, 0)
/-- Cubic subfield generator `η = ζ_7 + ζ_7^{-1}` (`η^3 + η^2 - 2η - 1 = 0`). -/
def cyc7Eta : Cyc7 := (-1, 0, -1, -1, -1, -1)

def cyc7Add (x y : Cyc7) : Cyc7 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1,
    x.2.2.2.1 + y.2.2.2.1, x.2.2.2.2.1 + y.2.2.2.2.1, x.2.2.2.2.2 + y.2.2.2.2.2)

def cyc7Sub (x y : Cyc7) : Cyc7 :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1,
    x.2.2.2.1 - y.2.2.2.1, x.2.2.2.2.1 - y.2.2.2.2.1, x.2.2.2.2.2 - y.2.2.2.2.2)

def cyc7Neg (x : Cyc7) : Cyc7 :=
  (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2.1, -x.2.2.2.2.1, -x.2.2.2.2.2)

def cyc7Scale (c : ℤ) (x : Cyc7) : Cyc7 :=
  (c * x.1, c * x.2.1, c * x.2.2.1, c * x.2.2.2.1, c * x.2.2.2.2.1, c * x.2.2.2.2.2)

def cyc7Mul (x y : Cyc7) : Cyc7 :=
  let a0 := x.1; let a1 := x.2.1; let a2 := x.2.2.1
  let a3 := x.2.2.2.1; let a4 := x.2.2.2.2.1; let a5 := x.2.2.2.2.2
  let b0 := y.1; let b1 := y.2.1; let b2 := y.2.2.1
  let b3 := y.2.2.2.1; let b4 := y.2.2.2.2.1; let b5 := y.2.2.2.2.2
  let c6 := a1 * b5 + a2 * b4 + a3 * b3 + a4 * b2 + a5 * b1
  ( a0 * b0 + a2 * b5 + a3 * b4 + a4 * b3 + a5 * b2 - c6,
    a0 * b1 + a1 * b0 + a3 * b5 + a4 * b4 + a5 * b3 - c6,
    a0 * b2 + a1 * b1 + a2 * b0 + a4 * b5 + a5 * b4 - c6,
    a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a5 * b5 - c6,
    a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0 - c6,
    a0 * b5 + a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1 + a5 * b0 - c6 )

def cyc7Pow (x : Cyc7) : ℕ → Cyc7
  | 0 => cyc7One
  | n + 1 => cyc7Mul (cyc7Pow x n) x

theorem cyc7Mul_comm (x y : Cyc7) : cyc7Mul x y = cyc7Mul y x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  dsimp [cyc7Mul]
  exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
    (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))

theorem cyc7Mul_assoc (x y z : Cyc7) : cyc7Mul (cyc7Mul x y) z = cyc7Mul x (cyc7Mul y z) := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  rcases z with ⟨c0, c1, c2, c3, c4, c5⟩; dsimp [cyc7Mul]
  exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
    (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))

theorem cyc7Mul_one_left (x : Cyc7) : cyc7Mul cyc7One x = x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; dsimp [cyc7Mul, cyc7One]
  exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
    (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))

theorem cyc7Mul_one_right (x : Cyc7) : cyc7Mul x cyc7One = x := by
  rw [cyc7Mul_comm, cyc7Mul_one_left]

theorem cyc7Mul_zero_left (x : Cyc7) : cyc7Mul cyc7Zero x = cyc7Zero := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; dsimp [cyc7Mul, cyc7Zero]
  exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
    (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))

theorem cyc7Mul_zero_right (x : Cyc7) : cyc7Mul x cyc7Zero = cyc7Zero := by
  rw [cyc7Mul_comm, cyc7Mul_zero_left]

theorem cyc7Mul_add (x y z : Cyc7) :
    cyc7Mul x (cyc7Add y z) = cyc7Add (cyc7Mul x y) (cyc7Mul x z) := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  rcases z with ⟨c0, c1, c2, c3, c4, c5⟩; dsimp [cyc7Mul, cyc7Add]
  exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
    (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))

theorem cyc7Add_mul (x y z : Cyc7) :
    cyc7Mul (cyc7Add x y) z = cyc7Add (cyc7Mul x z) (cyc7Mul y z) := by
  rw [cyc7Mul_comm, cyc7Mul_add, cyc7Mul_comm z x, cyc7Mul_comm z y]

theorem cyc7Mul_sub (x y z : Cyc7) :
    cyc7Mul x (cyc7Sub y z) = cyc7Sub (cyc7Mul x y) (cyc7Mul x z) := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  rcases z with ⟨c0, c1, c2, c3, c4, c5⟩; dsimp [cyc7Mul, cyc7Sub]
  exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
    (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))

theorem cyc7Add_assoc (x y z : Cyc7) : cyc7Add (cyc7Add x y) z = cyc7Add x (cyc7Add y z) := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  rcases z with ⟨c0, c1, c2, c3, c4, c5⟩; dsimp [cyc7Add]
  exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
    (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))

theorem cyc7Mul_scale_left (c : ℤ) (x y : Cyc7) :
    cyc7Mul (cyc7Scale c x) y = cyc7Scale c (cyc7Mul x y) := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  dsimp [cyc7Mul, cyc7Scale]
  exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
    (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))

theorem cyc7Mul_scale_right (c : ℤ) (x y : Cyc7) :
    cyc7Mul x (cyc7Scale c y) = cyc7Scale c (cyc7Mul x y) := by
  rw [cyc7Mul_comm, cyc7Mul_scale_left, cyc7Mul_comm]

theorem cyc7Pow_succ' (x : Cyc7) (n : ℕ) :
    cyc7Pow x (n + 1) = cyc7Mul x (cyc7Pow x n) := by
  induction n with
  | zero => simp only [cyc7Pow, cyc7Mul_one_left, cyc7Mul_one_right]
  | succ n ih =>
    change cyc7Mul (cyc7Pow x (n + 1)) x = cyc7Mul x (cyc7Mul (cyc7Pow x n) x)
    rw [ih, cyc7Mul_assoc]

theorem cyc7Pow_add (x : Cyc7) (m n : ℕ) :
    cyc7Pow x (m + n) = cyc7Mul (cyc7Pow x m) (cyc7Pow x n) := by
  induction n with
  | zero => rw [Nat.add_zero, cyc7Pow, cyc7Mul_one_right]
  | succ n ih => rw [← Nat.add_assoc, cyc7Pow, ih, cyc7Pow, cyc7Mul_assoc]

/-- Fundamental cyclotomic & subfield relations in `ℤ[ζ_7]`. -/
theorem cyc7_cyclotomic_relations :
    cyc7Pow cyc7Zeta 7 = cyc7One ∧
    cyc7Add cyc7One (cyc7Add cyc7Zeta (cyc7Add cyc7ZetaSq
      (cyc7Add cyc7ZetaCu (cyc7Add cyc7Zeta4 (cyc7Add cyc7Zeta5 cyc7Zeta6))))) = cyc7Zero ∧
    cyc7Add (cyc7Mul cyc7Pi2 cyc7Pi2) (cyc7Add cyc7Pi2 (2, 0, 0, 0, 0, 0)) = cyc7Zero ∧
    cyc7Add (cyc7Mul cyc7W cyc7W) (cyc7Add (cyc7Neg cyc7W) (2, 0, 0, 0, 0, 0)) = cyc7Zero ∧
    cyc7Sub (cyc7Add (cyc7Pow cyc7Eta 3) (cyc7Pow cyc7Eta 2))
      (cyc7Add (cyc7Scale 2 cyc7Eta) cyc7One) = cyc7Zero := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Cyclic generator `σ_3 : ζ ↦ ζ^3` (`Gal(ℚ(ζ_7)/ℚ) ≅ ℤ/6ℤ`). -/
def cyc7Sigma3 (x : Cyc7) : Cyc7 :=
  let a0 := x.1; let a1 := x.2.1; let a2 := x.2.2.1
  let a3 := x.2.2.2.1; let a4 := x.2.2.2.2.1; let a5 := x.2.2.2.2.2
  (a0 - a2, a5 - a2, a3 - a2, a1 - a2, -a2, a4 - a2)

def cyc7Sigma2 (x : Cyc7) : Cyc7 := cyc7Sigma3 (cyc7Sigma3 x)
def cyc7Sigma6 (x : Cyc7) : Cyc7 := cyc7Sigma3 (cyc7Sigma2 x)
def cyc7Sigma4 (x : Cyc7) : Cyc7 := cyc7Sigma2 (cyc7Sigma2 x)
def cyc7Sigma5 (x : Cyc7) : Cyc7 := cyc7Sigma3 (cyc7Sigma4 x)

theorem cyc7Sigma3_add (x y : Cyc7) :
    cyc7Sigma3 (cyc7Add x y) = cyc7Add (cyc7Sigma3 x) (cyc7Sigma3 y) := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  dsimp [cyc7Sigma3, cyc7Add]
  exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
    (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))

theorem cyc7Sigma3_scale (c : ℤ) (x : Cyc7) :
    cyc7Sigma3 (cyc7Scale c x) = cyc7Scale c (cyc7Sigma3 x) := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; dsimp [cyc7Sigma3, cyc7Scale]
  exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
    (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))

theorem cyc7Sigma3_mul (x y : Cyc7) :
    cyc7Sigma3 (cyc7Mul x y) = cyc7Mul (cyc7Sigma3 x) (cyc7Sigma3 y) := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  dsimp [cyc7Sigma3, cyc7Mul]
  exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
    (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))

theorem cyc7Sigma2_add (x y : Cyc7) : cyc7Sigma2 (cyc7Add x y) = cyc7Add (cyc7Sigma2 x) (cyc7Sigma2 y) := by
  dsimp [cyc7Sigma2]; rw [cyc7Sigma3_add, cyc7Sigma3_add]
theorem cyc7Sigma2_scale (c : ℤ) (x : Cyc7) : cyc7Sigma2 (cyc7Scale c x) = cyc7Scale c (cyc7Sigma2 x) := by
  dsimp [cyc7Sigma2]; rw [cyc7Sigma3_scale, cyc7Sigma3_scale]
theorem cyc7Sigma2_mul (x y : Cyc7) : cyc7Sigma2 (cyc7Mul x y) = cyc7Mul (cyc7Sigma2 x) (cyc7Sigma2 y) := by
  dsimp [cyc7Sigma2]; rw [cyc7Sigma3_mul, cyc7Sigma3_mul]

theorem cyc7Sigma4_add (x y : Cyc7) : cyc7Sigma4 (cyc7Add x y) = cyc7Add (cyc7Sigma4 x) (cyc7Sigma4 y) := by
  dsimp [cyc7Sigma4]; rw [cyc7Sigma2_add, cyc7Sigma2_add]
theorem cyc7Sigma4_scale (c : ℤ) (x : Cyc7) : cyc7Sigma4 (cyc7Scale c x) = cyc7Scale c (cyc7Sigma4 x) := by
  dsimp [cyc7Sigma4]; rw [cyc7Sigma2_scale, cyc7Sigma2_scale]
theorem cyc7Sigma4_mul (x y : Cyc7) : cyc7Sigma4 (cyc7Mul x y) = cyc7Mul (cyc7Sigma4 x) (cyc7Sigma4 y) := by
  dsimp [cyc7Sigma4]; rw [cyc7Sigma2_mul, cyc7Sigma2_mul]

theorem cyc7Sigma6_mul (x y : Cyc7) : cyc7Sigma6 (cyc7Mul x y) = cyc7Mul (cyc7Sigma6 x) (cyc7Sigma6 y) := by
  dsimp [cyc7Sigma6]; rw [cyc7Sigma2_mul, cyc7Sigma3_mul]
theorem cyc7Sigma5_mul (x y : Cyc7) : cyc7Sigma5 (cyc7Mul x y) = cyc7Mul (cyc7Sigma5 x) (cyc7Sigma5 y) := by
  dsimp [cyc7Sigma5]; rw [cyc7Sigma4_mul, cyc7Sigma3_mul]

/-- **Cyclic `ℤ/6ℤ` Galois Order-6 Lattice (`ℤ[ζ_7] ⊃ ℤ[w]`, `ℤ[η]`)**:
`σ_3^6 = id`, `σ_3^2 = σ_2` fixes quadratic `ℤ[w]`, `σ_3^3 = σ_6` (complex conjugation) fixes
totally real cubic `ℤ[η]`, and `σ_3(ζ) ≠ ζ`, `σ_6(ω_7) ≠ ω_7`, `σ_3(η) ≠ η`. -/
theorem cyc7Sigma_cyclic_order6 (x : Cyc7) :
    ((cyc7Sigma3^[6]) x = x) ∧
    (cyc7Sigma3 (cyc7Sigma3 x) = cyc7Sigma2 x) ∧
    (cyc7Sigma3 (cyc7Sigma2 x) = cyc7Sigma6 x) ∧
    (cyc7Sigma3 (cyc7Sigma6 x) = cyc7Sigma4 x) ∧
    (cyc7Sigma3 (cyc7Sigma4 x) = cyc7Sigma5 x) ∧
    (cyc7Sigma3 (cyc7Sigma5 x) = x) ∧
    (cyc7Sigma6 (cyc7Sigma6 x) = x) ∧
    (cyc7Sigma2 cyc7W = cyc7W ∧ cyc7Sigma6 cyc7W ≠ cyc7W ∧
      cyc7Sigma6 cyc7Eta = cyc7Eta ∧ cyc7Sigma3 cyc7Eta ≠ cyc7Eta ∧
      cyc7Sigma3 cyc7Zeta = cyc7ZetaCu ∧ cyc7Sigma6 cyc7Zeta = cyc7Zeta6 ∧
      cyc7Sigma3 cyc7Zeta ≠ cyc7Zeta) := by
  have hgen :
      cyc7Sigma2 cyc7W = cyc7W ∧ cyc7Sigma6 cyc7W ≠ cyc7W ∧
      cyc7Sigma6 cyc7Eta = cyc7Eta ∧ cyc7Sigma3 cyc7Eta ≠ cyc7Eta ∧
      cyc7Sigma3 cyc7Zeta = cyc7ZetaCu ∧ cyc7Sigma6 cyc7Zeta = cyc7Zeta6 ∧
      cyc7Sigma3 cyc7Zeta ≠ cyc7Zeta :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨?_, rfl, rfl, rfl, rfl, ?_, ?_, hgen⟩ <;>
    · rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
      dsimp [cyc7Sigma6, cyc7Sigma5, cyc7Sigma4, cyc7Sigma2, cyc7Sigma3]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
        (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))

/-- Quadratic relative norm `N_{ℤ[ζ_7]/ℤ[w]}(x) = x * σ_2(x) * σ_4(x) = u + v w` (`w = 1 + ω_7`). -/
def cyc7RelQuad (x : Cyc7) : ℤ × ℤ :=
  let p := cyc7Mul x (cyc7Mul (cyc7Sigma2 x) (cyc7Sigma4 x))
  (p.1 - p.2.1, p.2.1)

/-- Embedding `ℤ[w] → ℤ[ζ_7]` via `(u, v) ↦ u + v w` (`w = (1 + √(-7))/2`). -/
def quadToCyc7 (u v : ℤ) : Cyc7 := (u + v, v, v, 0, v, 0)

theorem cyc7Mul_sigma2_sigma4_eq_quadToCyc7 (x : Cyc7) :
    cyc7Mul x (cyc7Mul (cyc7Sigma2 x) (cyc7Sigma4 x)) =
      quadToCyc7 (cyc7RelQuad x).1 (cyc7RelQuad x).2 := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  dsimp [cyc7RelQuad, quadToCyc7, cyc7Mul, cyc7Sigma4, cyc7Sigma2, cyc7Sigma3]
  exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
    (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))

theorem quadToCyc7_hom (u1 v1 u2 v2 : ℤ) :
    quadToCyc7 (u1 + u2) (v1 + v2) = cyc7Add (quadToCyc7 u1 v1) (quadToCyc7 u2 v2) ∧
    quadToCyc7 (heegMul 7 (u1, v1) (u2, v2)).1 (heegMul 7 (u1, v1) (u2, v2)).2 =
      cyc7Mul (quadToCyc7 u1 v1) (quadToCyc7 u2 v2) ∧
    (quadToCyc7 u1 v1 = cyc7Zero ↔ u1 = 0 ∧ v1 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp [quadToCyc7, cyc7Add]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
      (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
  · dsimp [quadToCyc7, heegMul, cyc7Mul]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
      (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
  · dsimp [quadToCyc7, cyc7Zero]
    refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · simp only [Prod.mk.injEq] at h
      exact ⟨by omega, h.2.1⟩
    · simp only [Prod.mk.injEq]
      exact ⟨by omega, h2, h2, trivial, h2, trivial⟩

/-- Cubic relative norm `N_{ℤ[ζ_7]/ℤ[η]}(x) = x * σ_6(x)` landing in real symmetric `ℤ[η]`. -/
def cyc7RelCubic (x : Cyc7) : Cyc7 := cyc7Mul x (cyc7Sigma6 x)

theorem cyc7RelCubic_symm (x : Cyc7) :
    let y := cyc7RelCubic x
    y.2.1 = 0 ∧ y.2.2.2.2.2 = y.2.2.1 ∧ y.2.2.2.2.1 = y.2.2.2.1 := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  dsimp [cyc7RelCubic, cyc7Mul, cyc7Sigma6, cyc7Sigma2, cyc7Sigma3]
  refine ⟨by ring, by ring, by ring⟩

/-- Sextic field norm `N_{ℚ(ζ_7)/ℚ}(x) = heegNorm 7 u v = u^2 + u v + 2 v^2` linked directly
to `StarkHeegnerCompleteLatticeAndPrimeSplittingDuality.heegNorm 7`. -/
def cyc7Norm (x : Cyc7) : ℤ :=
  let q := cyc7RelQuad x
  heegNorm 7 q.1 q.2

theorem cyc7Norm_nonneg (x : Cyc7) : 0 ≤ cyc7Norm x :=
  heegNorm_nonneg (by decide) (by decide) (cyc7RelQuad x).1 (cyc7RelQuad x).2

theorem cyc7RelQuad_mul (x y : Cyc7) :
    cyc7RelQuad (cyc7Mul x y) = heegMul 7 (cyc7RelQuad x) (cyc7RelQuad y) := by
  have hrel : cyc7Mul (cyc7Mul x y) (cyc7Mul (cyc7Sigma2 (cyc7Mul x y)) (cyc7Sigma4 (cyc7Mul x y))) =
      cyc7Mul (cyc7Mul x (cyc7Mul (cyc7Sigma2 x) (cyc7Sigma4 x)))
        (cyc7Mul y (cyc7Mul (cyc7Sigma2 y) (cyc7Sigma4 y))) := by
    rw [cyc7Sigma2_mul, cyc7Sigma4_mul]
    simp only [cyc7Mul_assoc]
    congr 1
    rw [← cyc7Mul_assoc y, cyc7Mul_comm y (cyc7Sigma2 x), cyc7Mul_assoc]
    congr 1
    rw [← cyc7Mul_assoc, ← cyc7Mul_assoc (cyc7Mul y (cyc7Sigma2 y)),
      cyc7Mul_comm (cyc7Mul y (cyc7Sigma2 y)) (cyc7Sigma4 x),
      cyc7Mul_assoc (cyc7Sigma4 x), cyc7Mul_assoc y]
  rw [cyc7Mul_sigma2_sigma4_eq_quadToCyc7, cyc7Mul_sigma2_sigma4_eq_quadToCyc7,
    cyc7Mul_sigma2_sigma4_eq_quadToCyc7] at hrel
  rw [← (quadToCyc7_hom _ _ _ _).2.1] at hrel
  dsimp [quadToCyc7, heegMul] at hrel ⊢
  simp only [Prod.mk.injEq] at hrel
  exact Prod.ext (by omega) (by omega)

theorem cyc7Norm_mul (x y : Cyc7) :
    cyc7Norm (cyc7Mul x y) = cyc7Norm x * cyc7Norm y := by
  dsimp [cyc7Norm]
  rw [cyc7RelQuad_mul]
  exact heegNorm_mul 7 (cyc7RelQuad x) (cyc7RelQuad y)

theorem cyc7Norm_pow (x : Cyc7) (n : ℕ) : cyc7Norm (cyc7Pow x n) = cyc7Norm x ^ n := by
  induction n with
  | zero =>
    dsimp [cyc7Pow]
    rw [pow_zero]
    exact (by decide : cyc7Norm cyc7One = 1)
  | succ n ih => rw [cyc7Pow, cyc7Norm_mul, ih, pow_succ]

theorem cyc7Norm_eq_galois_prod (x : Cyc7) :
    (cyc7Norm x, 0, 0, 0, 0, 0) =
      cyc7Mul x (cyc7Mul (cyc7Sigma2 x) (cyc7Mul (cyc7Sigma4 x)
        (cyc7Mul (cyc7Sigma6 x) (cyc7Mul (cyc7Sigma3 x) (cyc7Sigma5 x))))) := by
  have hs6_1 : cyc7Sigma6 (quadToCyc7 (cyc7RelQuad x).1 (cyc7RelQuad x).2) =
      quadToCyc7 ((cyc7RelQuad x).1 + (cyc7RelQuad x).2) (-(cyc7RelQuad x).2) := by
    dsimp [quadToCyc7, cyc7Sigma6, cyc7Sigma2, cyc7Sigma3]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
      (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
  have hprod : cyc7Mul (cyc7Sigma6 x) (cyc7Mul (cyc7Sigma3 x) (cyc7Sigma5 x)) =
      cyc7Sigma6 (cyc7Mul x (cyc7Mul (cyc7Sigma2 x) (cyc7Sigma4 x))) := by
    have h26 : cyc7Sigma6 (cyc7Sigma2 x) = cyc7Sigma5 x := rfl
    have h46 : cyc7Sigma6 (cyc7Sigma4 x) = cyc7Sigma3 x := by
      rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
      dsimp [cyc7Sigma6, cyc7Sigma4, cyc7Sigma2, cyc7Sigma3]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
        (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
    rw [cyc7Sigma6_mul, cyc7Sigma6_mul, h26, h46, cyc7Mul_comm (cyc7Sigma5 x) (cyc7Sigma3 x)]
  have hnorm_q : cyc7Mul (quadToCyc7 (cyc7RelQuad x).1 (cyc7RelQuad x).2)
      (quadToCyc7 ((cyc7RelQuad x).1 + (cyc7RelQuad x).2) (-(cyc7RelQuad x).2)) =
      (cyc7Norm x, 0, 0, 0, 0, 0) := by
    rw [← (quadToCyc7_hom _ _ _ _).2.1]
    dsimp [quadToCyc7, heegMul, cyc7Norm, heegNorm]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
      (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
  calc (cyc7Norm x, 0, 0, 0, 0, 0)
      = cyc7Mul (cyc7Mul x (cyc7Mul (cyc7Sigma2 x) (cyc7Sigma4 x)))
          (cyc7Sigma6 (cyc7Mul x (cyc7Mul (cyc7Sigma2 x) (cyc7Sigma4 x)))) := by
        rw [cyc7Mul_sigma2_sigma4_eq_quadToCyc7, hs6_1, hnorm_q]
    _ = cyc7Mul (cyc7Mul x (cyc7Mul (cyc7Sigma2 x) (cyc7Sigma4 x)))
          (cyc7Mul (cyc7Sigma6 x) (cyc7Mul (cyc7Sigma3 x) (cyc7Sigma5 x))) := by rw [hprod]
    _ = cyc7Mul x (cyc7Mul (cyc7Sigma2 x) (cyc7Mul (cyc7Sigma4 x)
          (cyc7Mul (cyc7Sigma6 x) (cyc7Mul (cyc7Sigma3 x) (cyc7Sigma5 x))))) := by
        simp only [cyc7Mul_assoc]

private theorem cyc7RelQuad_add_scale (r q : Cyc7) (m : ℤ) :
    ∃ da db : ℤ, cyc7RelQuad (cyc7Add r (cyc7Scale m q)) =
      ((cyc7RelQuad r).1 + m * da, (cyc7RelQuad r).2 + m * db) := by
  let r2 := cyc7Sigma2 r; let r4 := cyc7Sigma4 r
  let q2 := cyc7Sigma2 q; let q4 := cyc7Sigma4 q
  have h12 : cyc7Mul (cyc7Add r (cyc7Scale m q)) (cyc7Sigma2 (cyc7Add r (cyc7Scale m q))) =
      cyc7Add (cyc7Mul r r2) (cyc7Scale m (cyc7Add (cyc7Mul q r2)
        (cyc7Add (cyc7Mul r q2) (cyc7Scale m (cyc7Mul q q2))))) := by
    rw [cyc7Sigma2_add, cyc7Sigma2_scale, cyc7Mul_add, cyc7Add_mul, cyc7Add_mul,
      cyc7Mul_scale_left, cyc7Mul_scale_right, cyc7Mul_scale_left, cyc7Mul_scale_right]
    rcases cyc7Mul r r2 with ⟨a0, a1, a2, a3, a4, a5⟩
    rcases cyc7Mul q r2 with ⟨b0, b1, b2, b3, b4, b5⟩
    rcases cyc7Mul r q2 with ⟨c0, c1, c2, c3, c4, c5⟩
    rcases cyc7Mul q q2 with ⟨d0, d1, d2, d3, d4, d5⟩
    dsimp [cyc7Add, cyc7Scale]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
      (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
  set t1 := cyc7Add (cyc7Mul q r2) (cyc7Add (cyc7Mul r q2) (cyc7Scale m (cyc7Mul q q2)))
  have h124 : cyc7Mul (cyc7Add (cyc7Mul r r2) (cyc7Scale m t1))
      (cyc7Sigma4 (cyc7Add r (cyc7Scale m q))) =
      cyc7Add (cyc7Mul (cyc7Mul r r2) r4) (cyc7Scale m (cyc7Add (cyc7Mul t1 r4)
        (cyc7Add (cyc7Mul (cyc7Mul r r2) q4) (cyc7Scale m (cyc7Mul t1 q4))))) := by
    rw [cyc7Sigma4_add, cyc7Sigma4_scale, cyc7Mul_add, cyc7Add_mul, cyc7Add_mul,
      cyc7Mul_scale_left, cyc7Mul_scale_right, cyc7Mul_scale_left, cyc7Mul_scale_right]
    rcases cyc7Mul (cyc7Mul r r2) r4 with ⟨a0, a1, a2, a3, a4, a5⟩
    rcases cyc7Mul t1 r4 with ⟨b0, b1, b2, b3, b4, b5⟩
    rcases cyc7Mul (cyc7Mul r r2) q4 with ⟨c0, c1, c2, c3, c4, c5⟩
    rcases cyc7Mul t1 q4 with ⟨d0, d1, d2, d3, d4, d5⟩
    dsimp [cyc7Add, cyc7Scale]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
      (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
  set w := cyc7Add (cyc7Mul t1 r4) (cyc7Add (cyc7Mul (cyc7Mul r r2) q4) (cyc7Scale m (cyc7Mul t1 q4)))
  refine ⟨w.1 - w.2.1, w.2.1, ?_⟩
  dsimp [cyc7RelQuad]
  rw [← cyc7Mul_assoc (cyc7Add r (cyc7Scale m q)), h12, h124, ← cyc7Mul_assoc r]
  dsimp [cyc7Add, cyc7Scale, r2, r4]
  exact Prod.ext (by ring) (by ring)

theorem cyc7Norm_add_scale (r q : Cyc7) (m : ℤ) :
    ∃ k : ℤ, cyc7Norm (cyc7Add r (cyc7Scale m q)) = cyc7Norm r + m * k := by
  obtain ⟨da, db, hrq⟩ := cyc7RelQuad_add_scale r q m
  dsimp [cyc7Norm]; rw [hrq]
  dsimp [heegNorm]
  refine ⟨2 * (cyc7RelQuad r).1 * da + m * da ^ 2 + (cyc7RelQuad r).1 * db +
      (cyc7RelQuad r).2 * da + m * da * db + 2 * (2 * (cyc7RelQuad r).2 * db + m * db ^ 2), ?_⟩
  ring

private theorem cyc7Norm_emod3 (x : Cyc7) :
    cyc7Norm x % 3 =
      cyc7Norm (x.1 % 3, x.2.1 % 3, x.2.2.1 % 3,
        x.2.2.2.1 % 3, x.2.2.2.2.1 % 3, x.2.2.2.2.2 % 3) % 3 := by
  let r : Cyc7 := (x.1 % 3, x.2.1 % 3, x.2.2.1 % 3,
    x.2.2.2.1 % 3, x.2.2.2.2.1 % 3, x.2.2.2.2.2 % 3)
  let q : Cyc7 := (x.1 / 3, x.2.1 / 3, x.2.2.1 / 3,
    x.2.2.2.1 / 3, x.2.2.2.2.1 / 3, x.2.2.2.2.2 / 3)
  have hx : x = cyc7Add r (cyc7Scale 3 q) := by
    dsimp [r, q, cyc7Add, cyc7Scale]
    exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))
  obtain ⟨k, hk⟩ := cyc7Norm_add_scale r q 3
  conv_lhs => rw [hx, hk]
  dsimp only [r]; omega

private theorem cyc7_three_inert_bool :
    checkNatBox6 3 (fun r => decide (cyc7Norm r % 3 = 0) == decide (r = cyc7Zero)) = true := by
  decide

/-- Positive-definite sextic trace form `cyc7TrPos x = 1/2 Tr(x * σ_6(x))`:
`2 cyc7TrPos x = ∑_{0≤i<j≤6} (c_i - c_j)^2` with `c = (a0..a5, 0)`. -/
def cyc7TrPos (x : Cyc7) : ℤ :=
  let a0 := x.1; let a1 := x.2.1; let a2 := x.2.2.1
  let a3 := x.2.2.2.1; let a4 := x.2.2.2.2.1; let a5 := x.2.2.2.2.2
  3 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2) -
    (a0 * a1 + a0 * a2 + a0 * a3 + a0 * a4 + a0 * a5 +
      a1 * a2 + a1 * a3 + a1 * a4 + a1 * a5 +
      a2 * a3 + a2 * a4 + a2 * a5 +
      a3 * a4 + a3 * a5 + a4 * a5)

theorem cyc7TrPos_sos (x : Cyc7) :
    2 * cyc7TrPos x =
      x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2.1 ^ 2 + x.2.2.2.2.1 ^ 2 + x.2.2.2.2.2 ^ 2 +
      (x.1 - x.2.1) ^ 2 + (x.1 - x.2.2.1) ^ 2 + (x.1 - x.2.2.2.1) ^ 2 +
      (x.1 - x.2.2.2.2.1) ^ 2 + (x.1 - x.2.2.2.2.2) ^ 2 +
      (x.2.1 - x.2.2.1) ^ 2 + (x.2.1 - x.2.2.2.1) ^ 2 +
      (x.2.1 - x.2.2.2.2.1) ^ 2 + (x.2.1 - x.2.2.2.2.2) ^ 2 +
      (x.2.2.1 - x.2.2.2.1) ^ 2 + (x.2.2.1 - x.2.2.2.2.1) ^ 2 + (x.2.2.1 - x.2.2.2.2.2) ^ 2 +
      (x.2.2.2.1 - x.2.2.2.2.1) ^ 2 + (x.2.2.2.1 - x.2.2.2.2.2) ^ 2 +
      (x.2.2.2.2.1 - x.2.2.2.2.2) ^ 2 := by
  dsimp [cyc7TrPos]; ring

theorem cyc7TrPos_nonneg (x : Cyc7) : 0 ≤ cyc7TrPos x := by
  have h2 := cyc7TrPos_sos x
  nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2.1,
    sq_nonneg x.2.2.2.1, sq_nonneg x.2.2.2.2.1, sq_nonneg x.2.2.2.2.2,
    sq_nonneg (x.1 - x.2.1), sq_nonneg (x.1 - x.2.2.1), sq_nonneg (x.1 - x.2.2.2.1),
    sq_nonneg (x.1 - x.2.2.2.2.1), sq_nonneg (x.1 - x.2.2.2.2.2),
    sq_nonneg (x.2.1 - x.2.2.1), sq_nonneg (x.2.1 - x.2.2.2.1),
    sq_nonneg (x.2.1 - x.2.2.2.2.1), sq_nonneg (x.2.1 - x.2.2.2.2.2),
    sq_nonneg (x.2.2.1 - x.2.2.2.1), sq_nonneg (x.2.2.1 - x.2.2.2.2.1),
    sq_nonneg (x.2.2.1 - x.2.2.2.2.2), sq_nonneg (x.2.2.2.1 - x.2.2.2.2.1),
    sq_nonneg (x.2.2.2.1 - x.2.2.2.2.2), sq_nonneg (x.2.2.2.2.1 - x.2.2.2.2.2)]

theorem cyc7TrPos_eq_zero_iff (x : Cyc7) : cyc7TrPos x = 0 ↔ x = cyc7Zero := by
  constructor
  · intro h
    have h2 := cyc7TrPos_sos x
    rw [h] at h2
    have hsum : x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2.1 ^ 2 + x.2.2.2.2.1 ^ 2 + x.2.2.2.2.2 ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (x.1 - x.2.1), sq_nonneg (x.1 - x.2.2.1), sq_nonneg (x.1 - x.2.2.2.1),
        sq_nonneg (x.1 - x.2.2.2.2.1), sq_nonneg (x.1 - x.2.2.2.2.2),
        sq_nonneg (x.2.1 - x.2.2.1), sq_nonneg (x.2.1 - x.2.2.2.1),
        sq_nonneg (x.2.1 - x.2.2.2.2.1), sq_nonneg (x.2.1 - x.2.2.2.2.2),
        sq_nonneg (x.2.2.1 - x.2.2.2.1), sq_nonneg (x.2.2.1 - x.2.2.2.2.1),
        sq_nonneg (x.2.2.1 - x.2.2.2.2.2), sq_nonneg (x.2.2.2.1 - x.2.2.2.2.1),
        sq_nonneg (x.2.2.2.1 - x.2.2.2.2.2), sq_nonneg (x.2.2.2.2.1 - x.2.2.2.2.2)]
    have h6sq : x.1 ^ 2 = 0 ∧ x.2.1 ^ 2 = 0 ∧ x.2.2.1 ^ 2 = 0 ∧
        x.2.2.2.1 ^ 2 = 0 ∧ x.2.2.2.2.1 ^ 2 = 0 ∧ x.2.2.2.2.2 ^ 2 = 0 := by
      have s0 := sq_nonneg x.1; have s1 := sq_nonneg x.2.1; have s2 := sq_nonneg x.2.2.1
      have s3 := sq_nonneg x.2.2.2.1; have s4 := sq_nonneg x.2.2.2.2.1; have s5 := sq_nonneg x.2.2.2.2.2
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have h0 := sq_eq_zero_iff.mp h6sq.1
    have h1 := sq_eq_zero_iff.mp h6sq.2.1
    have h2' := sq_eq_zero_iff.mp h6sq.2.2.1
    have h3 := sq_eq_zero_iff.mp h6sq.2.2.2.1
    have h4 := sq_eq_zero_iff.mp h6sq.2.2.2.2.1
    have h5 := sq_eq_zero_iff.mp h6sq.2.2.2.2.2
    rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; dsimp at h0 h1 h2' h3 h4 h5
    subst h0 h1 h2' h3 h4 h5; rfl
  · rintro rfl; decide

theorem cyc7TrPos_scale (c : ℤ) (x : Cyc7) :
    cyc7TrPos (cyc7Scale c x) = c ^ 2 * cyc7TrPos x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; dsimp [cyc7TrPos, cyc7Scale]; ring

def cyc7Dvd (a x : Cyc7) : Prop := ∃ q : Cyc7, cyc7Mul a q = x

/-- **`(3)` Is Inert in `ℤ[ζ_7]` (`ℤ[ζ_7]/(3) ≅ 𝔽_{729}`)**:
`3 ∣ N(x) ↔ 729 ∣ N(x) ↔ (3) ∣ x`, and every nonzero `{0,1,2}^6` coset has a mod-`3` inverse
given explicitly by `(N(r) % 3) * ∏_{k=2}^6 σ_k(r)`. -/
theorem cyc7_three_inert :
    (∀ x : Cyc7, (3 ∣ cyc7Norm x ↔ 729 ∣ cyc7Norm x) ∧
      (3 ∣ cyc7Norm x ↔ cyc7Dvd (3, 0, 0, 0, 0, 0) x)) ∧
    (∀ r : Cyc7, (0 ≤ r.1 ∧ r.1 < 3) → (0 ≤ r.2.1 ∧ r.2.1 < 3) →
      (0 ≤ r.2.2.1 ∧ r.2.2.1 < 3) → (0 ≤ r.2.2.2.1 ∧ r.2.2.2.1 < 3) →
      (0 ≤ r.2.2.2.2.1 ∧ r.2.2.2.2.1 < 3) → (0 ≤ r.2.2.2.2.2 ∧ r.2.2.2.2.2 < 3) →
      r ≠ cyc7Zero →
      cyc7Norm r % 3 ≠ 0 ∧ ∃ y : Cyc7,
        (0 ≤ y.1 ∧ y.1 < 3) ∧ (0 ≤ y.2.1 ∧ y.2.1 < 3) ∧
        (0 ≤ y.2.2.1 ∧ y.2.2.1 < 3) ∧ (0 ≤ y.2.2.2.1 ∧ y.2.2.2.1 < 3) ∧
        (0 ≤ y.2.2.2.2.1 ∧ y.2.2.2.2.1 < 3) ∧ (0 ≤ y.2.2.2.2.2 ∧ y.2.2.2.2.2 < 3) ∧
        (cyc7Mul r y).1 % 3 = 1 ∧ (cyc7Mul r y).2.1 % 3 = 0 ∧
        (cyc7Mul r y).2.2.1 % 3 = 0 ∧ (cyc7Mul r y).2.2.2.1 % 3 = 0 ∧
        (cyc7Mul r y).2.2.2.2.1 % 3 = 0 ∧ (cyc7Mul r y).2.2.2.2.2 % 3 = 0) := by
  have hdiv : ∀ x : Cyc7, 3 ∣ cyc7Norm x ↔ cyc7Dvd (3, 0, 0, 0, 0, 0) x := by
    intro x
    let r : Cyc7 := (x.1 % 3, x.2.1 % 3, x.2.2.1 % 3,
      x.2.2.2.1 % 3, x.2.2.2.2.1 % 3, x.2.2.2.2.2 % 3)
    have hr0 : 0 ≤ r.1 ∧ r.1 < 3 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hr1 : 0 ≤ r.2.1 ∧ r.2.1 < 3 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hr2 : 0 ≤ r.2.2.1 ∧ r.2.2.1 < 3 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hr3 : 0 ≤ r.2.2.2.1 ∧ r.2.2.2.1 < 3 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hr4 : 0 ≤ r.2.2.2.2.1 ∧ r.2.2.2.2.1 < 3 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hr5 : 0 ≤ r.2.2.2.2.2 ∧ r.2.2.2.2.2 < 3 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hb := checkNatBox6_sound cyc7_three_inert_bool r hr0 hr1 hr2 hr3 hr4 hr5
    have hem := cyc7Norm_emod3 x
    constructor
    · rintro ⟨k, hk⟩
      change cyc7Norm x % 3 = cyc7Norm r % 3 at hem
      have hmod0 : cyc7Norm r % 3 = 0 := by omega
      rw [decide_eq_true hmod0] at hb
      have hrzero : r = cyc7Zero := by simpa using hb
      refine ⟨(x.1 / 3, x.2.1 / 3, x.2.2.1 / 3,
        x.2.2.2.1 / 3, x.2.2.2.2.1 / 3, x.2.2.2.2.2 / 3), ?_⟩
      dsimp [r, cyc7Zero] at hrzero
      simp only [Prod.mk.injEq] at hrzero
      dsimp [cyc7Mul]
      simp only [zero_mul, add_zero, sub_zero]
      exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
          (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))
    · rintro ⟨q, hq⟩
      have hn : cyc7Norm x = 729 * cyc7Norm q := by
        rw [← hq, cyc7Norm_mul, show cyc7Norm (3, 0, 0, 0, 0, 0) = 729 by decide]
      exact ⟨243 * cyc7Norm q, by omega⟩
  refine ⟨fun x => ⟨?_, hdiv x⟩, ?_⟩
  · constructor
    · intro h
      obtain ⟨q, hq⟩ := (hdiv x).mp h
      rw [← hq, cyc7Norm_mul, show cyc7Norm (3, 0, 0, 0, 0, 0) = 729 by decide]
      exact ⟨cyc7Norm q, rfl⟩
    · rintro ⟨k, hk⟩; exact ⟨243 * k, by omega⟩
  · intro r h0 h1 h2 h3 h4 h5 hne
    have hb := checkNatBox6_sound cyc7_three_inert_bool r h0 h1 h2 h3 h4 h5
    have hneq : decide (r = cyc7Zero) = false := decide_eq_false hne
    have hn0 : cyc7Norm r % 3 ≠ 0 := by
      intro hz; rw [decide_eq_true hz, hneq] at hb; contradiction
    let cof := cyc7Mul (cyc7Sigma2 r) (cyc7Mul (cyc7Sigma4 r)
      (cyc7Mul (cyc7Sigma6 r) (cyc7Mul (cyc7Sigma3 r) (cyc7Sigma5 r))))
    let w := cyc7Scale (cyc7Norm r % 3) cof
    let y : Cyc7 := (w.1 % 3, w.2.1 % 3, w.2.2.1 % 3,
      w.2.2.2.1 % 3, w.2.2.2.2.1 % 3, w.2.2.2.2.2 % 3)
    have hwy : w = cyc7Add y (cyc7Scale 3 (w.1 / 3, w.2.1 / 3, w.2.2.1 / 3,
        w.2.2.2.1 / 3, w.2.2.2.2.1 / 3, w.2.2.2.2.2 / 3)) := by
      dsimp [y, cyc7Add, cyc7Scale]
      exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
          (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))
    have hrw : cyc7Mul r w = ((cyc7Norm r % 3) * cyc7Norm r, 0, 0, 0, 0, 0) := by
      dsimp [w]
      rw [cyc7Mul_scale_right]
      have hgp := (cyc7Norm_eq_galois_prod r).symm
      change cyc7Mul r cof = (cyc7Norm r, 0, 0, 0, 0, 0) at hgp
      rw [hgp]; dsimp [cyc7Scale]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
        (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
    have hrw_sub : cyc7Mul r w = cyc7Add (cyc7Mul r y) (cyc7Scale 3 (cyc7Mul r (w.1 / 3,
        w.2.1 / 3, w.2.2.1 / 3, w.2.2.2.1 / 3, w.2.2.2.2.1 / 3, w.2.2.2.2.2 / 3))) := by
      conv_lhs => rw [hwy]
      rw [cyc7Mul_add, cyc7Mul_scale_right]
    have hsq1 : ((cyc7Norm r % 3) * cyc7Norm r) % 3 = 1 := by
      have hm : cyc7Norm r % 3 = 1 ∨ cyc7Norm r % 3 = 2 := by omega
      rw [Int.mul_emod, Int.emod_emod]
      rcases hm with h | h <;> rw [h] <;> decide
    refine ⟨hn0, y,
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩,
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩,
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩,
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩,
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩,
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩, ?_⟩
    rw [hrw_sub] at hrw
    dsimp [cyc7Add, cyc7Scale] at hrw
    simp only [Prod.mk.injEq] at hrw
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem cyc7Norm_eq_zero_iff (x : Cyc7) : cyc7Norm x = 0 ↔ x = cyc7Zero := by
  constructor
  · intro hn
    suffices h : ∀ n : ℕ, ∀ z : Cyc7, (cyc7TrPos z).natAbs = n → cyc7Norm z = 0 → z = cyc7Zero from
      h _ x rfl hn
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro z hz_n hnz
      by_cases hz0 : z = cyc7Zero
      · exact hz0
      · have h3n : 3 ∣ cyc7Norm z := ⟨0, by omega⟩
        obtain ⟨q, hq⟩ := (cyc7_three_inert.1 z).2.mp h3n
        have hq_sc : z = cyc7Scale 3 q := by
          rw [← hq]; rcases q with ⟨q0, q1, q2, q3, q4, q5⟩; dsimp [cyc7Mul, cyc7Scale]
          exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
            (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
        have hqn : cyc7Norm q = 0 := by
          have := congrArg cyc7Norm hq
          rw [cyc7Norm_mul, show cyc7Norm (3, 0, 0, 0, 0, 0) = 729 by decide] at this
          omega
        have htr_z : 1 ≤ cyc7TrPos z := by
          have hnn := cyc7TrPos_nonneg z
          have hne : cyc7TrPos z ≠ 0 := fun h => hz0 ((cyc7TrPos_eq_zero_iff z).mp h)
          omega
        have htr_q : cyc7TrPos z = 9 * cyc7TrPos q := by
          rw [hq_sc, cyc7TrPos_scale]; ring
        have hnn_q := cyc7TrPos_nonneg q
        have hlt_nat : (cyc7TrPos q).natAbs < n := by omega
        have hqz := ih _ hlt_nat q rfl hqn
        rw [hq_sc, hqz]; rfl
  · rintro rfl; exact (by decide : cyc7Norm cyc7Zero = 0)

theorem cyc7Mul_left_cancel {x y z : Cyc7} (hx : x ≠ cyc7Zero)
    (h : cyc7Mul x y = cyc7Mul x z) : y = z := by
  have hsub : cyc7Mul x (cyc7Sub y z) = cyc7Zero := by
    rw [cyc7Mul_sub, h]
    rcases cyc7Mul x z with ⟨u0, u1, u2, u3, u4, u5⟩
    dsimp [cyc7Sub, cyc7Zero]; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have hn := congrArg cyc7Norm hsub
  rw [cyc7Norm_mul, show cyc7Norm cyc7Zero = 0 by decide] at hn
  have hxn : cyc7Norm x ≠ 0 := fun h0 => hx ((cyc7Norm_eq_zero_iff x).mp h0)
  have hyn : cyc7Norm (cyc7Sub y z) = 0 := (mul_eq_zero.mp hn).resolve_left hxn
  have hyz := (cyc7Norm_eq_zero_iff _).mp hyn
  rcases y with ⟨y0, y1, y2, y3, y4, y5⟩; rcases z with ⟨z0, z1, z2, z3, z4, z5⟩
  dsimp [cyc7Sub, cyc7Zero] at hyz
  simp only [Prod.mk.injEq] at hyz ⊢
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem cyc7TrPos_pair_sos (a0 ak u v w z : ℤ) :
    7 * (2 * ak - a0) ^ 2 + 21 * a0 ^ 2 ≤
      12 * (3 * (a0 ^ 2 + ak ^ 2 + u ^ 2 + v ^ 2 + w ^ 2 + z ^ 2) -
        (a0 * ak + a0 * u + a0 * v + a0 * w + a0 * z +
          ak * u + ak * v + ak * w + ak * z +
          u * v + u * w + u * z + v * w + v * z + w * z)) := by
  have hdiff :
      24 * (3 * (a0 ^ 2 + ak ^ 2 + u ^ 2 + v ^ 2 + w ^ 2 + z ^ 2) -
        (a0 * ak + a0 * u + a0 * v + a0 * w + a0 * z +
          ak * u + ak * v + ak * w + ak * z +
          u * v + u * w + u * z + v * w + v * z + w * z)) -
        2 * (7 * (2 * ak - a0) ^ 2 + 21 * a0 ^ 2) =
      (3 * (u + v + w + z) - 4 * (a0 + ak)) ^ 2 +
        21 * ((u - v) ^ 2 + (u - w) ^ 2 + (u - z) ^ 2 +
          (v - w) ^ 2 + (v - z) ^ 2 + (w - z) ^ 2) := by ring
  nlinarith [sq_nonneg (3 * (u + v + w + z) - 4 * (a0 + ak)),
    sq_nonneg (u - v), sq_nonneg (u - w), sq_nonneg (u - z),
    sq_nonneg (v - w), sq_nonneg (v - z), sq_nonneg (w - z)]

/-- Tight 2D slice inequality `7 (2 a_k - a_0)^2 + 21 a_0^2 ≤ 12 cyc7TrPos x` for all `k = 1..5`. -/
theorem cyc7TrPos_tight_slice (x : Cyc7) :
    7 * (2 * x.2.1 - x.1) ^ 2 + 21 * x.1 ^ 2 ≤ 12 * cyc7TrPos x ∧
    7 * (2 * x.2.2.1 - x.1) ^ 2 + 21 * x.1 ^ 2 ≤ 12 * cyc7TrPos x ∧
    7 * (2 * x.2.2.2.1 - x.1) ^ 2 + 21 * x.1 ^ 2 ≤ 12 * cyc7TrPos x ∧
    7 * (2 * x.2.2.2.2.1 - x.1) ^ 2 + 21 * x.1 ^ 2 ≤ 12 * cyc7TrPos x ∧
    7 * (2 * x.2.2.2.2.2 - x.1) ^ 2 + 21 * x.1 ^ 2 ≤ 12 * cyc7TrPos x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  dsimp [cyc7TrPos]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [show 3 * (a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2) - (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 +
        a1*a2 + a1*a3 + a1*a4 + a1*a5 + a2*a3 + a2*a4 + a2*a5 + a3*a4 + a3*a5 + a4*a5) =
      3 * (a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2) - (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 +
        a1*a2 + a1*a3 + a1*a4 + a1*a5 + a2*a3 + a2*a4 + a2*a5 + a3*a4 + a3*a5 + a4*a5) from rfl] using
      cyc7TrPos_pair_sos a0 a1 a2 a3 a4 a5
  · exact le_trans (cyc7TrPos_pair_sos a0 a2 a1 a3 a4 a5) (by linarith [show
      3 * (a0^2 + a2^2 + a1^2 + a3^2 + a4^2 + a5^2) - (a0*a2 + a0*a1 + a0*a3 + a0*a4 + a0*a5 +
        a2*a1 + a2*a3 + a2*a4 + a2*a5 + a1*a3 + a1*a4 + a1*a5 + a3*a4 + a3*a5 + a4*a5) =
      3 * (a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2) - (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 +
        a1*a2 + a1*a3 + a1*a4 + a1*a5 + a2*a3 + a2*a4 + a2*a5 + a3*a4 + a3*a5 + a4*a5) by ring])
  · exact le_trans (cyc7TrPos_pair_sos a0 a3 a1 a2 a4 a5) (by linarith [show
      3 * (a0^2 + a3^2 + a1^2 + a2^2 + a4^2 + a5^2) - (a0*a3 + a0*a1 + a0*a2 + a0*a4 + a0*a5 +
        a3*a1 + a3*a2 + a3*a4 + a3*a5 + a1*a2 + a1*a4 + a1*a5 + a2*a4 + a2*a5 + a4*a5) =
      3 * (a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2) - (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 +
        a1*a2 + a1*a3 + a1*a4 + a1*a5 + a2*a3 + a2*a4 + a2*a5 + a3*a4 + a3*a5 + a4*a5) by ring])
  · exact le_trans (cyc7TrPos_pair_sos a0 a4 a1 a2 a3 a5) (by linarith [show
      3 * (a0^2 + a4^2 + a1^2 + a2^2 + a3^2 + a5^2) - (a0*a4 + a0*a1 + a0*a2 + a0*a3 + a0*a5 +
        a4*a1 + a4*a2 + a4*a3 + a4*a5 + a1*a2 + a1*a3 + a1*a5 + a2*a3 + a2*a5 + a3*a5) =
      3 * (a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2) - (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 +
        a1*a2 + a1*a3 + a1*a4 + a1*a5 + a2*a3 + a2*a4 + a2*a5 + a3*a4 + a3*a5 + a4*a5) by ring])
  · exact le_trans (cyc7TrPos_pair_sos a0 a5 a1 a2 a3 a4) (by linarith [show
      3 * (a0^2 + a5^2 + a1^2 + a2^2 + a3^2 + a4^2) - (a0*a5 + a0*a1 + a0*a2 + a0*a3 + a0*a4 +
        a5*a1 + a5*a2 + a5*a3 + a5*a4 + a1*a2 + a1*a3 + a1*a4 + a2*a3 + a2*a4 + a3*a4) =
      3 * (a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2) - (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 +
        a1*a2 + a1*a3 + a1*a4 + a1*a5 + a2*a3 + a2*a4 + a2*a5 + a3*a4 + a3*a5 + a4*a5) by ring])

/-- Sharp coordinate bound `7 a_i^2 ≤ 4 cyc7TrPos x` (`= (2^2 * 7)` equality at `(2,1,1,1,1,1)`). -/
theorem cyc7TrPos_coord_bounds (x : Cyc7) :
    7 * x.1 ^ 2 ≤ 4 * cyc7TrPos x ∧
    7 * x.2.1 ^ 2 ≤ 4 * cyc7TrPos x ∧
    7 * x.2.2.1 ^ 2 ≤ 4 * cyc7TrPos x ∧
    7 * x.2.2.2.1 ^ 2 ≤ 4 * cyc7TrPos x ∧
    7 * x.2.2.2.2.1 ^ 2 ≤ 4 * cyc7TrPos x ∧
    7 * x.2.2.2.2.2 ^ 2 ≤ 4 * cyc7TrPos x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  have h1 := cyc7TrPos_pair_sos a0 a1 a2 a3 a4 a5
  have ha0 : 7 * a0 ^ 2 ≤ 4 * cyc7TrPos (a0, a1, a2, a3, a4, a5) := by
    dsimp [cyc7TrPos]; nlinarith [sq_nonneg (2 * a1 - a0)]
  have ha1 : 7 * a1 ^ 2 ≤ 4 * cyc7TrPos (a0, a1, a2, a3, a4, a5) := by
    have h := cyc7TrPos_pair_sos a1 a0 a2 a3 a4 a5
    dsimp [cyc7TrPos]
    nlinarith [sq_nonneg (2 * a0 - a1), show
      3 * (a1^2 + a0^2 + a2^2 + a3^2 + a4^2 + a5^2) - (a1*a0 + a1*a2 + a1*a3 + a1*a4 + a1*a5 +
        a0*a2 + a0*a3 + a0*a4 + a0*a5 + a2*a3 + a2*a4 + a2*a5 + a3*a4 + a3*a5 + a4*a5) =
      3 * (a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2) - (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 +
        a1*a2 + a1*a3 + a1*a4 + a1*a5 + a2*a3 + a2*a4 + a2*a5 + a3*a4 + a3*a5 + a4*a5) by ring]
  have ha2 : 7 * a2 ^ 2 ≤ 4 * cyc7TrPos (a0, a1, a2, a3, a4, a5) := by
    have h := cyc7TrPos_pair_sos a2 a0 a1 a3 a4 a5
    dsimp [cyc7TrPos]
    nlinarith [sq_nonneg (2 * a0 - a2), show
      3 * (a2^2 + a0^2 + a1^2 + a3^2 + a4^2 + a5^2) - (a2*a0 + a2*a1 + a2*a3 + a2*a4 + a2*a5 +
        a0*a1 + a0*a3 + a0*a4 + a0*a5 + a1*a3 + a1*a4 + a1*a5 + a3*a4 + a3*a5 + a4*a5) =
      3 * (a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2) - (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 +
        a1*a2 + a1*a3 + a1*a4 + a1*a5 + a2*a3 + a2*a4 + a2*a5 + a3*a4 + a3*a5 + a4*a5) by ring]
  have ha3 : 7 * a3 ^ 2 ≤ 4 * cyc7TrPos (a0, a1, a2, a3, a4, a5) := by
    have h := cyc7TrPos_pair_sos a3 a0 a1 a2 a4 a5
    dsimp [cyc7TrPos]
    nlinarith [sq_nonneg (2 * a0 - a3), show
      3 * (a3^2 + a0^2 + a1^2 + a2^2 + a4^2 + a5^2) - (a3*a0 + a3*a1 + a3*a2 + a3*a4 + a3*a5 +
        a0*a1 + a0*a2 + a0*a4 + a0*a5 + a1*a2 + a1*a4 + a1*a5 + a2*a4 + a2*a5 + a4*a5) =
      3 * (a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2) - (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 +
        a1*a2 + a1*a3 + a1*a4 + a1*a5 + a2*a3 + a2*a4 + a2*a5 + a3*a4 + a3*a5 + a4*a5) by ring]
  have ha4 : 7 * a4 ^ 2 ≤ 4 * cyc7TrPos (a0, a1, a2, a3, a4, a5) := by
    have h := cyc7TrPos_pair_sos a4 a0 a1 a2 a3 a5
    dsimp [cyc7TrPos]
    nlinarith [sq_nonneg (2 * a0 - a4), show
      3 * (a4^2 + a0^2 + a1^2 + a2^2 + a3^2 + a5^2) - (a4*a0 + a4*a1 + a4*a2 + a4*a3 + a4*a5 +
        a0*a1 + a0*a2 + a0*a3 + a0*a5 + a1*a2 + a1*a3 + a1*a5 + a2*a3 + a2*a5 + a3*a5) =
      3 * (a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2) - (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 +
        a1*a2 + a1*a3 + a1*a4 + a1*a5 + a2*a3 + a2*a4 + a2*a5 + a3*a4 + a3*a5 + a4*a5) by ring]
  have ha5 : 7 * a5 ^ 2 ≤ 4 * cyc7TrPos (a0, a1, a2, a3, a4, a5) := by
    have h := cyc7TrPos_pair_sos a5 a0 a1 a2 a3 a4
    dsimp [cyc7TrPos]
    nlinarith [sq_nonneg (2 * a0 - a5), show
      3 * (a5^2 + a0^2 + a1^2 + a2^2 + a3^2 + a4^2) - (a5*a0 + a5*a1 + a5*a2 + a5*a3 + a5*a4 +
        a0*a1 + a0*a2 + a0*a3 + a0*a4 + a1*a2 + a1*a3 + a1*a4 + a2*a3 + a2*a4 + a3*a4) =
      3 * (a0^2 + a1^2 + a2^2 + a3^2 + a4^2 + a5^2) - (a0*a1 + a0*a2 + a0*a3 + a0*a4 + a0*a5 +
        a1*a2 + a1*a3 + a1*a4 + a1*a5 + a2*a3 + a2*a4 + a2*a5 + a3*a4 + a3*a5 + a4*a5) by ring]
  exact ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩

/-- Exact denominator-free bilinear cross-term `cyc7Bilin2` (`cyc7TrPos(x+y) = cyc7TrPos x + cyc7Bilin2 x y + cyc7TrPos y`). -/
def cyc7Bilin2 (x y : Cyc7) : ℤ :=
  let a0 := x.1; let a1 := x.2.1; let a2 := x.2.2.1
  let a3 := x.2.2.2.1; let a4 := x.2.2.2.2.1; let a5 := x.2.2.2.2.2
  let b0 := y.1; let b1 := y.2.1; let b2 := y.2.2.1
  let b3 := y.2.2.2.1; let b4 := y.2.2.2.2.1; let b5 := y.2.2.2.2.2
  6 * (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4 + a5 * b5) -
    (a0 * (b1 + b2 + b3 + b4 + b5) + a1 * (b0 + b2 + b3 + b4 + b5) +
      a2 * (b0 + b1 + b3 + b4 + b5) + a3 * (b0 + b1 + b2 + b4 + b5) +
      a4 * (b0 + b1 + b2 + b3 + b5) + a5 * (b0 + b1 + b2 + b3 + b4))

theorem cyc7Bilin2_symm (x y : Cyc7) : cyc7Bilin2 x y = cyc7Bilin2 y x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  dsimp [cyc7Bilin2]; ring

theorem cyc7TrPos_add (x y : Cyc7) :
    cyc7TrPos (cyc7Add x y) = cyc7TrPos x + cyc7Bilin2 x y + cyc7TrPos y := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  dsimp [cyc7TrPos, cyc7Add, cyc7Bilin2]; ring

theorem cyc7Bilin2_scale_left (c : ℤ) (x y : Cyc7) :
    cyc7Bilin2 (cyc7Scale c x) y = c * cyc7Bilin2 x y := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
  dsimp [cyc7Bilin2, cyc7Scale]; ring

theorem cyc7Bilin2_scale_right (c : ℤ) (x y : Cyc7) :
    cyc7Bilin2 x (cyc7Scale c y) = c * cyc7Bilin2 x y := by
  rw [cyc7Bilin2_symm, cyc7Bilin2_scale_left, cyc7Bilin2_symm]

theorem cyc7Bilin2_sq_le (x y : Cyc7) :
    cyc7Bilin2 x y ^ 2 ≤ 4 * cyc7TrPos x * cyc7TrPos y := by
  by_cases hy0 : cyc7TrPos y = 0
  · have hyz := (cyc7TrPos_eq_zero_iff y).mp hy0
    subst hyz
    have hb0 : cyc7Bilin2 x cyc7Zero = 0 := by
      rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; dsimp [cyc7Bilin2, cyc7Zero]; ring
    rw [hb0, hy0]; norm_num
  · have hy_pos : 0 < cyc7TrPos y := lt_of_le_of_ne (cyc7TrPos_nonneg y) (Ne.symm hy0)
    have hnn := cyc7TrPos_nonneg
      (cyc7Add (cyc7Scale (2 * cyc7TrPos y) x) (cyc7Scale (-cyc7Bilin2 x y) y))
    rw [cyc7TrPos_add, cyc7TrPos_scale, cyc7TrPos_scale,
      cyc7Bilin2_scale_left, cyc7Bilin2_scale_right] at hnn
    have hfact :
        (2 * cyc7TrPos y) ^ 2 * cyc7TrPos x +
          (2 * cyc7TrPos y) * (-cyc7Bilin2 x y * cyc7Bilin2 x y) +
          (-cyc7Bilin2 x y) ^ 2 * cyc7TrPos y =
        cyc7TrPos y * (4 * cyc7TrPos x * cyc7TrPos y - cyc7Bilin2 x y ^ 2) := by ring
    rw [hfact] at hnn
    nlinarith

/-- Generic Cauchy–Schwarz descent step shared across `mod π_2` and `mod 2`. -/
theorem cyc7TrPos_drop_of_bounds {q y s x : Cyc7}
    {d_num d_den m_num m_den R : ℤ}
    (hq : d_den * cyc7TrPos q ≤ d_num * cyc7TrPos (cyc7Add y s))
    (hm : m_den * cyc7TrPos y ≤ m_num * cyc7TrPos x)
    (hs : cyc7TrPos s ≤ R)
    (hd_pos : 0 < d_den) (hd_nn : 0 ≤ d_num)
    (hm_pos : 0 < m_den) (hm_nn : 0 ≤ m_num)
    (_hr_nn : 0 ≤ R) (hx_nn : 0 ≤ cyc7TrPos x)
    (hnonneg : d_num * m_den * R ≤ (d_den * m_den - d_num * m_num) * cyc7TrPos x)
    (hquad : 4 * d_num ^ 2 * m_num * m_den * R * cyc7TrPos x <
      ((d_den * m_den - d_num * m_num) * cyc7TrPos x - d_num * m_den * R) ^ 2) :
    cyc7TrPos q < cyc7TrPos x := by
  have hcs : cyc7Bilin2 y s ^ 2 ≤ 4 * cyc7TrPos y * cyc7TrPos s := cyc7Bilin2_sq_le y s
  have hy_nn := cyc7TrPos_nonneg y
  have hs_nn := cyc7TrPos_nonneg s
  have hcs_m : (m_den * cyc7Bilin2 y s) ^ 2 ≤ 4 * m_num * m_den * R * cyc7TrPos x := by
    have h1 : (m_den * cyc7Bilin2 y s) ^ 2 = m_den ^ 2 * cyc7Bilin2 y s ^ 2 := by ring
    have h2 : m_den ^ 2 * cyc7Bilin2 y s ^ 2 ≤ 4 * (m_den * cyc7TrPos y) * (m_den * cyc7TrPos s) := by
      nlinarith [sq_nonneg m_den]
    have h3 : 4 * (m_den * cyc7TrPos y) * (m_den * cyc7TrPos s) ≤
        4 * (m_num * cyc7TrPos x) * (m_den * R) := by
      have hms : m_den * cyc7TrPos s ≤ m_den * R := mul_le_mul_of_nonneg_left hs (by positivity)
      have hpd := mul_le_mul hm hms (mul_nonneg (by positivity) hs_nn) (mul_nonneg hm_nn hx_nn)
      linarith
    linarith
  have hlin_b : d_num * (m_den * cyc7Bilin2 y s) <
      (d_den * m_den - d_num * m_num) * cyc7TrPos x - d_num * m_den * R := by
    by_contra hnot
    have hge : (d_den * m_den - d_num * m_num) * cyc7TrPos x - d_num * m_den * R ≤
        d_num * (m_den * cyc7Bilin2 y s) := by omega
    have hsq : ((d_den * m_den - d_num * m_num) * cyc7TrPos x - d_num * m_den * R) ^ 2 ≤
        (d_num * (m_den * cyc7Bilin2 y s)) ^ 2 := by nlinarith
    have hsq2 : (d_num * (m_den * cyc7Bilin2 y s)) ^ 2 ≤ 4 * d_num ^ 2 * m_num * m_den * R * cyc7TrPos x := by
      nlinarith [sq_nonneg d_num]
    linarith
  have hadd := cyc7TrPos_add y s
  have hm_dn : d_den * m_den * cyc7TrPos q ≤ d_num * (m_den * cyc7TrPos (cyc7Add y s)) := by nlinarith
  have hm_step : m_den * cyc7TrPos (cyc7Add y s) ≤
      m_num * cyc7TrPos x + m_den * cyc7Bilin2 y s + m_den * R := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ m_den) hy_nn]
  have hm_total : d_den * m_den * cyc7TrPos q ≤
      d_num * (m_num * cyc7TrPos x + m_den * cyc7Bilin2 y s + m_den * R) := by
    nlinarith
  have hm_lt : d_den * m_den * cyc7TrPos q < d_den * m_den * cyc7TrPos x := by nlinarith
  exact lt_of_mul_lt_mul_left hm_lt (le_of_lt (mul_pos hd_pos hm_pos))

theorem cyc7TrPos_mul_torsion (x : Cyc7) :
    cyc7TrPos (cyc7Neg x) = cyc7TrPos x ∧ cyc7TrPos (cyc7Mul cyc7Zeta x) = cyc7TrPos x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  dsimp [cyc7TrPos, cyc7Neg, cyc7Mul, cyc7Zeta]
  exact ⟨by ring, by ring⟩

theorem cyc7TrPos_mul_pi2 (x : Cyc7) :
    cyc7TrPos (cyc7Mul cyc7Pi2 x) = 2 * cyc7TrPos x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  dsimp [cyc7TrPos, cyc7Mul, cyc7Pi2]; ring

theorem cyc7TrPos_mul_pi2c (x : Cyc7) :
    cyc7TrPos (cyc7Mul cyc7Pi2Conj x) = 2 * cyc7TrPos x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  dsimp [cyc7TrPos, cyc7Mul, cyc7Pi2Conj]; ring

theorem cyc7TrPos_mul_two (x : Cyc7) :
    cyc7TrPos (cyc7Mul (2, 0, 0, 0, 0, 0) x) = 4 * cyc7TrPos x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; dsimp [cyc7TrPos, cyc7Mul]; ring

-- Private real cubic embeddings for sharp 1+zeta bound & mod pi_7 escape
private theorem eta_cubic_exists :
    ∃ η : ℝ, η ^ 3 + η ^ 2 - 2 * η - 1 = 0 ∧ (6 / 5 : ℝ) ≤ η ∧ η ≤ 5 / 4 := by
  let f : ℝ → ℝ := fun t => t ^ 3 + t ^ 2 - 2 * t - 1
  have hcont : ContinuousOn f (Set.Icc (6 / 5 : ℝ) (5 / 4)) := Continuous.continuousOn
    ((((continuous_id.pow 3).add (continuous_id.pow 2)).sub (continuous_const.mul continuous_id)).sub continuous_const)
  have hmem : (0 : ℝ) ∈ Set.Icc (f (6 / 5)) (f (5 / 4)) := by dsimp [f]; constructor <;> norm_num
  obtain ⟨η, hIcc, hzero⟩ := intermediate_value_Icc (by norm_num) hcont hmem
  exact ⟨η, hzero, hIcc.1, hIcc.2⟩

private def cpMul (p q : ℝ × ℝ) : ℝ × ℝ := (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)
private def cpConj (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)
private def cpNormSq (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

private theorem cpNormSq_nonneg (p : ℝ × ℝ) : 0 ≤ cpNormSq p := by
  dsimp [cpNormSq]; nlinarith [sq_nonneg p.1, sq_nonneg p.2]

private theorem cpNormSq_mul (p q : ℝ × ℝ) : cpNormSq (cpMul p q) = cpNormSq p * cpNormSq q := by
  dsimp [cpNormSq, cpMul]; ring

private def cyc7Emb (c s : ℝ) (x : Cyc7) : ℝ × ℝ :=
  let re : ℝ := x.1 + x.2.1 * c + x.2.2.1 * (2 * c ^ 2 - 1) + x.2.2.2.1 * (4 * c ^ 3 - 3 * c) +
    x.2.2.2.2.1 * (4 * c ^ 3 - 3 * c) + x.2.2.2.2.2 * (2 * c ^ 2 - 1)
  let im : ℝ := s * (x.2.1 + x.2.2.1 * (2 * c) + x.2.2.2.1 * (4 * c ^ 2 - 1) -
    x.2.2.2.2.1 * (4 * c ^ 2 - 1) - x.2.2.2.2.2 * (2 * c))
  (re, im)

private theorem cyc7Emb_mul (c s : ℝ) (hc : 8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1 = 0) (hs : s ^ 2 = 1 - c ^ 2)
    (x y : Cyc7) : cyc7Emb c s (cyc7Mul x y) = cpMul (cyc7Emb c s x) (cyc7Emb c s y) := by
  have hc3 : 8 * c ^ 3 = -4 * c ^ 2 + 4 * c + 1 := by linarith
  have hs2 : s * s = 1 - c ^ 2 := by rw [← sq]; exact hs
  have hz2_re : c * c - s * s = 2 * c ^ 2 - 1 := by rw [hs2]; ring
  have hz3_re : c * (2 * c ^ 2 - 1) - s * (s * (2 * c)) = 4 * c ^ 3 - 3 * c := by
    calc c * (2 * c ^ 2 - 1) - s * (s * (2 * c)) = c * (2 * c ^ 2 - 1) - (s * s) * (2 * c) := by ring
      _ = c * (2 * c ^ 2 - 1) - (1 - c ^ 2) * (2 * c) := by rw [hs2]
      _ = 4 * c ^ 3 - 3 * c := by ring
  have hz4_re : c * (4 * c ^ 3 - 3 * c) - s * (s * (4 * c ^ 2 - 1)) = 4 * c ^ 3 - 3 * c := by
    calc c * (4 * c ^ 3 - 3 * c) - s * (s * (4 * c ^ 2 - 1))
        = 4 * c ^ 4 - 3 * c ^ 2 - (s * s) * (4 * c ^ 2 - 1) := by ring
      _ = 4 * c ^ 4 - 3 * c ^ 2 - (1 - c ^ 2) * (4 * c ^ 2 - 1) := by rw [hs2]
      _ = c * (8 * c ^ 3) - 8 * c ^ 2 + 1 := by ring
      _ = c * (-4 * c ^ 2 + 4 * c + 1) - 8 * c ^ 2 + 1 := by rw [hc3]
      _ = -(8 * c ^ 3) / 2 - 4 * c ^ 2 + c + 1 := by ring
      _ = -(-4 * c ^ 2 + 4 * c + 1) / 2 - 4 * c ^ 2 + c + 1 := by rw [hc3]
      _ = (-4 * c ^ 2 + 4 * c + 1) / 2 - 3 * c := by ring
      _ = (8 * c ^ 3) / 2 - 3 * c := by rw [hc3]
      _ = 4 * c ^ 3 - 3 * c := by ring
  have hz4_im : c * (4 * c ^ 2 - 1) + (4 * c ^ 3 - 3 * c) = -(4 * c ^ 2 - 1) := by linarith
  have hz5_re : c * (4 * c ^ 3 - 3 * c) + s * (s * (4 * c ^ 2 - 1)) = 2 * c ^ 2 - 1 := by
    calc c * (4 * c ^ 3 - 3 * c) + s * (s * (4 * c ^ 2 - 1))
        = 4 * c ^ 4 - 3 * c ^ 2 + (s * s) * (4 * c ^ 2 - 1) := by ring
      _ = 4 * c ^ 4 - 3 * c ^ 2 + (1 - c ^ 2) * (4 * c ^ 2 - 1) := by rw [hs2]
      _ = 2 * c ^ 2 - 1 := by ring
  have hz5_im : -(c * (4 * c ^ 2 - 1)) + (4 * c ^ 3 - 3 * c) = -(2 * c) := by linarith
  have hz6_re : c * (2 * c ^ 2 - 1) + s * (s * (2 * c)) = c := by
    calc c * (2 * c ^ 2 - 1) + s * (s * (2 * c)) = c * (2 * c ^ 2 - 1) + (s * s) * (2 * c) := by ring
      _ = c * (2 * c ^ 2 - 1) + (1 - c ^ 2) * (2 * c) := by rw [hs2]
      _ = c := by ring
  have hsum_re : (1 : ℝ) + c + (2 * c ^ 2 - 1) + (4 * c ^ 3 - 3 * c) +
      (4 * c ^ 3 - 3 * c) + (2 * c ^ 2 - 1) + c = 0 := by linarith
  have hzeta : ∀ u : Cyc7, cyc7Emb c s (cyc7Mul cyc7Zeta u) = cpMul (c, s) (cyc7Emb c s u) := by
    rintro ⟨b0, b1, b2, b3, b4, b5⟩
    have hm : cyc7Mul cyc7Zeta (b0, b1, b2, b3, b4, b5) =
        (-b5, b0 - b5, b1 - b5, b2 - b5, b3 - b5, b4 - b5) := by
      dsimp [cyc7Mul, cyc7Zeta]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
        (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
    rw [hm]; dsimp [cyc7Emb, cpMul]; push_cast; ext
    · calc -(b5 : ℝ) + (b0 - b5) * c + (b1 - b5) * (2 * c ^ 2 - 1) + (b2 - b5) * (4 * c ^ 3 - 3 * c) +
          (b3 - b5) * (4 * c ^ 3 - 3 * c) + (b4 - b5) * (2 * c ^ 2 - 1)
          = b0 * c + b1 * (2 * c ^ 2 - 1) + b2 * (4 * c ^ 3 - 3 * c) + b3 * (4 * c ^ 3 - 3 * c) +
            b4 * (2 * c ^ 2 - 1) + b5 * (c - (1 + c + (2 * c ^ 2 - 1) + (4 * c ^ 3 - 3 * c) +
              (4 * c ^ 3 - 3 * c) + (2 * c ^ 2 - 1) + c)) := by ring
        _ = b0 * c + b1 * (c * c - s * s) + b2 * (c * (2 * c ^ 2 - 1) - s * (s * (2 * c))) +
            b3 * (c * (4 * c ^ 3 - 3 * c) - s * (s * (4 * c ^ 2 - 1))) +
            b4 * (c * (4 * c ^ 3 - 3 * c) + s * (s * (4 * c ^ 2 - 1))) +
            b5 * (c * (2 * c ^ 2 - 1) + s * (s * (2 * c))) := by
              rw [hsum_re, hz2_re, hz3_re, hz4_re, hz5_re, hz6_re]; ring
        _ = _ := by ring
    · calc s * ((b0 - b5 : ℝ) + (b1 - b5) * (2 * c) + (b2 - b5) * (4 * c ^ 2 - 1) -
          (b3 - b5) * (4 * c ^ 2 - 1) - (b4 - b5) * (2 * c))
          = s * (b0 + b1 * (2 * c) + b2 * (c * (2 * c) + (2 * c ^ 2 - 1)) +
              b3 * (c * (4 * c ^ 2 - 1) + (4 * c ^ 3 - 3 * c)) +
              b4 * (-(c * (4 * c ^ 2 - 1)) + (4 * c ^ 3 - 3 * c)) + b5 * (-1)) := by
              rw [hz4_im, hz5_im]; ring
        _ = _ := by ring
  have hadd : ∀ u v : Cyc7, cyc7Emb c s (cyc7Add u v) =
      ((cyc7Emb c s u).1 + (cyc7Emb c s v).1, (cyc7Emb c s u).2 + (cyc7Emb c s v).2) := by
    intro u v; dsimp [cyc7Emb, cyc7Add]; push_cast; ext <;> ring
  have hsc : ∀ (k : ℤ) (u : Cyc7), cyc7Emb c s (cyc7Scale k u) =
      ((k : ℝ) * (cyc7Emb c s u).1, (k : ℝ) * (cyc7Emb c s u).2) := by
    intro k u; dsimp [cyc7Emb, cyc7Scale]; push_cast; ext <;> ring
  let e1 : Cyc7 := cyc7Zeta
  let e2 : Cyc7 := cyc7Mul cyc7Zeta e1
  let e3 : Cyc7 := cyc7Mul cyc7Zeta e2
  let e4 : Cyc7 := cyc7Mul cyc7Zeta e3
  let e5 : Cyc7 := cyc7Mul cyc7Zeta e4
  have hx_eq : cyc7Mul x y = cyc7Add (cyc7Scale x.1 y) (cyc7Add (cyc7Scale x.2.1 (cyc7Mul e1 y))
      (cyc7Add (cyc7Scale x.2.2.1 (cyc7Mul e2 y)) (cyc7Add (cyc7Scale x.2.2.2.1 (cyc7Mul e3 y))
        (cyc7Add (cyc7Scale x.2.2.2.2.1 (cyc7Mul e4 y)) (cyc7Scale x.2.2.2.2.2 (cyc7Mul e5 y)))))) := by
    rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; rcases y with ⟨b0, b1, b2, b3, b4, b5⟩
    dsimp [e1, e2, e3, e4, e5, cyc7Mul, cyc7Add, cyc7Scale, cyc7Zeta]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
      (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
  have hx_only : x = cyc7Add (cyc7Scale x.1 cyc7One) (cyc7Add (cyc7Scale x.2.1 e1)
      (cyc7Add (cyc7Scale x.2.2.1 e2) (cyc7Add (cyc7Scale x.2.2.2.1 e3)
        (cyc7Add (cyc7Scale x.2.2.2.2.1 e4) (cyc7Scale x.2.2.2.2.2 e5))))) := by
    rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
    dsimp [e1, e2, e3, e4, e5, cyc7One, cyc7Mul, cyc7Add, cyc7Scale, cyc7Zeta]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
      (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
  have hone_emb : cyc7Emb c s cyc7One = (1, 0) := by dsimp [cyc7Emb, cyc7One]; norm_num
  have hmul_zeta_assoc : ∀ u v : Cyc7, cyc7Mul (cyc7Mul cyc7Zeta u) v = cyc7Mul cyc7Zeta (cyc7Mul u v) := by
    rintro ⟨u0, u1, u2, u3, u4, u5⟩ ⟨v0, v1, v2, v3, v4, v5⟩
    dsimp [cyc7Mul, cyc7Zeta]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
      (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
  have step_e : ∀ e : Cyc7,
      cyc7Emb c s (cyc7Mul e y) = cpMul (cyc7Emb c s e) (cyc7Emb c s y) →
      cyc7Emb c s (cyc7Mul (cyc7Mul cyc7Zeta e) y) =
        cpMul (cyc7Emb c s (cyc7Mul cyc7Zeta e)) (cyc7Emb c s y) := by
    intro e ih
    calc cyc7Emb c s (cyc7Mul (cyc7Mul cyc7Zeta e) y)
        = cyc7Emb c s (cyc7Mul cyc7Zeta (cyc7Mul e y)) := by rw [hmul_zeta_assoc]
      _ = cpMul (c, s) (cyc7Emb c s (cyc7Mul e y)) := hzeta _
      _ = cpMul (c, s) (cpMul (cyc7Emb c s e) (cyc7Emb c s y)) := by rw [ih]
      _ = cpMul (cpMul (c, s) (cyc7Emb c s e)) (cyc7Emb c s y) := by dsimp [cpMul]; ext <;> ring
      _ = cpMul (cyc7Emb c s (cyc7Mul cyc7Zeta e)) (cyc7Emb c s y) := by rw [← hzeta]
  have he1 : cyc7Emb c s (cyc7Mul e1 y) = cpMul (cyc7Emb c s e1) (cyc7Emb c s y) := by
    have he1_emb : cyc7Emb c s e1 = (c, s) := by dsimp [e1, cyc7Emb, cyc7Zeta]; ext <;> ring
    rw [he1_emb]; exact hzeta y
  have he2 : cyc7Emb c s (cyc7Mul e2 y) = cpMul (cyc7Emb c s e2) (cyc7Emb c s y) := step_e e1 he1
  have he3 : cyc7Emb c s (cyc7Mul e3 y) = cpMul (cyc7Emb c s e3) (cyc7Emb c s y) := step_e e2 he2
  have he4 : cyc7Emb c s (cyc7Mul e4 y) = cpMul (cyc7Emb c s e4) (cyc7Emb c s y) := step_e e3 he3
  have he5 : cyc7Emb c s (cyc7Mul e5 y) = cpMul (cyc7Emb c s e5) (cyc7Emb c s y) := step_e e4 he4
  conv_lhs => rw [hx_eq]
  conv_rhs => rw [hx_only]
  rw [hadd, hadd, hadd, hadd, hadd, hadd, hadd, hadd, hadd, hadd]
  rw [hsc, hsc, hsc, hsc, hsc, hsc, hsc, hsc, hsc, hsc, hsc, hsc]
  rw [hone_emb, he1, he2, he3, he4, he5]
  dsimp [cpMul]; ext <;> ring

private theorem cyc7Emb_sigma6_normSq (c s : ℝ) (hc : 8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1 = 0)
    (hs : s ^ 2 = 1 - c ^ 2) (x : Cyc7) :
    (cyc7Emb c s (cyc7RelCubic x)).1 = cpNormSq (cyc7Emb c s x) := by
  have hc3 : 8 * c ^ 3 = -4 * c ^ 2 + 4 * c + 1 := by linarith
  have hs2 : s * s = 1 - c ^ 2 := by rw [← sq]; exact hs
  have hsum_re : (1 : ℝ) + c + (2 * c ^ 2 - 1) + (4 * c ^ 3 - 3 * c) +
      (4 * c ^ 3 - 3 * c) + (2 * c ^ 2 - 1) + c = 0 := by linarith
  have hs6_emb : cyc7Emb c s (cyc7Sigma6 x) = cpConj (cyc7Emb c s x) := by
    rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
    have hs6_eq : cyc7Sigma6 (a0, a1, a2, a3, a4, a5) =
        (a0 - a1, -a1, a5 - a1, a4 - a1, a3 - a1, a2 - a1) := by
      dsimp [cyc7Sigma6, cyc7Sigma2, cyc7Sigma3]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
        (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
    rw [hs6_eq]
    dsimp [cyc7Emb, cpConj]
    push_cast
    ext
    · calc (a0 - a1 : ℝ) + (-a1) * c + (a5 - a1) * (2 * c ^ 2 - 1) +
          (a4 - a1) * (4 * c ^ 3 - 3 * c) + (a3 - a1) * (4 * c ^ 3 - 3 * c) +
          (a2 - a1) * (2 * c ^ 2 - 1)
          = a0 + a1 * c + a2 * (2 * c ^ 2 - 1) + a3 * (4 * c ^ 3 - 3 * c) +
            a4 * (4 * c ^ 3 - 3 * c) + a5 * (2 * c ^ 2 - 1) -
            a1 * ((1 : ℝ) + c + (2 * c ^ 2 - 1) + (4 * c ^ 3 - 3 * c) +
              (4 * c ^ 3 - 3 * c) + (2 * c ^ 2 - 1) + c) := by ring
        _ = _ := by rw [hsum_re]; ring
    · ring
  dsimp [cyc7RelCubic]
  rw [cyc7Emb_mul c s hc hs, hs6_emb]
  dsimp [cpMul, cpConj, cpNormSq]; ring

private theorem cyc7TrPos_eq_three_embs (η : ℝ) (hη : η ^ 3 + η ^ 2 - 2 * η - 1 = 0)
    (hlo : (6 / 5 : ℝ) ≤ η) (hhi : η ≤ 5 / 4) (x : Cyc7) :
    let c1 : ℝ := η / 2
    let c2 : ℝ := (η ^ 2 - 2) / 2
    let c3 : ℝ := (1 - η - η ^ 2) / 2
    let s1 : ℝ := Real.sqrt (1 - c1 ^ 2)
    let s2 : ℝ := Real.sqrt (1 - c2 ^ 2)
    let s3 : ℝ := Real.sqrt (1 - c3 ^ 2)
    (cyc7TrPos x : ℝ) = cpNormSq (cyc7Emb c1 s1 x) + cpNormSq (cyc7Emb c2 s2 x) +
      cpNormSq (cyc7Emb c3 s3 x) ∧
    (8 * c1 ^ 3 + 4 * c1 ^ 2 - 4 * c1 - 1 = 0 ∧ s1 ^ 2 = 1 - c1 ^ 2) ∧
    (8 * c2 ^ 3 + 4 * c2 ^ 2 - 4 * c2 - 1 = 0 ∧ s2 ^ 2 = 1 - c2 ^ 2) ∧
    (8 * c3 ^ 3 + 4 * c3 ^ 2 - 4 * c3 - 1 = 0 ∧ s3 ^ 2 = 1 - c3 ^ 2) := by
  intro c1 c2 c3 s1 s2 s3
  have hc1 : 8 * c1 ^ 3 + 4 * c1 ^ 2 - 4 * c1 - 1 = 0 := by
    calc 8 * c1 ^ 3 + 4 * c1 ^ 2 - 4 * c1 - 1 = η ^ 3 + η ^ 2 - 2 * η - 1 := by dsimp [c1]; ring
      _ = 0 := hη
  have hc2 : 8 * c2 ^ 3 + 4 * c2 ^ 2 - 4 * c2 - 1 = 0 := by
    calc 8 * c2 ^ 3 + 4 * c2 ^ 2 - 4 * c2 - 1
        = (η ^ 3 + η ^ 2 - 2 * η - 1) * (η ^ 3 - η ^ 2 - 2 * η + 1) := by dsimp [c2]; ring
      _ = 0 := by rw [hη, zero_mul]
  have hc3 : 8 * c3 ^ 3 + 4 * c3 ^ 2 - 4 * c3 - 1 = 0 := by
    calc 8 * c3 ^ 3 + 4 * c3 ^ 2 - 4 * c3 - 1
        = (η ^ 3 + η ^ 2 - 2 * η - 1) * (-η ^ 3 - 2 * η ^ 2 + η + 1) := by dsimp [c3]; ring
      _ = 0 := by rw [hη, zero_mul]
  have hs1 : s1 ^ 2 = 1 - c1 ^ 2 := Real.sq_sqrt (by dsimp [c1]; nlinarith)
  have hs2 : s2 ^ 2 = 1 - c2 ^ 2 := Real.sq_sqrt (by dsimp [c2]; nlinarith)
  have hs3 : s3 ^ 2 = 1 - c3 ^ 2 := Real.sq_sqrt (by dsimp [c3]; nlinarith)
  have h1 := cyc7Emb_sigma6_normSq c1 s1 hc1 hs1 x
  have h2 := cyc7Emb_sigma6_normSq c2 s2 hc2 hs2 x
  have h3 := cyc7Emb_sigma6_normSq c3 s3 hc3 hs3 x
  have hsym := cyc7RelCubic_symm x
  set y := cyc7RelCubic x
  have hy_re : ∀ c s : ℝ, (cyc7Emb c s y).1 =
      (y.1 : ℝ) + y.2.2.1 * (4 * c ^ 2 - 2) + y.2.2.2.1 * (8 * c ^ 3 - 6 * c) := by
    intro c s; dsimp [cyc7Emb]
    have h21 : y.2.1 = 0 := hsym.1
    have h52 : y.2.2.2.2.2 = y.2.2.1 := hsym.2.1
    have h43 : y.2.2.2.2.1 = y.2.2.2.1 := hsym.2.2
    rw [h21, h52, h43]; push_cast; ring
  have htr_y : cyc7TrPos x = 3 * y.1 - y.2.2.1 - y.2.2.2.1 := by
    rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
    dsimp [y, cyc7TrPos, cyc7RelCubic, cyc7Mul, cyc7Sigma6, cyc7Sigma2, cyc7Sigma3]; ring
  have hs_y2 : (4 * c1 ^ 2 - 2) + (4 * c2 ^ 2 - 2) + (4 * c3 ^ 2 - 2) = -1 := by
    calc (4 * c1 ^ 2 - 2) + (4 * c2 ^ 2 - 2) + (4 * c3 ^ 2 - 2)
        = -1 + 2 * η * (η ^ 3 + η ^ 2 - 2 * η - 1) := by dsimp [c1, c2, c3]; ring
      _ = -1 := by rw [hη]; ring
  have hs_y3 : (8 * c1 ^ 3 - 6 * c1) + (8 * c2 ^ 3 - 6 * c2) + (8 * c3 ^ 3 - 6 * c3) = -1 := by
    calc (8 * c1 ^ 3 - 6 * c1) + (8 * c2 ^ 3 - 6 * c2) + (8 * c3 ^ 3 - 6 * c3)
        = -1 + (3 - 3 * η - 3 * η ^ 2) * (η ^ 3 + η ^ 2 - 2 * η - 1) := by dsimp [c1, c2, c3]; ring
      _ = -1 := by rw [hη]; ring
  refine ⟨?_, ⟨hc1, hs1⟩, ⟨hc2, hs2⟩, ⟨hc3, hs3⟩⟩
  rw [← h1, ← h2, ← h3, hy_re c1 s1, hy_re c2 s2, hy_re c3 s3, htr_y]
  push_cast
  calc 3 * (y.1 : ℝ) - y.2.2.1 - y.2.2.2.1
      = 3 * y.1 + y.2.2.1 * ((4 * c1 ^ 2 - 2) + (4 * c2 ^ 2 - 2) + (4 * c3 ^ 2 - 2)) +
          y.2.2.2.1 * ((8 * c1 ^ 3 - 6 * c1) + (8 * c2 ^ 3 - 6 * c2) + (8 * c3 ^ 3 - 6 * c3)) := by
        rw [hs_y2, hs_y3]; ring
    _ = _ := by ring

/-- Sharp real circular unit multiplier bound `4 * cyc7TrPos ((1 + ζ_7) * x) ≤ 13 * cyc7TrPos x`. -/
theorem cyc7TrPos_mul_onePlusZeta_bound (x : Cyc7) :
    4 * cyc7TrPos (cyc7Mul cyc7OnePlusZeta x) ≤ 13 * cyc7TrPos x := by
  obtain ⟨η, hη, hlo, hhi⟩ := eta_cubic_exists
  set c1 : ℝ := η / 2; set c2 : ℝ := (η ^ 2 - 2) / 2; set c3 : ℝ := (1 - η - η ^ 2) / 2
  set s1 : ℝ := Real.sqrt (1 - c1 ^ 2)
  set s2 : ℝ := Real.sqrt (1 - c2 ^ 2)
  set s3 : ℝ := Real.sqrt (1 - c3 ^ 2)
  obtain ⟨htr_x, ⟨hc1, hs1⟩, ⟨hc2, hs2⟩, ⟨hc3, hs3⟩⟩ := cyc7TrPos_eq_three_embs η hη hlo hhi x
  obtain ⟨htr_ux, _, _, _⟩ := cyc7TrPos_eq_three_embs η hη hlo hhi (cyc7Mul cyc7OnePlusZeta x)
  have hu_norm : ∀ c s : ℝ, s ^ 2 = 1 - c ^ 2 →
      cpNormSq (cyc7Emb c s cyc7OnePlusZeta) = 2 + 2 * c := by
    intro c s hs; dsimp [cpNormSq, cyc7Emb, cyc7OnePlusZeta]; push_cast
    calc (1 + 1 * c + 0 * (2 * c ^ 2 - 1) + 0 * (4 * c ^ 3 - 3 * c) +
          0 * (4 * c ^ 3 - 3 * c) + 0 * (2 * c ^ 2 - 1)) ^ 2 +
        (s * (1 + 0 * (2 * c) + 0 * (4 * c ^ 2 - 1) - 0 * (4 * c ^ 2 - 1) - 0 * (2 * c))) ^ 2
        = (1 + c) ^ 2 + s ^ 2 := by ring
      _ = (1 + c) ^ 2 + (1 - c ^ 2) := by rw [hs]
      _ = 2 + 2 * c := by ring
  have hm1 : 4 * (2 + 2 * c1) ≤ 13 := by dsimp [c1]; linarith
  have hm2 : 4 * (2 + 2 * c2) ≤ 13 := by dsimp [c2]; nlinarith
  have hm3 : 4 * (2 + 2 * c3) ≤ 13 := by dsimp [c3]; nlinarith
  have hn1 := cpNormSq_nonneg (cyc7Emb c1 s1 x)
  have hn2 := cpNormSq_nonneg (cyc7Emb c2 s2 x)
  have hn3 := cpNormSq_nonneg (cyc7Emb c3 s3 x)
  have hmul1 : cpNormSq (cyc7Emb c1 s1 (cyc7Mul cyc7OnePlusZeta x)) =
      (2 + 2 * c1) * cpNormSq (cyc7Emb c1 s1 x) := by
    rw [cyc7Emb_mul c1 s1 hc1 hs1, cpNormSq_mul, hu_norm c1 s1 hs1]
  have hmul2 : cpNormSq (cyc7Emb c2 s2 (cyc7Mul cyc7OnePlusZeta x)) =
      (2 + 2 * c2) * cpNormSq (cyc7Emb c2 s2 x) := by
    rw [cyc7Emb_mul c2 s2 hc2 hs2, cpNormSq_mul, hu_norm c2 s2 hs2]
  have hmul3 : cpNormSq (cyc7Emb c3 s3 (cyc7Mul cyc7OnePlusZeta x)) =
      (2 + 2 * c3) * cpNormSq (cyc7Emb c3 s3 x) := by
    rw [cyc7Emb_mul c3 s3 hc3 hs3, cpNormSq_mul, hu_norm c3 s3 hs3]
  have hreal : (4 * cyc7TrPos (cyc7Mul cyc7OnePlusZeta x) : ℝ) ≤ (13 * cyc7TrPos x : ℝ) := by
    rw [htr_ux, htr_x, hmul1, hmul2, hmul3]
    nlinarith
  exact_mod_cast hreal

end CyclotomicSexticRingAndGalois


/-!
===============================================================================
§2. SPLIT `(2) = 𝔭_2 · 𝔭_2'` (`𝔽_8 × 𝔽_8`), RAMIFIED `(7) = π_7^6`, & RANK-2 UNITS
===============================================================================
-/

section SplitTwoRamifiedSevenAndUnits

/-- Exact division by split prime `π_2 = ω_7` using `π_2 * π_2' = 2`. -/
def cyc7DivPi2 (x : Cyc7) : Cyc7 :=
  let p := cyc7Mul x cyc7Pi2Conj
  (p.1 / 2, p.2.1 / 2, p.2.2.1 / 2, p.2.2.2.1 / 2, p.2.2.2.2.1 / 2, p.2.2.2.2.2 / 2)

/-- Exact division by conjugate split prime `π_2' = σ_6(ω_7)` using `π_2 * π_2' = 2`. -/
def cyc7DivPi2Conj (x : Cyc7) : Cyc7 :=
  let p := cyc7Mul x cyc7Pi2
  (p.1 / 2, p.2.1 / 2, p.2.2.1 / 2, p.2.2.2.1 / 2, p.2.2.2.2.1 / 2, p.2.2.2.2.2 / 2)

def cyc7IsDivPi2 (x : Cyc7) : Bool :=
  let p := cyc7Mul x cyc7Pi2Conj
  decide (p.1 % 2 = 0 ∧ p.2.1 % 2 = 0 ∧ p.2.2.1 % 2 = 0 ∧
    p.2.2.2.1 % 2 = 0 ∧ p.2.2.2.2.1 % 2 = 0 ∧ p.2.2.2.2.2 % 2 = 0)

def cyc7IsDivPi2Conj (x : Cyc7) : Bool :=
  let p := cyc7Mul x cyc7Pi2
  decide (p.1 % 2 = 0 ∧ p.2.1 % 2 = 0 ∧ p.2.2.1 % 2 = 0 ∧
    p.2.2.2.1 % 2 = 0 ∧ p.2.2.2.2.1 % 2 = 0 ∧ p.2.2.2.2.2 % 2 = 0)

theorem cyc7Pi2_mul_pi2Conj : cyc7Mul cyc7Pi2 cyc7Pi2Conj = (2, 0, 0, 0, 0, 0) := by decide

theorem cyc7DivPi2_pi2_mul (q : Cyc7) : cyc7DivPi2 (cyc7Mul cyc7Pi2 q) = q := by
  have hm : cyc7Mul (cyc7Mul cyc7Pi2 q) cyc7Pi2Conj = cyc7Scale 2 q := by
    rw [cyc7Mul_comm cyc7Pi2 q, cyc7Mul_assoc, cyc7Pi2_mul_pi2Conj]
    rcases q with ⟨q0, q1, q2, q3, q4, q5⟩; dsimp [cyc7Mul, cyc7Scale]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
      (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
  dsimp [cyc7DivPi2]; rw [hm]; dsimp [cyc7Scale]
  exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
    (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))

theorem cyc7DivPi2Conj_pi2c_mul (q : Cyc7) : cyc7DivPi2Conj (cyc7Mul cyc7Pi2Conj q) = q := by
  have hm : cyc7Mul (cyc7Mul cyc7Pi2Conj q) cyc7Pi2 = cyc7Scale 2 q := by
    rw [cyc7Mul_comm cyc7Pi2Conj q, cyc7Mul_assoc, cyc7Mul_comm cyc7Pi2Conj cyc7Pi2,
      cyc7Pi2_mul_pi2Conj]
    rcases q with ⟨q0, q1, q2, q3, q4, q5⟩; dsimp [cyc7Mul, cyc7Scale]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
      (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
  dsimp [cyc7DivPi2Conj]; rw [hm]; dsimp [cyc7Scale]
  exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
    (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))

theorem cyc7Pi2_mul_divPi2 {x : Cyc7} (hx : cyc7IsDivPi2 x = true) :
    cyc7Mul cyc7Pi2 (cyc7DivPi2 x) = x := by
  dsimp [cyc7IsDivPi2] at hx
  simp only [decide_eq_true_eq] at hx
  have h2q : cyc7Scale 2 (cyc7DivPi2 x) = cyc7Mul x cyc7Pi2Conj := by
    dsimp [cyc7Scale, cyc7DivPi2]
    exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))
  have hmul2 : cyc7Scale 2 (cyc7Mul cyc7Pi2 (cyc7DivPi2 x)) = cyc7Scale 2 x := by
    rw [← cyc7Mul_scale_right, h2q, cyc7Mul_comm x cyc7Pi2Conj, ← cyc7Mul_assoc, cyc7Pi2_mul_pi2Conj]
    rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; dsimp [cyc7Mul, cyc7Scale]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
      (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
  dsimp [cyc7Scale] at hmul2
  simp only [Prod.mk.injEq] at hmul2
  exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega)
    (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))))

theorem cyc7Pi2Conj_mul_divPi2Conj {x : Cyc7} (hx : cyc7IsDivPi2Conj x = true) :
    cyc7Mul cyc7Pi2Conj (cyc7DivPi2Conj x) = x := by
  dsimp [cyc7IsDivPi2Conj] at hx
  simp only [decide_eq_true_eq] at hx
  have h2q : cyc7Scale 2 (cyc7DivPi2Conj x) = cyc7Mul x cyc7Pi2 := by
    dsimp [cyc7Scale, cyc7DivPi2Conj]
    exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))
  have hmul2 : cyc7Scale 2 (cyc7Mul cyc7Pi2Conj (cyc7DivPi2Conj x)) = cyc7Scale 2 x := by
    rw [← cyc7Mul_scale_right, h2q, cyc7Mul_comm x cyc7Pi2, ← cyc7Mul_assoc,
      cyc7Mul_comm cyc7Pi2Conj cyc7Pi2, cyc7Pi2_mul_pi2Conj]
    rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; dsimp [cyc7Mul, cyc7Scale]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
      (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
  dsimp [cyc7Scale] at hmul2
  simp only [Prod.mk.injEq] at hmul2
  exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega)
    (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))))

theorem cyc7Dvd_pi2_iff (x : Cyc7) : cyc7Dvd cyc7Pi2 x ↔ cyc7IsDivPi2 x = true := by
  constructor
  · rintro ⟨q, rfl⟩
    have hm : cyc7Mul (cyc7Mul cyc7Pi2 q) cyc7Pi2Conj = cyc7Scale 2 q := by
      rw [cyc7Mul_comm cyc7Pi2 q, cyc7Mul_assoc, cyc7Pi2_mul_pi2Conj]
      rcases q with ⟨q0, q1, q2, q3, q4, q5⟩; dsimp [cyc7Mul, cyc7Scale]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
        (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
    dsimp [cyc7IsDivPi2]; rw [hm]; dsimp [cyc7Scale]
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · intro hx; exact ⟨cyc7DivPi2 x, cyc7Pi2_mul_divPi2 hx⟩

theorem cyc7Dvd_pi2c_iff (x : Cyc7) : cyc7Dvd cyc7Pi2Conj x ↔ cyc7IsDivPi2Conj x = true := by
  constructor
  · rintro ⟨q, rfl⟩
    have hm : cyc7Mul (cyc7Mul cyc7Pi2Conj q) cyc7Pi2 = cyc7Scale 2 q := by
      rw [cyc7Mul_comm cyc7Pi2Conj q, cyc7Mul_assoc,
        cyc7Mul_comm cyc7Pi2Conj cyc7Pi2, cyc7Pi2_mul_pi2Conj]
      rcases q with ⟨q0, q1, q2, q3, q4, q5⟩; dsimp [cyc7Mul, cyc7Scale]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
        (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
    dsimp [cyc7IsDivPi2Conj]; rw [hm]; dsimp [cyc7Scale]
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · intro hx; exact ⟨cyc7DivPi2Conj x, cyc7Pi2Conj_mul_divPi2Conj hx⟩

def cyc7Pi2Mod2Cosets : List Cyc7 :=
  [(0, 0, 0, 0, 0, 0), (0, 0, 1, 1, 0, 1), (0, 1, 0, 1, 1, 1), (0, 1, 1, 0, 1, 0),
   (1, 0, 0, 0, 1, 1), (1, 0, 1, 1, 1, 0), (1, 1, 0, 1, 0, 0), (1, 1, 1, 0, 0, 1)]

def cyc7Pi2ConjMod2Cosets : List Cyc7 :=
  [(0, 0, 0, 0, 0, 0), (0, 0, 1, 0, 1, 1), (0, 1, 0, 1, 1, 0), (0, 1, 1, 1, 0, 1),
   (1, 0, 0, 1, 1, 1), (1, 0, 1, 1, 0, 0), (1, 1, 0, 0, 0, 1), (1, 1, 1, 0, 1, 0)]

private theorem cyc7Norm_emod2 (x : Cyc7) :
    cyc7Norm x % 2 =
      cyc7Norm (x.1 % 2, x.2.1 % 2, x.2.2.1 % 2,
        x.2.2.2.1 % 2, x.2.2.2.2.1 % 2, x.2.2.2.2.2 % 2) % 2 := by
  let r : Cyc7 := (x.1 % 2, x.2.1 % 2, x.2.2.1 % 2,
    x.2.2.2.1 % 2, x.2.2.2.2.1 % 2, x.2.2.2.2.2 % 2)
  let q : Cyc7 := (x.1 / 2, x.2.1 / 2, x.2.2.1 / 2,
    x.2.2.2.1 / 2, x.2.2.2.2.1 / 2, x.2.2.2.2.2 / 2)
  have hx : x = cyc7Add r (cyc7Scale 2 q) := by
    dsimp [r, q, cyc7Add, cyc7Scale]
    exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))
  obtain ⟨k, hk⟩ := cyc7Norm_add_scale r q 2
  conv_lhs => rw [hx, hk]
  dsimp only [r]; omega

private theorem cyc7_two_split_bool :
    checkNatBox6 2 (fun r =>
      (decide (cyc7Norm r % 2 = 0) == (cyc7IsDivPi2 r || cyc7IsDivPi2Conj r)) &&
      ((cyc7IsDivPi2 r) == decide (r ∈ cyc7Pi2Mod2Cosets)) &&
      ((cyc7IsDivPi2Conj r) == decide (r ∈ cyc7Pi2ConjMod2Cosets))) = true := by
  decide

/-- **`(2)` Splits in `ℤ[ζ_7]` as `(2) = (π_2) · (π_2')` (`ℤ[ζ_7]/𝔭_2 ≅ 𝔽_8`, `ℤ[ζ_7]/(2) ≅ 𝔽_8 × 𝔽_8`)**:
- `π_2 = ζ + ζ^2 + ζ^4`, `π_2' = -1 - π_2`, `π_2 * π_2' = 2`, `N(π_2) = N(π_2') = 8`, `N(2) = 64`.
- `2 ∣ N(x) ↔ (π_2 ∣ x ∨ π_2' ∣ x)` while `(2) ∣ x ↔ (π_2 ∣ x ∧ π_2' ∣ x)`.
- On `{0, 1}^6` (`64` cosets mod `2`), `𝔭_2/(2)` and `𝔭_2'/(2)` each have size `8`, intersect only at
  `{0}`, and all `49` remaining unit classes have odd norm and explicit mod-`2` inverses! -/
theorem cyc7_two_split :
    (cyc7Mul cyc7Pi2 cyc7Pi2Conj = (2, 0, 0, 0, 0, 0) ∧
      cyc7Norm cyc7Pi2 = 8 ∧ cyc7Norm cyc7Pi2Conj = 8 ∧ cyc7Norm (2, 0, 0, 0, 0, 0) = 64) ∧
    (∀ x : Cyc7, (2 ∣ cyc7Norm x ↔ cyc7Dvd cyc7Pi2 x ∨ cyc7Dvd cyc7Pi2Conj x) ∧
      (cyc7Dvd (2, 0, 0, 0, 0, 0) x ↔ cyc7Dvd cyc7Pi2 x ∧ cyc7Dvd cyc7Pi2Conj x)) ∧
    (cyc7Pi2Mod2Cosets.length = 8 ∧ cyc7Pi2Mod2Cosets.Nodup ∧
      cyc7Pi2ConjMod2Cosets.length = 8 ∧ cyc7Pi2ConjMod2Cosets.Nodup ∧
      (∀ u ∈ cyc7Pi2Mod2Cosets, cyc7Dvd cyc7Pi2 u) ∧
      (∀ u ∈ cyc7Pi2ConjMod2Cosets, cyc7Dvd cyc7Pi2Conj u)) ∧
    (∀ r : Cyc7, (0 ≤ r.1 ∧ r.1 < 2) → (0 ≤ r.2.1 ∧ r.2.1 < 2) →
      (0 ≤ r.2.2.1 ∧ r.2.2.1 < 2) → (0 ≤ r.2.2.2.1 ∧ r.2.2.2.1 < 2) →
      (0 ≤ r.2.2.2.2.1 ∧ r.2.2.2.2.1 < 2) → (0 ≤ r.2.2.2.2.2 ∧ r.2.2.2.2.2 < 2) →
      ¬cyc7Dvd cyc7Pi2 r → ¬cyc7Dvd cyc7Pi2Conj r →
      cyc7Norm r % 2 = 1 ∧ ∃ y : Cyc7,
        (0 ≤ y.1 ∧ y.1 < 2) ∧ (0 ≤ y.2.1 ∧ y.2.1 < 2) ∧
        (0 ≤ y.2.2.1 ∧ y.2.2.1 < 2) ∧ (0 ≤ y.2.2.2.1 ∧ y.2.2.2.1 < 2) ∧
        (0 ≤ y.2.2.2.2.1 ∧ y.2.2.2.2.1 < 2) ∧ (0 ≤ y.2.2.2.2.2 ∧ y.2.2.2.2.2 < 2) ∧
        (cyc7Mul r y).1 % 2 = 1 ∧ (cyc7Mul r y).2.1 % 2 = 0 ∧
        (cyc7Mul r y).2.2.1 % 2 = 0 ∧ (cyc7Mul r y).2.2.2.1 % 2 = 0 ∧
        (cyc7Mul r y).2.2.2.2.1 % 2 = 0 ∧ (cyc7Mul r y).2.2.2.2.2 % 2 = 0) := by
  have hdec :
      cyc7Mul cyc7Pi2 cyc7Pi2Conj = (2, 0, 0, 0, 0, 0) ∧
      cyc7Norm cyc7Pi2 = 8 ∧ cyc7Norm cyc7Pi2Conj = 8 ∧ cyc7Norm (2, 0, 0, 0, 0, 0) = 64 ∧
      cyc7Pi2Mod2Cosets.length = 8 ∧ cyc7Pi2Mod2Cosets.Nodup ∧
      cyc7Pi2ConjMod2Cosets.length = 8 ∧ cyc7Pi2ConjMod2Cosets.Nodup ∧
      (∀ u ∈ cyc7Pi2Mod2Cosets, cyc7IsDivPi2 u = true) ∧
      (∀ u ∈ cyc7Pi2ConjMod2Cosets, cyc7IsDivPi2Conj u = true) :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      fun u hu => List.all_eq_true.mp (by decide : cyc7Pi2Mod2Cosets.all cyc7IsDivPi2 = true) u hu,
      fun u hu => List.all_eq_true.mp (by decide : cyc7Pi2ConjMod2Cosets.all cyc7IsDivPi2Conj = true) u hu⟩
  have hshift_div2 : ∀ (x : Cyc7) (c : Cyc7),
      cyc7IsDivPi2 x = cyc7IsDivPi2 (x.1 % 2, x.2.1 % 2, x.2.2.1 % 2,
        x.2.2.2.1 % 2, x.2.2.2.2.1 % 2, x.2.2.2.2.2 % 2) := by
    intro x _
    let r : Cyc7 := (x.1 % 2, x.2.1 % 2, x.2.2.1 % 2,
      x.2.2.2.1 % 2, x.2.2.2.2.1 % 2, x.2.2.2.2.2 % 2)
    let q : Cyc7 := (x.1 / 2, x.2.1 / 2, x.2.2.1 / 2,
      x.2.2.2.1 / 2, x.2.2.2.2.1 / 2, x.2.2.2.2.2 / 2)
    have hx : x = cyc7Add r (cyc7Scale 2 q) := by
      dsimp [r, q, cyc7Add, cyc7Scale]
      exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
          (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))
    dsimp [cyc7IsDivPi2]
    conv_lhs => rw [hx, cyc7Add_mul, cyc7Mul_scale_left]
    congr 1; apply propext
    dsimp [cyc7Add, cyc7Scale, r]
    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;>
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hshift_div2c : ∀ x : Cyc7,
      cyc7IsDivPi2Conj x = cyc7IsDivPi2Conj (x.1 % 2, x.2.1 % 2, x.2.2.1 % 2,
        x.2.2.2.1 % 2, x.2.2.2.2.1 % 2, x.2.2.2.2.2 % 2) := by
    intro x
    let r : Cyc7 := (x.1 % 2, x.2.1 % 2, x.2.2.1 % 2,
      x.2.2.2.1 % 2, x.2.2.2.2.1 % 2, x.2.2.2.2.2 % 2)
    let q : Cyc7 := (x.1 / 2, x.2.1 / 2, x.2.2.1 / 2,
      x.2.2.2.1 / 2, x.2.2.2.2.1 / 2, x.2.2.2.2.2 / 2)
    have hx : x = cyc7Add r (cyc7Scale 2 q) := by
      dsimp [r, q, cyc7Add, cyc7Scale]
      exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
          (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))
    dsimp [cyc7IsDivPi2Conj]
    conv_lhs => rw [hx, cyc7Add_mul, cyc7Mul_scale_left]
    congr 1; apply propext
    dsimp [cyc7Add, cyc7Scale, r]
    constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;>
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hnorm_split : ∀ x : Cyc7, 2 ∣ cyc7Norm x ↔ cyc7Dvd cyc7Pi2 x ∨ cyc7Dvd cyc7Pi2Conj x := by
    intro x
    let r : Cyc7 := (x.1 % 2, x.2.1 % 2, x.2.2.1 % 2,
      x.2.2.2.1 % 2, x.2.2.2.2.1 % 2, x.2.2.2.2.2 % 2)
    have hb := checkNatBox6_sound cyc7_two_split_bool r
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
    have hem := cyc7Norm_emod2 x
    rw [cyc7Dvd_pi2_iff, cyc7Dvd_pi2c_iff, hshift_div2 x x, hshift_div2c x]
    change cyc7Norm x % 2 = cyc7Norm r % 2 at hem
    constructor
    · rintro ⟨k, hk⟩
      have h0 : cyc7Norm r % 2 = 0 := by omega
      exact (Bool.or_eq_true _ _).mp (hb.1.1.symm.trans (decide_eq_true h0))
    · intro h
      have h0 : decide (cyc7Norm r % 2 = 0) = true := hb.1.1.trans ((Bool.or_eq_true _ _).mpr h)
      rw [decide_eq_true_eq] at h0
      exact ⟨cyc7Norm x / 2, by omega⟩
  have h2_eq : ∀ x : Cyc7, cyc7Dvd (2, 0, 0, 0, 0, 0) x ↔ cyc7Dvd cyc7Pi2 x ∧ cyc7Dvd cyc7Pi2Conj x := by
    intro x
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨⟨cyc7Mul cyc7Pi2Conj q, ?_⟩, ⟨cyc7Mul cyc7Pi2 q, ?_⟩⟩
      · rw [← cyc7Mul_assoc, cyc7Pi2_mul_pi2Conj]
      · rw [← cyc7Mul_assoc, cyc7Mul_comm cyc7Pi2Conj cyc7Pi2, cyc7Pi2_mul_pi2Conj]
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨cyc7Neg (cyc7Add a b), ?_⟩
      have hbez : cyc7Add cyc7Pi2 cyc7Pi2Conj = (-1, 0, 0, 0, 0, 0) := by decide
      have hmin1 : cyc7Mul x (-1, 0, 0, 0, 0, 0) = cyc7Neg x := by
        rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; dsimp [cyc7Mul, cyc7Neg]
        exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
          (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
      have hprod : cyc7Add (cyc7Mul cyc7Pi2 x) (cyc7Mul cyc7Pi2Conj x) = cyc7Neg x := by
        rw [← cyc7Add_mul, hbez, cyc7Mul_comm, hmin1]
      have hadd_comm : ∀ u v : Cyc7, cyc7Add u v = cyc7Add v u := by
        rintro ⟨u0, u1, u2, u3, u4, u5⟩ ⟨v0, v1, v2, v3, v4, v5⟩; dsimp [cyc7Add]
        exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
          (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
      have h2sum : cyc7Mul (2, 0, 0, 0, 0, 0) (cyc7Add a b) = cyc7Neg x := by
        rw [cyc7Mul_add, ← cyc7Pi2_mul_pi2Conj]
        have hp1 : cyc7Mul (cyc7Mul cyc7Pi2 cyc7Pi2Conj) a = cyc7Mul cyc7Pi2Conj x := by
          rw [cyc7Mul_comm cyc7Pi2 cyc7Pi2Conj, cyc7Mul_assoc, ha]
        have hp2 : cyc7Mul (cyc7Mul cyc7Pi2 cyc7Pi2Conj) b = cyc7Mul cyc7Pi2 x := by
          rw [cyc7Mul_assoc, hb]
        rw [hp1, hp2, hadd_comm, hprod]
      have hneg_mul : ∀ m z : Cyc7, cyc7Mul m (cyc7Neg z) = cyc7Neg (cyc7Mul m z) := by
        rintro ⟨m0, m1, m2, m3, m4, m5⟩ ⟨z0, z1, z2, z3, z4, z5⟩; dsimp [cyc7Mul, cyc7Neg]
        exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
          (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
      have hneg_neg : cyc7Neg (cyc7Neg x) = x := by
        rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; dsimp [cyc7Neg]
        exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
          (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
      rw [hneg_mul, h2sum, hneg_neg]
  refine ⟨⟨hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2.1⟩, fun x => ⟨hnorm_split x, h2_eq x⟩,
    ⟨hdec.2.2.2.2.1, hdec.2.2.2.2.2.1, hdec.2.2.2.2.2.2.1, hdec.2.2.2.2.2.2.2.1,
      fun u hu => (cyc7Dvd_pi2_iff u).mpr (hdec.2.2.2.2.2.2.2.2.1 u hu),
      fun u hu => (cyc7Dvd_pi2c_iff u).mpr (hdec.2.2.2.2.2.2.2.2.2 u hu)⟩, ?_⟩
  intro r h0 h1 h2 h3 h4 h5 hnp hnpc
  have hb := checkNatBox6_sound cyc7_two_split_bool r h0 h1 h2 h3 h4 h5
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
  have hf1 : cyc7IsDivPi2 r = false := by
    by_contra h; simp only [Bool.not_eq_false] at h; exact hnp ((cyc7Dvd_pi2_iff r).mpr h)
  have hf2 : cyc7IsDivPi2Conj r = false := by
    by_contra h; simp only [Bool.not_eq_false] at h; exact hnpc ((cyc7Dvd_pi2c_iff r).mpr h)
  have hodd : cyc7Norm r % 2 = 1 := by
    have hz : decide (cyc7Norm r % 2 = 0) = false := by
      by_contra h; simp only [Bool.not_eq_false] at h
      have hlor := (Bool.or_eq_true _ _).mp (hb.1.1.symm.trans h)
      rcases hlor with h1 | h2 <;> [exact absurd h1 (by simp [hf1]); exact absurd h2 (by simp [hf2])]
    rw [decide_eq_false_iff_not] at hz; omega
  let cof := cyc7Mul (cyc7Sigma2 r) (cyc7Mul (cyc7Sigma4 r)
    (cyc7Mul (cyc7Sigma6 r) (cyc7Mul (cyc7Sigma3 r) (cyc7Sigma5 r))))
  let y : Cyc7 := (cof.1 % 2, cof.2.1 % 2, cof.2.2.1 % 2,
    cof.2.2.2.1 % 2, cof.2.2.2.2.1 % 2, cof.2.2.2.2.2 % 2)
  have hcof_eq : cof = cyc7Add y (cyc7Scale 2 (cof.1 / 2, cof.2.1 / 2, cof.2.2.1 / 2,
      cof.2.2.2.1 / 2, cof.2.2.2.2.1 / 2, cof.2.2.2.2.2 / 2)) := by
    dsimp [y, cyc7Add, cyc7Scale]
    exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))
  have hgp := (cyc7Norm_eq_galois_prod r).symm
  change cyc7Mul r cof = (cyc7Norm r, 0, 0, 0, 0, 0) at hgp
  have hsplit : cyc7Mul r cof = cyc7Add (cyc7Mul r y) (cyc7Scale 2 (cyc7Mul r (cof.1 / 2,
      cof.2.1 / 2, cof.2.2.1 / 2, cof.2.2.2.1 / 2, cof.2.2.2.2.1 / 2, cof.2.2.2.2.2 / 2))) := by
    conv_lhs => rw [hcof_eq]
    rw [cyc7Mul_add, cyc7Mul_scale_right]
  rw [hsplit] at hgp
  dsimp [cyc7Add, cyc7Scale] at hgp
  simp only [Prod.mk.injEq] at hgp
  refine ⟨hodd, y,
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩,
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩,
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩,
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩,
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩,
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Exact division by `π_7 = 1 - ζ_7` when `7 ∣ ∑ a_i`. -/
def cyc7DivPi7 (x : Cyc7) : Cyc7 :=
  let q5 := (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2) / 7
  let q4 := 2 * q5 - x.2.2.2.2.2
  let q3 := q4 + q5 - x.2.2.2.2.1
  let q2 := q3 + q5 - x.2.2.2.1
  let q1 := q2 + q5 - x.2.2.1
  let q0 := q1 + q5 - x.2.1
  (q0, q1, q2, q3, q4, q5)

theorem cyc7DivPi7_pi7_mul (q : Cyc7) : cyc7DivPi7 (cyc7Mul cyc7Pi7 q) = q := by
  rcases q with ⟨q0, q1, q2, q3, q4, q5⟩
  dsimp [cyc7DivPi7, cyc7Mul, cyc7Pi7]
  have hsum : (q0 + q5) + (q1 - q0 + q5) + (q2 - q1 + q5) + (q3 - q2 + q5) +
      (q4 - q3 + q5) + (q5 - q4 + q5) = 7 * q5 := by ring
  have h7 : (7 * q5) / 7 = q5 := by omega
  exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
    (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))

theorem cyc7Pi7_mul_divPi7 {x : Cyc7}
    (hx : (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2) % 7 = 0) :
    cyc7Mul cyc7Pi7 (cyc7DivPi7 x) = x := by
  rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
  dsimp [cyc7Pi7, cyc7DivPi7, cyc7Mul] at hx ⊢
  exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
    (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))

theorem cyc7Dvd_pi7_iff (x : Cyc7) :
    cyc7Dvd cyc7Pi7 x ↔
      (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2) % 7 = 0 := by
  constructor
  · rintro ⟨⟨q0, q1, q2, q3, q4, q5⟩, rfl⟩; dsimp [cyc7Mul, cyc7Pi7]; omega
  · intro hx; exact ⟨cyc7DivPi7 x, cyc7Pi7_mul_divPi7 hx⟩

/-- **Total Ramification `(7) = (1 - ζ_7)^6` (`N = 7`)**:
`cyc7Norm π_7 = 7`, `cyc7Norm 7 = 117649 = 7^6`, mutual divisibility `π_7^6 ∣ 7` and `7 ∣ π_7^6`
with unit cofactor `(3, 3, 0, -4, -6, -4)` of norm `1`. -/
theorem cyc7_seven_total_ramification :
    cyc7Norm cyc7Pi7 = 7 ∧ cyc7Norm (7, 0, 0, 0, 0, 0) = 117649 ∧
    cyc7Dvd (cyc7Pow cyc7Pi7 6) (7, 0, 0, 0, 0, 0) ∧
    cyc7Dvd (7, 0, 0, 0, 0, 0) (cyc7Pow cyc7Pi7 6) ∧
    cyc7Mul (3, 3, 0, -4, -6, -4) (cyc7Pow cyc7Pi7 6) = (7, 0, 0, 0, 0, 0) ∧
    cyc7Norm (3, 3, 0, -4, -6, -4) = 1 ∧
    (∀ x : Cyc7, cyc7Dvd cyc7Pi7 x ↔
      (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2) % 7 = 0) := by
  have hdec :
      cyc7Norm cyc7Pi7 = 7 ∧ cyc7Norm (7, 0, 0, 0, 0, 0) = 117649 ∧
      cyc7Mul (cyc7Pow cyc7Pi7 6) (3, 3, 0, -4, -6, -4) = (7, 0, 0, 0, 0, 0) ∧
      cyc7Mul (7, 0, 0, 0, 0, 0) (0, -1, 2, -3, 2, -1) = cyc7Pow cyc7Pi7 6 ∧
      cyc7Mul (3, 3, 0, -4, -6, -4) (cyc7Pow cyc7Pi7 6) = (7, 0, 0, 0, 0, 0) ∧
      cyc7Norm (3, 3, 0, -4, -6, -4) = 1 := by decide
  exact ⟨hdec.1, hdec.2.1, ⟨(3, 3, 0, -4, -6, -4), hdec.2.2.1⟩,
    ⟨(0, -1, 2, -3, 2, -1), hdec.2.2.2.1⟩, hdec.2.2.2.2.1, hdec.2.2.2.2.2, cyc7Dvd_pi7_iff⟩

def cyc7TorsionUnits : List Cyc7 :=
  [cyc7One, cyc7Zeta, cyc7ZetaSq, cyc7ZetaCu, cyc7Zeta4, cyc7Zeta5, cyc7Zeta6,
   cyc7Neg cyc7One, cyc7Neg cyc7Zeta, cyc7Neg cyc7ZetaSq, cyc7Neg cyc7ZetaCu,
   cyc7Neg cyc7Zeta4, cyc7Neg cyc7Zeta5, cyc7Neg cyc7Zeta6]

theorem cyc7TorsionUnits_properties :
    cyc7TorsionUnits.length = 14 ∧ cyc7TorsionUnits.Nodup ∧
    (∀ u ∈ cyc7TorsionUnits, cyc7Norm u = 1 ∧ cyc7Pow u 14 = cyc7One) := by
  refine ⟨by decide, by decide, fun u hu => ?_⟩
  simp only [cyc7TorsionUnits, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide⟩

/-- **Rank-2 Real Circular Unit Lattice & Exponential Height Explosion**:
Both `u_1 = 1 + ζ_7` and `u_2 = 1 + ζ_7 + ζ_7^2` have `cyc7Norm = 1` for all powers, are
multiplicatively independent (`u_1^a ≠ u_2^b` for all `a, b ≥ 1`, because `|σ_2(u_1)| > 1 > |σ_2(u_2)|`),
and `cyc7TrPos ((1 + ζ_7)^n) ≥ 2^n → ∞` via `t_{n+3} = 5 t_{n+2} - 6 t_{n+1} + t_n`. -/
theorem cyc7_circular_unit_height_explosion :
    (∀ n : ℕ, cyc7Norm (cyc7Pow cyc7OnePlusZeta n) = 1) ∧
    (∀ n : ℕ, cyc7Norm (cyc7Pow cyc7U2 n) = 1) ∧
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → cyc7Pow cyc7OnePlusZeta a ≠ cyc7Pow cyc7U2 b) ∧
    (∀ n : ℕ, (2 : ℤ) ^ n ≤ cyc7TrPos (cyc7Pow cyc7OnePlusZeta n)) ∧
    (∀ B : ℤ, ∃ n : ℕ, B < cyc7TrPos (cyc7Pow cyc7OnePlusZeta n)) := by
  have hnorm1 : ∀ n : ℕ, cyc7Norm (cyc7Pow cyc7OnePlusZeta n) = 1 := fun n => by
    rw [cyc7Norm_pow, show cyc7Norm cyc7OnePlusZeta = 1 by decide, one_pow]
  have hnorm2 : ∀ n : ℕ, cyc7Norm (cyc7Pow cyc7U2 n) = 1 := fun n => by
    rw [cyc7Norm_pow, show cyc7Norm cyc7U2 = 1 by decide, one_pow]
  have hindep : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → cyc7Pow cyc7OnePlusZeta a ≠ cyc7Pow cyc7U2 b := by
    intro a b ha hb heq
    obtain ⟨η, hη, hlo, hhi⟩ := eta_cubic_exists
    set c2 : ℝ := (η ^ 2 - 2) / 2
    set s2 : ℝ := Real.sqrt (1 - c2 ^ 2)
    have hc2 : 8 * c2 ^ 3 + 4 * c2 ^ 2 - 4 * c2 - 1 = 0 := by
      calc 8 * c2 ^ 3 + 4 * c2 ^ 2 - 4 * c2 - 1
          = (η ^ 3 + η ^ 2 - 2 * η - 1) * (η ^ 3 - η ^ 2 - 2 * η + 1) := by dsimp [c2]; ring
        _ = 0 := by rw [hη, zero_mul]
    have hs2 : s2 ^ 2 = 1 - c2 ^ 2 := Real.sq_sqrt (by dsimp [c2]; nlinarith)
    have hpow_norm : ∀ u : Cyc7, ∀ n : ℕ,
        cpNormSq (cyc7Emb c2 s2 (cyc7Pow u n)) = cpNormSq (cyc7Emb c2 s2 u) ^ n := by
      intro u n; induction n with
      | zero => dsimp [cyc7Pow, cyc7Emb, cyc7One, cpNormSq]; norm_num
      | succ n ih => rw [cyc7Pow, cyc7Emb_mul c2 s2 hc2 hs2, cpNormSq_mul, ih, pow_succ]
    have h1_gt : 1 < cpNormSq (cyc7Emb c2 s2 cyc7OnePlusZeta) := by
      have hu : cpNormSq (cyc7Emb c2 s2 cyc7OnePlusZeta) = η ^ 2 := by
        have he : cyc7Emb c2 s2 cyc7OnePlusZeta = (1 + c2, s2) := by
          dsimp [cyc7Emb, cyc7OnePlusZeta]; push_cast; ext <;> ring
        rw [he]; dsimp [cpNormSq]
        calc (1 + c2) ^ 2 + s2 ^ 2 = (1 + c2) ^ 2 + (1 - c2 ^ 2) := by rw [hs2]
          _ = η ^ 2 := by dsimp [c2]; ring
      rw [hu]; nlinarith
    have h2_lt : cpNormSq (cyc7Emb c2 s2 cyc7U2) < 1 := by
      have hu2_eq : cyc7Mul cyc7Zeta (cyc7Add cyc7One cyc7Eta) = cyc7U2 := by decide
      have hz_n : cpNormSq (cyc7Emb c2 s2 cyc7Zeta) = 1 := by
        have he : cyc7Emb c2 s2 cyc7Zeta = (c2, s2) := by
          dsimp [cyc7Emb, cyc7Zeta]; push_cast; ext <;> ring
        rw [he]; dsimp [cpNormSq]; rw [hs2]; ring
      have heta_emb : cyc7Emb c2 s2 (cyc7Add cyc7One cyc7Eta) = (η ^ 2 - 1, 0) := by
        dsimp [cyc7Emb, cyc7Add, cyc7One, cyc7Eta]; push_cast
        have hsum0 : (1 : ℝ) + c2 + (2 * c2 ^ 2 - 1) + (4 * c2 ^ 3 - 3 * c2) +
            (4 * c2 ^ 3 - 3 * c2) + (2 * c2 ^ 2 - 1) + c2 = 0 := by linarith [hc2]
        ext
        · calc (0 : ℝ) + 0 * c2 + (-1) * (2 * c2 ^ 2 - 1) + (-1) * (4 * c2 ^ 3 - 3 * c2) +
              (-1) * (4 * c2 ^ 3 - 3 * c2) + (-1) * (2 * c2 ^ 2 - 1)
              = 1 + 2 * c2 - ((1 : ℝ) + c2 + (2 * c2 ^ 2 - 1) + (4 * c2 ^ 3 - 3 * c2) +
                  (4 * c2 ^ 3 - 3 * c2) + (2 * c2 ^ 2 - 1) + c2) := by ring
            _ = η ^ 2 - 1 := by rw [hsum0]; dsimp [c2]; ring
        · ring
      have hu2n : cpNormSq (cyc7Emb c2 s2 cyc7U2) = (η ^ 2 - 1) ^ 2 := by
        rw [← hu2_eq, cyc7Emb_mul c2 s2 hc2 hs2, cpNormSq_mul, hz_n, one_mul, heta_emb]
        dsimp [cpNormSq]; ring
      rw [hu2n]; nlinarith
    have h2_nn := cpNormSq_nonneg (cyc7Emb c2 s2 cyc7U2)
    have hpow_a : 1 < cpNormSq (cyc7Emb c2 s2 (cyc7Pow cyc7OnePlusZeta a)) := by
      rw [hpow_norm]; exact one_lt_pow₀ h1_gt (by omega)
    have hpow_b : cpNormSq (cyc7Emb c2 s2 (cyc7Pow cyc7U2 b)) < 1 := by
      rw [hpow_norm]; exact pow_lt_one₀ h2_nn h2_lt (by omega)
    rw [heq] at hpow_a; linarith
  -- Height explosion via exact cubic recurrence on t(n) = cyc7TrPos((1+zeta_7)^n)
  let w0 : Cyc7 := cyc7Mul cyc7OnePlusZeta (cyc7Sigma6 cyc7OnePlusZeta)
  have hw0_eq : ∀ n : ℕ, cyc7RelCubic (cyc7Pow cyc7OnePlusZeta n) = cyc7Pow w0 n := by
    intro n; induction n with
    | zero => dsimp [cyc7RelCubic, cyc7Pow]; decide
    | succ n ih =>
      dsimp [cyc7RelCubic] at ih ⊢
      rw [cyc7Pow, cyc7Sigma6_mul]
      dsimp [w0]
      calc cyc7Mul (cyc7Mul (cyc7Pow cyc7OnePlusZeta n) cyc7OnePlusZeta)
            (cyc7Mul (cyc7Sigma6 (cyc7Pow cyc7OnePlusZeta n)) (cyc7Sigma6 cyc7OnePlusZeta))
          = cyc7Mul (cyc7Pow cyc7OnePlusZeta n)
              (cyc7Mul (cyc7Mul cyc7OnePlusZeta (cyc7Sigma6 (cyc7Pow cyc7OnePlusZeta n)))
                (cyc7Sigma6 cyc7OnePlusZeta)) := by simp only [cyc7Mul_assoc]
        _ = cyc7Mul (cyc7Pow cyc7OnePlusZeta n)
              (cyc7Mul (cyc7Mul (cyc7Sigma6 (cyc7Pow cyc7OnePlusZeta n)) cyc7OnePlusZeta)
                (cyc7Sigma6 cyc7OnePlusZeta)) := by
              rw [cyc7Mul_comm cyc7OnePlusZeta (cyc7Sigma6 (cyc7Pow cyc7OnePlusZeta n))]
        _ = cyc7Mul (cyc7Mul (cyc7Pow cyc7OnePlusZeta n) (cyc7Sigma6 (cyc7Pow cyc7OnePlusZeta n)))
              (cyc7Mul cyc7OnePlusZeta (cyc7Sigma6 cyc7OnePlusZeta)) := by
              simp only [cyc7Mul_assoc]
        _ = cyc7Mul (cyc7Pow w0 n) w0 := by rw [ih]
        _ = cyc7Pow w0 (n + 1) := rfl
  let trSym : Cyc7 → ℤ := fun y => 3 * y.1 - y.2.2.1 - y.2.2.2.1
  have htr_sym : ∀ x : Cyc7, cyc7TrPos x = trSym (cyc7RelCubic x) := by
    intro x; rcases x with ⟨a0, a1, a2, a3, a4, a5⟩
    dsimp [cyc7TrPos, trSym, cyc7RelCubic, cyc7Mul, cyc7Sigma6, cyc7Sigma2, cyc7Sigma3]; ring
  have hw0_cub : cyc7Add (cyc7Pow w0 3) (cyc7Scale 6 w0) =
      cyc7Add (cyc7Scale 5 (cyc7Pow w0 2)) cyc7One := by decide
  have hrec : ∀ n : ℕ,
      cyc7TrPos (cyc7Pow cyc7OnePlusZeta (n + 3)) =
        5 * cyc7TrPos (cyc7Pow cyc7OnePlusZeta (n + 2)) -
        6 * cyc7TrPos (cyc7Pow cyc7OnePlusZeta (n + 1)) +
        cyc7TrPos (cyc7Pow cyc7OnePlusZeta n) := by
    intro n
    rw [htr_sym, htr_sym, htr_sym, htr_sym, hw0_eq, hw0_eq, hw0_eq, hw0_eq]
    have hpow_rel : cyc7Add (cyc7Pow w0 (n + 3)) (cyc7Scale 6 (cyc7Pow w0 (n + 1))) =
        cyc7Add (cyc7Scale 5 (cyc7Pow w0 (n + 2))) (cyc7Pow w0 n) := by
      have hm := congrArg (cyc7Mul (cyc7Pow w0 n)) hw0_cub
      rw [cyc7Mul_add, cyc7Mul_add, cyc7Mul_scale_right, cyc7Mul_scale_right, cyc7Mul_one_right,
        show cyc7Mul (cyc7Pow w0 n) (cyc7Pow w0 3) = cyc7Pow w0 (n + 3) by rw [← cyc7Pow_add],
        show cyc7Mul (cyc7Pow w0 n) (cyc7Pow w0 2) = cyc7Pow w0 (n + 2) by rw [← cyc7Pow_add],
        show cyc7Mul (cyc7Pow w0 n) w0 = cyc7Pow w0 (n + 1) from rfl] at hm
      exact hm
    have hlin_add : ∀ u v : Cyc7, trSym (cyc7Add u v) = trSym u + trSym v := by
      intro u v; dsimp [trSym, cyc7Add]; ring
    have hlin_sc : ∀ k : ℤ, ∀ u : Cyc7, trSym (cyc7Scale k u) = k * trSym u := by
      intro k u; dsimp [trSym, cyc7Scale]; ring
    have ht := congrArg trSym hpow_rel
    rw [hlin_add, hlin_add, hlin_sc, hlin_sc] at ht
    omega
  let t : ℕ → ℤ := fun n => cyc7TrPos (cyc7Pow cyc7OnePlusZeta n)
  have hinv : ∀ n : ℕ, 0 ≤ t (n + 2) - 3 * t (n + 1) + t n ∧ 0 ≤ t (n + 1) - t n := by
    intro n; induction n with
    | zero =>
      change 0 ≤ t 2 - 3 * t 1 + t 0 ∧ 0 ≤ t 1 - t 0
      have h0 : t 0 = 3 := by decide
      have h1 : t 1 = 5 := by decide
      have h2 : t 2 = 13 := by decide
      omega
    | succ n ih =>
      change 0 ≤ t (n + 3) - 3 * t (n + 2) + t (n + 1) ∧ 0 ≤ t (n + 2) - t (n + 1)
      have htn : 0 ≤ t n := cyc7TrPos_nonneg _
      have hr := hrec n
      change t (n + 3) = 5 * t (n + 2) - 6 * t (n + 1) + t n at hr
      omega
  have hpow2 : ∀ n : ℕ, (2 : ℤ) ^ n ≤ cyc7TrPos (cyc7Pow cyc7OnePlusZeta n) := by
    intro n; induction n with
    | zero => decide
    | succ n ih =>
      cases n with
      | zero => decide
      | succ k =>
        obtain ⟨hd, hg⟩ := hinv k
        have hd_ge : 2 * t (k + 1) ≤ t (k + 2) := by omega
        rw [pow_succ']
        change (2 : ℤ) * 2 ^ (k + 1) ≤ t (k + 2)
        have ih' : (2 : ℤ) ^ (k + 1) ≤ t (k + 1) := ih
        omega
  have hdiv : ∀ B : ℤ, ∃ n : ℕ, B < cyc7TrPos (cyc7Pow cyc7OnePlusZeta n) := by
    intro B
    refine ⟨B.toNat + 1, ?_⟩
    have h2 := hpow2 (B.toNat + 1)
    have hlt : ∀ m : ℕ, (m : ℤ) < (2 : ℤ) ^ m := fun m => by
      induction m with
      | zero => decide
      | succ m ihm =>
        have hm1 : (1 : ℤ) ≤ (2 : ℤ) ^ m := one_le_pow₀ (by decide)
        rw [pow_succ']; omega
    have hb := hlt (B.toNat + 1)
    omega
  exact ⟨hnorm1, hnorm2, hindep, hpow2, hdiv⟩

end SplitTwoRamifiedSevenAndUnits


/-!
===============================================================================
§3. SPLIT `mod π_2` (`N=8`), RAMIFIED `mod π_7` (`N=7`), & `mod 2` (`N=64`) COLLATZ
===============================================================================
-/

section SplitPi2RamifiedPi7AndMod2Collatz

private theorem step2_eq_iter {α : Type} (f : α → α) (x : α) : f (f x) = (f^[2]) x := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]

private theorem step3_eq_iter {α : Type} (f : α → α) (x : α) : f (f (f x)) = (f^[3]) x := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]

private theorem step4_eq_iter {α : Type} (f : α → α) (x : α) : f (f (f (f x))) = (f^[4]) x := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]

private theorem step5_eq_iter {α : Type} (f : α → α) (x : α) : f (f (f (f (f x)))) = (f^[5]) x := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]

private theorem step7_eq_iter {α : Type} (f : α → α) (x : α) :
    f (f (f (f (f (f (f x)))))) = (f^[7]) x := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]

private theorem step8_eq_iter {α : Type} (f : α → α) (x : α) :
    f (f (f (f (f (f (f (f x))))))) = (f^[8]) x := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]

private theorem tight_slice_coord {a0 ak tr : ℤ} (K : ℕ) {lo : ℤ} {w : ℕ}
    (hs : 7 * (2 * ak - a0) ^ 2 + 21 * a0 ^ 2 ≤ 12 * tr)
    (hrem : 12 * tr - 21 * a0 ^ 2 < 7 * ((K : ℤ) + 1) ^ 2)
    (hl : 2 * lo - 1 ≤ a0 - K) (hh : a0 + K < 2 * (lo + w)) :
    lo ≤ ak ∧ ak < lo + w := by
  have hsq : (2 * ak - a0) ^ 2 < ((K : ℤ) + 1) ^ 2 := by nlinarith
  have hb := int_sq_le_bound (2 * ak - a0) K hsq
  omega

private theorem tight_slice_coords {x : Cyc7} {a0 lo : ℤ} (w K : ℕ)
    (h0 : x.1 = a0)
    (hrem : 12 * cyc7TrPos x - 21 * a0 ^ 2 < 7 * ((K : ℤ) + 1) ^ 2)
    (hl : 2 * lo - 1 ≤ a0 - K) (hh : a0 + K < 2 * (lo + w)) :
    (lo ≤ x.2.1 ∧ x.2.1 < lo + w) ∧ (lo ≤ x.2.2.1 ∧ x.2.2.1 < lo + w) ∧
    (lo ≤ x.2.2.2.1 ∧ x.2.2.2.1 < lo + w) ∧ (lo ≤ x.2.2.2.2.1 ∧ x.2.2.2.2.1 < lo + w) ∧
    (lo ≤ x.2.2.2.2.2 ∧ x.2.2.2.2.2 < lo + w) := by
  have hs := cyc7TrPos_tight_slice x
  rw [h0] at hs
  exact ⟨tight_slice_coord K hs.1 hrem hl hh, tight_slice_coord K hs.2.1 hrem hl hh,
    tight_slice_coord K hs.2.2.1 hrem hl hh, tight_slice_coord K hs.2.2.2.1 hrem hl hh,
    tight_slice_coord K hs.2.2.2.2 hrem hl hh⟩

private theorem checkBand5_of_tight_slice {x : Cyc7} {a0 lo : ℤ} {w : ℕ} (K : ℕ)
    {pred : Cyc7 → Bool} (hcheck : checkBand5 a0 lo w pred = true)
    (h0 : x.1 = a0)
    (hrem : 12 * cyc7TrPos x - 21 * a0 ^ 2 < 7 * ((K : ℤ) + 1) ^ 2)
    (hl : 2 * lo - 1 ≤ a0 - K) (hh : a0 + K < 2 * (lo + w)) :
    pred x = true := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := tight_slice_coords w K h0 hrem hl hh
  exact checkBand5_sound hcheck x h0 c1 c2 c3 c4 c5

private theorem checkBand5_of_tight_slice_split3 {x : Cyc7} {a0 lo : ℤ} (K : ℕ)
    {pred : Cyc7 → Bool}
    (hA : checkBand5Slice a0 lo 2 lo 6 pred = true)
    (hB : checkBand5Slice a0 (lo + 2) 2 lo 6 pred = true)
    (hC : checkBand5Slice a0 (lo + 4) 2 lo 6 pred = true)
    (h0 : x.1 = a0)
    (hrem : 12 * cyc7TrPos x - 21 * a0 ^ 2 < 7 * ((K : ℤ) + 1) ^ 2)
    (hl : 2 * lo - 1 ≤ a0 - K) (hh : a0 + K < 2 * (lo + (6 : ℕ))) :
    pred x = true := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := tight_slice_coords 6 K h0 hrem hl hh
  rcases (by omega : (lo ≤ x.2.1 ∧ x.2.1 < lo + 2) ∨ (lo + 2 ≤ x.2.1 ∧ x.2.1 < lo + 4) ∨
      (lo + 4 ≤ x.2.1 ∧ x.2.1 < lo + 6)) with h1 | h1 | h1
  · exact checkBand5Slice_sound hA x h0 h1 c2 c3 c4 c5
  · exact checkBand5Slice_sound hB x h0 ⟨h1.1, by omega⟩ c2 c3 c4 c5
  · exact checkBand5Slice_sound hC x h0 ⟨h1.1, by omega⟩ c2 c3 c4 c5

private theorem checkBand5_of_tight_slice_split4 {x : Cyc7} {a0 lo : ℤ} (K : ℕ)
    {pred : Cyc7 → Bool}
    (h0s : checkBand5Slice a0 lo 1 lo 4 pred = true)
    (h1s : checkBand5Slice a0 (lo + 1) 1 lo 4 pred = true)
    (h2s : checkBand5Slice a0 (lo + 2) 1 lo 4 pred = true)
    (h3s : checkBand5Slice a0 (lo + 3) 1 lo 4 pred = true)
    (h0 : x.1 = a0)
    (hrem : 12 * cyc7TrPos x - 21 * a0 ^ 2 < 7 * ((K : ℤ) + 1) ^ 2)
    (hl : 2 * lo - 1 ≤ a0 - K) (hh : a0 + K < 2 * (lo + (4 : ℕ))) :
    pred x = true := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := tight_slice_coords 4 K h0 hrem hl hh
  rcases (by omega : x.2.1 = lo ∨ x.2.1 = lo + 1 ∨ x.2.1 = lo + 2 ∨ x.2.1 = lo + 3) with
      h1 | h1 | h1 | h1
  · exact checkBand5Slice_sound h0s x h0 ⟨by omega, by omega⟩ c2 c3 c4 c5
  · exact checkBand5Slice_sound h1s x h0 ⟨by omega, by omega⟩ c2 c3 c4 c5
  · exact checkBand5Slice_sound h2s x h0 ⟨by omega, by omega⟩ c2 c3 c4 c5
  · exact checkBand5Slice_sound h3s x h0 ⟨by omega, by omega⟩ c2 c3 c4 c5

private theorem checkBand5_of_tight_slice_split5 {x : Cyc7} {a0 lo : ℤ} (K : ℕ)
    {pred : Cyc7 → Bool}
    (h0s : checkBand5Slice a0 lo 1 lo 5 pred = true)
    (h1s : checkBand5Slice a0 (lo + 1) 1 lo 5 pred = true)
    (h2s : checkBand5Slice a0 (lo + 2) 1 lo 5 pred = true)
    (h3s : checkBand5Slice a0 (lo + 3) 1 lo 5 pred = true)
    (h4s : checkBand5Slice a0 (lo + 4) 1 lo 5 pred = true)
    (h0 : x.1 = a0)
    (hrem : 12 * cyc7TrPos x - 21 * a0 ^ 2 < 7 * ((K : ℤ) + 1) ^ 2)
    (hl : 2 * lo - 1 ≤ a0 - K) (hh : a0 + K < 2 * (lo + (5 : ℕ))) :
    pred x = true := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := tight_slice_coords 5 K h0 hrem hl hh
  rcases (by omega : x.2.1 = lo ∨ x.2.1 = lo + 1 ∨ x.2.1 = lo + 2 ∨
      x.2.1 = lo + 3 ∨ x.2.1 = lo + 4) with h1 | h1 | h1 | h1 | h1
  · exact checkBand5Slice_sound h0s x h0 ⟨by omega, by omega⟩ c2 c3 c4 c5
  · exact checkBand5Slice_sound h1s x h0 ⟨by omega, by omega⟩ c2 c3 c4 c5
  · exact checkBand5Slice_sound h2s x h0 ⟨by omega, by omega⟩ c2 c3 c4 c5
  · exact checkBand5Slice_sound h3s x h0 ⟨by omega, by omega⟩ c2 c3 c4 c5
  · exact checkBand5Slice_sound h4s x h0 ⟨by omega, by omega⟩ c2 c3 c4 c5

-- ---------------------------------------------------------------------------
-- §3a. Split Prime `mod π_2` (`𝔽_8`, `N(π_2) = 8`)
-- ---------------------------------------------------------------------------

/-- Minimal-trace coset representative in `ℤ[ζ_7]/(π_2) ≅ 𝔽_8`: `{0, 1, ζ, ζ^2, ζ^3, ζ^4, ζ^5, ζ^6}` (`cyc7TrPos ≤ 3`). -/
def cyc7RemPi2 (x : Cyc7) : Cyc7 :=
  let p := cyc7Mul x cyc7Pi2Conj
  let b0 := p.1 % 2; let b1 := p.2.1 % 2; let b2 := p.2.2.1 % 2
  if b0 = 0 ∧ b1 = 0 ∧ b2 = 0 then cyc7Zero
  else if b0 = 1 ∧ b1 = 1 ∧ b2 = 1 then cyc7One
  else if b0 = 0 ∧ b1 = 1 ∧ b2 = 1 then cyc7Zeta
  else if b0 = 1 ∧ b1 = 1 ∧ b2 = 0 then cyc7ZetaSq
  else if b0 = 1 ∧ b1 = 0 ∧ b2 = 0 then cyc7ZetaCu
  else if b0 = 1 ∧ b1 = 0 ∧ b2 = 1 then cyc7Zeta4
  else if b0 = 0 ∧ b1 = 1 ∧ b2 = 0 then cyc7Zeta5
  else cyc7Zeta6

def cyc7ModPi2Step (m x : Cyc7) : Cyc7 :=
  if cyc7IsDivPi2 x then cyc7DivPi2 x
  else
    let y := cyc7Mul m x
    cyc7DivPi2 (cyc7Sub y (cyc7RemPi2 y))

private theorem cyc7RemPi2_bool :
    checkNatBox6 2 (fun r => cyc7IsDivPi2 (cyc7Sub r (cyc7RemPi2 r))) = true := by
  decide

theorem cyc7RemPi2_spec (x : Cyc7) :
    cyc7IsDivPi2 (cyc7Sub x (cyc7RemPi2 x)) = true ∧
    cyc7TrPos (cyc7Neg (cyc7RemPi2 x)) ≤ 3 := by
  let r : Cyc7 := (x.1 % 2, x.2.1 % 2, x.2.2.1 % 2,
    x.2.2.2.1 % 2, x.2.2.2.2.1 % 2, x.2.2.2.2.2 % 2)
  let q : Cyc7 := (x.1 / 2, x.2.1 / 2, x.2.2.1 / 2,
    x.2.2.2.1 / 2, x.2.2.2.2.1 / 2, x.2.2.2.2.2 / 2)
  have hx : x = cyc7Add r (cyc7Scale 2 q) := by
    dsimp [r, q, cyc7Add, cyc7Scale]
    exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))
  have hp : cyc7Mul x cyc7Pi2Conj = cyc7Add (cyc7Mul r cyc7Pi2Conj) (cyc7Scale 2 (cyc7Mul q cyc7Pi2Conj)) := by
    conv_lhs => rw [hx]
    rw [cyc7Add_mul, cyc7Mul_scale_left]
  have hmod : (cyc7Mul x cyc7Pi2Conj).1 % 2 = (cyc7Mul r cyc7Pi2Conj).1 % 2 ∧
      (cyc7Mul x cyc7Pi2Conj).2.1 % 2 = (cyc7Mul r cyc7Pi2Conj).2.1 % 2 ∧
      (cyc7Mul x cyc7Pi2Conj).2.2.1 % 2 = (cyc7Mul r cyc7Pi2Conj).2.2.1 % 2 := by
    rw [hp]; dsimp [cyc7Add, cyc7Scale]; exact ⟨by omega, by omega, by omega⟩
  have hrem_eq : cyc7RemPi2 x = cyc7RemPi2 r := by
    dsimp [cyc7RemPi2]; rw [hmod.1, hmod.2.1, hmod.2.2]
  have hb := checkNatBox6_sound cyc7RemPi2_bool r
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  have hdiv : cyc7IsDivPi2 (cyc7Sub x (cyc7RemPi2 x)) = true := by
    have hsub : cyc7Sub x (cyc7RemPi2 x) = cyc7Add (cyc7Sub r (cyc7RemPi2 r)) (cyc7Scale 2 q) := by
      rw [hrem_eq]; conv_lhs => rw [hx]
      rcases r with ⟨r0, r1, r2, r3, r4, r5⟩; rcases q with ⟨q0, q1, q2, q3, q4, q5⟩
      rcases cyc7RemPi2 (r0, r1, r2, r3, r4, r5) with ⟨s0, s1, s2, s3, s4, s5⟩
      dsimp [cyc7Add, cyc7Sub, cyc7Scale]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
        (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
    dsimp [cyc7IsDivPi2] at hb ⊢
    rw [hsub, cyc7Add_mul, cyc7Mul_scale_left]
    dsimp [cyc7Add, cyc7Scale]
    have hb' := of_decide_eq_true hb
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have htr : cyc7TrPos (cyc7Neg (cyc7RemPi2 x)) ≤ 3 := by
    rw [(cyc7TrPos_mul_torsion _).1]
    dsimp [cyc7RemPi2]
    split_ifs <;> decide
  exact ⟨hdiv, htr⟩

theorem cyc7TrPos_divPi2 {y : Cyc7} (hy : cyc7IsDivPi2 y = true) :
    2 * cyc7TrPos (cyc7DivPi2 y) = cyc7TrPos y := by
  have hm := cyc7Pi2_mul_divPi2 hy
  conv_rhs => rw [← hm, cyc7TrPos_mul_pi2]

theorem cyc7ModPi2Step_torsion_drop {m x : Cyc7}
    (hm : m = cyc7One ∨ m = cyc7Neg cyc7One ∨ m = cyc7Zeta) (hx : 18 ≤ cyc7TrPos x) :
    cyc7TrPos (cyc7ModPi2Step m x) < cyc7TrPos x := by
  unfold cyc7ModPi2Step
  split_ifs with hdiv
  · have h2 := cyc7TrPos_divPi2 hdiv
    omega
  · set y := cyc7Mul m x
    set r := cyc7RemPi2 y
    have hy_tr : cyc7TrPos y = cyc7TrPos x := by
      rcases hm with rfl | rfl | rfl
      · rw [show y = cyc7Mul cyc7One x from rfl, cyc7Mul_one_left]
      · have hneg : cyc7Mul (cyc7Neg cyc7One) x = cyc7Neg x := by
          rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; dsimp [cyc7Mul, cyc7Neg, cyc7One]
          exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
            (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
        rw [show y = cyc7Mul (cyc7Neg cyc7One) x from rfl, hneg]
        exact (cyc7TrPos_mul_torsion x).1
      · exact (cyc7TrPos_mul_torsion x).2
    obtain ⟨hsd, hstr⟩ := cyc7RemPi2_spec y
    have h2 := cyc7TrPos_divPi2 hsd
    have hsub_add : cyc7Sub y r = cyc7Add y (cyc7Neg r) := by
      rcases y with ⟨y0, y1, y2, y3, y4, y5⟩; rcases r with ⟨r0, r1, r2, r3, r4, r5⟩
      dsimp [cyc7Sub, cyc7Add, cyc7Neg]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
        (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
    change cyc7TrPos (cyc7DivPi2 (cyc7Sub y r)) < cyc7TrPos x
    rw [hsub_add] at h2 ⊢
    exact @cyc7TrPos_drop_of_bounds (cyc7DivPi2 (cyc7Add y (cyc7Neg r))) y (cyc7Neg r) x 1 2 1 1 3
      (by omega) (by omega) hstr (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by nlinarith)

def cyc7Pi21Attractors : List Cyc7 :=
  [(-1, -1, -1, -1, 0, 0), (-1, -1, 0, -1, -1, 0), (-1, -1, 0, -1, 0, -1), (-1, -1, 0, 0, -1, -1),
   (-1, 0, -1, -1, 0, -1), (-1, 0, -1, 0, -1, -1), (0, -1, -1, -1, -1, 0), (0, -1, -1, 0, -1, -1),
   (0, 0, -1, -1, -1, -1), (0, 0, 0, 0, 0, 0), (0, 0, 0, 1, 1, 1), (0, 0, 1, 1, 1, 0),
   (0, 1, 0, 0, 1, 1), (0, 1, 0, 1, 0, 1), (0, 1, 1, 0, 0, 1), (0, 1, 1, 1, 0, 0),
   (1, 0, 0, 1, 0, 1), (1, 0, 0, 1, 1, 0), (1, 0, 1, 0, 0, 1), (1, 0, 1, 0, 1, 0),
   (1, 1, 0, 0, 1, 0), (1, 1, 1, 0, 0, 0)]

def cyc7Pi2Neg1Attractors : List Cyc7 :=
  [(-1, -1, -1, -1, -1, -1), (-1, -1, -1, 0, 0, -1), (-1, -1, 0, 0, 0, -1), (-1, -1, 0, 0, 0, 0),
   (-1, 0, -1, -1, -1, 0), (-1, 0, -1, -1, 0, 0), (-1, 0, -1, 0, 0, 0), (-1, 0, 0, -1, 0, 0),
   (-1, 0, 0, 0, -1, 0), (-1, 0, 0, 0, 0, -1), (0, -1, -1, 0, 0, 0), (0, -1, 0, -1, -1, -1),
   (0, -1, 0, -1, -1, 0), (0, -1, 0, -1, 0, 0), (0, -1, 0, 0, -1, 0), (0, -1, 0, 0, 0, -1),
   (0, 0, -1, -1, 0, 0), (0, 0, -1, 0, -1, -1), (0, 0, -1, 0, -1, 0), (0, 0, -1, 0, 0, -1),
   (0, 0, 0, -1, -1, 0), (0, 0, 0, -1, 0, -1), (0, 0, 0, 0, -1, -1), (0, 0, 0, 0, 0, 0),
   (0, 0, 0, 0, 0, 1), (0, 0, 0, 0, 1, 0), (0, 0, 0, 1, 0, 0), (0, 0, 1, 0, 0, 0),
   (0, 0, 1, 1, 0, 1), (0, 1, 0, 0, 0, 0), (0, 1, 1, 0, 1, 0), (0, 1, 1, 1, 0, 1),
   (0, 1, 1, 1, 1, 1), (1, 0, 0, 0, 0, 0), (1, 0, 0, 0, 1, 1), (1, 0, 0, 1, 1, 1),
   (1, 0, 1, 1, 1, 1), (1, 1, 0, 1, 0, 0), (1, 1, 0, 1, 1, 1), (1, 1, 1, 0, 1, 0),
   (1, 1, 1, 0, 1, 1), (1, 1, 1, 1, 0, 1), (1, 1, 1, 1, 1, 0)]

private def cyc7ModPi2Step2 (m x : Cyc7) : Cyc7 :=
  cyc7ModPi2Step m (cyc7ModPi2Step m x)

private def cyc7ModPi2Step3 (m x : Cyc7) : Cyc7 :=
  cyc7ModPi2Step m (cyc7ModPi2Step2 m x)

private def cyc7ModPi2Step5 (m x : Cyc7) : Cyc7 :=
  cyc7ModPi2Step m (cyc7ModPi2Step m (cyc7ModPi2Step3 m x))

private theorem cyc7ModPi2Step2_eq (m x : Cyc7) :
    cyc7ModPi2Step2 m x = ((cyc7ModPi2Step m)^[2]) x :=
  step2_eq_iter (cyc7ModPi2Step m) x

private theorem cyc7ModPi2Step3_eq (m x : Cyc7) :
    cyc7ModPi2Step3 m x = ((cyc7ModPi2Step m)^[3]) x :=
  step3_eq_iter (cyc7ModPi2Step m) x

private theorem cyc7ModPi2Step5_eq (m x : Cyc7) :
    cyc7ModPi2Step5 m x = ((cyc7ModPi2Step m)^[5]) x :=
  step5_eq_iter (cyc7ModPi2Step m) x

private def predModPi2_14_17 (x : Cyc7) : Bool :=
  let t := cyc7TrPos x
  if 14 ≤ t ∧ t ≤ 17 then
    decide (cyc7TrPos (cyc7ModPi2Step cyc7One x) < t) &&
    decide (cyc7TrPos (cyc7ModPi2Step (cyc7Neg cyc7One) x) < t) &&
    decide (cyc7TrPos (cyc7ModPi2Step cyc7Zeta x) < t)
  else true

private def predModPi2_le13 (x : Cyc7) : Bool :=
  if cyc7TrPos x ≤ 13 then
    decide (cyc7TrPos (cyc7ModPi2Step3 cyc7One x) ≤ 6) &&
    decide (cyc7TrPos (cyc7ModPi2Step3 (cyc7Neg cyc7One) x) ≤ 6) &&
    decide (cyc7TrPos (cyc7ModPi2Step3 cyc7Zeta x) ≤ 6)
  else true

private theorem pi2_14_m3 : checkBand5 (-3) (-2) 2 predModPi2_14_17 = true := by decide
private theorem pi2_14_m2 : checkBand5 (-2) (-3) 5 predModPi2_14_17 = true := by decide
private theorem pi2_14_m1_a : checkBand5Slice (-1) (-3) 2 (-3) 6 predModPi2_14_17 = true := by decide
private theorem pi2_14_m1_b : checkBand5Slice (-1) (-1) 2 (-3) 6 predModPi2_14_17 = true := by decide
private theorem pi2_14_m1_c : checkBand5Slice (-1) 1 2 (-3) 6 predModPi2_14_17 = true := by decide
private theorem pi2_14_z0 : checkBand5 0 (-2) 5 predModPi2_14_17 = true := by decide
private theorem pi2_14_p1_a : checkBand5Slice 1 (-2) 2 (-2) 6 predModPi2_14_17 = true := by decide
private theorem pi2_14_p1_b : checkBand5Slice 1 0 2 (-2) 6 predModPi2_14_17 = true := by decide
private theorem pi2_14_p1_c : checkBand5Slice 1 2 2 (-2) 6 predModPi2_14_17 = true := by decide
private theorem pi2_14_p2 : checkBand5 2 (-1) 5 predModPi2_14_17 = true := by decide
private theorem pi2_14_p3 : checkBand5 3 1 2 predModPi2_14_17 = true := by decide

private theorem pi2_le13_m2 : checkBand5 (-2) (-2) 3 predModPi2_le13 = true := by decide
private theorem pi2_le13_m1_0 : checkBand5Slice (-1) (-2) 1 (-2) 4 predModPi2_le13 = true := by decide
private theorem pi2_le13_m1_1 : checkBand5Slice (-1) (-1) 1 (-2) 4 predModPi2_le13 = true := by decide
private theorem pi2_le13_m1_2 : checkBand5Slice (-1) 0 1 (-2) 4 predModPi2_le13 = true := by decide
private theorem pi2_le13_m1_3 : checkBand5Slice (-1) 1 1 (-2) 4 predModPi2_le13 = true := by decide
private theorem pi2_le13_z0_0 : checkBand5Slice 0 (-2) 1 (-2) 5 predModPi2_le13 = true := by decide
private theorem pi2_le13_z0_1 : checkBand5Slice 0 (-1) 1 (-2) 5 predModPi2_le13 = true := by decide
private theorem pi2_le13_z0_2 : checkBand5Slice 0 0 1 (-2) 5 predModPi2_le13 = true := by decide
private theorem pi2_le13_z0_3 : checkBand5Slice 0 1 1 (-2) 5 predModPi2_le13 = true := by decide
private theorem pi2_le13_z0_4 : checkBand5Slice 0 2 1 (-2) 5 predModPi2_le13 = true := by decide
private theorem pi2_le13_p1_0 : checkBand5Slice 1 (-1) 1 (-1) 4 predModPi2_le13 = true := by decide
private theorem pi2_le13_p1_1 : checkBand5Slice 1 0 1 (-1) 4 predModPi2_le13 = true := by decide
private theorem pi2_le13_p1_2 : checkBand5Slice 1 1 1 (-1) 4 predModPi2_le13 = true := by decide
private theorem pi2_le13_p1_3 : checkBand5Slice 1 2 1 (-1) 4 predModPi2_le13 = true := by decide
private theorem pi2_le13_p2 : checkBand5 2 0 3 predModPi2_le13 = true := by decide

private theorem pi2_le6_one_bool :
    checkSym6 1 (fun x =>
      if cyc7TrPos x ≤ 6 then cyc7Pi21Attractors.contains (cyc7ModPi2Step5 cyc7One x)
      else true) = true := by decide

private theorem pi2_le6_neg1_bool :
    checkSym6 1 (fun x =>
      if cyc7TrPos x ≤ 6 then cyc7Pi2Neg1Attractors.contains (cyc7ModPi2Step2 (cyc7Neg cyc7One) x)
      else true) = true := by decide

private theorem pi2_le6_zeta_bool :
    checkSym6 1 (fun x =>
      if cyc7TrPos x ≤ 6 then cyc7Pi21Attractors.contains (cyc7ModPi2Step5 cyc7Zeta x)
      else true) = true := by decide

private theorem predModPi2_14_17_all {x : Cyc7} (hx : 14 ≤ cyc7TrPos x ∧ cyc7TrPos x ≤ 17) :
    cyc7TrPos (cyc7ModPi2Step cyc7One x) < cyc7TrPos x ∧
    cyc7TrPos (cyc7ModPi2Step (cyc7Neg cyc7One) x) < cyc7TrPos x ∧
    cyc7TrPos (cyc7ModPi2Step cyc7Zeta x) < cyc7TrPos x := by
  have hb := cyc7TrPos_coord_bounds x
  have ha0 := int_sq_le_bound x.1 3 (by norm_num; linarith [hb.1])
  have hdisj : x.1 = -3 ∨ x.1 = -2 ∨ x.1 = -1 ∨ x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 := by omega
  have hp : predModPi2_14_17 x = true := by
    rcases hdisj with h0 | h0 | h0 | h0 | h0 | h0 | h0
    · exact checkBand5_of_tight_slice 1 pi2_14_m3 h0 (by norm_num; omega) (by decide) (by decide)
    · exact checkBand5_of_tight_slice 4 pi2_14_m2 h0 (by norm_num; omega) (by decide) (by decide)
    · exact checkBand5_of_tight_slice_split3 5 pi2_14_m1_a pi2_14_m1_b pi2_14_m1_c
        h0 (by norm_num; omega) (by decide) (by decide)
    · exact checkBand5_of_tight_slice 5 pi2_14_z0 h0 (by norm_num; omega) (by decide) (by decide)
    · exact checkBand5_of_tight_slice_split3 5 pi2_14_p1_a pi2_14_p1_b pi2_14_p1_c
        h0 (by norm_num; omega) (by decide) (by decide)
    · exact checkBand5_of_tight_slice 4 pi2_14_p2 h0 (by norm_num; omega) (by decide) (by decide)
    · exact checkBand5_of_tight_slice 1 pi2_14_p3 h0 (by norm_num; omega) (by decide) (by decide)
  dsimp [predModPi2_14_17] at hp
  simp only [hx.1, hx.2, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨hp.1.1, hp.1.2, hp.2⟩

private theorem predModPi2_le13_all {x : Cyc7} (hx : cyc7TrPos x ≤ 13) :
    ((cyc7ModPi2Step cyc7One)^[8]) x ∈ cyc7Pi21Attractors ∧
    ((cyc7ModPi2Step (cyc7Neg cyc7One))^[5]) x ∈ cyc7Pi2Neg1Attractors ∧
    ((cyc7ModPi2Step cyc7Zeta)^[8]) x ∈ cyc7Pi21Attractors := by
  have hb := cyc7TrPos_coord_bounds x
  have ha0 := int_sq_le_bound x.1 2 (by norm_num; linarith [hb.1])
  have hdisj : x.1 = -2 ∨ x.1 = -1 ∨ x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by omega
  have hp : predModPi2_le13 x = true := by
    rcases hdisj with h0 | h0 | h0 | h0 | h0
    · exact checkBand5_of_tight_slice 3 pi2_le13_m2 h0 (by norm_num; omega) (by decide) (by decide)
    · exact checkBand5_of_tight_slice_split4 4 pi2_le13_m1_0 pi2_le13_m1_1 pi2_le13_m1_2
        pi2_le13_m1_3 h0 (by norm_num; omega) (by decide) (by decide)
    · exact checkBand5_of_tight_slice_split5 4 pi2_le13_z0_0 pi2_le13_z0_1 pi2_le13_z0_2
        pi2_le13_z0_3 pi2_le13_z0_4 h0 (by norm_num; omega) (by decide) (by decide)
    · exact checkBand5_of_tight_slice_split4 4 pi2_le13_p1_0 pi2_le13_p1_1 pi2_le13_p1_2
        pi2_le13_p1_3 h0 (by norm_num; omega) (by decide) (by decide)
    · exact checkBand5_of_tight_slice 3 pi2_le13_p2 h0 (by norm_num; omega) (by decide) (by decide)
  dsimp [predModPi2_le13] at hp
  simp only [hx, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp
  have hpi2_le6 : ∀ y : Cyc7, cyc7TrPos y ≤ 6 →
      cyc7ModPi2Step5 cyc7One y ∈ cyc7Pi21Attractors ∧
      cyc7ModPi2Step2 (cyc7Neg cyc7One) y ∈ cyc7Pi2Neg1Attractors ∧
      cyc7ModPi2Step5 cyc7Zeta y ∈ cyc7Pi21Attractors := by
    intro y hy
    have hyb := cyc7TrPos_coord_bounds y
    have b0 := int_sq_le_bound y.1 1 (by norm_num; linarith [hyb.1])
    have b1 := int_sq_le_bound y.2.1 1 (by norm_num; linarith [hyb.2.1])
    have b2 := int_sq_le_bound y.2.2.1 1 (by norm_num; linarith [hyb.2.2.1])
    have b3 := int_sq_le_bound y.2.2.2.1 1 (by norm_num; linarith [hyb.2.2.2.1])
    have b4 := int_sq_le_bound y.2.2.2.2.1 1 (by norm_num; linarith [hyb.2.2.2.2.1])
    have b5 := int_sq_le_bound y.2.2.2.2.2 1 (by norm_num; linarith [hyb.2.2.2.2.2])
    have hbox1 := checkSym6_sound pi2_le6_one_bool y b0 b1 b2 b3 b4 b5
    have hbox2 := checkSym6_sound pi2_le6_neg1_bool y b0 b1 b2 b3 b4 b5
    have hbox3 := checkSym6_sound pi2_le6_zeta_bool y b0 b1 b2 b3 b4 b5
    simp only [hy, ↓reduceIte] at hbox1 hbox2 hbox3
    exact ⟨List.contains_iff_mem.mp hbox1, List.contains_iff_mem.mp hbox2,
      List.contains_iff_mem.mp hbox3⟩
  have h1 := (hpi2_le6 _ hp.1.1).1
  have h2 := (hpi2_le6 _ hp.1.2).2.1
  have h3 := (hpi2_le6 _ hp.2).2.2
  rw [cyc7ModPi2Step5_eq, cyc7ModPi2Step3_eq, ← Function.iterate_add_apply] at h1 h3
  rw [cyc7ModPi2Step2_eq, cyc7ModPi2Step3_eq, ← Function.iterate_add_apply] at h2
  exact ⟨h1, h2, h3⟩

theorem cyc7ModPi2Step_shift_pi2 {m x q : Cyc7} (hx : cyc7IsDivPi2 x = false) :
    cyc7ModPi2Step m (cyc7Add x (cyc7Mul cyc7Pi2 q)) =
      cyc7Add (cyc7ModPi2Step m x) (cyc7Mul m q) := by
  have hpi_sum : cyc7IsDivPi2 (cyc7Mul cyc7Pi2 q) = true := (cyc7Dvd_pi2_iff _).mp ⟨q, rfl⟩
  have hadd_div : cyc7IsDivPi2 (cyc7Add x (cyc7Mul cyc7Pi2 q)) = false := by
    by_contra htrue
    simp only [Bool.not_eq_false] at htrue
    obtain ⟨u, hu⟩ := (cyc7Dvd_pi2_iff _).mpr htrue
    have hdiff : cyc7Mul cyc7Pi2 (cyc7Sub u q) = x := by
      rw [cyc7Mul_sub, hu]
      rcases x with ⟨x0, x1, x2, x3, x4, x5⟩; rcases cyc7Mul cyc7Pi2 q with ⟨y0, y1, y2, y3, y4, y5⟩
      dsimp [cyc7Sub, cyc7Add]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
        (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
    have ht : cyc7IsDivPi2 x = true := (cyc7Dvd_pi2_iff x).mp ⟨cyc7Sub u q, hdiff⟩
    rw [ht] at hx; contradiction
  unfold cyc7ModPi2Step
  simp only [hx, hadd_div, Bool.false_eq_true, ↓reduceIte]
  rw [cyc7Mul_add]
  have hcomm : cyc7Mul m (cyc7Mul cyc7Pi2 q) = cyc7Mul cyc7Pi2 (cyc7Mul m q) := by
    rw [← cyc7Mul_assoc, cyc7Mul_comm m cyc7Pi2, cyc7Mul_assoc]
  rw [hcomm]
  have hrem : cyc7RemPi2 (cyc7Add (cyc7Mul m x) (cyc7Mul cyc7Pi2 (cyc7Mul m q))) =
      cyc7RemPi2 (cyc7Mul m x) := by
    have hmul2 : ∀ z : Cyc7, cyc7Mul z (2, 0, 0, 0, 0, 0) = cyc7Scale 2 z := by
      intro ⟨z0, z1, z2, z3, z4, z5⟩; dsimp [cyc7Mul, cyc7Scale]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
        (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
    have hp : cyc7Mul (cyc7Add (cyc7Mul m x) (cyc7Mul cyc7Pi2 (cyc7Mul m q))) cyc7Pi2Conj =
        cyc7Add (cyc7Mul (cyc7Mul m x) cyc7Pi2Conj) (cyc7Scale 2 (cyc7Mul m q)) := by
      rw [cyc7Add_mul, cyc7Mul_comm cyc7Pi2 (cyc7Mul m q),
        cyc7Mul_assoc (cyc7Mul m q) cyc7Pi2 cyc7Pi2Conj, cyc7Pi2_mul_pi2Conj, hmul2]
    dsimp [cyc7RemPi2]; rw [hp]; dsimp [cyc7Add, cyc7Scale]
    simp only [show ∀ a b : ℤ, (a + 2 * b) % 2 = a % 2 from fun a b => by omega]
  rw [hrem]
  have hsub : cyc7Sub (cyc7Add (cyc7Mul m x) (cyc7Mul cyc7Pi2 (cyc7Mul m q))) (cyc7RemPi2 (cyc7Mul m x)) =
      cyc7Add (cyc7Sub (cyc7Mul m x) (cyc7RemPi2 (cyc7Mul m x))) (cyc7Mul cyc7Pi2 (cyc7Mul m q)) := by
    dsimp [cyc7Sub, cyc7Add]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
      (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
  rw [hsub]
  have hdiv_add : ∀ u v : Cyc7, cyc7IsDivPi2 u = true → cyc7IsDivPi2 v = true →
      cyc7DivPi2 (cyc7Add u v) = cyc7Add (cyc7DivPi2 u) (cyc7DivPi2 v) := by
    intro u v hu hv
    dsimp [cyc7IsDivPi2] at hu hv
    simp only [decide_eq_true_eq] at hu hv
    dsimp [cyc7DivPi2]; rw [cyc7Add_mul]
    dsimp [cyc7Add]
    exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))
  rw [hdiv_add _ _ (cyc7RemPi2_spec (cyc7Mul m x)).1 (cyc7Dvd_pi2_iff _ |>.mp ⟨cyc7Mul m q, rfl⟩),
    cyc7DivPi2_pi2_mul]

def cyc7Pi21zCycle (k : ℕ) : Cyc7 :=
  if k % 7 = 0 then cyc7Neg cyc7One
  else if k % 7 = 1 then (1, 1, 1, 1, 1, 1)
  else if k % 7 = 2 then (0, 0, 0, 0, 0, -1)
  else if k % 7 = 3 then (0, 0, 0, 0, -1, 0)
  else if k % 7 = 4 then (0, 0, 0, -1, 0, 0)
  else if k % 7 = 5 then (0, 0, -1, 0, 0, 0)
  else (0, -1, 0, 0, 0, 0)

private theorem cyc7Pi21zCycle_step (k : ℕ) :
    cyc7ModPi2Step cyc7OnePlusZeta (cyc7Pi21zCycle k) = cyc7Pi21zCycle (k + 1) ∧
    cyc7IsDivPi2 (cyc7Pi21zCycle k) = false := by
  have hk7 : k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2 ∨ k % 7 = 3 ∨
      k % 7 = 4 ∨ k % 7 = 5 ∨ k % 7 = 6 := by omega
  rcases hk7 with h | h | h | h | h | h | h <;>
    · have h1 : (k + 1) % 7 = (k % 7 + 1) % 7 := by omega
      dsimp [cyc7Pi21zCycle]
      simp only [h1, h]
      decide

/-- **Complete Classification of Split Prime `mod π_2` (`𝔽_8`, `N = 8`) Collatz on `ℤ[ζ_7]`**:
- Torsion `1` (`22` attractors), `-1` (`43` attractors), `ζ_7` (`22` attractors): ALL `x : Cyc7`
  converge globally!
- Real circular unit `1 + ζ_7` (`N = 1 < 8`!): Archimedean imbalance drives unbounded escape
  `(-1,0,0,0,0,0) + π_2^k ↦ cycle_{k % 7} + (1 + ζ_7)^k` (`N((1+ζ_7)^k) = 1`, `tr → ∞`).
- Supercritical `2` (`N = 64 > 8`) and conjugate `π_2'` (`N = 8`): explicit escaping orbits
  `(-1,0,0,0,0,0) + π_2^k` -> `(1+2^k)` / `1 + (π_2')^k`. -/
theorem cyc7ModPi2_classification :
    (cyc7Pi21Attractors.length = 22 ∧ cyc7Pi21Attractors.Nodup ∧
      (∀ u ∈ cyc7Pi21Attractors, cyc7ModPi2Step cyc7One u ∈ cyc7Pi21Attractors) ∧
      (∀ x : Cyc7, ∃ k : ℕ, ((cyc7ModPi2Step cyc7One)^[k]) x ∈ cyc7Pi21Attractors)) ∧
    (cyc7Pi2Neg1Attractors.length = 43 ∧ cyc7Pi2Neg1Attractors.Nodup ∧
      (∀ u ∈ cyc7Pi2Neg1Attractors, cyc7ModPi2Step (cyc7Neg cyc7One) u ∈ cyc7Pi2Neg1Attractors) ∧
      (∀ x : Cyc7, ∃ k : ℕ, ((cyc7ModPi2Step (cyc7Neg cyc7One))^[k]) x ∈ cyc7Pi2Neg1Attractors)) ∧
    (∀ u ∈ cyc7Pi21Attractors, cyc7ModPi2Step cyc7Zeta u ∈ cyc7Pi21Attractors) ∧
    (∀ x : Cyc7, ∃ k : ℕ, ((cyc7ModPi2Step cyc7Zeta)^[k]) x ∈ cyc7Pi21Attractors) ∧
    ((∀ k : ℕ, ((cyc7ModPi2Step cyc7OnePlusZeta)^[k])
        (cyc7Add (cyc7Neg cyc7One) (cyc7Pow cyc7Pi2 k)) =
        cyc7Add (cyc7Pi21zCycle k) (cyc7Pow cyc7OnePlusZeta k) ∧
        cyc7Norm (cyc7Pow cyc7OnePlusZeta k) = 1) ∧
      (∀ B : ℤ, ∃ k : ℕ, B < cyc7TrPos (((cyc7ModPi2Step cyc7OnePlusZeta)^[k])
        (cyc7Add (cyc7Neg cyc7One) (cyc7Pow cyc7Pi2 k))))) ∧
    (∀ k : ℕ, ((cyc7ModPi2Step (2, 0, 0, 0, 0, 0))^[k])
        (cyc7Add cyc7One (cyc7Pow cyc7Pi2 k)) =
        cyc7Add (cyc7Pow cyc7Pi2Conj k) (cyc7Pow (2, 0, 0, 0, 0, 0) k) ∧
      cyc7Norm (cyc7Pow cyc7Pi2 k) = 8 ^ k ∧
      cyc7Norm (cyc7Pow (2, 0, 0, 0, 0, 0) k) = 64 ^ k) := by
  have hlist1 : cyc7Pi21Attractors.length = 22 ∧ cyc7Pi21Attractors.Nodup ∧
      (∀ u ∈ cyc7Pi21Attractors, cyc7ModPi2Step cyc7One u ∈ cyc7Pi21Attractors) :=
    ⟨by decide, by decide, fun u hu => List.contains_iff_mem.mp (List.all_eq_true.mp
      (by decide : cyc7Pi21Attractors.all
        (fun v => cyc7Pi21Attractors.contains (cyc7ModPi2Step cyc7One v)) = true) u hu)⟩
  have hlistn : cyc7Pi2Neg1Attractors.length = 43 ∧ cyc7Pi2Neg1Attractors.Nodup ∧
      (∀ u ∈ cyc7Pi2Neg1Attractors, cyc7ModPi2Step (cyc7Neg cyc7One) u ∈ cyc7Pi2Neg1Attractors) :=
    ⟨by decide, by decide, fun u hu => List.contains_iff_mem.mp (List.all_eq_true.mp
      (by decide : cyc7Pi2Neg1Attractors.all
        (fun v => cyc7Pi2Neg1Attractors.contains (cyc7ModPi2Step (cyc7Neg cyc7One) v)) = true) u hu)⟩
  have hlistz : ∀ u ∈ cyc7Pi21Attractors, cyc7ModPi2Step cyc7Zeta u ∈ cyc7Pi21Attractors :=
    fun u hu => List.contains_iff_mem.mp (List.all_eq_true.mp
      (by decide : cyc7Pi21Attractors.all
        (fun v => cyc7Pi21Attractors.contains (cyc7ModPi2Step cyc7Zeta v)) = true) u hu)
  have hdesc1 : ∀ n : ℕ, ∀ x : Cyc7, (cyc7TrPos x).natAbs = n →
      ∃ k : ℕ, ((cyc7ModPi2Step cyc7One)^[k]) x ∈ cyc7Pi21Attractors := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases h13 : cyc7TrPos x ≤ 13
      · exact ⟨8, (predModPi2_le13_all h13).1⟩
      · have hlt : cyc7TrPos (cyc7ModPi2Step cyc7One x) < cyc7TrPos x := by
          by_cases h17 : cyc7TrPos x ≤ 17
          · exact (predModPi2_14_17_all ⟨by omega, h17⟩).1
          · exact cyc7ModPi2Step_torsion_drop (Or.inl rfl) (by omega)
        have hnn := cyc7TrPos_nonneg (cyc7ModPi2Step cyc7One x)
        have hlt_nat : (cyc7TrPos (cyc7ModPi2Step cyc7One x)).natAbs < n := by omega
        rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdescn : ∀ n : ℕ, ∀ x : Cyc7, (cyc7TrPos x).natAbs = n →
      ∃ k : ℕ, ((cyc7ModPi2Step (cyc7Neg cyc7One))^[k]) x ∈ cyc7Pi2Neg1Attractors := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases h13 : cyc7TrPos x ≤ 13
      · exact ⟨5, (predModPi2_le13_all h13).2.1⟩
      · have hlt : cyc7TrPos (cyc7ModPi2Step (cyc7Neg cyc7One) x) < cyc7TrPos x := by
          by_cases h17 : cyc7TrPos x ≤ 17
          · exact (predModPi2_14_17_all ⟨by omega, h17⟩).2.1
          · exact cyc7ModPi2Step_torsion_drop (Or.inr (Or.inl rfl)) (by omega)
        have hnn := cyc7TrPos_nonneg (cyc7ModPi2Step (cyc7Neg cyc7One) x)
        have hlt_nat : (cyc7TrPos (cyc7ModPi2Step (cyc7Neg cyc7One) x)).natAbs < n := by omega
        rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdescz : ∀ n : ℕ, ∀ x : Cyc7, (cyc7TrPos x).natAbs = n →
      ∃ k : ℕ, ((cyc7ModPi2Step cyc7Zeta)^[k]) x ∈ cyc7Pi21Attractors := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases h13 : cyc7TrPos x ≤ 13
      · exact ⟨8, (predModPi2_le13_all h13).2.2⟩
      · have hlt : cyc7TrPos (cyc7ModPi2Step cyc7Zeta x) < cyc7TrPos x := by
          by_cases h17 : cyc7TrPos x ≤ 17
          · exact (predModPi2_14_17_all ⟨by omega, h17⟩).2.2
          · exact cyc7ModPi2Step_torsion_drop (Or.inr (Or.inr rfl)) (by omega)
        have hnn := cyc7TrPos_nonneg (cyc7ModPi2Step cyc7Zeta x)
        have hlt_nat : (cyc7TrPos (cyc7ModPi2Step cyc7Zeta x)).natAbs < n := by omega
        rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have h1z_gen : ∀ j k : ℕ,
      ((cyc7ModPi2Step cyc7OnePlusZeta)^[j])
        (cyc7Add (cyc7Pi21zCycle 0) (cyc7Mul (cyc7Pow cyc7OnePlusZeta 0) (cyc7Pow cyc7Pi2 (j + k)))) =
        cyc7Add (cyc7Pi21zCycle j) (cyc7Mul (cyc7Pow cyc7OnePlusZeta j) (cyc7Pow cyc7Pi2 k)) := by
    intro j k; induction j generalizing k with
    | zero => simp [cyc7Pow, cyc7Mul_one_left]
    | succ j ih =>
      have hprev := ih (k + 1)
      rw [show j + (k + 1) = j + 1 + k by omega] at hprev
      rw [Function.iterate_succ_apply', hprev]
      have hst := cyc7Pi21zCycle_step j
      have hpow_pi : cyc7Pow cyc7Pi2 (k + 1) = cyc7Mul cyc7Pi2 (cyc7Pow cyc7Pi2 k) := cyc7Pow_succ' _ k
      rw [hpow_pi]
      have hassoc : cyc7Mul (cyc7Pow cyc7OnePlusZeta j) (cyc7Mul cyc7Pi2 (cyc7Pow cyc7Pi2 k)) =
          cyc7Mul cyc7Pi2 (cyc7Mul (cyc7Pow cyc7OnePlusZeta j) (cyc7Pow cyc7Pi2 k)) := by
        rw [← cyc7Mul_assoc, cyc7Mul_comm _ cyc7Pi2, cyc7Mul_assoc]
      rw [hassoc, cyc7ModPi2Step_shift_pi2 hst.2, hst.1]
      have hassoc2 : cyc7Mul cyc7OnePlusZeta (cyc7Mul (cyc7Pow cyc7OnePlusZeta j) (cyc7Pow cyc7Pi2 k)) =
          cyc7Mul (cyc7Pow cyc7OnePlusZeta (j + 1)) (cyc7Pow cyc7Pi2 k) := by
        rw [← cyc7Mul_assoc, ← cyc7Pow_succ']
      rw [hassoc2]
  have h1z_orb : ∀ k : ℕ,
      ((cyc7ModPi2Step cyc7OnePlusZeta)^[k]) (cyc7Add (cyc7Neg cyc7One) (cyc7Pow cyc7Pi2 k)) =
        cyc7Add (cyc7Pi21zCycle k) (cyc7Pow cyc7OnePlusZeta k) ∧
      cyc7Norm (cyc7Pow cyc7OnePlusZeta k) = 1 := by
    intro k
    have h := h1z_gen k 0
    simp only [Nat.add_zero, cyc7Pow, cyc7Mul_one_left, cyc7Mul_one_right, cyc7Pi21zCycle,
      Nat.zero_mod, ↓reduceIte] at h
    exact ⟨h, cyc7_circular_unit_height_explosion.1 k⟩
  have h1z_div : ∀ B : ℤ, ∃ k : ℕ, B < cyc7TrPos (((cyc7ModPi2Step cyc7OnePlusZeta)^[k])
      (cyc7Add (cyc7Neg cyc7One) (cyc7Pow cyc7Pi2 k))) := by
    intro B
    obtain ⟨k0, hk0⟩ := cyc7_circular_unit_height_explosion.2.2.2.2 (max (4 * B + 1) 25)
    refine ⟨k0, ?_⟩
    have hc_tr : cyc7TrPos (cyc7Pi21zCycle k0) = 3 := by
      have hk7 : k0 % 7 = 0 ∨ k0 % 7 = 1 ∨ k0 % 7 = 2 ∨ k0 % 7 = 3 ∨
          k0 % 7 = 4 ∨ k0 % 7 = 5 ∨ k0 % 7 = 6 := by omega
      rcases hk7 with h | h | h | h | h | h | h <;> · dsimp [cyc7Pi21zCycle]; simp only [h]; decide
    rw [(h1z_orb k0).1, cyc7TrPos_add, cyc7Bilin2_symm (cyc7Pi21zCycle k0), hc_tr]
    have hcs := cyc7Bilin2_sq_le (cyc7Pow cyc7OnePlusZeta k0) (cyc7Pi21zCycle k0)
    rw [hc_tr] at hcs
    have hw : 25 < cyc7TrPos (cyc7Pow cyc7OnePlusZeta k0) := lt_of_le_of_lt (le_max_right _ _) hk0
    have h4B : 4 * B + 1 < cyc7TrPos (cyc7Pow cyc7OnePlusZeta k0) := lt_of_le_of_lt (le_max_left _ _) hk0
    have hbi : -3 * cyc7TrPos (cyc7Pow cyc7OnePlusZeta k0) ≤
        4 * cyc7Bilin2 (cyc7Pow cyc7OnePlusZeta k0) (cyc7Pi21zCycle k0) := by
      by_contra hlt
      have hneg : 4 * cyc7Bilin2 (cyc7Pow cyc7OnePlusZeta k0) (cyc7Pi21zCycle k0) +
          3 * cyc7TrPos (cyc7Pow cyc7OnePlusZeta k0) < 0 := by omega
      have hpos : 0 < 3 * cyc7TrPos (cyc7Pow cyc7OnePlusZeta k0) -
          4 * cyc7Bilin2 (cyc7Pow cyc7OnePlusZeta k0) (cyc7Pi21zCycle k0) := by omega
      nlinarith
    omega
  have hpi2c_mod : ∀ j : ℕ, ∃ q : Cyc7,
      cyc7Pow cyc7Pi2Conj j = cyc7Add cyc7One (cyc7Mul cyc7Pi2 q) ∨
      cyc7Pow cyc7Pi2Conj j = cyc7Add (cyc7Neg cyc7One) (cyc7Mul cyc7Pi2 q) := by
    intro j; induction j with
    | zero => exact ⟨cyc7Zero, Or.inl (by decide)⟩
    | succ j ih =>
      rcases ih with ⟨q, hq | hq⟩
      · refine ⟨cyc7Add (cyc7Mul q cyc7Pi2Conj) (cyc7Neg cyc7One), Or.inr ?_⟩
        rw [cyc7Pow, hq]
        rcases q with ⟨q0, q1, q2, q3, q4, q5⟩
        dsimp [cyc7Mul, cyc7Add, cyc7One, cyc7Neg, cyc7Pi2, cyc7Pi2Conj]
        exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
          (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
      · refine ⟨cyc7Add (cyc7Mul q cyc7Pi2Conj) cyc7One, Or.inl ?_⟩
        rw [cyc7Pow, hq]
        rcases q with ⟨q0, q1, q2, q3, q4, q5⟩
        dsimp [cyc7Mul, cyc7Add, cyc7One, cyc7Neg, cyc7Pi2, cyc7Pi2Conj]
        exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
          (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
  have hpi2c_ndiv : ∀ j : ℕ, cyc7IsDivPi2 (cyc7Pow cyc7Pi2Conj j) = false := by
    intro j
    by_contra htrue
    simp only [Bool.not_eq_false] at htrue
    obtain ⟨u, hu⟩ := (cyc7Dvd_pi2_iff _).mpr htrue
    obtain ⟨q, hq | hq⟩ := hpi2c_mod j
    · have hd1 : cyc7Mul cyc7Pi2 (cyc7Sub u q) = cyc7One := by
        rw [cyc7Mul_sub, hu, hq]
        rcases cyc7Mul cyc7Pi2 q with ⟨y0, y1, y2, y3, y4, y5⟩
        dsimp [cyc7Sub, cyc7Add, cyc7One]
        exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
          (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
      have hbad : cyc7IsDivPi2 cyc7One = true := (cyc7Dvd_pi2_iff _).mp ⟨_, hd1⟩
      exact absurd hbad (by decide)
    · have hd1 : cyc7Mul cyc7Pi2 (cyc7Sub u q) = cyc7Neg cyc7One := by
        rw [cyc7Mul_sub, hu, hq]
        rcases cyc7Mul cyc7Pi2 q with ⟨y0, y1, y2, y3, y4, y5⟩
        dsimp [cyc7Sub, cyc7Add, cyc7One, cyc7Neg]
        exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
          (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
      have hbad : cyc7IsDivPi2 (cyc7Neg cyc7One) = true := (cyc7Dvd_pi2_iff _).mp ⟨_, hd1⟩
      exact absurd hbad (by decide)
  have hpi2c_step : ∀ j : ℕ,
      cyc7ModPi2Step (2, 0, 0, 0, 0, 0) (cyc7Pow cyc7Pi2Conj j) = cyc7Pow cyc7Pi2Conj (j + 1) := by
    intro j
    unfold cyc7ModPi2Step; simp only [hpi2c_ndiv j, Bool.false_eq_true, ↓reduceIte]
    have hy : cyc7Mul (2, 0, 0, 0, 0, 0) (cyc7Pow cyc7Pi2Conj j) = cyc7Scale 2 (cyc7Pow cyc7Pi2Conj j) := by
      rcases cyc7Pow cyc7Pi2Conj j with ⟨z0, z1, z2, z3, z4, z5⟩; dsimp [cyc7Mul, cyc7Scale]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
        (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
    have hrem0 : cyc7RemPi2 (cyc7Mul (2, 0, 0, 0, 0, 0) (cyc7Pow cyc7Pi2Conj j)) = cyc7Zero := by
      rw [hy]
      dsimp [cyc7RemPi2]
      have hm2 : cyc7Mul (cyc7Scale 2 (cyc7Pow cyc7Pi2Conj j)) cyc7Pi2Conj =
          cyc7Scale 2 (cyc7Mul (cyc7Pow cyc7Pi2Conj j) cyc7Pi2Conj) := cyc7Mul_scale_left _ _ _
      rw [hm2]; dsimp [cyc7Scale]
      simp only [show ∀ a : ℤ, (2 * a) % 2 = 0 from fun a => by omega, and_self, ↓reduceIte]
    have hsub0 : cyc7Sub (cyc7Mul (2, 0, 0, 0, 0, 0) (cyc7Pow cyc7Pi2Conj j)) cyc7Zero =
        cyc7Mul cyc7Pi2 (cyc7Pow cyc7Pi2Conj (j + 1)) := by
      rw [cyc7Pow_succ']
      rcases cyc7Pow cyc7Pi2Conj j with ⟨z0, z1, z2, z3, z4, z5⟩
      dsimp [cyc7Sub, cyc7Zero, cyc7Mul, cyc7Pi2, cyc7Pi2Conj]
      exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
        (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
    rw [hrem0, hsub0, cyc7DivPi2_pi2_mul]
  have h2_gen : ∀ j k : ℕ,
      ((cyc7ModPi2Step (2, 0, 0, 0, 0, 0))^[j])
        (cyc7Add cyc7One (cyc7Mul (cyc7Pow (2, 0, 0, 0, 0, 0) 0) (cyc7Pow cyc7Pi2 (j + k)))) =
        cyc7Add (cyc7Pow cyc7Pi2Conj j) (cyc7Mul (cyc7Pow (2, 0, 0, 0, 0, 0) j) (cyc7Pow cyc7Pi2 k)) := by
    intro j k; induction j generalizing k with
    | zero => simp [cyc7Pow, cyc7Mul_one_left]
    | succ j ih =>
      have hprev := ih (k + 1)
      rw [show j + (k + 1) = j + 1 + k by omega] at hprev
      rw [Function.iterate_succ_apply', hprev, cyc7Pow_succ' cyc7Pi2 k]
      have hassoc : cyc7Mul (cyc7Pow (2, 0, 0, 0, 0, 0) j) (cyc7Mul cyc7Pi2 (cyc7Pow cyc7Pi2 k)) =
          cyc7Mul cyc7Pi2 (cyc7Mul (cyc7Pow (2, 0, 0, 0, 0, 0) j) (cyc7Pow cyc7Pi2 k)) := by
        rw [← cyc7Mul_assoc, cyc7Mul_comm _ cyc7Pi2, cyc7Mul_assoc]
      rw [hassoc, cyc7ModPi2Step_shift_pi2 (hpi2c_ndiv j), hpi2c_step j]
      have hassoc2 : cyc7Mul (2, 0, 0, 0, 0, 0) (cyc7Mul (cyc7Pow (2, 0, 0, 0, 0, 0) j) (cyc7Pow cyc7Pi2 k)) =
          cyc7Mul (cyc7Pow (2, 0, 0, 0, 0, 0) (j + 1)) (cyc7Pow cyc7Pi2 k) := by
        rw [← cyc7Mul_assoc, ← cyc7Pow_succ']
      rw [hassoc2]
  have h2_orb : ∀ k : ℕ,
      ((cyc7ModPi2Step (2, 0, 0, 0, 0, 0))^[k]) (cyc7Add cyc7One (cyc7Pow cyc7Pi2 k)) =
        cyc7Add (cyc7Pow cyc7Pi2Conj k) (cyc7Pow (2, 0, 0, 0, 0, 0) k) ∧
      cyc7Norm (cyc7Pow cyc7Pi2 k) = 8 ^ k ∧
      cyc7Norm (cyc7Pow (2, 0, 0, 0, 0, 0) k) = 64 ^ k := by
    intro k
    have h := h2_gen k 0
    simp only [Nat.add_zero, cyc7Pow, cyc7Mul_one_left, cyc7Mul_one_right] at h
    refine ⟨h, ?_, ?_⟩
    · rw [cyc7Norm_pow, show cyc7Norm cyc7Pi2 = 8 by decide]
    · rw [cyc7Norm_pow, show cyc7Norm (2, 0, 0, 0, 0, 0) = 64 by decide]
  exact ⟨⟨hlist1.1, hlist1.2.1, hlist1.2.2, fun x => hdesc1 _ x rfl⟩,
    ⟨hlistn.1, hlistn.2.1, hlistn.2.2, fun x => hdescn _ x rfl⟩,
    hlistz, fun x => hdescz _ x rfl, ⟨h1z_orb, h1z_div⟩, h2_orb⟩

-- ---------------------------------------------------------------------------
-- §3b. Totally Ramified `mod π_7 = 1 - ζ_7` (`N = 7`, `|σ_1(π_7)| < 1` Blowup)
-- ---------------------------------------------------------------------------

def cyc7RemPi7 (x : Cyc7) : Cyc7 :=
  let s := (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2) % 7
  if s = 0 then cyc7Zero
  else if s = 1 then cyc7Zeta6
  else if s = 6 then cyc7Neg cyc7One
  else if s = 2 then (-1, -1, -1, -1, -1, 0)
  else if s = 5 then (-1, -1, 0, 0, 0, 0)
  else if s = 3 then (-1, -1, -1, -1, 0, 0)
  else (-1, -1, -1, 0, 0, 0)

def cyc7ModPi7Step (m x : Cyc7) : Cyc7 :=
  if (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2) % 7 = 0 then cyc7DivPi7 x
  else
    let y := cyc7Mul m x
    cyc7DivPi7 (cyc7Sub y (cyc7RemPi7 y))

theorem cyc7RemPi7_spec (x : Cyc7) :
    ((cyc7Sub x (cyc7RemPi7 x)).1 + (cyc7Sub x (cyc7RemPi7 x)).2.1 +
      (cyc7Sub x (cyc7RemPi7 x)).2.2.1 + (cyc7Sub x (cyc7RemPi7 x)).2.2.2.1 +
      (cyc7Sub x (cyc7RemPi7 x)).2.2.2.2.1 + (cyc7Sub x (cyc7RemPi7 x)).2.2.2.2.2) % 7 = 0 ∧
    cyc7TrPos (cyc7RemPi7 x) ≤ 6 := by
  have hs : (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2) % 7 = 0 ∨
      (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2) % 7 = 1 ∨
      (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2) % 7 = 2 ∨
      (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2) % 7 = 3 ∨
      (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2) % 7 = 4 ∨
      (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2) % 7 = 5 ∨
      (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2) % 7 = 6 := by omega
  rcases hs with h | h | h | h | h | h | h <;>
    · dsimp [cyc7RemPi7, cyc7Sub, cyc7Zero, cyc7Zeta6, cyc7Neg, cyc7One]
      simp only [h]; norm_num
      exact ⟨by omega, by decide⟩

def cyc7Pi7OneFixed : List Cyc7 :=
  [(0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1), (0, 0, 0, 0, 1, 1), (0, 0, 0, 1, 1, 1),
   (0, 0, 1, 1, 1, 1), (0, 1, 1, 1, 1, 1), (1, 1, 1, 1, 1, 1)]

theorem cyc7ModPi7Step_shift_pi7 {m x q : Cyc7}
    (hx : (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2) % 7 ≠ 0) :
    cyc7ModPi7Step m (cyc7Add x (cyc7Mul cyc7Pi7 q)) =
      cyc7Add (cyc7ModPi7Step m x) (cyc7Mul m q) := by
  have hpi_sum : ∀ z : Cyc7, ((cyc7Mul cyc7Pi7 z).1 + (cyc7Mul cyc7Pi7 z).2.1 +
      (cyc7Mul cyc7Pi7 z).2.2.1 + (cyc7Mul cyc7Pi7 z).2.2.2.1 +
      (cyc7Mul cyc7Pi7 z).2.2.2.2.1 + (cyc7Mul cyc7Pi7 z).2.2.2.2.2) % 7 = 0 := by
    intro z; dsimp [cyc7Mul, cyc7Pi7]; omega
  have hsum_add : ((cyc7Add x (cyc7Mul cyc7Pi7 q)).1 + (cyc7Add x (cyc7Mul cyc7Pi7 q)).2.1 +
      (cyc7Add x (cyc7Mul cyc7Pi7 q)).2.2.1 + (cyc7Add x (cyc7Mul cyc7Pi7 q)).2.2.2.1 +
      (cyc7Add x (cyc7Mul cyc7Pi7 q)).2.2.2.2.1 + (cyc7Add x (cyc7Mul cyc7Pi7 q)).2.2.2.2.2) % 7 ≠ 0 := by
    have hq := hpi_sum q; dsimp [cyc7Add]; omega
  unfold cyc7ModPi7Step
  simp only [hx, hsum_add, ↓reduceIte]
  rw [cyc7Mul_add]
  have hcomm : cyc7Mul m (cyc7Mul cyc7Pi7 q) = cyc7Mul cyc7Pi7 (cyc7Mul m q) := by
    rw [← cyc7Mul_assoc, cyc7Mul_comm m cyc7Pi7, cyc7Mul_assoc]
  rw [hcomm]
  have hrem : cyc7RemPi7 (cyc7Add (cyc7Mul m x) (cyc7Mul cyc7Pi7 (cyc7Mul m q))) =
      cyc7RemPi7 (cyc7Mul m x) := by
    have hq := hpi_sum (cyc7Mul m q); dsimp [cyc7RemPi7, cyc7Add]
    have hmod : ((cyc7Mul m x).1 + (cyc7Mul cyc7Pi7 (cyc7Mul m q)).1 +
        ((cyc7Mul m x).2.1 + (cyc7Mul cyc7Pi7 (cyc7Mul m q)).2.1) +
        ((cyc7Mul m x).2.2.1 + (cyc7Mul cyc7Pi7 (cyc7Mul m q)).2.2.1) +
        ((cyc7Mul m x).2.2.2.1 + (cyc7Mul cyc7Pi7 (cyc7Mul m q)).2.2.2.1) +
        ((cyc7Mul m x).2.2.2.2.1 + (cyc7Mul cyc7Pi7 (cyc7Mul m q)).2.2.2.2.1) +
        ((cyc7Mul m x).2.2.2.2.2 + (cyc7Mul cyc7Pi7 (cyc7Mul m q)).2.2.2.2.2)) % 7 =
        ((cyc7Mul m x).1 + (cyc7Mul m x).2.1 + (cyc7Mul m x).2.2.1 +
          (cyc7Mul m x).2.2.2.1 + (cyc7Mul m x).2.2.2.2.1 + (cyc7Mul m x).2.2.2.2.2) % 7 := by omega
    rw [hmod]
  rw [hrem]
  have hsub : cyc7Sub (cyc7Add (cyc7Mul m x) (cyc7Mul cyc7Pi7 (cyc7Mul m q))) (cyc7RemPi7 (cyc7Mul m x)) =
      cyc7Add (cyc7Sub (cyc7Mul m x) (cyc7RemPi7 (cyc7Mul m x))) (cyc7Mul cyc7Pi7 (cyc7Mul m q)) := by
    dsimp [cyc7Sub, cyc7Add]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
      (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
  rw [hsub]
  have hdiv_add : ∀ u v : Cyc7,
      (u.1 + u.2.1 + u.2.2.1 + u.2.2.2.1 + u.2.2.2.2.1 + u.2.2.2.2.2) % 7 = 0 →
      (v.1 + v.2.1 + v.2.2.1 + v.2.2.2.1 + v.2.2.2.2.1 + v.2.2.2.2.2) % 7 = 0 →
      cyc7DivPi7 (cyc7Add u v) = cyc7Add (cyc7DivPi7 u) (cyc7DivPi7 v) := by
    rintro ⟨u0, u1, u2, u3, u4, u5⟩ ⟨v0, v1, v2, v3, v4, v5⟩ hu hv
    dsimp [cyc7DivPi7, cyc7Add] at hu hv ⊢
    have hsum : ((u0 + v0) + (u1 + v1) + (u2 + v2) + (u3 + v3) + (u4 + v4) + (u5 + v5)) / 7 =
        (u0 + u1 + u2 + u3 + u4 + u5) / 7 + (v0 + v1 + v2 + v3 + v4 + v5) / 7 := by omega
    rw [hsum]
    exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
      (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
  rw [hdiv_add _ _ (cyc7RemPi7_spec (cyc7Mul m x)).1 (hpi_sum (cyc7Mul m q)), cyc7DivPi7_pi7_mul]

/-- **Complete Classification of Ramified `mod π_7 = 1 - ζ_7` (`N = 7`) Collatz on `ℤ[ζ_7]`**:
Because `|σ_1(1 - ζ_7)|^2 = 2 - η ≤ 4/5 < 1` (unique to odd cyclotomic primes `p ≥ 7`, contrasting
`ℤ[ζ_5]` where `|1 - ζ_5| > 1`), **even torsion multipliers `m = 1` and `m = ζ_7`** (`N = 1 < 7`!)
fail global convergence and blow up exponentially from `(30, 0, 0, 0, 0, 0)`, alongside real unit
`1 + ζ_7` and supercritical `2` (`(-1,0,0,0,0,0) + π_7^k ↦ (-1,0,0,0,0,0) + 2^k`)! -/
theorem cyc7ModPi7_classification :
    (cyc7Pi7OneFixed.length = 7 ∧ cyc7Pi7OneFixed.Nodup ∧
      (∀ u ∈ cyc7Pi7OneFixed, cyc7ModPi7Step cyc7One u = u)) ∧
    ((∀ m : Cyc7, m = cyc7One ∨ m = cyc7Zeta ∨ m = cyc7OnePlusZeta →
      ∀ B : ℤ, ∃ k : ℕ, B < cyc7TrPos (((cyc7ModPi7Step m)^[k]) (30, 0, 0, 0, 0, 0))) ∧
      (∀ k : ℕ, ((cyc7ModPi7Step (2, 0, 0, 0, 0, 0))^[k])
          (cyc7Add (cyc7Neg cyc7One) (cyc7Pow cyc7Pi7 k)) =
          cyc7Add (cyc7Neg cyc7One) (cyc7Pow (2, 0, 0, 0, 0, 0) k) ∧
        cyc7Norm (cyc7Pow cyc7Pi7 k) = 7 ^ k ∧
        cyc7Norm (cyc7Pow (2, 0, 0, 0, 0, 0) k) = 64 ^ k)) := by
  have hfix : cyc7Pi7OneFixed.length = 7 ∧ cyc7Pi7OneFixed.Nodup ∧
      (∀ u ∈ cyc7Pi7OneFixed, cyc7ModPi7Step cyc7One u = u) :=
    ⟨by decide, by decide, fun u hu => of_decide_eq_true (List.all_eq_true.mp
      (by decide : cyc7Pi7OneFixed.all (fun v => decide (cyc7ModPi7Step cyc7One v = v)) = true) u hu)⟩
  have hesc : ∀ m : Cyc7, m = cyc7One ∨ m = cyc7Zeta ∨ m = cyc7OnePlusZeta →
      ∀ B : ℤ, ∃ k : ℕ, B < cyc7TrPos (((cyc7ModPi7Step m)^[k]) (30, 0, 0, 0, 0, 0)) := by
    intro m hm B
    obtain ⟨η, hη, hlo, hhi⟩ := eta_cubic_exists
    set c1 : ℝ := η / 2; set c2 : ℝ := (η ^ 2 - 2) / 2; set c3 : ℝ := (1 - η - η ^ 2) / 2
    set s1 : ℝ := Real.sqrt (1 - c1 ^ 2)
    set s2 : ℝ := Real.sqrt (1 - c2 ^ 2)
    set s3 : ℝ := Real.sqrt (1 - c3 ^ 2)
    have hc1 : 8 * c1 ^ 3 + 4 * c1 ^ 2 - 4 * c1 - 1 = 0 := by
      calc 8 * c1 ^ 3 + 4 * c1 ^ 2 - 4 * c1 - 1 = η ^ 3 + η ^ 2 - 2 * η - 1 := by dsimp [c1]; ring
        _ = 0 := hη
    have hs1 : s1 ^ 2 = 1 - c1 ^ 2 := Real.sq_sqrt (by dsimp [c1]; nlinarith)
    have htr_le : ∀ z : Cyc7, cpNormSq (cyc7Emb c1 s1 z) ≤ (cyc7TrPos z : ℝ) := by
      intro z
      obtain ⟨htr, _, _, _⟩ := cyc7TrPos_eq_three_embs η hη hlo hhi z
      have h2 := cpNormSq_nonneg (cyc7Emb c2 s2 z)
      have h3 := cpNormSq_nonneg (cyc7Emb c3 s3 z)
      linarith
    have hpi7_norm : cpNormSq (cyc7Emb c1 s1 cyc7Pi7) = 2 - η := by
      have he : cyc7Emb c1 s1 cyc7Pi7 = (1 - c1, -s1) := by
        dsimp [cyc7Emb, cyc7Pi7]; push_cast; ext <;> ring
      rw [he]; dsimp [cpNormSq]
      calc (1 - c1) ^ 2 + (-s1) ^ 2 = (1 - c1) ^ 2 + (1 - c1 ^ 2) := by rw [neg_sq, hs1]
        _ = 2 - η := by dsimp [c1]; ring
    have hm_ge : 1 ≤ cpNormSq (cyc7Emb c1 s1 m) := by
      rcases hm with rfl | rfl | rfl
      · dsimp [cpNormSq, cyc7Emb, cyc7One]; norm_num
      · have he : cyc7Emb c1 s1 cyc7Zeta = (c1, s1) := by
          dsimp [cyc7Emb, cyc7Zeta]; push_cast; ext <;> ring
        rw [he]; dsimp [cpNormSq]; rw [hs1]; ring_nf; norm_num
      · have he : cyc7Emb c1 s1 cyc7OnePlusZeta = (1 + c1, s1) := by
          dsimp [cyc7Emb, cyc7OnePlusZeta]; push_cast; ext <;> ring
        rw [he]; dsimp [cpNormSq]
        have hval : (1 + c1) ^ 2 + s1 ^ 2 = 2 + η := by
          calc (1 + c1) ^ 2 + s1 ^ 2 = (1 + c1) ^ 2 + (1 - c1 ^ 2) := by rw [hs1]
            _ = 2 + η := by dsimp [c1]; ring
        linarith
    have hstep : ∀ z : Cyc7, 800 ≤ cpNormSq (cyc7Emb c1 s1 z) →
        (51 / 50 : ℝ) * cpNormSq (cyc7Emb c1 s1 z) ≤
          cpNormSq (cyc7Emb c1 s1 (cyc7ModPi7Step m z)) := by
      intro z hz
      unfold cyc7ModPi7Step
      split_ifs with hdiv
      · have hpi := cyc7Pi7_mul_divPi7 hdiv
        have he := congrArg (fun w => cpNormSq (cyc7Emb c1 s1 w)) hpi
        rw [cyc7Emb_mul c1 s1 hc1 hs1, cpNormSq_mul, hpi7_norm] at he
        have hnn := cpNormSq_nonneg (cyc7Emb c1 s1 (cyc7DivPi7 z))
        have h_up : (2 - η) * cpNormSq (cyc7Emb c1 s1 (cyc7DivPi7 z)) ≤
            (4 / 5 : ℝ) * cpNormSq (cyc7Emb c1 s1 (cyc7DivPi7 z)) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
        linarith
      · set y := cyc7Mul m z
        set r := cyc7RemPi7 y
        have hy_ge : cpNormSq (cyc7Emb c1 s1 z) ≤ cpNormSq (cyc7Emb c1 s1 y) := by
          dsimp [y]; rw [cyc7Emb_mul c1 s1 hc1 hs1, cpNormSq_mul]
          nlinarith [cpNormSq_nonneg (cyc7Emb c1 s1 z)]
        have hy800 : 800 ≤ cpNormSq (cyc7Emb c1 s1 y) := by linarith
        have hpi := cyc7Pi7_mul_divPi7 (cyc7RemPi7_spec y).1
        have he := congrArg (fun w => cpNormSq (cyc7Emb c1 s1 w)) hpi
        rw [cyc7Emb_mul c1 s1 hc1 hs1, cpNormSq_mul, hpi7_norm] at he
        have hr_le : cpNormSq (cyc7Emb c1 s1 r) ≤ 6 := by
          have h1 := htr_le r
          have h2 : (cyc7TrPos r : ℝ) ≤ 6 := by exact_mod_cast (cyc7RemPi7_spec y).2
          linarith
        have hsub_emb : cyc7Emb c1 s1 (cyc7Sub y r) =
            ((cyc7Emb c1 s1 y).1 - (cyc7Emb c1 s1 r).1,
              (cyc7Emb c1 s1 y).2 - (cyc7Emb c1 s1 r).2) := by
          rcases y with ⟨y0, y1, y2, y3, y4, y5⟩; rcases r with ⟨r0, r1, r2, r3, r4, r5⟩
          dsimp [cyc7Emb, cyc7Sub]; push_cast; ext <;> ring
        rw [hsub_emb] at he
        set a := (cyc7Emb c1 s1 y).1; set b := (cyc7Emb c1 s1 y).2
        set u := (cyc7Emb c1 s1 r).1; set v := (cyc7Emb c1 s1 r).2
        have hcs_real : (a * u + b * v) ^ 2 ≤ (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) := by
          nlinarith [sq_nonneg (a * v - b * u)]
        have hcs2 : 4 * (a * u + b * v) ^ 2 ≤ 24 * cpNormSq (cyc7Emb c1 s1 y) := by
          change 4 * (a * u + b * v) ^ 2 ≤ 24 * (a ^ 2 + b ^ 2)
          change u ^ 2 + v ^ 2 ≤ 6 at hr_le
          nlinarith [sq_nonneg a, sq_nonneg b]
        have hlin_au : 2 * (a * u + b * v) ≤ (23 / 125 : ℝ) * cpNormSq (cyc7Emb c1 s1 y) := by
          by_contra hnot
          have hgt : (23 / 125 : ℝ) * cpNormSq (cyc7Emb c1 s1 y) < 2 * (a * u + b * v) := by linarith
          have hsq : ((23 / 125 : ℝ) * cpNormSq (cyc7Emb c1 s1 y)) ^ 2 < 4 * (a * u + b * v) ^ 2 := by
            nlinarith
          have h800_sq : (24 : ℝ) * cpNormSq (cyc7Emb c1 s1 y) <
              ((23 / 125 : ℝ) * cpNormSq (cyc7Emb c1 s1 y)) ^ 2 := by nlinarith
          linarith
        have hsub_ge : (102 / 125 : ℝ) * cpNormSq (cyc7Emb c1 s1 y) ≤
            cpNormSq (a - u, b - v) := by
          dsimp [cpNormSq] at hr_le ⊢
          have hr_nn : 0 ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg u, sq_nonneg v]
          change (102 / 125 : ℝ) * (a ^ 2 + b ^ 2) ≤ (a - u) ^ 2 + (b - v) ^ 2
          change 2 * (a * u + b * v) ≤ (23 / 125 : ℝ) * (a ^ 2 + b ^ 2) at hlin_au
          linarith
        change (2 - η) * cpNormSq (cyc7Emb c1 s1 (cyc7DivPi7 (cyc7Sub y r))) = cpNormSq (a - u, b - v) at he
        have hnn_q := cpNormSq_nonneg (cyc7Emb c1 s1 (cyc7DivPi7 (cyc7Sub y r)))
        have h_up : (2 - η) * cpNormSq (cyc7Emb c1 s1 (cyc7DivPi7 (cyc7Sub y r))) ≤
            (4 / 5 : ℝ) * cpNormSq (cyc7Emb c1 s1 (cyc7DivPi7 (cyc7Sub y r))) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn_q
        linarith
    have hpow : ∀ k : ℕ, (51 / 50 : ℝ) ^ k * 900 ≤
        cpNormSq (cyc7Emb c1 s1 (((cyc7ModPi7Step m)^[k]) (30, 0, 0, 0, 0, 0))) := by
      intro k; induction k with
      | zero =>
        dsimp [Function.iterate_zero_apply, cpNormSq, cyc7Emb]; norm_num
      | succ k ih =>
        have hk800 : 800 ≤ cpNormSq (cyc7Emb c1 s1 (((cyc7ModPi7Step m)^[k]) (30, 0, 0, 0, 0, 0))) := by
          have h1 : (1 : ℝ) ≤ (51 / 50 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          nlinarith
        have hs' := hstep _ hk800
        rw [Function.iterate_succ_apply']
        calc (51 / 50 : ℝ) ^ (k + 1) * 900
            = (51 / 50 : ℝ) * ((51 / 50 : ℝ) ^ k * 900) := by rw [pow_succ'] ; ring
          _ ≤ (51 / 50 : ℝ) * cpNormSq (cyc7Emb c1 s1 (((cyc7ModPi7Step m)^[k]) (30, 0, 0, 0, 0, 0))) := by
            nlinarith
          _ ≤ _ := hs'
    have hbern : ∀ k : ℕ, (1 : ℝ) + (k : ℝ) / 50 ≤ (51 / 50 : ℝ) ^ k := fun k => by
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [pow_succ', Nat.cast_succ]
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
    refine ⟨50 * (B.toNat + 1), ?_⟩
    have hB := hpow (50 * (B.toNat + 1))
    have hb2 := hbern (50 * (B.toNat + 1))
    have htr := htr_le (((cyc7ModPi7Step m)^[50 * (B.toNat + 1)]) (30, 0, 0, 0, 0, 0))
    have hcast : ((50 * (B.toNat + 1) : ℕ) : ℝ) = 50 * ((B.toNat : ℝ) + 1) := by push_cast; ring
    rw [hcast] at hb2
    have hreal : (B : ℝ) < (cyc7TrPos (((cyc7ModPi7Step m)^[50 * (B.toNat + 1)]) (30, 0, 0, 0, 0, 0)) : ℝ) := by
      have hB_le : (B : ℝ) ≤ (B.toNat : ℝ) := by exact_mod_cast (by omega : B ≤ (B.toNat : ℤ))
      nlinarith
    exact_mod_cast hreal
  have h2_gen : ∀ j k : ℕ,
      ((cyc7ModPi7Step (2, 0, 0, 0, 0, 0))^[j])
        (cyc7Add (cyc7Neg cyc7One) (cyc7Mul (cyc7Pow (2, 0, 0, 0, 0, 0) 0) (cyc7Pow cyc7Pi7 (j + k)))) =
        cyc7Add (cyc7Neg cyc7One) (cyc7Mul (cyc7Pow (2, 0, 0, 0, 0, 0) j) (cyc7Pow cyc7Pi7 k)) := by
    intro j k; induction j generalizing k with
    | zero => simp [cyc7Pow, cyc7Mul_one_left]
    | succ j ih =>
      have hprev := ih (k + 1)
      rw [show j + (k + 1) = j + 1 + k by omega] at hprev
      rw [Function.iterate_succ_apply', hprev]
      have hfix : cyc7ModPi7Step (2, 0, 0, 0, 0, 0) (cyc7Neg cyc7One) = cyc7Neg cyc7One := by decide
      have hndiv : ((cyc7Neg cyc7One).1 + (cyc7Neg cyc7One).2.1 + (cyc7Neg cyc7One).2.2.1 +
          (cyc7Neg cyc7One).2.2.2.1 + (cyc7Neg cyc7One).2.2.2.2.1 + (cyc7Neg cyc7One).2.2.2.2.2) % 7 ≠ 0 := by decide
      have hpow_pi : cyc7Pow cyc7Pi7 (k + 1) = cyc7Mul cyc7Pi7 (cyc7Pow cyc7Pi7 k) := cyc7Pow_succ' _ k
      rw [hpow_pi]
      have hassoc : cyc7Mul (cyc7Pow (2, 0, 0, 0, 0, 0) j) (cyc7Mul cyc7Pi7 (cyc7Pow cyc7Pi7 k)) =
          cyc7Mul cyc7Pi7 (cyc7Mul (cyc7Pow (2, 0, 0, 0, 0, 0) j) (cyc7Pow cyc7Pi7 k)) := by
        rw [← cyc7Mul_assoc, cyc7Mul_comm _ cyc7Pi7, cyc7Mul_assoc]
      rw [hassoc, cyc7ModPi7Step_shift_pi7 hndiv, hfix]
      have hassoc2 : cyc7Mul (2, 0, 0, 0, 0, 0) (cyc7Mul (cyc7Pow (2, 0, 0, 0, 0, 0) j) (cyc7Pow cyc7Pi7 k)) =
          cyc7Mul (cyc7Pow (2, 0, 0, 0, 0, 0) (j + 1)) (cyc7Pow cyc7Pi7 k) := by
        rw [← cyc7Mul_assoc, ← cyc7Pow_succ']
      rw [hassoc2]
  have h2_orb : ∀ k : ℕ,
      ((cyc7ModPi7Step (2, 0, 0, 0, 0, 0))^[k]) (cyc7Add (cyc7Neg cyc7One) (cyc7Pow cyc7Pi7 k)) =
        cyc7Add (cyc7Neg cyc7One) (cyc7Pow (2, 0, 0, 0, 0, 0) k) ∧
      cyc7Norm (cyc7Pow cyc7Pi7 k) = 7 ^ k ∧
      cyc7Norm (cyc7Pow (2, 0, 0, 0, 0, 0) k) = 64 ^ k := by
    intro k
    have h := h2_gen k 0
    simp only [Nat.add_zero, cyc7Pow, cyc7Mul_one_left, cyc7Mul_one_right] at h
    refine ⟨h, ?_, ?_⟩
    · rw [cyc7Norm_pow, show cyc7Norm cyc7Pi7 = 7 by decide]
    · rw [cyc7Norm_pow, show cyc7Norm (2, 0, 0, 0, 0, 0) = 64 by decide]
  exact ⟨hfix, hesc, h2_orb⟩

-- ---------------------------------------------------------------------------
-- §3c. Split-Ideal Product Behavior & Classification `mod 2 = π_2 · π_2'` (`N = 64`)
-- ---------------------------------------------------------------------------

def cyc7Rem2 (x : Cyc7) : Cyc7 :=
  (x.1 % 2, x.2.1 % 2, x.2.2.1 % 2, x.2.2.2.1 % 2, x.2.2.2.2.1 % 2, x.2.2.2.2.2 % 2)

def cyc7Div2 (x : Cyc7) : Cyc7 :=
  (x.1 / 2, x.2.1 / 2, x.2.2.1 / 2, x.2.2.2.1 / 2, x.2.2.2.2.1 / 2, x.2.2.2.2.2 / 2)

def cyc7Mod2Step (m x : Cyc7) : Cyc7 :=
  if x.1 % 2 = 0 ∧ x.2.1 % 2 = 0 ∧ x.2.2.1 % 2 = 0 ∧
      x.2.2.2.1 % 2 = 0 ∧ x.2.2.2.2.1 % 2 = 0 ∧ x.2.2.2.2.2 % 2 = 0 then cyc7Div2 x
  else cyc7Div2 (cyc7Mul m x)

theorem cyc7TrPos_div2_eq (y : Cyc7) :
    4 * cyc7TrPos (cyc7Div2 y) = cyc7TrPos (cyc7Add y (cyc7Neg (cyc7Rem2 y))) := by
  have heq : cyc7Add y (cyc7Neg (cyc7Rem2 y)) = cyc7Scale 2 (cyc7Div2 y) := by
    dsimp [cyc7Add, cyc7Neg, cyc7Rem2, cyc7Scale, cyc7Div2]
    exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))
  rw [heq, cyc7TrPos_scale]; ring

private theorem cyc7Rem2_trPos_le (y : Cyc7) : cyc7TrPos (cyc7Neg (cyc7Rem2 y)) ≤ 6 := by
  rw [(cyc7TrPos_mul_torsion _).1]
  let r := cyc7Rem2 y
  have hr_bool : checkNatBox6 2 (fun z => decide (cyc7TrPos z ≤ 6)) = true := by decide
  exact of_decide_eq_true (checkNatBox6_sound hr_bool r
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩)

theorem cyc7Mod2_drop_thresholds {m x : Cyc7} :
    ((m = cyc7One ∨ m = cyc7Neg cyc7One ∨ m = cyc7Zeta) → 7 ≤ cyc7TrPos x →
      cyc7TrPos (cyc7Mod2Step m x) < cyc7TrPos x) ∧
    ((m = cyc7Pi2 ∨ m = cyc7Pi2Conj) → 18 ≤ cyc7TrPos x →
      cyc7TrPos (cyc7Mod2Step m x) < cyc7TrPos x) ∧
    (m = cyc7OnePlusZeta → 155 ≤ cyc7TrPos x →
      cyc7TrPos (cyc7Mod2Step m x) < cyc7TrPos x) := by
  have hdiv2 : ∀ z : Cyc7, z.1 % 2 = 0 ∧ z.2.1 % 2 = 0 ∧ z.2.2.1 % 2 = 0 ∧
      z.2.2.2.1 % 2 = 0 ∧ z.2.2.2.2.1 % 2 = 0 ∧ z.2.2.2.2.2 % 2 = 0 →
      1 ≤ cyc7TrPos z → cyc7TrPos (cyc7Div2 z) < cyc7TrPos z := by
    intro z hz hzp
    have heq : z = cyc7Scale 2 (cyc7Div2 z) := by
      dsimp [cyc7Scale, cyc7Div2]
      exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
          (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))
    have h4 : 4 * cyc7TrPos (cyc7Div2 z) = cyc7TrPos z := by
      conv_rhs => rw [heq]
      rw [cyc7TrPos_scale]; ring
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hm hx
    unfold cyc7Mod2Step; split_ifs with hd
    · exact hdiv2 x hd (by omega)
    · set y := cyc7Mul m x
      have hy : cyc7TrPos y = cyc7TrPos x := by
        rcases hm with rfl | rfl | rfl
        · rw [show y = cyc7Mul cyc7One x from rfl, cyc7Mul_one_left]
        · have hneg : cyc7Mul (cyc7Neg cyc7One) x = cyc7Neg x := by
            rcases x with ⟨a0, a1, a2, a3, a4, a5⟩; dsimp [cyc7Mul, cyc7Neg, cyc7One]
            exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
              (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
          rw [show y = cyc7Mul (cyc7Neg cyc7One) x from rfl, hneg]; exact (cyc7TrPos_mul_torsion x).1
        · exact (cyc7TrPos_mul_torsion x).2
      have h4d := cyc7TrPos_div2_eq y
      exact @cyc7TrPos_drop_of_bounds (cyc7Div2 y) y (cyc7Neg (cyc7Rem2 y)) x 1 4 1 1 6
        (by omega) (by omega) (cyc7Rem2_trPos_le y)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by omega) (by omega) (by nlinarith)
  · intro hm hx
    unfold cyc7Mod2Step; split_ifs with hd
    · exact hdiv2 x hd (by omega)
    · set y := cyc7Mul m x
      have hy : cyc7TrPos y = 2 * cyc7TrPos x := by
        rcases hm with rfl | rfl
        · exact cyc7TrPos_mul_pi2 x
        · exact cyc7TrPos_mul_pi2c x
      have h4d := cyc7TrPos_div2_eq y
      exact @cyc7TrPos_drop_of_bounds (cyc7Div2 y) y (cyc7Neg (cyc7Rem2 y)) x 1 4 2 1 6
        (by omega) (by omega) (cyc7Rem2_trPos_le y)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by omega) (by omega) (by nlinarith)
  · rintro rfl hx
    unfold cyc7Mod2Step; split_ifs with hd
    · exact hdiv2 x hd (by omega)
    · set y := cyc7Mul cyc7OnePlusZeta x
      have h4d := cyc7TrPos_div2_eq y
      exact @cyc7TrPos_drop_of_bounds (cyc7Div2 y) y (cyc7Neg (cyc7Rem2 y)) x 1 4 13 4 6
        (by omega) (cyc7TrPos_mul_onePlusZeta_bound x) (cyc7Rem2_trPos_le y)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by omega) (by omega) (by nlinarith)

private def cyc7Mod2Step2 (m x : Cyc7) : Cyc7 := cyc7Mod2Step m (cyc7Mod2Step m x)
private def cyc7Mod2Step4 (m x : Cyc7) : Cyc7 :=
  cyc7Mod2Step m (cyc7Mod2Step m (cyc7Mod2Step2 m x))
private def cyc7Mod2Step7 (m x : Cyc7) : Cyc7 :=
  cyc7Mod2Step m (cyc7Mod2Step m (cyc7Mod2Step m (cyc7Mod2Step4 m x)))
private def cyc7Mod2Step8 (m x : Cyc7) : Cyc7 := cyc7Mod2Step4 m (cyc7Mod2Step4 m x)

private theorem cyc7Mod2Step2_eq (m x : Cyc7) : cyc7Mod2Step2 m x = ((cyc7Mod2Step m)^[2]) x :=
  step2_eq_iter (cyc7Mod2Step m) x
private theorem cyc7Mod2Step4_eq (m x : Cyc7) : cyc7Mod2Step4 m x = ((cyc7Mod2Step m)^[4]) x :=
  step4_eq_iter (cyc7Mod2Step m) x
private theorem cyc7Mod2Step7_eq (m x : Cyc7) : cyc7Mod2Step7 m x = ((cyc7Mod2Step m)^[7]) x :=
  step7_eq_iter (cyc7Mod2Step m) x
private theorem cyc7Mod2Step8_eq (m x : Cyc7) : cyc7Mod2Step8 m x = ((cyc7Mod2Step m)^[8]) x :=
  step8_eq_iter (cyc7Mod2Step m) x

private theorem mod2_tor_le6_bool :
    checkSym6 1 (fun x =>
      if cyc7TrPos x ≤ 6 then
        let q1 := cyc7Mod2Step cyc7One x
        decide (-1 ≤ q1.1 ∧ q1.1 ≤ 0 ∧ -1 ≤ q1.2.1 ∧ q1.2.1 ≤ 0 ∧
          -1 ≤ q1.2.2.1 ∧ q1.2.2.1 ≤ 0 ∧ -1 ≤ q1.2.2.2.1 ∧ q1.2.2.2.1 ≤ 0 ∧
          -1 ≤ q1.2.2.2.2.1 ∧ q1.2.2.2.2.1 ≤ 0 ∧ -1 ≤ q1.2.2.2.2.2 ∧ q1.2.2.2.2.2 ≤ 0) &&
        decide (cyc7Mod2Step2 (cyc7Neg cyc7One) x = cyc7Zero) &&
        decide (cyc7Mod2Step7 cyc7Zeta x = cyc7Zero)
      else true) = true := by
  decide

private def predMod2Pi_14_17 (x : Cyc7) : Bool :=
  let t := cyc7TrPos x
  if 14 ≤ t ∧ t ≤ 17 then
    decide (cyc7TrPos (cyc7Mod2Step cyc7Pi2 x) < t) &&
    decide (cyc7TrPos (cyc7Mod2Step cyc7Pi2Conj x) < t)
  else true

private def predMod2Pi_le13 (x : Cyc7) : Bool :=
  if cyc7TrPos x ≤ 13 then
    decide (cyc7TrPos (cyc7Mod2Step4 cyc7Pi2 x) ≤ 6) &&
    decide (cyc7TrPos (cyc7Mod2Step4 cyc7Pi2Conj x) ≤ 6)
  else true

private theorem m2pi_14_m3 : checkBand5 (-3) (-2) 2 predMod2Pi_14_17 = true := by decide
private theorem m2pi_14_m2 : checkBand5 (-2) (-3) 5 predMod2Pi_14_17 = true := by decide
private theorem m2pi_14_m1_a : checkBand5Slice (-1) (-3) 2 (-3) 6 predMod2Pi_14_17 = true := by decide
private theorem m2pi_14_m1_b : checkBand5Slice (-1) (-1) 2 (-3) 6 predMod2Pi_14_17 = true := by decide
private theorem m2pi_14_m1_c : checkBand5Slice (-1) 1 2 (-3) 6 predMod2Pi_14_17 = true := by decide
private theorem m2pi_14_z0 : checkBand5 0 (-2) 5 predMod2Pi_14_17 = true := by decide
private theorem m2pi_14_p1_a : checkBand5Slice 1 (-2) 2 (-2) 6 predMod2Pi_14_17 = true := by decide
private theorem m2pi_14_p1_b : checkBand5Slice 1 0 2 (-2) 6 predMod2Pi_14_17 = true := by decide
private theorem m2pi_14_p1_c : checkBand5Slice 1 2 2 (-2) 6 predMod2Pi_14_17 = true := by decide
private theorem m2pi_14_p2 : checkBand5 2 (-1) 5 predMod2Pi_14_17 = true := by decide
private theorem m2pi_14_p3 : checkBand5 3 1 2 predMod2Pi_14_17 = true := by decide

private theorem m2pi_le13_m2 : checkBand5 (-2) (-2) 3 predMod2Pi_le13 = true := by decide
private theorem m2pi_le13_m1 : checkBand5 (-1) (-2) 4 predMod2Pi_le13 = true := by decide
private theorem m2pi_le13_z0_0 : checkBand5Slice 0 (-2) 1 (-2) 5 predMod2Pi_le13 = true := by decide
private theorem m2pi_le13_z0_1 : checkBand5Slice 0 (-1) 1 (-2) 5 predMod2Pi_le13 = true := by decide
private theorem m2pi_le13_z0_2 : checkBand5Slice 0 0 1 (-2) 5 predMod2Pi_le13 = true := by decide
private theorem m2pi_le13_z0_3 : checkBand5Slice 0 1 1 (-2) 5 predMod2Pi_le13 = true := by decide
private theorem m2pi_le13_z0_4 : checkBand5Slice 0 2 1 (-2) 5 predMod2Pi_le13 = true := by decide
private theorem m2pi_le13_p1 : checkBand5 1 (-1) 4 predMod2Pi_le13 = true := by decide
private theorem m2pi_le13_p2 : checkBand5 2 0 3 predMod2Pi_le13 = true := by decide

private theorem m2pi_le6_bool :
    checkSym6 1 (fun x =>
      if cyc7TrPos x ≤ 6 then
        decide (cyc7Mod2Step8 cyc7Pi2 x = cyc7Zero) &&
        decide (cyc7Mod2Step8 cyc7Pi2Conj x = cyc7Zero)
      else true) = true := by decide

private theorem predMod2Pi_14_17_all {x : Cyc7} (hx : 14 ≤ cyc7TrPos x ∧ cyc7TrPos x ≤ 17) :
    cyc7TrPos (cyc7Mod2Step cyc7Pi2 x) < cyc7TrPos x ∧
    cyc7TrPos (cyc7Mod2Step cyc7Pi2Conj x) < cyc7TrPos x := by
  have hb := cyc7TrPos_coord_bounds x
  have ha0 := int_sq_le_bound x.1 3 (by norm_num; linarith [hb.1])
  have hdisj : x.1 = -3 ∨ x.1 = -2 ∨ x.1 = -1 ∨ x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 := by omega
  have hp : predMod2Pi_14_17 x = true := by
    rcases hdisj with h0 | h0 | h0 | h0 | h0 | h0 | h0
    · exact checkBand5_of_tight_slice 1 m2pi_14_m3 h0 (by norm_num; omega) (by decide) (by decide)
    · exact checkBand5_of_tight_slice 4 m2pi_14_m2 h0 (by norm_num; omega) (by decide) (by decide)
    · exact checkBand5_of_tight_slice_split3 5 m2pi_14_m1_a m2pi_14_m1_b m2pi_14_m1_c
        h0 (by norm_num; omega) (by decide) (by decide)
    · exact checkBand5_of_tight_slice 5 m2pi_14_z0 h0 (by norm_num; omega) (by decide) (by decide)
    · exact checkBand5_of_tight_slice_split3 5 m2pi_14_p1_a m2pi_14_p1_b m2pi_14_p1_c
        h0 (by norm_num; omega) (by decide) (by decide)
    · exact checkBand5_of_tight_slice 4 m2pi_14_p2 h0 (by norm_num; omega) (by decide) (by decide)
    · exact checkBand5_of_tight_slice 1 m2pi_14_p3 h0 (by norm_num; omega) (by decide) (by decide)
  dsimp [predMod2Pi_14_17] at hp
  simp only [hx.1, hx.2, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact hp

private theorem predMod2Pi_le13_all {x : Cyc7} (hx : cyc7TrPos x ≤ 13) :
    ((cyc7Mod2Step cyc7Pi2)^[12]) x = cyc7Zero ∧
    ((cyc7Mod2Step cyc7Pi2Conj)^[12]) x = cyc7Zero := by
  have hb := cyc7TrPos_coord_bounds x
  have ha0 := int_sq_le_bound x.1 2 (by norm_num; linarith [hb.1])
  have hdisj : x.1 = -2 ∨ x.1 = -1 ∨ x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by omega
  have hp : predMod2Pi_le13 x = true := by
    rcases hdisj with h0 | h0 | h0 | h0 | h0
    · exact checkBand5_of_tight_slice 3 m2pi_le13_m2 h0 (by norm_num; omega) (by decide) (by decide)
    · exact checkBand5_of_tight_slice 4 m2pi_le13_m1 h0 (by norm_num; omega) (by decide) (by decide)
    · exact checkBand5_of_tight_slice_split5 4 m2pi_le13_z0_0 m2pi_le13_z0_1 m2pi_le13_z0_2
        m2pi_le13_z0_3 m2pi_le13_z0_4 h0 (by norm_num; omega) (by decide) (by decide)
    · exact checkBand5_of_tight_slice 4 m2pi_le13_p1 h0 (by norm_num; omega) (by decide) (by decide)
    · exact checkBand5_of_tight_slice 3 m2pi_le13_p2 h0 (by norm_num; omega) (by decide) (by decide)
  dsimp [predMod2Pi_le13] at hp
  simp only [hx, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp
  have hle6 : ∀ y : Cyc7, cyc7TrPos y ≤ 6 →
      cyc7Mod2Step8 cyc7Pi2 y = cyc7Zero ∧ cyc7Mod2Step8 cyc7Pi2Conj y = cyc7Zero := by
    intro y hy
    have hyb := cyc7TrPos_coord_bounds y
    have hbox := checkSym6_sound m2pi_le6_bool y
      (int_sq_le_bound y.1 1 (by norm_num; linarith [hyb.1]))
      (int_sq_le_bound y.2.1 1 (by norm_num; linarith [hyb.2.1]))
      (int_sq_le_bound y.2.2.1 1 (by norm_num; linarith [hyb.2.2.1]))
      (int_sq_le_bound y.2.2.2.1 1 (by norm_num; linarith [hyb.2.2.2.1]))
      (int_sq_le_bound y.2.2.2.2.1 1 (by norm_num; linarith [hyb.2.2.2.2.1]))
      (int_sq_le_bound y.2.2.2.2.2 1 (by norm_num; linarith [hyb.2.2.2.2.2]))
    simp only [hy, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbox
    exact hbox
  have h1 := (hle6 _ hp.1).1
  have h2 := (hle6 _ hp.2).2
  rw [cyc7Mod2Step8_eq, cyc7Mod2Step4_eq, ← Function.iterate_add_apply] at h1 h2
  exact ⟨h1, h2⟩

/-- Exact split-ideal behavior in `mod 2 = π_2 · π_2'`:
- On `x ∈ 𝔭_2 \ (2)`: `cyc7Mod2Step π_2' x = cyc7DivPi2 x` (pure `π_2`-division, `2 * tr(step) = tr(x)`!).
- On `x ∈ 𝔭_2' \ (2)`: `cyc7Mod2Step π_2 x = cyc7DivPi2Conj x` (`2 * tr(step) = tr(x)`!). -/
theorem cyc7Mod2_split_ideal_exact (x : Cyc7) :
    (cyc7Dvd cyc7Pi2 x → ¬cyc7Dvd (2, 0, 0, 0, 0, 0) x →
      cyc7Mod2Step cyc7Pi2Conj x = cyc7DivPi2 x ∧
      2 * cyc7TrPos (cyc7Mod2Step cyc7Pi2Conj x) = cyc7TrPos x) ∧
    (cyc7Dvd cyc7Pi2Conj x → ¬cyc7Dvd (2, 0, 0, 0, 0, 0) x →
      cyc7Mod2Step cyc7Pi2 x = cyc7DivPi2Conj x ∧
      2 * cyc7TrPos (cyc7Mod2Step cyc7Pi2 x) = cyc7TrPos x) := by
  have heven_iff : ∀ z : Cyc7, cyc7Dvd (2, 0, 0, 0, 0, 0) z ↔
      (z.1 % 2 = 0 ∧ z.2.1 % 2 = 0 ∧ z.2.2.1 % 2 = 0 ∧
        z.2.2.2.1 % 2 = 0 ∧ z.2.2.2.2.1 % 2 = 0 ∧ z.2.2.2.2.2 % 2 = 0) := by
    intro z; constructor
    · rintro ⟨⟨q0, q1, q2, q3, q4, q5⟩, rfl⟩
      dsimp [cyc7Mul]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · intro hz; refine ⟨cyc7Div2 z, ?_⟩
      dsimp [cyc7Mul, cyc7Div2]
      simp only [zero_mul, add_zero, sub_zero]
      exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
          (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))
  refine ⟨fun hp h2 => ?_, fun hpc h2 => ?_⟩
  · have hn := mt (heven_iff x).mpr h2
    have hdiv := (cyc7Dvd_pi2_iff x).mp hp
    unfold cyc7Mod2Step; simp only [hn, ↓reduceIte]
    have heq : cyc7Div2 (cyc7Mul cyc7Pi2Conj x) = cyc7DivPi2 x := by
      rw [cyc7Mul_comm]; rfl
    rw [heq]; exact ⟨rfl, cyc7TrPos_divPi2 hdiv⟩
  · have hn := mt (heven_iff x).mpr h2
    have hdiv := (cyc7Dvd_pi2c_iff x).mp hpc
    unfold cyc7Mod2Step; simp only [hn, ↓reduceIte]
    have heq : cyc7Div2 (cyc7Mul cyc7Pi2 x) = cyc7DivPi2Conj x := by
      rw [cyc7Mul_comm]; rfl
    rw [heq]; have hm := cyc7Pi2Conj_mul_divPi2Conj hdiv
    refine ⟨rfl, ?_⟩; conv_rhs => rw [← hm, cyc7TrPos_mul_pi2c]

theorem cyc7Mod2Step_shift_two {m x q : Cyc7}
    (hx : ¬(x.1 % 2 = 0 ∧ x.2.1 % 2 = 0 ∧ x.2.2.1 % 2 = 0 ∧
      x.2.2.2.1 % 2 = 0 ∧ x.2.2.2.2.1 % 2 = 0 ∧ x.2.2.2.2.2 % 2 = 0)) :
    cyc7Mod2Step m (cyc7Add x (cyc7Scale 2 q)) =
      cyc7Add (cyc7Mod2Step m x) (cyc7Mul m q) := by
  have hodd : ¬((cyc7Add x (cyc7Scale 2 q)).1 % 2 = 0 ∧
      (cyc7Add x (cyc7Scale 2 q)).2.1 % 2 = 0 ∧
      (cyc7Add x (cyc7Scale 2 q)).2.2.1 % 2 = 0 ∧
      (cyc7Add x (cyc7Scale 2 q)).2.2.2.1 % 2 = 0 ∧
      (cyc7Add x (cyc7Scale 2 q)).2.2.2.2.1 % 2 = 0 ∧
      (cyc7Add x (cyc7Scale 2 q)).2.2.2.2.2 % 2 = 0) := by
    dsimp [cyc7Add, cyc7Scale]; omega
  unfold cyc7Mod2Step; simp only [hx, hodd, ↓reduceIte]
  rw [cyc7Mul_add, cyc7Mul_scale_right]
  dsimp [cyc7Div2, cyc7Add, cyc7Scale]
  exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
    (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))

/-- **Complete Classification of Split-Product `mod 2` (`(2) = π_2 · π_2'`, `N = 64`) Collatz**:
- Torsion `1` (`64` fixed points `{-1, 0}^6`), `-1` (`{0}`), `ζ_7` (`{0}`), AND split prime
  multipliers `π_2`, `π_2'` (`N = 8 < 64`, `{0}`!): ALL converge globally across `ℤ[ζ_7]`!
- Real unit `1 + ζ_7` (`N = 1 < 64`): bounded-ball contraction into `{cyc7TrPos ≤ 154}`!
- Split-ideal exact product collapse (`x ∈ 𝔭_2 \ (2) ↦ x/π_2`, `x ∈ 𝔭_2' \ (2) ↦ x/π_2'`).
- Supercritical `3` (`N = 729 > 64`): `1 + 2^k ↦ 1 + 3^k` (`N = 64^k → 729^k`). -/
theorem cyc7Mod2_classification :
    ((∀ x : Cyc7, -1 ≤ x.1 ∧ x.1 ≤ 0 → -1 ≤ x.2.1 ∧ x.2.1 ≤ 0 →
        -1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 0 → -1 ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ 0 →
        -1 ≤ x.2.2.2.2.1 ∧ x.2.2.2.2.1 ≤ 0 → -1 ≤ x.2.2.2.2.2 ∧ x.2.2.2.2.2 ≤ 0 →
        cyc7Mod2Step cyc7One x = x) ∧
      (∀ x : Cyc7, ∃ k : ℕ, let y := ((cyc7Mod2Step cyc7One)^[k]) x;
        -1 ≤ y.1 ∧ y.1 ≤ 0 ∧ -1 ≤ y.2.1 ∧ y.2.1 ≤ 0 ∧
        -1 ≤ y.2.2.1 ∧ y.2.2.1 ≤ 0 ∧ -1 ≤ y.2.2.2.1 ∧ y.2.2.2.1 ≤ 0 ∧
        -1 ≤ y.2.2.2.2.1 ∧ y.2.2.2.2.1 ≤ 0 ∧ -1 ≤ y.2.2.2.2.2 ∧ y.2.2.2.2.2 ≤ 0) ∧
      (∀ x : Cyc7, ∃ k : ℕ, ((cyc7Mod2Step (cyc7Neg cyc7One))^[k]) x = cyc7Zero) ∧
      (∀ x : Cyc7, ∃ k : ℕ, ((cyc7Mod2Step cyc7Zeta)^[k]) x = cyc7Zero)) ∧
    ((∀ x : Cyc7, ∃ k : ℕ, ((cyc7Mod2Step cyc7Pi2)^[k]) x = cyc7Zero) ∧
      (∀ x : Cyc7, ∃ k : ℕ, ((cyc7Mod2Step cyc7Pi2Conj)^[k]) x = cyc7Zero) ∧
      (∀ x : Cyc7, ∃ k : ℕ, cyc7TrPos (((cyc7Mod2Step cyc7OnePlusZeta)^[k]) x) ≤ 154)) ∧
    (∀ k : ℕ, ((cyc7Mod2Step (3, 0, 0, 0, 0, 0))^[k])
        (cyc7Add cyc7One (cyc7Pow (2, 0, 0, 0, 0, 0) k)) =
        cyc7Add cyc7One (cyc7Pow (3, 0, 0, 0, 0, 0) k) ∧
      cyc7Norm (cyc7Pow (2, 0, 0, 0, 0, 0) k) = 64 ^ k ∧
      cyc7Norm (cyc7Pow (3, 0, 0, 0, 0, 0) k) = 729 ^ k) := by
  have h1fix : ∀ x : Cyc7, -1 ≤ x.1 ∧ x.1 ≤ 0 → -1 ≤ x.2.1 ∧ x.2.1 ≤ 0 →
      -1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 0 → -1 ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ 0 →
      -1 ≤ x.2.2.2.2.1 ∧ x.2.2.2.2.1 ≤ 0 → -1 ≤ x.2.2.2.2.2 ∧ x.2.2.2.2.2 ≤ 0 →
      cyc7Mod2Step cyc7One x = x := by
    intro x h0 h1 h2 h3 h4 h5
    unfold cyc7Mod2Step; split_ifs with hd
    · dsimp [cyc7Div2]
      exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
          (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))
    · rw [cyc7Mul_one_left]; dsimp [cyc7Div2]
      exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
        (Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega)
          (Prod.ext (by dsimp only; omega) (by dsimp only; omega)))))
  have hsmall_tor : ∀ x : Cyc7, cyc7TrPos x ≤ 6 →
      let q1 := cyc7Mod2Step cyc7One x;
      (-1 ≤ q1.1 ∧ q1.1 ≤ 0 ∧ -1 ≤ q1.2.1 ∧ q1.2.1 ≤ 0 ∧
        -1 ≤ q1.2.2.1 ∧ q1.2.2.1 ≤ 0 ∧ -1 ≤ q1.2.2.2.1 ∧ q1.2.2.2.1 ≤ 0 ∧
        -1 ≤ q1.2.2.2.2.1 ∧ q1.2.2.2.2.1 ≤ 0 ∧ -1 ≤ q1.2.2.2.2.2 ∧ q1.2.2.2.2.2 ≤ 0) ∧
      ((cyc7Mod2Step (cyc7Neg cyc7One))^[2]) x = cyc7Zero ∧
      ((cyc7Mod2Step cyc7Zeta)^[7]) x = cyc7Zero := by
    intro x hx
    have hb := cyc7TrPos_coord_bounds x
    have hbox := checkSym6_sound mod2_tor_le6_bool x
      (int_sq_le_bound x.1 1 (by norm_num; linarith [hb.1]))
      (int_sq_le_bound x.2.1 1 (by norm_num; linarith [hb.2.1]))
      (int_sq_le_bound x.2.2.1 1 (by norm_num; linarith [hb.2.2.1]))
      (int_sq_le_bound x.2.2.2.1 1 (by norm_num; linarith [hb.2.2.2.1]))
      (int_sq_le_bound x.2.2.2.2.1 1 (by norm_num; linarith [hb.2.2.2.2.1]))
      (int_sq_le_bound x.2.2.2.2.2 1 (by norm_num; linarith [hb.2.2.2.2.2]))
    simp only [hx, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbox
    rw [← cyc7Mod2Step2_eq, ← cyc7Mod2Step7_eq]
    exact ⟨hbox.1.1, hbox.1.2, hbox.2⟩
  have hdesc1 : ∀ n : ℕ, ∀ x : Cyc7, (cyc7TrPos x).natAbs = n →
      ∃ k : ℕ, let y := ((cyc7Mod2Step cyc7One)^[k]) x;
        -1 ≤ y.1 ∧ y.1 ≤ 0 ∧ -1 ≤ y.2.1 ∧ y.2.1 ≤ 0 ∧
        -1 ≤ y.2.2.1 ∧ y.2.2.1 ≤ 0 ∧ -1 ≤ y.2.2.2.1 ∧ y.2.2.2.1 ≤ 0 ∧
        -1 ≤ y.2.2.2.2.1 ∧ y.2.2.2.2.1 ≤ 0 ∧ -1 ≤ y.2.2.2.2.2 ∧ y.2.2.2.2.2 ≤ 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases h6 : cyc7TrPos x ≤ 6
      · exact ⟨1, (hsmall_tor x h6).1⟩
      · have hlt := (cyc7Mod2_drop_thresholds (x := x)).1 (Or.inl rfl) (by omega)
        have hnn := cyc7TrPos_nonneg (cyc7Mod2Step cyc7One x)
        have hlt_nat : (cyc7TrPos (cyc7Mod2Step cyc7One x)).natAbs < n := by omega
        rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdescn : ∀ n : ℕ, ∀ x : Cyc7, (cyc7TrPos x).natAbs = n →
      ∃ k : ℕ, ((cyc7Mod2Step (cyc7Neg cyc7One))^[k]) x = cyc7Zero := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases h6 : cyc7TrPos x ≤ 6
      · exact ⟨2, (hsmall_tor x h6).2.1⟩
      · have hlt := (cyc7Mod2_drop_thresholds (x := x)).1 (Or.inr (Or.inl rfl)) (by omega)
        have hnn := cyc7TrPos_nonneg (cyc7Mod2Step (cyc7Neg cyc7One) x)
        have hlt_nat : (cyc7TrPos (cyc7Mod2Step (cyc7Neg cyc7One) x)).natAbs < n := by omega
        rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdescz : ∀ n : ℕ, ∀ x : Cyc7, (cyc7TrPos x).natAbs = n →
      ∃ k : ℕ, ((cyc7Mod2Step cyc7Zeta)^[k]) x = cyc7Zero := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases h6 : cyc7TrPos x ≤ 6
      · exact ⟨7, (hsmall_tor x h6).2.2⟩
      · have hlt := (cyc7Mod2_drop_thresholds (x := x)).1 (Or.inr (Or.inr rfl)) (by omega)
        have hnn := cyc7TrPos_nonneg (cyc7Mod2Step cyc7Zeta x)
        have hlt_nat : (cyc7TrPos (cyc7Mod2Step cyc7Zeta x)).natAbs < n := by omega
        rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdesc_pi2 : ∀ n : ℕ, ∀ x : Cyc7, (cyc7TrPos x).natAbs = n →
      ∃ k : ℕ, ((cyc7Mod2Step cyc7Pi2)^[k]) x = cyc7Zero := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases h13 : cyc7TrPos x ≤ 13
      · exact ⟨12, (predMod2Pi_le13_all h13).1⟩
      · have hlt : cyc7TrPos (cyc7Mod2Step cyc7Pi2 x) < cyc7TrPos x := by
          by_cases h17 : cyc7TrPos x ≤ 17
          · exact (predMod2Pi_14_17_all ⟨by omega, h17⟩).1
          · exact (cyc7Mod2_drop_thresholds (x := x)).2.1 (Or.inl rfl) (by omega)
        have hnn := cyc7TrPos_nonneg (cyc7Mod2Step cyc7Pi2 x)
        have hlt_nat : (cyc7TrPos (cyc7Mod2Step cyc7Pi2 x)).natAbs < n := by omega
        rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdesc_pi2c : ∀ n : ℕ, ∀ x : Cyc7, (cyc7TrPos x).natAbs = n →
      ∃ k : ℕ, ((cyc7Mod2Step cyc7Pi2Conj)^[k]) x = cyc7Zero := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases h13 : cyc7TrPos x ≤ 13
      · exact ⟨12, (predMod2Pi_le13_all h13).2⟩
      · have hlt : cyc7TrPos (cyc7Mod2Step cyc7Pi2Conj x) < cyc7TrPos x := by
          by_cases h17 : cyc7TrPos x ≤ 17
          · exact (predMod2Pi_14_17_all ⟨by omega, h17⟩).2
          · exact (cyc7Mod2_drop_thresholds (x := x)).2.1 (Or.inr rfl) (by omega)
        have hnn := cyc7TrPos_nonneg (cyc7Mod2Step cyc7Pi2Conj x)
        have hlt_nat : (cyc7TrPos (cyc7Mod2Step cyc7Pi2Conj x)).natAbs < n := by omega
        rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdesc1z : ∀ n : ℕ, ∀ x : Cyc7, (cyc7TrPos x).natAbs = n →
      ∃ k : ℕ, cyc7TrPos (((cyc7Mod2Step cyc7OnePlusZeta)^[k]) x) ≤ 154 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hle : cyc7TrPos x ≤ 154
      · exact ⟨0, hle⟩
      · have hlt := (cyc7Mod2_drop_thresholds (x := x)).2.2 rfl (by omega)
        have hnn := cyc7TrPos_nonneg (cyc7Mod2Step cyc7OnePlusZeta x)
        have hlt_nat : (cyc7TrPos (cyc7Mod2Step cyc7OnePlusZeta x)).natAbs < n := by omega
        rcases ih _ hlt_nat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have h3_gen : ∀ j k : ℕ,
      ((cyc7Mod2Step (3, 0, 0, 0, 0, 0))^[j])
        (cyc7Add cyc7One (cyc7Mul (cyc7Pow (3, 0, 0, 0, 0, 0) 0) (cyc7Pow (2, 0, 0, 0, 0, 0) (j + k)))) =
        cyc7Add cyc7One (cyc7Mul (cyc7Pow (3, 0, 0, 0, 0, 0) j) (cyc7Pow (2, 0, 0, 0, 0, 0) k)) := by
    intro j k; induction j generalizing k with
    | zero => simp [cyc7Pow, cyc7Mul_one_left]
    | succ j ih =>
      have hprev := ih (k + 1)
      rw [show j + (k + 1) = j + 1 + k by omega] at hprev
      rw [Function.iterate_succ_apply', hprev]
      have hfix : cyc7Mod2Step (3, 0, 0, 0, 0, 0) cyc7One = cyc7One := by decide
      have hodd1 : ¬(cyc7One.1 % 2 = 0 ∧ cyc7One.2.1 % 2 = 0 ∧ cyc7One.2.2.1 % 2 = 0 ∧
          cyc7One.2.2.2.1 % 2 = 0 ∧ cyc7One.2.2.2.2.1 % 2 = 0 ∧ cyc7One.2.2.2.2.2 % 2 = 0) := by decide
      have hmul_two : ∀ z : Cyc7, cyc7Mul (2, 0, 0, 0, 0, 0) z = cyc7Scale 2 z := by
        intro ⟨z0, z1, z2, z3, z4, z5⟩; dsimp [cyc7Mul, cyc7Scale]
        exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring)
          (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))))
      rw [cyc7Pow_succ']
      have hassoc : cyc7Mul (cyc7Pow (3, 0, 0, 0, 0, 0) j) (cyc7Mul (2, 0, 0, 0, 0, 0) (cyc7Pow (2, 0, 0, 0, 0, 0) k)) =
          cyc7Scale 2 (cyc7Mul (cyc7Pow (3, 0, 0, 0, 0, 0) j) (cyc7Pow (2, 0, 0, 0, 0, 0) k)) := by
        rw [← cyc7Mul_assoc, cyc7Mul_comm _ (2, 0, 0, 0, 0, 0), cyc7Mul_assoc, hmul_two]
      rw [hassoc, cyc7Mod2Step_shift_two hodd1, hfix]
      have hassoc2 : cyc7Mul (3, 0, 0, 0, 0, 0) (cyc7Mul (cyc7Pow (3, 0, 0, 0, 0, 0) j) (cyc7Pow (2, 0, 0, 0, 0, 0) k)) =
          cyc7Mul (cyc7Pow (3, 0, 0, 0, 0, 0) (j + 1)) (cyc7Pow (2, 0, 0, 0, 0, 0) k) := by
        rw [← cyc7Mul_assoc, ← cyc7Pow_succ']
      rw [hassoc2]
  have h3_orb : ∀ k : ℕ,
      ((cyc7Mod2Step (3, 0, 0, 0, 0, 0))^[k]) (cyc7Add cyc7One (cyc7Pow (2, 0, 0, 0, 0, 0) k)) =
        cyc7Add cyc7One (cyc7Pow (3, 0, 0, 0, 0, 0) k) ∧
      cyc7Norm (cyc7Pow (2, 0, 0, 0, 0, 0) k) = 64 ^ k ∧
      cyc7Norm (cyc7Pow (3, 0, 0, 0, 0, 0) k) = 729 ^ k := by
    intro k
    have h := h3_gen k 0
    simp only [Nat.add_zero, cyc7Pow, cyc7Mul_one_left, cyc7Mul_one_right] at h
    refine ⟨h, ?_, ?_⟩
    · rw [cyc7Norm_pow, show cyc7Norm (2, 0, 0, 0, 0, 0) = 64 by decide]
    · rw [cyc7Norm_pow, show cyc7Norm (3, 0, 0, 0, 0, 0) = 729 by decide]
  exact ⟨⟨h1fix, fun x => hdesc1 _ x rfl, fun x => hdescn _ x rfl, fun x => hdescz _ x rfl⟩,
    ⟨fun x => hdesc_pi2 _ x rfl, fun x => hdesc_pi2c _ x rfl, fun x => hdesc1z _ x rfl⟩, h3_orb⟩

end SplitPi2RamifiedPi7AndMod2Collatz

/-!
===============================================================================
§4. MASTER SEXTIC CYCLOTOMIC CAPSTONE
===============================================================================
-/

/-- **Master Capstone: Sextic Cyclotomic `ℤ[ζ_7]` (`Gal = ℤ/6ℤ`), Split `(2) = 𝔭_2 · 𝔭_2'`,
Cubic Subfield `ℤ[η]`, Rank-2 Units, & Ramified `π_7` Blowup**:
Unifies the order-`6` cyclic Galois subfield lattice (`σ_3^6 = id`, `ℤ[w] ⊔ ℤ[η]`), integral
`heegNorm 7` norm (`N ≥ 0` + multiplicativity), **first cyclotomic splitting `(2) = π_2 · π_2'`**
(`𝔽_8 × 𝔽_8`, `N(π_2) = 8`, `N(2) = 64`), inert `(3)` (`𝔽_{729}`), totally ramified `(7) = π_7^6`,
rank-2 independent circular units `u_1 = 1+ζ_7, u_2 = 1+ζ_7+ζ_7^2` (`2^n ≤ tr((1+ζ_7)^n) → ∞`),
and complete Collatz orbit trichotomies modulo split `π_2` (`N=8`), ramified `π_7` (`N=7`, where
`|σ_1(1-ζ_7)| < 1` forces even `mult = 1` to diverge!), and `(2)` (`N=64`, with split-ideal collapse
`cyc7Mod2Step π_2' x = cyc7DivPi2 x` on `𝔭_2 \ (2)`). -/
theorem cyclotomic_sextic_split_two_and_cubic_subfield_master :
    -- (1) Cyclic Z/6Z Galois lattice & non-negative multiplicative norm
    ((∀ x : Cyc7, (cyc7Sigma3^[6]) x = x) ∧
      cyc7Sigma2 cyc7W = cyc7W ∧ cyc7Sigma6 cyc7W ≠ cyc7W ∧
      cyc7Sigma6 cyc7Eta = cyc7Eta ∧ cyc7Sigma3 cyc7Eta ≠ cyc7Eta ∧
      (∀ x y : Cyc7, 0 ≤ cyc7Norm x ∧ cyc7Norm (cyc7Mul x y) = cyc7Norm x * cyc7Norm y)) ∧
    -- (2) Split (2) = pi_2 * pi_2' (N=8), inert (3) -> F_729, ramified (7) = pi_7^6, rank-2 units
    ((cyc7Mul cyc7Pi2 cyc7Pi2Conj = (2, 0, 0, 0, 0, 0) ∧
        cyc7Norm cyc7Pi2 = 8 ∧ cyc7Norm (2, 0, 0, 0, 0, 0) = 64 ∧
        (∀ x : Cyc7, (2 ∣ cyc7Norm x ↔ cyc7Dvd cyc7Pi2 x ∨ cyc7Dvd cyc7Pi2Conj x) ∧
          (cyc7Dvd (2, 0, 0, 0, 0, 0) x ↔ cyc7Dvd cyc7Pi2 x ∧ cyc7Dvd cyc7Pi2Conj x))) ∧
      (∀ x : Cyc7, (3 ∣ cyc7Norm x ↔ 729 ∣ cyc7Norm x) ∧ (3 ∣ cyc7Norm x ↔ cyc7Dvd (3, 0, 0, 0, 0, 0) x)) ∧
      (cyc7Norm cyc7Pi7 = 7 ∧ cyc7Dvd (cyc7Pow cyc7Pi7 6) (7, 0, 0, 0, 0, 0) ∧
        cyc7Dvd (7, 0, 0, 0, 0, 0) (cyc7Pow cyc7Pi7 6)) ∧
      (cyc7TorsionUnits.length = 14 ∧ cyc7TorsionUnits.Nodup ∧
        (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → cyc7Pow cyc7OnePlusZeta a ≠ cyc7Pow cyc7U2 b) ∧
        (∀ B : ℤ, ∃ n : ℕ, B < cyc7TrPos (cyc7Pow cyc7OnePlusZeta n)))) ∧
    -- (3) Complete Collatz dynamics: split mod pi_2, ramified mod pi_7, split-ideal mod 2
    ((∀ x : Cyc7, ∃ k : ℕ, ((cyc7ModPi2Step cyc7One)^[k]) x ∈ cyc7Pi21Attractors) ∧
      (∀ x : Cyc7, ∃ k : ℕ, ((cyc7ModPi2Step cyc7Zeta)^[k]) x ∈ cyc7Pi21Attractors) ∧
      (∀ B : ℤ, ∃ k : ℕ, B < cyc7TrPos (((cyc7ModPi2Step cyc7OnePlusZeta)^[k])
        (cyc7Add (cyc7Neg cyc7One) (cyc7Pow cyc7Pi2 k)))) ∧
      (∀ k : ℕ, ((cyc7ModPi2Step (2, 0, 0, 0, 0, 0))^[k]) (cyc7Add cyc7One (cyc7Pow cyc7Pi2 k)) =
        cyc7Add (cyc7Pow cyc7Pi2Conj k) (cyc7Pow (2, 0, 0, 0, 0, 0) k)) ∧
      (∀ B : ℤ, ∃ k : ℕ, B < cyc7TrPos (((cyc7ModPi7Step cyc7One)^[k]) (30, 0, 0, 0, 0, 0))) ∧
      (∀ B : ℤ, ∃ k : ℕ, B < cyc7TrPos (((cyc7ModPi7Step cyc7OnePlusZeta)^[k]) (30, 0, 0, 0, 0, 0))) ∧
      (∀ x : Cyc7, ∃ k : ℕ, ((cyc7Mod2Step cyc7Pi2)^[k]) x = cyc7Zero) ∧
      (∀ x : Cyc7, ∃ k : ℕ, ((cyc7Mod2Step cyc7Pi2Conj)^[k]) x = cyc7Zero) ∧
      (∀ x : Cyc7, cyc7Dvd cyc7Pi2 x → ¬cyc7Dvd (2, 0, 0, 0, 0, 0) x →
        cyc7Mod2Step cyc7Pi2Conj x = cyc7DivPi2 x) ∧
      (∀ k : ℕ, ((cyc7Mod2Step (3, 0, 0, 0, 0, 0))^[k]) (cyc7Add cyc7One (cyc7Pow (2, 0, 0, 0, 0, 0) k)) =
        cyc7Add cyc7One (cyc7Pow (3, 0, 0, 0, 0, 0) k))) := by
  have hcyc := cyc7Sigma_cyclic_order6
  have h2 := cyc7_two_split
  have h3 := cyc7_three_inert
  have h7 := cyc7_seven_total_ramification
  have ht := cyc7TorsionUnits_properties
  have hcu := cyc7_circular_unit_height_explosion
  have hp2 := cyc7ModPi2_classification
  have hp7 := cyc7ModPi7_classification
  have hm2 := cyc7Mod2_classification
  refine ⟨⟨fun x => (hcyc x).1, (hcyc cyc7One).2.2.2.2.2.2.2.1, (hcyc cyc7One).2.2.2.2.2.2.2.2.1,
      (hcyc cyc7One).2.2.2.2.2.2.2.2.2.1, (hcyc cyc7One).2.2.2.2.2.2.2.2.2.2.1,
      fun x y => ⟨cyc7Norm_nonneg x, cyc7Norm_mul x y⟩⟩,
    ⟨⟨h2.1.1, h2.1.2.1, h2.1.2.2.2, h2.2.1⟩, h3.1, ⟨h7.1, h7.2.2.1, h7.2.2.2.1⟩,
      ⟨ht.1, ht.2.1, hcu.2.2.1, hcu.2.2.2.2⟩⟩,
    ⟨hp2.1.2.2.2, hp2.2.2.2.1, hp2.2.2.2.2.1.2, fun k => (hp2.2.2.2.2.2 k).1,
      hp7.2.1 cyc7One (Or.inl rfl), hp7.2.1 cyc7OnePlusZeta (Or.inr (Or.inr rfl)),
      hm2.2.1.1, hm2.2.1.2.1, fun x hx h2x => ((cyc7Mod2_split_ideal_exact x).1 hx h2x).1,
      fun k => (hm2.2.2 k).1⟩⟩

end Collatz.CyclotomicSexticSplitTwoAndCubicSubfieldCollatz

end
