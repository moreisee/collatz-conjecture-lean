module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# E₈ Integral Octonions `𝕆_ℤ`, `240` Kissing Units, Moufang Non-Associativity, & Associator Collatz

This module crowns the algebraic Collatz tower by ascending past associative rings (`ℤ`, `ℤ[i]`,
`ℤ[ω]`, cyclotomic fields, pure cubics, and Hurwitz quaternions `ℍ_ℤ` with `24` units) to the
final normed division algebra in Hurwitz's theorem: the **non-commutative, non-associative `E_8` /
Coxeter integral octonions `𝕆_ℤ`** (`240` kissing units).

1. **§1 — Exact `ℤ^8` Basis `OctInt`, Doubled `E_8` Embedding, 8-Square Norm, & Moufang Laws**:
   - Zero-invariant `OctInt` coordinates with exact `ℤ`-bilinear multiplication `octMul`, conjugation
     `octConj`, and `E_8` quadratic norm `octNorm`, embedded via `toDoubled : OctInt → OctDoubled`
     (`4 * octNorm x = fanoNorm (toDoubled x)`).
   - Unconditional `octNorm_mul : octNorm (octMul x y) = octNorm x * octNorm y`, cancellation,
     alternative & Moufang identities, Artin associativity on `ℍ_ℤ ⊂ 𝕆_ℤ`, and explicit
     non-associativity `(octMul (octMul octE1 octE2) octE4 ≠ octMul octE1 (octMul octE2 octE4))`.

2. **§2 — All `240` Kissing Units `octUnits240`, `π_2` / `π_3` Factorizations, & Tower**:
   - Constructive enumeration `octUnits240` (`16` axial + `224` half-integer Hamming `[8,4]` units)
     proved equivalent to `octNorm x = 1`, closed under multiplication and inverses, completing
     the Hurwitz unit-group tower `2 < 4 < 6 < 24 < 240`.
   - Exact rank-`4` right-divisibility criteria mod `π_2 = 1 + e_1` (`N = 2`, `16` cosets),
     `π_3 = 1 - e_1 + e_2` (`N = 3`, `81` cosets), and `2` (`N = 4`, `256` cosets).

3. **§3 — Non-Associative Octonionic Collatz (`mod π_2`, `mod π_3`, `mod 2`), Escapes, &
   Associator Bifurcation**:
   - Universal norm-contraction theorem `octNorm_step_lt` for ALL `240` unit multipliers:
     `mod 2` collapses globally to `{0}` for ALL `240` units; `mod π_3` & `mod π_2` trap ALL `240`
     unit multipliers in the `241`-point ball `octNorm x ≤ 1` with explicit finite attractors.
   - Supercritical escapes (`N(π_3) = 3 > 2` `mod π_2` yielding exact norm `1 + 3^k`;
     `N(2) = 4 > 3` `mod π_3` yielding exact `6`-step norm `(1 + 16^k)^2`; `N(3) = 9 > 4`
     `mod 2` yielding exact norm `(1 + 3^k)^2`; plus `m = 2` divisibility collapse `mod π_2`).
   - Explicit associator bifurcation at `octUAssoc = ⟨-2, -1, -1, -1, 1, 1, 2, -1⟩`:
     pointwise divergence `((u * x) + 1) / π_2 ≠ u * ((x + u⁻¹) / π_2)` splits global dynamics
     between `{0}` (`1` periodic point) and `{0} ∪ C_4` (`5` periodic points, non-conjugate),
     alongside `mod π_3` `13` vs `49` periodic points at `u = octH`.

4. **§4 — Master Capstone**: `octonion_e8_integral_lattice_and_non_associative_master`.
-/

@[expose] public section

namespace Collatz.OctonionE8IntegralLatticeAndNonAssociativeCollatz

-- ============================================================================
-- §0. Finite Decidability & Well-Founded Norm-Drop Helpers
-- ============================================================================

section FiniteOctHelpers

def allLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allLt k f

theorem allLt_sound {n : ℕ} {f : ℕ → Bool} (h : allLt n f = true) :
    ∀ k : ℕ, k < n → f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    dsimp [allLt] at h
    have hm : f m = true ∧ allLt m f = true := Bool.and_eq_true_iff.mp h
    intro k hk
    by_cases heq : k = m
    · subst heq; exact hm.1
    · exact ih hm.2 k (by omega)

def allBits8 (f : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool) : Bool :=
  let b : List ℤ := [0, 1]
  b.all fun a0 => b.all fun a1 => b.all fun a2 => b.all fun a3 =>
    b.all fun a4 => b.all fun a5 => b.all fun a6 => b.all fun a7 =>
      f a0 a1 a2 a3 a4 a5 a6 a7

private theorem list_all_01 {p : ℤ → Bool}
    (h : ([0, 1] : List ℤ).all p = true) :
    ∀ x : ℤ, 0 ≤ x → x < 2 → p x = true := by
  have hp := List.all_eq_true.mp h
  intro x hx0 hx2
  have hx01 : x = 0 ∨ x = 1 := by omega
  rcases hx01 with rfl | rfl
  · exact hp 0 (by decide)
  · exact hp 1 (by decide)

theorem allBits8_sound {f : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool}
    (h : allBits8 f = true) :
    ∀ a0 a1 a2 a3 a4 a5 a6 a7 : ℤ,
      0 ≤ a0 → a0 < 2 → 0 ≤ a1 → a1 < 2 → 0 ≤ a2 → a2 < 2 → 0 ≤ a3 → a3 < 2 →
      0 ≤ a4 → a4 < 2 → 0 ≤ a5 → a5 < 2 → 0 ≤ a6 → a6 < 2 → 0 ≤ a7 → a7 < 2 →
      f a0 a1 a2 a3 a4 a5 a6 a7 = true := by
  intro a0 a1 a2 a3 a4 a5 a6 a7 h0a h0b h1a h1b h2a h2b h3a h3b h4a h4b h5a h5b h6a h6b h7a h7b
  have h0 := list_all_01 h a0 h0a h0b
  have h1 := list_all_01 h0 a1 h1a h1b
  have h2 := list_all_01 h1 a2 h2a h2b
  have h3 := list_all_01 h2 a3 h3a h3b
  have h4 := list_all_01 h3 a4 h4a h4b
  have h5 := list_all_01 h4 a5 h5a h5b
  have h6 := list_all_01 h5 a6 h6a h6b
  exact list_all_01 h6 a7 h7a h7b

def allSigns4 (f : ℤ → ℤ → ℤ → ℤ → Bool) : Bool :=
  let s : List ℤ := [1, -1]
  s.all fun s0 => s.all fun s1 => s.all fun s2 => s.all fun s3 => f s0 s1 s2 s3

private theorem list_all_pm1 {p : ℤ → Bool}
    (h : ([1, -1] : List ℤ).all p = true) :
    ∀ x : ℤ, x = 1 ∨ x = -1 → p x = true := by
  have hp := List.all_eq_true.mp h
  rintro x (rfl | rfl)
  · exact hp 1 (by decide)
  · exact hp (-1) (by decide)

theorem allSigns4_sound {f : ℤ → ℤ → ℤ → ℤ → Bool} (h : allSigns4 f = true) :
    ∀ s0 s1 s2 s3 : ℤ,
      (s0 = 1 ∨ s0 = -1) → (s1 = 1 ∨ s1 = -1) →
      (s2 = 1 ∨ s2 = -1) → (s3 = 1 ∨ s3 = -1) →
      f s0 s1 s2 s3 = true := by
  intro s0 s1 s2 s3 hs0 hs1 hs2 hs3
  have h0 := list_all_pm1 h s0 hs0
  have h1 := list_all_pm1 h0 s1 hs1
  have h2 := list_all_pm1 h1 s2 hs2
  exact list_all_pm1 h2 s3 hs3

def reachesPred {α : Type} (step : α → α) (P : α → Bool) (x : α) : ℕ → Bool
  | 0 => P x
  | k + 1 => P x || reachesPred step P (step x) k

theorem reachesPred_sound {α : Type} (step : α → α) (P : α → Bool) (k : ℕ) (x : α)
    (h : reachesPred step P x k = true) : ∃ j : ℕ, P ((step^[j]) x) = true := by
  induction k generalizing x with
  | zero => exact ⟨0, h⟩
  | succ m ih =>
    dsimp [reachesPred] at h
    rcases Bool.or_eq_true_iff.mp h with hp | hrec
    · exact ⟨0, hp⟩
    · obtain ⟨j, hj⟩ := ih (step x) hrec
      exact ⟨j + 1, by simpa [Function.iterate_succ_apply] using hj⟩

theorem orbit_reaches_of_norm_drop {α : Type} (step : α → α) (nf : α → ℤ)
    (P : α → Prop) (hnn : ∀ x, 0 ≤ nf x)
    (hdrop : ∀ x, 1 < nf x → nf (step x) < nf x)
    (hbase : ∀ x, nf x ≤ 1 → ∃ k : ℕ, P ((step^[k]) x)) :
    ∀ x : α, ∃ k : ℕ, P ((step^[k]) x) := by
  suffices h : ∀ n : ℕ, ∀ x : α, nf x = (n : ℤ) → ∃ k : ℕ, P ((step^[k]) x) by
    intro x
    exact h (nf x).toNat x (Int.toNat_of_nonneg (hnn x)).symm
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx
    by_cases hle : nf x ≤ 1
    · exact hbase x hle
    · have hlt := hdrop x (by omega)
      have hnn1 := hnn (step x)
      have hltNat : (nf (step x)).toNat < n := by omega
      obtain ⟨k, hk⟩ := ih (nf (step x)).toNat hltNat (step x)
        (Int.toNat_of_nonneg hnn1).symm
      exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩

theorem orbit_reaches_zero_of_norm_drop {α : Type} (step : α → α) (nf : α → ℤ)
    (z0 : α) (hnn : ∀ x, 0 ≤ nf x) (hz : ∀ x, nf x = 0 → x = z0)
    (hdrop : ∀ x, 0 < nf x → nf (step x) < nf x) :
    ∀ x : α, ∃ k : ℕ, (step^[k]) x = z0 := by
  suffices h : ∀ n : ℕ, ∀ x : α, nf x = (n : ℤ) → ∃ k : ℕ, (step^[k]) x = z0 by
    intro x
    exact h (nf x).toNat x (Int.toNat_of_nonneg (hnn x)).symm
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx
    by_cases hz0 : nf x = 0
    · exact ⟨0, hz x hz0⟩
    · have hlt := hdrop x (by have := hnn x; omega)
      have hnn1 := hnn (step x)
      have hltNat : (nf (step x)).toNat < n := by omega
      obtain ⟨k, hk⟩ := ih (nf (step x)).toNat hltNat (step x)
        (Int.toNat_of_nonneg hnn1).symm
      exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩

end FiniteOctHelpers

-- ============================================================================
-- §1. Doubled E₈ Integral Octonions `OctInt`, Norm Multiplicativity, & Moufang
-- ============================================================================

section OctonionE8Lattice

/-- Integral Coxeter / `E_8` octonion `x : 𝕆_ℤ` in an explicit `ℤ^8` basis with zero
side-condition invariant (`1 = ⟨1, 0, 0, 0, 0, 0, 0, 0⟩`). -/
@[ext]
structure OctInt where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
  deriving DecidableEq, Repr

/-- Orthogonal Cayley–Dickson doubled coordinates `d_i = 2 x_i` (`x ∈ 𝕆_ℤ`). -/
@[ext]
structure OctDoubled where
  d0 : ℤ
  d1 : ℤ
  d2 : ℤ
  d3 : ℤ
  d4 : ℤ
  d5 : ℤ
  d6 : ℤ
  d7 : ℤ
  deriving DecidableEq, Repr

@[ext]
private structure Quat4 where
  q0 : ℤ
  q1 : ℤ
  q2 : ℤ
  q3 : ℤ

private def qMul (a b : Quat4) : Quat4 :=
  ⟨a.q0 * b.q0 - a.q1 * b.q1 - a.q2 * b.q2 - a.q3 * b.q3,
   a.q0 * b.q1 + a.q1 * b.q0 + a.q2 * b.q3 - a.q3 * b.q2,
   a.q0 * b.q2 - a.q1 * b.q3 + a.q2 * b.q0 + a.q3 * b.q1,
   a.q0 * b.q3 + a.q1 * b.q2 - a.q2 * b.q1 + a.q3 * b.q0⟩

private def qConj (a : Quat4) : Quat4 := ⟨a.q0, -a.q1, -a.q2, -a.q3⟩
private def qAdd (a b : Quat4) : Quat4 := ⟨a.q0 + b.q0, a.q1 + b.q1, a.q2 + b.q2, a.q3 + b.q3⟩
private def qSub (a b : Quat4) : Quat4 := ⟨a.q0 - b.q0, a.q1 - b.q1, a.q2 - b.q2, a.q3 - b.q3⟩

def toDoubled (x : OctInt) : OctDoubled :=
  ⟨2 * x.c0 + x.c4 + x.c5 + x.c6,
   2 * x.c1 + x.c4 + x.c5,
   2 * x.c2 + x.c4 + x.c6,
   x.c4,
   2 * x.c3 + x.c5 + x.c6 + x.c7,
   x.c5 + x.c7,
   x.c7,
   x.c6 + x.c7⟩

def fromDoubled (d : OctDoubled) : OctInt :=
  let c4 := d.d3
  let c7 := d.d6
  let c5 := d.d5 - d.d6
  let c6 := d.d7 - d.d6
  ⟨(d.d0 - c4 - c5 - c6) / 2,
   (d.d1 - c4 - c5) / 2,
   (d.d2 - c4 - c6) / 2,
   (d.d4 - c5 - c6 - c7) / 2,
   c4, c5, c6, c7⟩

theorem toDoubled_inj {x y : OctInt} (h : toDoubled x = toDoubled y) : x = y := by
  rcases x with ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩
  rcases y with ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩
  dsimp [toDoubled] at h
  have h0 := congrArg OctDoubled.d0 h
  have h1 := congrArg OctDoubled.d1 h
  have h2 := congrArg OctDoubled.d2 h
  have h3 := congrArg OctDoubled.d3 h
  have h4 := congrArg OctDoubled.d4 h
  have h5 := congrArg OctDoubled.d5 h
  have h6 := congrArg OctDoubled.d6 h
  have h7 := congrArg OctDoubled.d7 h
  dsimp only at h0 h1 h2 h3 h4 h5 h6 h7
  ext <;> dsimp only <;> omega

theorem fromDoubled_toDoubled (x : OctInt) : fromDoubled (toDoubled x) = x := by
  rcases x with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
  dsimp [fromDoubled, toDoubled]
  ext <;> dsimp only <;> omega

private def fanoMul (x y : OctDoubled) : OctDoubled :=
  let a : Quat4 := ⟨x.d0, x.d1, x.d2, x.d3⟩
  let b : Quat4 := ⟨x.d4, x.d5, x.d6, x.d7⟩
  let c : Quat4 := ⟨y.d0, y.d1, y.d2, y.d3⟩
  let d : Quat4 := ⟨y.d4, y.d5, y.d6, y.d7⟩
  let p0 := qSub (qMul a c) (qMul (qConj d) b)
  let p1 := qAdd (qMul d a) (qMul b (qConj c))
  ⟨p0.q0, p0.q1, p0.q2, p0.q3, p1.q0, p1.q1, p1.q2, p1.q3⟩

private def fanoNorm (x : OctDoubled) : ℤ :=
  x.d0 ^ 2 + x.d1 ^ 2 + x.d2 ^ 2 + x.d3 ^ 2 +
    x.d4 ^ 2 + x.d5 ^ 2 + x.d6 ^ 2 + x.d7 ^ 2

private def scaleD (k : ℤ) (x : OctDoubled) : OctDoubled :=
  ⟨k * x.d0, k * x.d1, k * x.d2, k * x.d3, k * x.d4, k * x.d5, k * x.d6, k * x.d7⟩

private theorem fanoNorm_scale (k : ℤ) (x : OctDoubled) :
    fanoNorm (scaleD k x) = k ^ 2 * fanoNorm x := by
  dsimp [fanoNorm, scaleD]; ring

private theorem fanoNorm_mul (x y : OctDoubled) :
    fanoNorm (fanoMul x y) = fanoNorm x * fanoNorm y := by
  dsimp [fanoNorm, fanoMul, qSub, qAdd, qConj, qMul]; ring

private theorem fano_left_alt (x y : OctDoubled) :
    fanoMul (fanoMul x x) y = fanoMul x (fanoMul x y) := by
  ext <;> dsimp [fanoMul, qSub, qAdd, qConj, qMul] <;> ring

private theorem fano_right_alt (x y : OctDoubled) :
    fanoMul (fanoMul y x) x = fanoMul y (fanoMul x x) := by
  ext <;> dsimp [fanoMul, qSub, qAdd, qConj, qMul] <;> ring

private theorem fano_middle_moufang (x y : OctDoubled) :
    fanoMul (fanoMul x y) x = fanoMul x (fanoMul y x) := by
  ext <;> dsimp [fanoMul, qSub, qAdd, qConj, qMul] <;> ring

private def fAdd (x y : OctDoubled) : OctDoubled :=
  ⟨x.d0 + y.d0, x.d1 + y.d1, x.d2 + y.d2, x.d3 + y.d3,
   x.d4 + y.d4, x.d5 + y.d5, x.d6 + y.d6, x.d7 + y.d7⟩

private def fSub (x y : OctDoubled) : OctDoubled :=
  ⟨x.d0 - y.d0, x.d1 - y.d1, x.d2 - y.d2, x.d3 - y.d3,
   x.d4 - y.d4, x.d5 - y.d5, x.d6 - y.d6, x.d7 - y.d7⟩

private def fZero : OctDoubled := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

private def fConj (x : OctDoubled) : OctDoubled :=
  ⟨x.d0, -x.d1, -x.d2, -x.d3, -x.d4, -x.d5, -x.d6, -x.d7⟩

private def fAssoc (x y z : OctDoubled) : OctDoubled :=
  fSub (fanoMul (fanoMul x y) z) (fanoMul x (fanoMul y z))

private theorem fAdd_mul (x y z : OctDoubled) :
    fanoMul (fAdd x y) z = fAdd (fanoMul x z) (fanoMul y z) := by
  ext <;> dsimp [fanoMul, fAdd, qSub, qAdd, qConj, qMul] <;> ring

private theorem fMul_add (x y z : OctDoubled) :
    fanoMul x (fAdd y z) = fAdd (fanoMul x y) (fanoMul x z) := by
  ext <;> dsimp [fanoMul, fAdd, qSub, qAdd, qConj, qMul] <;> ring

private theorem fSub_mul (x y z : OctDoubled) :
    fanoMul (fSub x y) z = fSub (fanoMul x z) (fanoMul y z) := by
  ext <;> dsimp [fanoMul, fSub, qSub, qAdd, qConj, qMul] <;> ring

private theorem fMul_sub (x y z : OctDoubled) :
    fanoMul x (fSub y z) = fSub (fanoMul x y) (fanoMul x z) := by
  ext <;> dsimp [fanoMul, fSub, qSub, qAdd, qConj, qMul] <;> ring

private theorem fMul_zero (x : OctDoubled) : fanoMul x fZero = fZero := by
  ext <;> dsimp [fanoMul, fZero, qSub, qAdd, qConj, qMul] <;> ring

private theorem fZero_mul (x : OctDoubled) : fanoMul fZero x = fZero := by
  ext <;> dsimp [fanoMul, fZero, qSub, qAdd, qConj, qMul] <;> ring

private theorem fConj_conj (x : OctDoubled) : fConj (fConj x) = x := by
  ext <;> dsimp [fConj] <;> ring

private theorem fConj_mul (x y : OctDoubled) :
    fConj (fanoMul x y) = fanoMul (fConj y) (fConj x) := by
  ext <;> dsimp [fanoMul, fConj, qSub, qAdd, qConj, qMul] <;> ring

private theorem fAssoc_self_left (x y : OctDoubled) : fAssoc x x y = fZero := by
  dsimp [fAssoc, fZero]; rw [fano_left_alt]; ext <;> dsimp [fSub] <;> omega

private theorem fAssoc_self_right (x y : OctDoubled) : fAssoc y x x = fZero := by
  dsimp [fAssoc, fZero]; rw [fano_right_alt]; ext <;> dsimp [fSub] <;> omega

private theorem fAssoc_self_mid (x y : OctDoubled) : fAssoc x y x = fZero := by
  dsimp [fAssoc, fZero]; rw [fano_middle_moufang]; ext <;> dsimp [fSub] <;> omega

private theorem fAssoc_alt12_aux {u v a1 b1 a2 b2 : OctDoubled}
    (h : fAdd (fAdd u b1) (fAdd a1 v) = fAdd (fAdd u b2) (fAdd a2 v)) :
    fAdd (fSub a1 a2) (fSub b1 b2) = fZero := by
  ext <;> dsimp [fAdd, fSub, fZero] at h ⊢ <;> [
    have := congrArg OctDoubled.d0 h; have := congrArg OctDoubled.d1 h;
    have := congrArg OctDoubled.d2 h; have := congrArg OctDoubled.d3 h;
    have := congrArg OctDoubled.d4 h; have := congrArg OctDoubled.d5 h;
    have := congrArg OctDoubled.d6 h; have := congrArg OctDoubled.d7 h] <;>
    dsimp only at * <;> omega

private theorem fAssoc_alt12 (x y z : OctDoubled) : fAdd (fAssoc x y z) (fAssoc y x z) = fZero := by
  have h := fano_left_alt (fAdd x y) z
  simp only [fAdd_mul, fMul_add] at h
  rw [fano_left_alt x z, fano_left_alt y z] at h
  dsimp [fAssoc]
  generalize fanoMul x (fanoMul x z) = u at h
  generalize fanoMul y (fanoMul y z) = v at h
  generalize fanoMul (fanoMul x y) z = a1 at h ⊢
  generalize fanoMul (fanoMul y x) z = b1 at h ⊢
  generalize fanoMul x (fanoMul y z) = a2 at h ⊢
  generalize fanoMul y (fanoMul x z) = b2 at h ⊢
  exact fAssoc_alt12_aux (u := u) (v := v) (a1 := a1) (b1 := b1) (a2 := a2) (b2 := b2) h

private theorem fTeichmuller (a b c d : OctDoubled) :
    fSub (fAdd (fSub (fAssoc (fanoMul a b) c d) (fAssoc a (fanoMul b c) d)) (fAssoc a b (fanoMul c d)))
      (fAdd (fanoMul a (fAssoc b c d)) (fanoMul (fAssoc a b c) d)) = fZero := by
  dsimp [fAssoc]
  simp only [fSub_mul, fMul_sub]
  generalize fanoMul (fanoMul (fanoMul a b) c) d = x1
  generalize fanoMul (fanoMul a b) (fanoMul c d) = x2
  generalize fanoMul (fanoMul a (fanoMul b c)) d = x3
  generalize fanoMul a (fanoMul (fanoMul b c) d) = x4
  generalize fanoMul a (fanoMul b (fanoMul c d)) = x5
  ext <;> dsimp [fSub, fAdd, fZero] <;> omega

private theorem moufang_coord_elim {a1 a2 a3 b1 c1 c2 c2p c3 a1p b1p : ℤ}
    (ht1 : a1 - a2 + a3 - (b1 + 0) = 0)
    (ht2 : c1 - c2 + c3 - (0 + 0) = 0)
    (ht3 : c2p - a1p + 0 - (b1p + 0) = 0)
    (hs1 : a2 + c1 = 0) (hs2 : a1 + a1p = 0) (hs3 : c2p + c2 = 0)
    (hs4 : a3 + c3 = 0) (hs5 : b1 + b1p = 0) : a1 + a3 = 0 := by omega

private theorem moufang_abs_elim {a1 a2 a3 b1 c1 c2 c2p c3 a1p b1p : OctDoubled}
    (ht1 : fSub (fAdd (fSub a1 a2) a3) (fAdd b1 fZero) = fZero)
    (ht2 : fSub (fAdd (fSub c1 c2) c3) (fAdd fZero fZero) = fZero)
    (ht3 : fSub (fAdd (fSub c2p a1p) fZero) (fAdd b1p fZero) = fZero)
    (hs1 : fAdd a2 c1 = fZero) (hs2 : fAdd a1 a1p = fZero) (hs3 : fAdd c2p c2 = fZero)
    (hs4 : fAdd a3 c3 = fZero) (hs5 : fAdd b1p b1 = fZero) : fAdd a1 a3 = fZero := by
  ext
  · exact moufang_coord_elim (congrArg OctDoubled.d0 ht1) (congrArg OctDoubled.d0 ht2)
      (congrArg OctDoubled.d0 ht3) (congrArg OctDoubled.d0 hs1) (congrArg OctDoubled.d0 hs2)
      (congrArg OctDoubled.d0 hs3) (congrArg OctDoubled.d0 hs4) (by have := congrArg OctDoubled.d0 hs5; dsimp [fAdd, fZero] at this ⊢; omega)
  · exact moufang_coord_elim (congrArg OctDoubled.d1 ht1) (congrArg OctDoubled.d1 ht2)
      (congrArg OctDoubled.d1 ht3) (congrArg OctDoubled.d1 hs1) (congrArg OctDoubled.d1 hs2)
      (congrArg OctDoubled.d1 hs3) (congrArg OctDoubled.d1 hs4) (by have := congrArg OctDoubled.d1 hs5; dsimp [fAdd, fZero] at this ⊢; omega)
  · exact moufang_coord_elim (congrArg OctDoubled.d2 ht1) (congrArg OctDoubled.d2 ht2)
      (congrArg OctDoubled.d2 ht3) (congrArg OctDoubled.d2 hs1) (congrArg OctDoubled.d2 hs2)
      (congrArg OctDoubled.d2 hs3) (congrArg OctDoubled.d2 hs4) (by have := congrArg OctDoubled.d2 hs5; dsimp [fAdd, fZero] at this ⊢; omega)
  · exact moufang_coord_elim (congrArg OctDoubled.d3 ht1) (congrArg OctDoubled.d3 ht2)
      (congrArg OctDoubled.d3 ht3) (congrArg OctDoubled.d3 hs1) (congrArg OctDoubled.d3 hs2)
      (congrArg OctDoubled.d3 hs3) (congrArg OctDoubled.d3 hs4) (by have := congrArg OctDoubled.d3 hs5; dsimp [fAdd, fZero] at this ⊢; omega)
  · exact moufang_coord_elim (congrArg OctDoubled.d4 ht1) (congrArg OctDoubled.d4 ht2)
      (congrArg OctDoubled.d4 ht3) (congrArg OctDoubled.d4 hs1) (congrArg OctDoubled.d4 hs2)
      (congrArg OctDoubled.d4 hs3) (congrArg OctDoubled.d4 hs4) (by have := congrArg OctDoubled.d4 hs5; dsimp [fAdd, fZero] at this ⊢; omega)
  · exact moufang_coord_elim (congrArg OctDoubled.d5 ht1) (congrArg OctDoubled.d5 ht2)
      (congrArg OctDoubled.d5 ht3) (congrArg OctDoubled.d5 hs1) (congrArg OctDoubled.d5 hs2)
      (congrArg OctDoubled.d5 hs3) (congrArg OctDoubled.d5 hs4) (by have := congrArg OctDoubled.d5 hs5; dsimp [fAdd, fZero] at this ⊢; omega)
  · exact moufang_coord_elim (congrArg OctDoubled.d6 ht1) (congrArg OctDoubled.d6 ht2)
      (congrArg OctDoubled.d6 ht3) (congrArg OctDoubled.d6 hs1) (congrArg OctDoubled.d6 hs2)
      (congrArg OctDoubled.d6 hs3) (congrArg OctDoubled.d6 hs4) (by have := congrArg OctDoubled.d6 hs5; dsimp [fAdd, fZero] at this ⊢; omega)
  · exact moufang_coord_elim (congrArg OctDoubled.d7 ht1) (congrArg OctDoubled.d7 ht2)
      (congrArg OctDoubled.d7 ht3) (congrArg OctDoubled.d7 hs1) (congrArg OctDoubled.d7 hs2)
      (congrArg OctDoubled.d7 hs3) (congrArg OctDoubled.d7 hs4) (by have := congrArg OctDoubled.d7 hs5; dsimp [fAdd, fZero] at this ⊢; omega)

private theorem eq_of_add_sub_zero {p1 p2 p3 : OctDoubled}
    (h : fAdd (fSub p1 p2) (fSub p2 p3) = fZero) : p3 = p1 := by
  ext <;> dsimp [fAdd, fSub, fZero] at h ⊢ <;> [
    have := congrArg OctDoubled.d0 h; have := congrArg OctDoubled.d1 h;
    have := congrArg OctDoubled.d2 h; have := congrArg OctDoubled.d3 h;
    have := congrArg OctDoubled.d4 h; have := congrArg OctDoubled.d5 h;
    have := congrArg OctDoubled.d6 h; have := congrArg OctDoubled.d7 h] <;>
    dsimp only at * <;> omega

private theorem fano_left_moufang (x y z : OctDoubled) :
    fanoMul x (fanoMul y (fanoMul x z)) = fanoMul (fanoMul (fanoMul x y) x) z := by
  have t1 := fTeichmuller x y x z
  have t2 := fTeichmuller y x x z
  have t3 := fTeichmuller x x y z
  rw [fAssoc_self_mid, fZero_mul] at t1
  rw [fAssoc_self_left, fMul_zero, fAssoc_self_right, fZero_mul] at t2
  rw [fAssoc_self_left, fAssoc_self_left, fZero_mul] at t3
  have s5 := congrArg (fanoMul x) (fAssoc_alt12 x y z)
  rw [fMul_add, fMul_zero] at s5
  have hz := moufang_abs_elim t1 t2 t3 (fAssoc_alt12 x (fanoMul y x) z)
    (fAssoc_alt12 (fanoMul x y) x z) (fAssoc_alt12 (fanoMul x x) y z)
    (fAssoc_alt12 x y (fanoMul x z)) s5
  dsimp [fAssoc] at hz
  exact eq_of_add_sub_zero hz

private theorem fano_right_moufang (x y z : OctDoubled) :
    fanoMul (fanoMul (fanoMul x y) z) y = fanoMul x (fanoMul y (fanoMul z y)) := by
  have hc := fano_left_moufang (fConj y) (fConj z) (fConj x)
  have heq : fConj (fanoMul (fanoMul (fanoMul x y) z) y) =
      fConj (fanoMul x (fanoMul y (fanoMul z y))) := by
    simp only [fConj_mul]
    exact hc
  rw [← fConj_conj (fanoMul (fanoMul (fanoMul x y) z) y), heq, fConj_conj]

def octZero : OctInt := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def octOne : OctInt := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
def octTwo : OctInt := ⟨2, 0, 0, 0, 0, 0, 0, 0⟩
def octThree : OctInt := ⟨3, 0, 0, 0, 0, 0, 0, 0⟩
def octE1 : OctInt := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
def octE2 : OctInt := ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
def octE3 : OctInt := ⟨-1, -1, -1, 0, 2, 0, 0, 0⟩
def octE4 : OctInt := ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
def octE5 : OctInt := ⟨-1, -1, 0, -1, 0, 2, 0, 0⟩
def octE6 : OctInt := ⟨2, 1, 1, 1, 0, -2, -2, 2⟩
def octE7 : OctInt := ⟨-1, 0, -1, -1, 0, 0, 2, 0⟩
def octW : OctInt := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
def octH : OctInt := ⟨0, 0, 0, 0, 0, 1, 0, 0⟩
def octUAssoc : OctInt := ⟨-2, -1, -1, -1, 1, 1, 2, -1⟩
def octPi2 : OctInt := ⟨1, 1, 0, 0, 0, 0, 0, 0⟩
def octPi2Conj : OctInt := ⟨1, -1, 0, 0, 0, 0, 0, 0⟩
def octPi3 : OctInt := ⟨1, -1, 1, 0, 0, 0, 0, 0⟩
def octPi3Conj : OctInt := ⟨1, 1, -1, 0, 0, 0, 0, 0⟩

def octAdd (x y : OctInt) : OctInt :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3,
   x.c4 + y.c4, x.c5 + y.c5, x.c6 + y.c6, x.c7 + y.c7⟩

def octNeg (x : OctInt) : OctInt :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5, -x.c6, -x.c7⟩

def octSub (x y : OctInt) : OctInt :=
  ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3,
   x.c4 - y.c4, x.c5 - y.c5, x.c6 - y.c6, x.c7 - y.c7⟩

def octScale (k : ℤ) (x : OctInt) : OctInt :=
  ⟨k * x.c0, k * x.c1, k * x.c2, k * x.c3, k * x.c4, k * x.c5, k * x.c6, k * x.c7⟩

def octConj (x : OctInt) : OctInt :=
  ⟨x.c0 + x.c4 + x.c5 + x.c6, -x.c1, -x.c2, -x.c3, -x.c4, -x.c5, -x.c6, -x.c7⟩

def octMul (x y : OctInt) : OctInt :=
  ⟨(((((x.c0 * y.c0 + -(x.c1 * y.c1)) + (-(x.c1 * y.c2) + -(x.c1 * y.c3))) + ((-(x.c1 * y.c4) + -(x.c1 * y.c5)) + (x.c1 * y.c7 + x.c2 * y.c1))) + (((-(x.c2 * y.c2) + 2 * (x.c2 * y.c3)) + (x.c2 * y.c5 + x.c2 * y.c6)) + ((x.c2 * y.c7 + x.c3 * y.c1) + ((-2) * (x.c3 * y.c2) + (-(x.c3 * y.c3) + (-2) * (x.c3 * y.c6)))))) + ((((-(x.c3 * y.c7) + -(x.c4 * y.c2)) + (-(x.c4 * y.c4) + -(x.c4 * y.c5))) + ((-(x.c5 * y.c2) + -(x.c5 * y.c3)) + (-(x.c5 * y.c5) + -(x.c5 * y.c6)))) + ((((-2) * (x.c6 * y.c2) + x.c6 * y.c3) + (-(x.c6 * y.c4) + -(x.c6 * y.c6))) + ((-(x.c7 * y.c1) + -(x.c7 * y.c2)) + (-(x.c7 * y.c5) + (-(x.c7 * y.c6) + -(x.c7 * y.c7))))))),
   ((((x.c0 * y.c1 + (x.c1 * y.c0 + -(x.c1 * y.c2))) + (-(x.c1 * y.c3) + (x.c2 * y.c1 + x.c2 * y.c3))) + ((x.c2 * y.c4 + (x.c2 * y.c5 + x.c2 * y.c6)) + ((x.c2 * y.c7 + x.c3 * y.c1) + (-(x.c3 * y.c2) + x.c3 * y.c5)))) + (((-(x.c3 * y.c6) + (x.c4 * y.c1 + -(x.c4 * y.c2))) + ((x.c5 * y.c1 + -(x.c5 * y.c2)) + (-(x.c5 * y.c3) + -(x.c5 * y.c6)))) + ((x.c6 * y.c1 + (-(x.c6 * y.c2) + x.c6 * y.c3)) + ((x.c6 * y.c5 + x.c6 * y.c7) + (-(x.c7 * y.c2) + -(x.c7 * y.c6)))))),
   ((((x.c0 * y.c2 + -(x.c1 * y.c2)) + (-(x.c1 * y.c4) + x.c1 * y.c7)) + ((x.c2 * y.c0 + x.c2 * y.c1) + (x.c2 * y.c3 + x.c2 * y.c4))) + (((x.c2 * y.c5 + x.c2 * y.c6) + (-(x.c3 * y.c2) + -(x.c3 * y.c6))) + ((x.c4 * y.c1 + x.c5 * y.c7) + (x.c6 * y.c3 + (-(x.c7 * y.c1) + -(x.c7 * y.c5)))))),
   ((((x.c0 * y.c3 + -(x.c1 * y.c3)) + (-(x.c1 * y.c5) + x.c2 * y.c3)) + ((x.c2 * y.c6 + x.c3 * y.c0) + (x.c3 * y.c1 + -(x.c3 * y.c2)))) + (((x.c3 * y.c4 + x.c3 * y.c5) + (-(x.c4 * y.c5) + -(x.c4 * y.c7))) + ((x.c5 * y.c1 + x.c5 * y.c4) + (-(x.c6 * y.c2) + (x.c6 * y.c3 + x.c7 * y.c4))))),
   ((((x.c0 * y.c4 + 2 * (x.c1 * y.c2)) + (x.c1 * y.c4 + (x.c1 * y.c6 + (-2) * (x.c2 * y.c1)))) + ((-(x.c2 * y.c4) + -(x.c2 * y.c5)) + (x.c3 * y.c6 + (x.c3 * y.c7 + x.c4 * y.c0)))) + (((-(x.c4 * y.c1) + x.c4 * y.c2) + (x.c4 * y.c4 + (x.c4 * y.c6 + x.c5 * y.c2))) + ((x.c5 * y.c4 + (x.c5 * y.c6 + -(x.c6 * y.c1))) + (-(x.c6 * y.c3) + (-(x.c6 * y.c5) + -(x.c7 * y.c3)))))),
   ((((x.c0 * y.c5 + (2 * (x.c1 * y.c3) + x.c1 * y.c5)) + ((-2) * (x.c2 * y.c3) + (-(x.c2 * y.c5) + (-2) * (x.c2 * y.c6)))) + (((-2) * (x.c2 * y.c7) + ((-2) * (x.c3 * y.c1) + 2 * (x.c3 * y.c2))) + (-(x.c3 * y.c5) + (x.c3 * y.c6 + x.c4 * y.c5)))) + (((-(x.c4 * y.c6) + (x.c5 * y.c0 + -(x.c5 * y.c1))) + (x.c5 * y.c2 + (x.c5 * y.c3 + x.c5 * y.c5))) + ((x.c5 * y.c6 + (2 * (x.c6 * y.c2) + -(x.c6 * y.c3))) + ((x.c6 * y.c4 + -(x.c6 * y.c7)) + (2 * (x.c7 * y.c2) + x.c7 * y.c6))))),
   ((((x.c0 * y.c6 + -(x.c1 * y.c6)) + ((-2) * (x.c1 * y.c7) + (-2) * (x.c2 * y.c3))) + ((-(x.c2 * y.c6) + 2 * (x.c3 * y.c2)) + (x.c3 * y.c6 + (x.c4 * y.c5 + -(x.c5 * y.c4))))) + (((-(x.c5 * y.c7) + x.c6 * y.c0) + (x.c6 * y.c1 + (x.c6 * y.c2 + -(x.c6 * y.c3)))) + ((x.c6 * y.c4 + x.c6 * y.c5) + (x.c6 * y.c6 + (2 * (x.c7 * y.c1) + x.c7 * y.c5))))),
   ((((x.c0 * y.c7 + x.c1 * y.c6) + (x.c1 * y.c7 + (2 * (x.c2 * y.c3) + x.c2 * y.c5))) + ((x.c2 * y.c6 + (x.c2 * y.c7 + (-2) * (x.c3 * y.c2))) + (-(x.c3 * y.c4) + (-(x.c3 * y.c6) + x.c4 * y.c3)))) + (((x.c4 * y.c6 + (x.c4 * y.c7 + -(x.c5 * y.c2))) + (x.c5 * y.c7 + (-(x.c6 * y.c1) + -(x.c6 * y.c2)))) + ((x.c6 * y.c3 + (-(x.c6 * y.c4) + x.c6 * y.c7)) + (x.c7 * y.c0 + (-(x.c7 * y.c1) + -(x.c7 * y.c2))))))⟩

def octPow (x : OctInt) : ℕ → OctInt
  | 0 => octOne
  | k + 1 => octMul x (octPow x k)

def octNorm (x : OctInt) : ℤ :=
  x.c0 ^ 2 + x.c0 * x.c4 + x.c0 * x.c5 + x.c0 * x.c6 + x.c1 ^ 2 + x.c1 * x.c4 +
    x.c1 * x.c5 + x.c2 ^ 2 + x.c2 * x.c4 + x.c2 * x.c6 + x.c3 ^ 2 + x.c3 * x.c5 +
    x.c3 * x.c6 + x.c3 * x.c7 + x.c4 ^ 2 + x.c4 * x.c5 + x.c4 * x.c6 + x.c5 ^ 2 +
    x.c5 * x.c6 + x.c5 * x.c7 + x.c6 ^ 2 + x.c6 * x.c7 + x.c7 ^ 2

def octDoubledDot (x y : OctInt) : ℤ :=
  let a := toDoubled x
  let b := toDoubled y
  a.d0 * b.d0 + a.d1 * b.d1 + a.d2 * b.d2 + a.d3 * b.d3 +
    a.d4 * b.d4 + a.d5 * b.d5 + a.d6 * b.d6 + a.d7 * b.d7

def octDvdR (d x : OctInt) : Prop := ∃ q : OctInt, octMul q d = x
def octDvdL (d x : OctInt) : Prop := ∃ q : OctInt, octMul d q = x

private theorem four_mul_octNorm (x : OctInt) : 4 * octNorm x = fanoNorm (toDoubled x) := by
  dsimp [octNorm, fanoNorm, toDoubled]; ring

private theorem two_mul_toDoubled_mul (x y : OctInt) :
    scaleD 2 (toDoubled (octMul x y)) = fanoMul (toDoubled x) (toDoubled y) := by
  ext <;> dsimp [scaleD, toDoubled, octMul, fanoMul, qSub, qAdd, qConj, qMul] <;> ring

private theorem scaleD_fanoMul_left (k : ℤ) (a b : OctDoubled) :
    fanoMul (scaleD k a) b = scaleD k (fanoMul a b) := by
  ext <;> dsimp [fanoMul, scaleD, qSub, qAdd, qConj, qMul] <;> ring

private theorem scaleD_fanoMul_right (k : ℤ) (a b : OctDoubled) :
    fanoMul a (scaleD k b) = scaleD k (fanoMul a b) := by
  ext <;> dsimp [fanoMul, scaleD, qSub, qAdd, qConj, qMul] <;> ring

private theorem toDoubled_scale_cancel {k : ℤ} (hk : k ≠ 0) {a b : OctDoubled}
    (h : scaleD k a = scaleD k b) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  dsimp [scaleD] at h
  have h0 : k * a0 = k * b0 := congrArg OctDoubled.d0 h
  have h1 : k * a1 = k * b1 := congrArg OctDoubled.d1 h
  have h2 : k * a2 = k * b2 := congrArg OctDoubled.d2 h
  have h3 : k * a3 = k * b3 := congrArg OctDoubled.d3 h
  have h4 : k * a4 = k * b4 := congrArg OctDoubled.d4 h
  have h5 : k * a5 = k * b5 := congrArg OctDoubled.d5 h
  have h6 : k * a6 = k * b6 := congrArg OctDoubled.d6 h
  have h7 : k * a7 = k * b7 := congrArg OctDoubled.d7 h
  ext <;> dsimp only <;> [
    exact mul_left_cancel₀ hk h0; exact mul_left_cancel₀ hk h1;
    exact mul_left_cancel₀ hk h2; exact mul_left_cancel₀ hk h3;
    exact mul_left_cancel₀ hk h4; exact mul_left_cancel₀ hk h5;
    exact mul_left_cancel₀ hk h6; exact mul_left_cancel₀ hk h7]

theorem octAdd_zero (x : OctInt) : octAdd x octZero = x := by
  ext <;> dsimp [octAdd, octZero] <;> ring

theorem octZero_add (x : OctInt) : octAdd octZero x = x := by
  ext <;> dsimp [octAdd, octZero] <;> ring

theorem octAdd_comm (x y : OctInt) : octAdd x y = octAdd y x := by
  ext <;> dsimp [octAdd] <;> ring

theorem octAdd_assoc (x y z : OctInt) : octAdd (octAdd x y) z = octAdd x (octAdd y z) := by
  ext <;> dsimp [octAdd] <;> ring

theorem octSub_self (x : OctInt) : octSub x x = octZero := by
  ext <;> dsimp [octSub, octZero] <;> ring

theorem octAdd_sub_cancel (x y : OctInt) : octAdd (octSub x y) y = x := by
  ext <;> dsimp [octAdd, octSub] <;> ring

theorem octMul_one (x : OctInt) : octMul x octOne = x := by
  ext <;> dsimp [octMul, octOne] <;> ring

theorem octOne_mul (x : OctInt) : octMul octOne x = x := by
  ext <;> dsimp [octMul, octOne] <;> ring

theorem octMul_zero (x : OctInt) : octMul x octZero = octZero := by
  ext <;> dsimp [octMul, octZero] <;> ring

theorem octZero_mul (x : OctInt) : octMul octZero x = octZero := by
  ext <;> dsimp [octMul, octZero] <;> ring

theorem octMul_add (x y z : OctInt) :
    octMul x (octAdd y z) = octAdd (octMul x y) (octMul x z) := by
  ext <;> dsimp [octMul, octAdd] <;> ring

theorem octAdd_mul (x y z : OctInt) :
    octMul (octAdd x y) z = octAdd (octMul x z) (octMul y z) := by
  ext <;> dsimp [octMul, octAdd] <;> ring

theorem octMul_sub (x y z : OctInt) :
    octMul x (octSub y z) = octSub (octMul x y) (octMul x z) := by
  ext <;> dsimp [octMul, octSub] <;> ring

theorem octSub_mul (x y z : OctInt) :
    octMul (octSub x y) z = octSub (octMul x z) (octMul y z) := by
  ext <;> dsimp [octMul, octSub] <;> ring

theorem octScale_mul_left (k : ℤ) (x y : OctInt) :
    octMul (octScale k x) y = octScale k (octMul x y) := by
  ext <;> dsimp [octScale, octMul] <;> ring

theorem octScale_mul_right (k : ℤ) (x y : OctInt) :
    octMul x (octScale k y) = octScale k (octMul x y) := by
  ext <;> dsimp [octScale, octMul] <;> ring

theorem octNorm_mul (x y : OctInt) : octNorm (octMul x y) = octNorm x * octNorm y := by
  have h1 := four_mul_octNorm (octMul x y)
  have h2 := fanoNorm_scale 2 (toDoubled (octMul x y))
  rw [two_mul_toDoubled_mul, fanoNorm_mul, ← four_mul_octNorm x, ← four_mul_octNorm y] at h2
  linarith

theorem octNorm_pow (x : OctInt) (n : ℕ) : octNorm (octPow x n) = (octNorm x) ^ n := by
  induction n with
  | zero => dsimp [octPow]; rw [pow_zero]; decide
  | succ k ih => rw [octPow, octNorm_mul, ih, pow_succ']

theorem octNorm_nonneg (x : OctInt) : 0 ≤ octNorm x := by
  have h := four_mul_octNorm x
  have hpos : 0 ≤ fanoNorm (toDoubled x) := by dsimp [fanoNorm]; positivity
  linarith

theorem octNorm_neg (x : OctInt) : octNorm (octNeg x) = octNorm x := by
  dsimp [octNorm, octNeg]; ring

theorem octNorm_conj (x : OctInt) : octNorm (octConj x) = octNorm x := by
  dsimp [octNorm, octConj]; ring

theorem octNorm_eq_zero_iff (x : OctInt) : octNorm x = 0 ↔ x = octZero := by
  constructor
  · intro h
    have h4 := four_mul_octNorm x
    rw [h, mul_zero] at h4
    dsimp [fanoNorm] at h4
    have hsq : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : ℤ,
        a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2 + a7 ^ 2 = 0 →
        a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧ a6 = 0 ∧ a7 = 0 := by
      intro a0 a1 a2 a3 a4 a5 a6 a7 hs
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3,
          sq_nonneg a4, sq_nonneg a5, sq_nonneg a6, sq_nonneg a7]
    obtain ⟨h0, h1, h2, h3, h4d, h5, h6, h7⟩ := hsq _ _ _ _ _ _ _ _ h4.symm
    apply toDoubled_inj
    dsimp [toDoubled, octZero]
    exact OctDoubled.ext h0 h1 h2 h3 h4d h5 h6 h7
  · rintro rfl; decide

theorem octMul_left_cancel {a x y : OctInt} (ha : a ≠ octZero)
    (h : octMul a x = octMul a y) : x = y := by
  have hsub : octMul a (octSub x y) = octZero := by
    rw [octMul_sub, h, octSub_self]
  have hnorm : octNorm a * octNorm (octSub x y) = 0 := by
    rw [← octNorm_mul, hsub]; decide
  have hna : octNorm a ≠ 0 := fun hz => ha ((octNorm_eq_zero_iff a).mp hz)
  have hnz : octNorm (octSub x y) = 0 := (mul_eq_zero.mp hnorm).resolve_left hna
  have hz := (octNorm_eq_zero_iff _).mp hnz
  rcases x with ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩
  rcases y with ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩
  dsimp [octSub, octZero] at hz
  ext <;> dsimp only <;> [
    exact sub_eq_zero.mp (congrArg OctInt.c0 hz);
    exact sub_eq_zero.mp (congrArg OctInt.c1 hz);
    exact sub_eq_zero.mp (congrArg OctInt.c2 hz);
    exact sub_eq_zero.mp (congrArg OctInt.c3 hz);
    exact sub_eq_zero.mp (congrArg OctInt.c4 hz);
    exact sub_eq_zero.mp (congrArg OctInt.c5 hz);
    exact sub_eq_zero.mp (congrArg OctInt.c6 hz);
    exact sub_eq_zero.mp (congrArg OctInt.c7 hz)]

private theorem scaleD_comp (k m : ℤ) (a : OctDoubled) :
    scaleD k (scaleD m a) = scaleD (k * m) a := by
  ext <;> dsimp [scaleD] <;> ring

private theorem four_mul_toDoubled_mul_left (x y z : OctInt) :
    scaleD 4 (toDoubled (octMul (octMul x y) z)) =
      fanoMul (fanoMul (toDoubled x) (toDoubled y)) (toDoubled z) := by
  have h1 := congrArg (scaleD 2) (two_mul_toDoubled_mul (octMul x y) z)
  rw [scaleD_comp, show (2 : ℤ) * 2 = 4 by norm_num, ← scaleD_fanoMul_left,
    two_mul_toDoubled_mul] at h1
  exact h1

private theorem four_mul_toDoubled_mul_right (x y z : OctInt) :
    scaleD 4 (toDoubled (octMul x (octMul y z))) =
      fanoMul (toDoubled x) (fanoMul (toDoubled y) (toDoubled z)) := by
  have h1 := congrArg (scaleD 2) (two_mul_toDoubled_mul x (octMul y z))
  rw [scaleD_comp, show (2 : ℤ) * 2 = 4 by norm_num, ← scaleD_fanoMul_right,
    two_mul_toDoubled_mul] at h1
  exact h1

theorem octLeftAlt (x y : OctInt) :
    octMul (octMul x x) y = octMul x (octMul x y) := by
  apply toDoubled_inj
  apply toDoubled_scale_cancel (by norm_num : (4 : ℤ) ≠ 0)
  rw [four_mul_toDoubled_mul_left, four_mul_toDoubled_mul_right, fano_left_alt]

theorem octRightAlt (x y : OctInt) :
    octMul (octMul y x) x = octMul y (octMul x x) := by
  apply toDoubled_inj
  apply toDoubled_scale_cancel (by norm_num : (4 : ℤ) ≠ 0)
  rw [four_mul_toDoubled_mul_left, four_mul_toDoubled_mul_right, fano_right_alt]

theorem octMiddleMoufang (x y : OctInt) :
    octMul (octMul x y) x = octMul x (octMul y x) := by
  apply toDoubled_inj
  apply toDoubled_scale_cancel (by norm_num : (4 : ℤ) ≠ 0)
  rw [four_mul_toDoubled_mul_left, four_mul_toDoubled_mul_right, fano_middle_moufang]

theorem octLeftMoufang (x y z : OctInt) :
    octMul x (octMul y (octMul x z)) = octMul (octMul (octMul x y) x) z := by
  apply toDoubled_inj
  apply toDoubled_scale_cancel (by norm_num : (8 : ℤ) ≠ 0)
  have hL := congrArg (scaleD 2) (four_mul_toDoubled_mul_right x y (octMul x z))
  rw [scaleD_comp, show (2 : ℤ) * 4 = 8 by norm_num, ← scaleD_fanoMul_right,
    ← scaleD_fanoMul_right, two_mul_toDoubled_mul] at hL
  have hR := congrArg (scaleD 2) (four_mul_toDoubled_mul_left (octMul x y) x z)
  rw [scaleD_comp, show (2 : ℤ) * 4 = 8 by norm_num, ← scaleD_fanoMul_left,
    ← scaleD_fanoMul_left, two_mul_toDoubled_mul] at hR
  rw [hL, hR, fano_left_moufang]

theorem octRightMoufang (x y z : OctInt) :
    octMul (octMul (octMul x y) z) y = octMul x (octMul y (octMul z y)) := by
  apply toDoubled_inj
  apply toDoubled_scale_cancel (by norm_num : (8 : ℤ) ≠ 0)
  have hL := congrArg (scaleD 2) (four_mul_toDoubled_mul_left (octMul x y) z y)
  rw [scaleD_comp, show (2 : ℤ) * 4 = 8 by norm_num, ← scaleD_fanoMul_left,
    ← scaleD_fanoMul_left, two_mul_toDoubled_mul] at hL
  have hR := congrArg (scaleD 2) (four_mul_toDoubled_mul_right x y (octMul z y))
  rw [scaleD_comp, show (2 : ℤ) * 4 = 8 by norm_num, ← scaleD_fanoMul_right,
    ← scaleD_fanoMul_right, two_mul_toDoubled_mul] at hR
  rw [hL, hR, fano_right_moufang]

theorem octConj_conj (x : OctInt) : octConj (octConj x) = x := by
  ext <;> dsimp [octConj] <;> ring

theorem octConj_mul (x y : OctInt) :
    octConj (octMul x y) = octMul (octConj y) (octConj x) := by
  ext <;> dsimp [octConj, octMul] <;> ring

theorem octMul_conj_self (x : OctInt) :
    octMul x (octConj x) = octScale (octNorm x) octOne := by
  ext <;> dsimp [octMul, octConj, octScale, octNorm, octOne] <;> ring

theorem octConj_mul_self (x : OctInt) :
    octMul (octConj x) x = octScale (octNorm x) octOne := by
  ext <;> dsimp [octMul, octConj, octScale, octNorm, octOne] <;> ring

theorem octMul_assoc_conj_right (q a : OctInt) :
    octMul (octMul q a) (octConj a) = octScale (octNorm a) q := by
  have htr : octConj a = octSub (octScale (2 * a.c0 + a.c4 + a.c5 + a.c6) octOne) a := by
    ext <;> dsimp [octConj, octSub, octScale, octOne] <;> ring
  have hlin : octMul (octMul q a) (octConj a) =
      octSub (octScale (2 * a.c0 + a.c4 + a.c5 + a.c6) (octMul q a)) (octMul (octMul q a) a) := by
    rw [htr, octMul_sub, octScale_mul_right, octMul_one]
  rw [hlin, octRightAlt, ← octScale_mul_right,
    show octMul a a = octSub (octScale (2 * a.c0 + a.c4 + a.c5 + a.c6) a) (octScale (octNorm a) octOne) by
      ext <;> dsimp [octMul, octSub, octScale, octNorm, octOne] <;> ring,
    octMul_sub, octScale_mul_right, octScale_mul_right, octMul_one]
  ext <;> dsimp [octSub, octScale] <;> ring

theorem octMul_assoc_conj_left (a q : OctInt) :
    octMul (octConj a) (octMul a q) = octScale (octNorm a) q := by
  have htr : octConj a = octSub (octScale (2 * a.c0 + a.c4 + a.c5 + a.c6) octOne) a := by
    ext <;> dsimp [octConj, octSub, octScale, octOne] <;> ring
  have hlin : octMul (octConj a) (octMul a q) =
      octSub (octScale (2 * a.c0 + a.c4 + a.c5 + a.c6) (octMul a q)) (octMul a (octMul a q)) := by
    rw [htr, octSub_mul, octScale_mul_left, octOne_mul]
  rw [hlin, ← octLeftAlt,
    show octMul a a = octSub (octScale (2 * a.c0 + a.c4 + a.c5 + a.c6) a) (octScale (octNorm a) octOne) by
      ext <;> dsimp [octMul, octSub, octScale, octNorm, octOne] <;> ring,
    octSub_mul, octScale_mul_left, octScale_mul_left, octOne_mul]
  ext <;> dsimp [octSub, octScale] <;> ring

theorem octDot_sub_norm (x y : OctInt) :
    4 * octNorm (octSub x y) = 4 * octNorm x - 2 * octDoubledDot x y + 4 * octNorm y := by
  dsimp [octNorm, octSub, octDoubledDot, toDoubled]; ring

theorem octMul_non_associative :
    octMul (octMul octE1 octE2) octE4 ≠ octMul octE1 (octMul octE2 octE4) ∧
    octMul (octMul octE1 octE2) octE4 = octE7 ∧
    octMul octE1 (octMul octE2 octE4) = octNeg octE7 ∧
    octMul octE1 octE2 ≠ octMul octE2 octE1 := by
  have h12 : octMul octE1 octE2 = octE3 := by ext <;> dsimp [octMul, octE1, octE2, octE3]
  have h21 : octMul octE2 octE1 = octNeg octE3 := by ext <;> dsimp [octMul, octE1, octE2, octE3, octNeg]
  have h34 : octMul octE3 octE4 = octE7 := by ext <;> dsimp [octMul, octE3, octE4, octE7]
  have h24 : octMul octE2 octE4 = octE6 := by ext <;> dsimp [octMul, octE2, octE4, octE6]
  have h16 : octMul octE1 octE6 = octNeg octE7 := by ext <;> dsimp [octMul, octE1, octE6, octE7, octNeg]
  have hlhs : octMul (octMul octE1 octE2) octE4 = octE7 := by rw [h12, h34]
  have hrhs : octMul octE1 (octMul octE2 octE4) = octNeg octE7 := by rw [h24, h16]
  refine ⟨?_, hlhs, hrhs, ?_⟩
  · rw [hlhs, hrhs]; decide
  · rw [h12, h21]; decide

/-- Embedded Hurwitz quaternion subalgebra `ℍ_ℤ ⊂ 𝕆_ℤ` (`c3 = c5 = c6 = c7 = 0`). -/
def isQuat (x : OctInt) : Prop := x.c3 = 0 ∧ x.c5 = 0 ∧ x.c6 = 0 ∧ x.c7 = 0

theorem isQuat_one : isQuat octOne := ⟨rfl, rfl, rfl, rfl⟩
theorem isQuat_pi2 : isQuat octPi2 := ⟨rfl, rfl, rfl, rfl⟩
theorem isQuat_pi3 : isQuat octPi3 := ⟨rfl, rfl, rfl, rfl⟩

theorem isQuat_mul {x y : OctInt} (hx : isQuat x) (hy : isQuat y) :
    isQuat (octMul x y) := by
  rcases hx with ⟨hx3, hx5, hx6, hx7⟩
  rcases hy with ⟨hy3, hy5, hy6, hy7⟩
  dsimp [isQuat, octMul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hx3, hx5, hx6, hx7, hy3, hy5, hy6, hy7]

theorem isQuat_pow {x : OctInt} (hx : isQuat x) (k : ℕ) : isQuat (octPow x k) := by
  induction k with
  | zero => exact isQuat_one
  | succ j ih => exact isQuat_mul hx ih

theorem octMul_assoc_of_quat {x y z : OctInt} (hx : isQuat x) (hy : isQuat y) (hz : isQuat z) :
    octMul (octMul x y) z = octMul x (octMul y z) := by
  rcases x with ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩
  rcases y with ⟨y0, y1, y2, y3, y4, y5, y6, y7⟩
  rcases z with ⟨z0, z1, z2, z3, z4, z5, z6, z7⟩
  rcases hx with ⟨rfl, rfl, rfl, rfl⟩
  rcases hy with ⟨rfl, rfl, rfl, rfl⟩
  rcases hz with ⟨rfl, rfl, rfl, rfl⟩
  ext <;> dsimp [octMul] <;> ring

theorem octDoubledDot_quat_e6 {q : OctInt} (hq : isQuat q) :
    octDoubledDot q octE6 = 0 := by
  rcases hq with ⟨hq3, hq5, hq6, hq7⟩
  dsimp [octDoubledDot, toDoubled, octE6]
  simp [hq3, hq5, hq6, hq7]

theorem octNorm_e4_add_quat {q : OctInt} (hq : isQuat q) :
    octNorm (octAdd octE4 q) = 1 + octNorm q := by
  rcases hq with ⟨hq3, hq5, hq6, hq7⟩
  dsimp [octNorm, octAdd, octE4]
  simp [hq3, hq5, hq6, hq7]; ring

end OctonionE8Lattice

-- ============================================================================
-- §2. All `240` Kissing Units (`E_8`), `π_2` / `π_3` Factorizations, & Tower
-- ============================================================================

section OctonionUnits240AndPrimes

def axialUnits16 : List OctInt := [
  ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨1, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, -1, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 1, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, -1, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 1, 0, 0, 0, 0, 0⟩,
  ⟨1, 1, 1, 0, -2, 0, 0, 0⟩,
  ⟨-1, -1, -1, 0, 2, 0, 0, 0⟩,
  ⟨0, 0, 0, -1, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 1, 0, 0, 0, 0⟩,
  ⟨1, 1, 0, 1, 0, -2, 0, 0⟩,
  ⟨-1, -1, 0, -1, 0, 2, 0, 0⟩,
  ⟨-2, -1, -1, -1, 0, 2, 2, -2⟩,
  ⟨2, 1, 1, 1, 0, -2, -2, 2⟩,
  ⟨1, 0, 1, 1, 0, 0, -2, 0⟩,
  ⟨-1, 0, -1, -1, 0, 0, 2, 0⟩
]

def hammingSupports14 : List (ℕ × ℕ × ℕ × ℕ) := [
  (4, 5, 6, 7), (2, 3, 6, 7), (2, 3, 4, 5), (1, 3, 5, 6), (1, 3, 4, 7), (1, 2, 5, 7), (1, 2, 4, 6), (0, 3, 5, 7), (0, 3, 4, 6), (0, 2, 5, 6), (0, 2, 4, 7), (0, 1, 6, 7), (0, 1, 4, 5), (0, 1, 2, 3)
]

def signQuads16 : List (ℤ × ℤ × ℤ × ℤ) := [
  (1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1), (1, 1, -1, -1), (1, -1, 1, 1), (1, -1, 1, -1), (1, -1, -1, 1), (1, -1, -1, -1), (-1, 1, 1, 1), (-1, 1, 1, -1), (-1, 1, -1, 1), (-1, 1, -1, -1), (-1, -1, 1, 1), (-1, -1, 1, -1), (-1, -1, -1, 1), (-1, -1, -1, -1)
]

def hammingWt4Bits : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (0, 0, 0, 0, 1, 1, 1, 1),
  (0, 0, 1, 1, 0, 0, 1, 1),
  (0, 0, 1, 1, 1, 1, 0, 0),
  (0, 1, 0, 1, 0, 1, 1, 0),
  (0, 1, 0, 1, 1, 0, 0, 1),
  (0, 1, 1, 0, 0, 1, 0, 1),
  (0, 1, 1, 0, 1, 0, 1, 0),
  (1, 0, 0, 1, 0, 1, 0, 1),
  (1, 0, 0, 1, 1, 0, 1, 0),
  (1, 0, 1, 0, 0, 1, 1, 0),
  (1, 0, 1, 0, 1, 0, 0, 1),
  (1, 1, 0, 0, 0, 0, 1, 1),
  (1, 1, 0, 0, 1, 1, 0, 0),
  (1, 1, 1, 1, 0, 0, 0, 0)
]

def halfUnitDoubled (q : ℕ × ℕ × ℕ × ℕ) (s : ℤ × ℤ × ℤ × ℤ) : OctDoubled :=
  let f : ℕ → ℤ := fun k =>
    if k = q.1 then s.1 else if k = q.2.1 then s.2.1
    else if k = q.2.2.1 then s.2.2.1 else if k = q.2.2.2 then s.2.2.2 else 0
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩

/-- Complete constructive list of all `240` norm-`1` kissing units in `𝕆_ℤ` (`E_8`):
`16` axial coordinate units `(± e_i)` together with `14 × 16 = 224` Hamming `[8,4]` half-units. -/
def octUnits240 : List OctInt :=
  axialUnits16 ++ (hammingSupports14.flatMap fun q =>
    signQuads16.map fun s => fromDoubled (halfUnitDoubled q s))

private def octNzMask (u : OctInt) : ℕ :=
  let d := toDoubled u
  (if d.d0 = 0 then 0 else 1) * 128 + (if d.d1 = 0 then 0 else 1) * 64 +
    (if d.d2 = 0 then 0 else 1) * 32 + (if d.d3 = 0 then 0 else 1) * 16 +
    (if d.d4 = 0 then 0 else 1) * 8 + (if d.d5 = 0 then 0 else 1) * 4 +
    (if d.d6 = 0 then 0 else 1) * 2 + (if d.d7 = 0 then 0 else 1)

private def octNzSum (u : OctInt) : ℕ :=
  let d := toDoubled u
  (if d.d0 = 0 then 0 else 1) + (if d.d1 = 0 then 0 else 1) +
    (if d.d2 = 0 then 0 else 1) + (if d.d3 = 0 then 0 else 1) +
    (if d.d4 = 0 then 0 else 1) + (if d.d5 = 0 then 0 else 1) +
    (if d.d6 = 0 then 0 else 1) + (if d.d7 = 0 then 0 else 1)

private theorem axial_norm_nodup :
    axialUnits16.length = 16 ∧ axialUnits16.Nodup ∧
      axialUnits16.all (fun u => decide (octNorm u = 1 ∧ octNzSum u = 1)) = true := by
  refine ⟨by decide, by decide, by decide⟩

private theorem half_norm_nz_ok :
    (hammingSupports14.all fun q =>
      signQuads16.all fun s =>
        decide (octNorm (fromDoubled (halfUnitDoubled q s)) = 1 ∧
          octNzSum (fromDoubled (halfUnitDoubled q s)) = 4)) = true := by
  decide

private theorem half_row_nodup :
    (hammingSupports14.all fun q =>
      decide ((signQuads16.map fun s => fromDoubled (halfUnitDoubled q s)).Nodup)) = true := by
  decide

private theorem half_mask_pair_disj :
    (hammingSupports14.all fun a => hammingSupports14.all fun b =>
      if decide (a = b) then true else
        decide (octNzMask (fromDoubled (halfUnitDoubled a (1, 1, 1, 1))) ≠
          octNzMask (fromDoubled (halfUnitDoubled b (1, 1, 1, 1))))) = true := by decide

private theorem half_mask_inj :
    hammingSupports14.Nodup ∧
      (hammingSupports14.all fun q =>
        signQuads16.all fun s =>
          decide (octNzMask (fromDoubled (halfUnitDoubled q s)) =
            octNzMask (fromDoubled (halfUnitDoubled q (1, 1, 1, 1))))) = true := by
  refine ⟨by decide, by decide⟩

private theorem octUnits240_decide :
    octUnits240.length = 240 ∧ octUnits240.Nodup ∧
      (∀ u ∈ octUnits240, octNorm u = 1) := by
  have hlen : octUnits240.length = 240 := by
    rw [octUnits240, List.length_append, axial_norm_nodup.1, List.length_flatMap]
    have hmap : (hammingSupports14.map fun q =>
        (signQuads16.map fun s => fromDoubled (halfUnitDoubled q s)).length).sum = 224 := by
      simp only [List.length_map, show signQuads16.length = 16 by decide]
      decide
    rw [hmap]
  have hnorm : ∀ u ∈ octUnits240, octNorm u = 1 := by
    intro u hu
    rw [octUnits240, List.mem_append] at hu
    rcases hu with hax | hhm
    · exact (of_decide_eq_true (List.all_eq_true.mp axial_norm_nodup.2.2 u hax)).1
    · rw [List.mem_flatMap] at hhm
      obtain ⟨q, hq, hsm⟩ := hhm
      rw [List.mem_map] at hsm
      obtain ⟨s, hs, rfl⟩ := hsm
      have hqok := List.all_eq_true.mp half_norm_nz_ok q hq
      exact (of_decide_eq_true (List.all_eq_true.mp hqok s hs)).1
  have hnodup_hm : (hammingSupports14.flatMap fun q =>
      signQuads16.map fun s => fromDoubled (halfUnitDoubled q s)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro q hq
      exact of_decide_eq_true (List.all_eq_true.mp half_row_nodup q hq)
    · refine (List.nodup_iff_pairwise_ne.mp half_mask_inj.1).imp_of_mem ?_
      intro q1 q2 hq1 hq2 hne u hu1 hu2
      rw [List.mem_map] at hu1 hu2
      obtain ⟨s1, hs1, rfl⟩ := hu1
      obtain ⟨s2, hs2, heq⟩ := hu2
      have hm1 := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp half_mask_inj.2 q1 hq1) s1 hs1)
      have hm2 := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp half_mask_inj.2 q2 hq2) s2 hs2)
      have hmask : octNzMask (fromDoubled (halfUnitDoubled q1 (1, 1, 1, 1))) =
          octNzMask (fromDoubled (halfUnitDoubled q2 (1, 1, 1, 1))) := by
        rw [← hm1, ← hm2, heq]
      have hq12 := List.all_eq_true.mp (List.all_eq_true.mp half_mask_pair_disj q1 hq1) q2 hq2
      have hne_d : decide (q1 = q2) = false := decide_eq_false hne
      simp only [hne_d, Bool.false_eq_true, ↓reduceIte] at hq12
      exact absurd hmask (of_decide_eq_true hq12)
  refine ⟨hlen, ?_, hnorm⟩
  rw [octUnits240, List.nodup_append]
  refine ⟨axial_norm_nodup.2.1, hnodup_hm, ?_⟩
  intro u hu1 v hu2 heq
  have hn1 := (of_decide_eq_true (List.all_eq_true.mp axial_norm_nodup.2.2 u hu1)).2
  rw [List.mem_flatMap] at hu2
  obtain ⟨q, hq, hsm⟩ := hu2
  rw [List.mem_map] at hsm
  obtain ⟨s, hs, hv⟩ := hsm
  have hn4 := (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp half_norm_nz_ok q hq) s hs)).2
  rw [hv, ← heq] at hn4
  omega

private theorem check_hamming_bits_true :
    allBits8 (fun b0 b1 b2 b3 b4 b5 b6 b7 =>
      if decide ((b0 + b3 + b5 + b7) % 2 = 0 ∧ (b1 + b3 + b5 + b6) % 2 = 0 ∧
          (b2 + b3 + b6 + b7) % 2 = 0 ∧ (b4 + b5 + b6 + b7) % 2 = 0 ∧
          b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 = 4) then
        decide ((b0, b1, b2, b3, b4, b5, b6, b7) ∈ hammingWt4Bits)
      else true) = true := by
  decide

private theorem check_half_units_valid :
    (hammingSupports14.all fun q =>
      allSigns4 fun s0 s1 s2 s3 =>
        decide (toDoubled (fromDoubled (halfUnitDoubled q (s0, s1, s2, s3))) =
          halfUnitDoubled q (s0, s1, s2, s3))) = true := by
  decide

private theorem check_axial_valid :
    (∀ d0 d1 d2 d3 d4 d5 d6 d7 : ℤ,
      d0 ^ 2 + d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2 + d5 ^ 2 + d6 ^ 2 + d7 ^ 2 = 4 →
      (d0 = 2 ∨ d0 = -2 ∨ d1 = 2 ∨ d1 = -2 ∨ d2 = 2 ∨ d2 = -2 ∨ d3 = 2 ∨ d3 = -2 ∨
       d4 = 2 ∨ d4 = -2 ∨ d5 = 2 ∨ d5 = -2 ∨ d6 = 2 ∨ d6 = -2 ∨ d7 = 2 ∨ d7 = -2) →
      fromDoubled ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ ∈ axialUnits16 ∧
        toDoubled (fromDoubled ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩) =
          ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩) := by
  intro d0 d1 d2 d3 d4 d5 d6 d7 hsum hor
  have hz : ∀ u a b c d e f g : ℤ,
      u ^ 2 = 4 → u ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 = 4 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 := by
    intro u a b c d e f g hu hs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d,
        sq_nonneg e, sq_nonneg f, sq_nonneg g]
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hrest := hz 2 d1 d2 d3 d4 d5 d6 d7 (by norm_num) (by linarith)
    rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; decide
  · have hrest := hz (-2) d1 d2 d3 d4 d5 d6 d7 (by norm_num) (by linarith)
    rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; decide
  · have hrest := hz 2 d0 d2 d3 d4 d5 d6 d7 (by norm_num) (by linarith)
    rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; decide
  · have hrest := hz (-2) d0 d2 d3 d4 d5 d6 d7 (by norm_num) (by linarith)
    rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; decide
  · have hrest := hz 2 d0 d1 d3 d4 d5 d6 d7 (by norm_num) (by linarith)
    rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; decide
  · have hrest := hz (-2) d0 d1 d3 d4 d5 d6 d7 (by norm_num) (by linarith)
    rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; decide
  · have hrest := hz 2 d0 d1 d2 d4 d5 d6 d7 (by norm_num) (by linarith)
    rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; decide
  · have hrest := hz (-2) d0 d1 d2 d4 d5 d6 d7 (by norm_num) (by linarith)
    rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; decide
  · have hrest := hz 2 d0 d1 d2 d3 d5 d6 d7 (by norm_num) (by linarith)
    rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; decide
  · have hrest := hz (-2) d0 d1 d2 d3 d5 d6 d7 (by norm_num) (by linarith)
    rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; decide
  · have hrest := hz 2 d0 d1 d2 d3 d4 d6 d7 (by norm_num) (by linarith)
    rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; decide
  · have hrest := hz (-2) d0 d1 d2 d3 d4 d6 d7 (by norm_num) (by linarith)
    rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; decide
  · have hrest := hz 2 d0 d1 d2 d3 d4 d5 d7 (by norm_num) (by linarith)
    rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; decide
  · have hrest := hz (-2) d0 d1 d2 d3 d4 d5 d7 (by norm_num) (by linarith)
    rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; decide
  · have hrest := hz 2 d0 d1 d2 d3 d4 d5 d6 (by norm_num) (by linarith)
    rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; decide
  · have hrest := hz (-2) d0 d1 d2 d3 d4 d5 d6 (by norm_num) (by linarith)
    rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; decide

private theorem toDoubled_hamming_parities (x : OctInt) :
    let d := toDoubled x
    (d.d0 + d.d3 + d.d5 + d.d7) % 2 = 0 ∧
    (d.d1 + d.d3 + d.d5 + d.d6) % 2 = 0 ∧
    (d.d2 + d.d3 + d.d6 + d.d7) % 2 = 0 ∧
    (d.d4 + d.d5 + d.d6 + d.d7) % 2 = 0 := by
  dsimp [toDoubled]; refine ⟨by omega, by omega, by omega, by omega⟩

private theorem mod2_sum4_of_diff {u0 u1 u2 u3 v0 v1 v2 v3 : ℤ}
    (hp : (u0 + u1 + u2 + u3) % 2 = 0)
    (ha : (u0 - v0) % 2 = 0) (hb : (u1 - v1) % 2 = 0)
    (hc : (u2 - v2) % 2 = 0) (hd : (u3 - v3) % 2 = 0) :
    (v0 + v1 + v2 + v3) % 2 = 0 := by omega

private theorem nz_of_natAbs {v : ℤ} (h : (v.natAbs : ℤ) = 0) : v = 0 := by omega

private theorem pm1_of_natAbs {v : ℤ} (hlo : -1 ≤ v) (hhi : v ≤ 1) (h : (v.natAbs : ℤ) = 1) :
    v = 1 ∨ v = -1 := by omega

theorem mem_octUnits240_iff (x : OctInt) : x ∈ octUnits240 ↔ octNorm x = 1 := by
  constructor
  · intro hx; exact octUnits240_decide.2.2 x hx
  · intro hn
    have h4 := four_mul_octNorm x
    rw [hn, mul_one] at h4
    dsimp [fanoNorm] at h4
    have hpar := toDoubled_hamming_parities x
    change ((toDoubled x).d0 + (toDoubled x).d3 + (toDoubled x).d5 + (toDoubled x).d7) % 2 = 0 ∧
      ((toDoubled x).d1 + (toDoubled x).d3 + (toDoubled x).d5 + (toDoubled x).d6) % 2 = 0 ∧
      ((toDoubled x).d2 + (toDoubled x).d3 + (toDoubled x).d6 + (toDoubled x).d7) % 2 = 0 ∧
      ((toDoubled x).d4 + (toDoubled x).d5 + (toDoubled x).d6 + (toDoubled x).d7) % 2 = 0 at hpar
    generalize hd_eq : toDoubled x = d at h4 hpar
    have hbd : ∀ v : ℤ, v ^ 2 ≤ 4 → -2 ≤ v ∧ v ≤ 2 := by
      intro v hv; constructor
      · by_contra hlt
        have : v ≤ -3 := by omega
        nlinarith
      · by_contra hgt
        have : v ≥ 3 := by omega
        nlinarith
    have hb0 := hbd d.d0 (by nlinarith [sq_nonneg d.d1, sq_nonneg d.d2, sq_nonneg d.d3, sq_nonneg d.d4, sq_nonneg d.d5, sq_nonneg d.d6, sq_nonneg d.d7])
    have hb1 := hbd d.d1 (by nlinarith [sq_nonneg d.d0, sq_nonneg d.d2, sq_nonneg d.d3, sq_nonneg d.d4, sq_nonneg d.d5, sq_nonneg d.d6, sq_nonneg d.d7])
    have hb2 := hbd d.d2 (by nlinarith [sq_nonneg d.d0, sq_nonneg d.d1, sq_nonneg d.d3, sq_nonneg d.d4, sq_nonneg d.d5, sq_nonneg d.d6, sq_nonneg d.d7])
    have hb3 := hbd d.d3 (by nlinarith [sq_nonneg d.d0, sq_nonneg d.d1, sq_nonneg d.d2, sq_nonneg d.d4, sq_nonneg d.d5, sq_nonneg d.d6, sq_nonneg d.d7])
    have hb4 := hbd d.d4 (by nlinarith [sq_nonneg d.d0, sq_nonneg d.d1, sq_nonneg d.d2, sq_nonneg d.d3, sq_nonneg d.d5, sq_nonneg d.d6, sq_nonneg d.d7])
    have hb5 := hbd d.d5 (by nlinarith [sq_nonneg d.d0, sq_nonneg d.d1, sq_nonneg d.d2, sq_nonneg d.d3, sq_nonneg d.d4, sq_nonneg d.d6, sq_nonneg d.d7])
    have hb6 := hbd d.d6 (by nlinarith [sq_nonneg d.d0, sq_nonneg d.d1, sq_nonneg d.d2, sq_nonneg d.d3, sq_nonneg d.d4, sq_nonneg d.d5, sq_nonneg d.d7])
    have hb7 := hbd d.d7 (by nlinarith [sq_nonneg d.d0, sq_nonneg d.d1, sq_nonneg d.d2, sq_nonneg d.d3, sq_nonneg d.d4, sq_nonneg d.d5, sq_nonneg d.d6])
    by_cases hax : d.d0 = 2 ∨ d.d0 = -2 ∨ d.d1 = 2 ∨ d.d1 = -2 ∨ d.d2 = 2 ∨ d.d2 = -2 ∨
        d.d3 = 2 ∨ d.d3 = -2 ∨ d.d4 = 2 ∨ d.d4 = -2 ∨ d.d5 = 2 ∨ d.d5 = -2 ∨
        d.d6 = 2 ∨ d.d6 = -2 ∨ d.d7 = 2 ∨ d.d7 = -2
    · obtain ⟨hmem, heq⟩ := check_axial_valid d.d0 d.d1 d.d2 d.d3 d.d4 d.d5 d.d6 d.d7 h4.symm hax
      have hx_eq : x = fromDoubled ⟨d.d0, d.d1, d.d2, d.d3, d.d4, d.d5, d.d6, d.d7⟩ :=
        toDoubled_inj (by rw [hd_eq]; exact heq.symm)
      rw [hx_eq]
      exact List.mem_append_left _ hmem
    · have ha0 : -1 ≤ d.d0 ∧ d.d0 ≤ 1 := by omega
      have ha1 : -1 ≤ d.d1 ∧ d.d1 ≤ 1 := by omega
      have ha2 : -1 ≤ d.d2 ∧ d.d2 ≤ 1 := by omega
      have ha3 : -1 ≤ d.d3 ∧ d.d3 ≤ 1 := by omega
      have ha4 : -1 ≤ d.d4 ∧ d.d4 ≤ 1 := by omega
      have ha5 : -1 ≤ d.d5 ∧ d.d5 ≤ 1 := by omega
      have ha6 : -1 ≤ d.d6 ∧ d.d6 ≤ 1 := by omega
      have ha7 : -1 ≤ d.d7 ∧ d.d7 ≤ 1 := by omega
      let b0 : ℤ := (d.d0.natAbs : ℤ); let b1 : ℤ := (d.d1.natAbs : ℤ)
      let b2 : ℤ := (d.d2.natAbs : ℤ); let b3 : ℤ := (d.d3.natAbs : ℤ)
      let b4 : ℤ := (d.d4.natAbs : ℤ); let b5 : ℤ := (d.d5.natAbs : ℤ)
      let b6 : ℤ := (d.d6.natAbs : ℤ); let b7 : ℤ := (d.d7.natAbs : ℤ)
      have hbsq : ∀ v : ℤ, -1 ≤ v → v ≤ 1 → v ^ 2 = (v.natAbs : ℤ) ∧
          0 ≤ (v.natAbs : ℤ) ∧ (v.natAbs : ℤ) < 2 ∧ (v - (v.natAbs : ℤ)) % 2 = 0 := by
        intro v hv1 hv2
        have h3 : v = -1 ∨ v = 0 ∨ v = 1 := by omega
        rcases h3 with rfl | rfl | rfl <;> refine ⟨by decide, by decide, by decide, by decide⟩
      obtain ⟨hs0, hr0a, hr0b, hm0⟩ := hbsq d.d0 ha0.1 ha0.2
      obtain ⟨hs1, hr1a, hr1b, hm1⟩ := hbsq d.d1 ha1.1 ha1.2
      obtain ⟨hs2, hr2a, hr2b, hm2⟩ := hbsq d.d2 ha2.1 ha2.2
      obtain ⟨hs3, hr3a, hr3b, hm3⟩ := hbsq d.d3 ha3.1 ha3.2
      obtain ⟨hs4, hr4a, hr4b, hm4⟩ := hbsq d.d4 ha4.1 ha4.2
      obtain ⟨hs5, hr5a, hr5b, hm5⟩ := hbsq d.d5 ha5.1 ha5.2
      obtain ⟨hs6, hr6a, hr6b, hm6⟩ := hbsq d.d6 ha6.1 ha6.2
      obtain ⟨hs7, hr7a, hr7b, hm7⟩ := hbsq d.d7 ha7.1 ha7.2

      have hb_chk := allBits8_sound check_hamming_bits_true b0 b1 b2 b3 b4 b5 b6 b7
        hr0a hr0b hr1a hr1b hr2a hr2b hr3a hr3b hr4a hr4b hr5a hr5b hr6a hr6b hr7a hr7b
      have hcond : (b0 + b3 + b5 + b7) % 2 = 0 ∧ (b1 + b3 + b5 + b6) % 2 = 0 ∧
          (b2 + b3 + b6 + b7) % 2 = 0 ∧ (b4 + b5 + b6 + b7) % 2 = 0 ∧
          b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 = 4 :=
        ⟨mod2_sum4_of_diff hpar.1 hm0 hm3 hm5 hm7,
         mod2_sum4_of_diff hpar.2.1 hm1 hm3 hm5 hm6,
         mod2_sum4_of_diff hpar.2.2.1 hm2 hm3 hm6 hm7,
         mod2_sum4_of_diff hpar.2.2.2 hm4 hm5 hm6 hm7,
         by dsimp [b0, b1, b2, b3, b4, b5, b6, b7]; rw [← hs0, ← hs1, ← hs2, ← hs3, ← hs4, ← hs5, ← hs6, ← hs7]; exact h4.symm⟩
      have hdt : decide ((b0 + b3 + b5 + b7) % 2 = 0 ∧ (b1 + b3 + b5 + b6) % 2 = 0 ∧
          (b2 + b3 + b6 + b7) % 2 = 0 ∧ (b4 + b5 + b6 + b7) % 2 = 0 ∧
          b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 = 4) = true := decide_eq_true hcond
      simp only [hdt, ↓reduceIte] at hb_chk
      have hmem_wt := of_decide_eq_true hb_chk
      have hsup : ∃ q ∈ hammingSupports14, ∃ s0 s1 s2 s3 : ℤ,
          (s0 = 1 ∨ s0 = -1) ∧ (s1 = 1 ∨ s1 = -1) ∧ (s2 = 1 ∨ s2 = -1) ∧ (s3 = 1 ∨ s3 = -1) ∧
          d = halfUnitDoubled q (s0, s1, s2, s3) := by
        have hnz : ∀ v : ℤ, (v.natAbs : ℤ) = 0 → v = 0 := fun _ h => nz_of_natAbs h
        have hpm : ∀ v : ℤ, -1 ≤ v → v ≤ 1 → (v.natAbs : ℤ) = 1 → v = 1 ∨ v = -1 := fun _ h1 h2 h => pm1_of_natAbs h1 h2 h
        have heq_0123 : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : ℤ, v4 = 0 → v5 = 0 → v6 = 0 → v7 = 0 →
            (⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ : OctDoubled) = halfUnitDoubled (0,1,2,3) (v0,v1,v2,v3) := by
          intro v0 v1 v2 v3 v4 v5 v6 v7 h4 h5 h6 h7; subst h4 h5 h6 h7; rfl
        have heq_0145 : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : ℤ, v2 = 0 → v3 = 0 → v6 = 0 → v7 = 0 →
            (⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ : OctDoubled) = halfUnitDoubled (0,1,4,5) (v0,v1,v4,v5) := by
          intro v0 v1 v2 v3 v4 v5 v6 v7 h2 h3 h6 h7; subst h2 h3 h6 h7; rfl
        have heq_0167 : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : ℤ, v2 = 0 → v3 = 0 → v4 = 0 → v5 = 0 →
            (⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ : OctDoubled) = halfUnitDoubled (0,1,6,7) (v0,v1,v6,v7) := by
          intro v0 v1 v2 v3 v4 v5 v6 v7 h2 h3 h4 h5; subst h2 h3 h4 h5; rfl
        have heq_0247 : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : ℤ, v1 = 0 → v3 = 0 → v5 = 0 → v6 = 0 →
            (⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ : OctDoubled) = halfUnitDoubled (0,2,4,7) (v0,v2,v4,v7) := by
          intro v0 v1 v2 v3 v4 v5 v6 v7 h1 h3 h5 h6; subst h1 h3 h5 h6; rfl
        have heq_0256 : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : ℤ, v1 = 0 → v3 = 0 → v4 = 0 → v7 = 0 →
            (⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ : OctDoubled) = halfUnitDoubled (0,2,5,6) (v0,v2,v5,v6) := by
          intro v0 v1 v2 v3 v4 v5 v6 v7 h1 h3 h4 h7; subst h1 h3 h4 h7; rfl
        have heq_0346 : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : ℤ, v1 = 0 → v2 = 0 → v5 = 0 → v7 = 0 →
            (⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ : OctDoubled) = halfUnitDoubled (0,3,4,6) (v0,v3,v4,v6) := by
          intro v0 v1 v2 v3 v4 v5 v6 v7 h1 h2 h5 h7; subst h1 h2 h5 h7; rfl
        have heq_0357 : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : ℤ, v1 = 0 → v2 = 0 → v4 = 0 → v6 = 0 →
            (⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ : OctDoubled) = halfUnitDoubled (0,3,5,7) (v0,v3,v5,v7) := by
          intro v0 v1 v2 v3 v4 v5 v6 v7 h1 h2 h4 h6; subst h1 h2 h4 h6; rfl
        have heq_1246 : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : ℤ, v0 = 0 → v3 = 0 → v5 = 0 → v7 = 0 →
            (⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ : OctDoubled) = halfUnitDoubled (1,2,4,6) (v1,v2,v4,v6) := by
          intro v0 v1 v2 v3 v4 v5 v6 v7 h0 h3 h5 h7; subst h0 h3 h5 h7; rfl
        have heq_1257 : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : ℤ, v0 = 0 → v3 = 0 → v4 = 0 → v6 = 0 →
            (⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ : OctDoubled) = halfUnitDoubled (1,2,5,7) (v1,v2,v5,v7) := by
          intro v0 v1 v2 v3 v4 v5 v6 v7 h0 h3 h4 h6; subst h0 h3 h4 h6; rfl
        have heq_1347 : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : ℤ, v0 = 0 → v2 = 0 → v5 = 0 → v6 = 0 →
            (⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ : OctDoubled) = halfUnitDoubled (1,3,4,7) (v1,v3,v4,v7) := by
          intro v0 v1 v2 v3 v4 v5 v6 v7 h0 h2 h5 h6; subst h0 h2 h5 h6; rfl
        have heq_1356 : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : ℤ, v0 = 0 → v2 = 0 → v4 = 0 → v7 = 0 →
            (⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ : OctDoubled) = halfUnitDoubled (1,3,5,6) (v1,v3,v5,v6) := by
          intro v0 v1 v2 v3 v4 v5 v6 v7 h0 h2 h4 h7; subst h0 h2 h4 h7; rfl
        have heq_2345 : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : ℤ, v0 = 0 → v1 = 0 → v6 = 0 → v7 = 0 →
            (⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ : OctDoubled) = halfUnitDoubled (2,3,4,5) (v2,v3,v4,v5) := by
          intro v0 v1 v2 v3 v4 v5 v6 v7 h0 h1 h6 h7; subst h0 h1 h6 h7; rfl
        have heq_2367 : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : ℤ, v0 = 0 → v1 = 0 → v4 = 0 → v5 = 0 →
            (⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ : OctDoubled) = halfUnitDoubled (2,3,6,7) (v2,v3,v6,v7) := by
          intro v0 v1 v2 v3 v4 v5 v6 v7 h0 h1 h4 h5; subst h0 h1 h4 h5; rfl
        have heq_4567 : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : ℤ, v0 = 0 → v1 = 0 → v2 = 0 → v3 = 0 →
            (⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ : OctDoubled) = halfUnitDoubled (4,5,6,7) (v4,v5,v6,v7) := by
          intro v0 v1 v2 v3 v4 v5 v6 v7 h0 h1 h2 h3; subst h0 h1 h2 h3; rfl
        simp only [hammingWt4Bits, List.mem_cons, List.not_mem_nil, or_false] at hmem_wt
        -- Wait: hammingWt4Bits order is reversed! Match each tuple directly using cases!
        rcases hmem_wt with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
          (rcases Prod.mk.inj hm with ⟨p0, pm⟩; rcases Prod.mk.inj pm with ⟨p1, pm⟩;
           rcases Prod.mk.inj pm with ⟨p2, pm⟩; rcases Prod.mk.inj pm with ⟨p3, pm⟩;
           rcases Prod.mk.inj pm with ⟨p4, pm⟩; rcases Prod.mk.inj pm with ⟨p5, pm⟩;
           rcases Prod.mk.inj pm with ⟨p6, p7⟩)
        · exact ⟨(4,5,6,7), by decide, d.d4, d.d5, d.d6, d.d7, hpm _ ha4.1 ha4.2 p4, hpm _ ha5.1 ha5.2 p5, hpm _ ha6.1 ha6.2 p6, hpm _ ha7.1 ha7.2 p7, heq_4567 _ _ _ _ _ _ _ _ (hnz _ p0) (hnz _ p1) (hnz _ p2) (hnz _ p3)⟩
        · exact ⟨(2,3,6,7), by decide, d.d2, d.d3, d.d6, d.d7, hpm _ ha2.1 ha2.2 p2, hpm _ ha3.1 ha3.2 p3, hpm _ ha6.1 ha6.2 p6, hpm _ ha7.1 ha7.2 p7, heq_2367 _ _ _ _ _ _ _ _ (hnz _ p0) (hnz _ p1) (hnz _ p4) (hnz _ p5)⟩
        · exact ⟨(2,3,4,5), by decide, d.d2, d.d3, d.d4, d.d5, hpm _ ha2.1 ha2.2 p2, hpm _ ha3.1 ha3.2 p3, hpm _ ha4.1 ha4.2 p4, hpm _ ha5.1 ha5.2 p5, heq_2345 _ _ _ _ _ _ _ _ (hnz _ p0) (hnz _ p1) (hnz _ p6) (hnz _ p7)⟩
        · exact ⟨(1,3,5,6), by decide, d.d1, d.d3, d.d5, d.d6, hpm _ ha1.1 ha1.2 p1, hpm _ ha3.1 ha3.2 p3, hpm _ ha5.1 ha5.2 p5, hpm _ ha6.1 ha6.2 p6, heq_1356 _ _ _ _ _ _ _ _ (hnz _ p0) (hnz _ p2) (hnz _ p4) (hnz _ p7)⟩
        · exact ⟨(1,3,4,7), by decide, d.d1, d.d3, d.d4, d.d7, hpm _ ha1.1 ha1.2 p1, hpm _ ha3.1 ha3.2 p3, hpm _ ha4.1 ha4.2 p4, hpm _ ha7.1 ha7.2 p7, heq_1347 _ _ _ _ _ _ _ _ (hnz _ p0) (hnz _ p2) (hnz _ p5) (hnz _ p6)⟩
        · exact ⟨(1,2,5,7), by decide, d.d1, d.d2, d.d5, d.d7, hpm _ ha1.1 ha1.2 p1, hpm _ ha2.1 ha2.2 p2, hpm _ ha5.1 ha5.2 p5, hpm _ ha7.1 ha7.2 p7, heq_1257 _ _ _ _ _ _ _ _ (hnz _ p0) (hnz _ p3) (hnz _ p4) (hnz _ p6)⟩
        · exact ⟨(1,2,4,6), by decide, d.d1, d.d2, d.d4, d.d6, hpm _ ha1.1 ha1.2 p1, hpm _ ha2.1 ha2.2 p2, hpm _ ha4.1 ha4.2 p4, hpm _ ha6.1 ha6.2 p6, heq_1246 _ _ _ _ _ _ _ _ (hnz _ p0) (hnz _ p3) (hnz _ p5) (hnz _ p7)⟩
        · exact ⟨(0,3,5,7), by decide, d.d0, d.d3, d.d5, d.d7, hpm _ ha0.1 ha0.2 p0, hpm _ ha3.1 ha3.2 p3, hpm _ ha5.1 ha5.2 p5, hpm _ ha7.1 ha7.2 p7, heq_0357 _ _ _ _ _ _ _ _ (hnz _ p1) (hnz _ p2) (hnz _ p4) (hnz _ p6)⟩
        · exact ⟨(0,3,4,6), by decide, d.d0, d.d3, d.d4, d.d6, hpm _ ha0.1 ha0.2 p0, hpm _ ha3.1 ha3.2 p3, hpm _ ha4.1 ha4.2 p4, hpm _ ha6.1 ha6.2 p6, heq_0346 _ _ _ _ _ _ _ _ (hnz _ p1) (hnz _ p2) (hnz _ p5) (hnz _ p7)⟩
        · exact ⟨(0,2,5,6), by decide, d.d0, d.d2, d.d5, d.d6, hpm _ ha0.1 ha0.2 p0, hpm _ ha2.1 ha2.2 p2, hpm _ ha5.1 ha5.2 p5, hpm _ ha6.1 ha6.2 p6, heq_0256 _ _ _ _ _ _ _ _ (hnz _ p1) (hnz _ p3) (hnz _ p4) (hnz _ p7)⟩
        · exact ⟨(0,2,4,7), by decide, d.d0, d.d2, d.d4, d.d7, hpm _ ha0.1 ha0.2 p0, hpm _ ha2.1 ha2.2 p2, hpm _ ha4.1 ha4.2 p4, hpm _ ha7.1 ha7.2 p7, heq_0247 _ _ _ _ _ _ _ _ (hnz _ p1) (hnz _ p3) (hnz _ p5) (hnz _ p6)⟩
        · exact ⟨(0,1,6,7), by decide, d.d0, d.d1, d.d6, d.d7, hpm _ ha0.1 ha0.2 p0, hpm _ ha1.1 ha1.2 p1, hpm _ ha6.1 ha6.2 p6, hpm _ ha7.1 ha7.2 p7, heq_0167 _ _ _ _ _ _ _ _ (hnz _ p2) (hnz _ p3) (hnz _ p4) (hnz _ p5)⟩
        · exact ⟨(0,1,4,5), by decide, d.d0, d.d1, d.d4, d.d5, hpm _ ha0.1 ha0.2 p0, hpm _ ha1.1 ha1.2 p1, hpm _ ha4.1 ha4.2 p4, hpm _ ha5.1 ha5.2 p5, heq_0145 _ _ _ _ _ _ _ _ (hnz _ p2) (hnz _ p3) (hnz _ p6) (hnz _ p7)⟩
        · exact ⟨(0,1,2,3), by decide, d.d0, d.d1, d.d2, d.d3, hpm _ ha0.1 ha0.2 p0, hpm _ ha1.1 ha1.2 p1, hpm _ ha2.1 ha2.2 p2, hpm _ ha3.1 ha3.2 p3, heq_0123 _ _ _ _ _ _ _ _ (hnz _ p4) (hnz _ p5) (hnz _ p6) (hnz _ p7)⟩
      obtain ⟨q, hq, s0, s1, s2, s3, hs0, hs1, hs2, hs3, hd⟩ := hsup
      have hall := List.all_eq_true.mp check_half_units_valid q hq
      have htd := of_decide_eq_true (allSigns4_sound hall s0 s1 s2 s3 hs0 hs1 hs2 hs3)
      have hx_eq : x = fromDoubled (halfUnitDoubled q (s0, s1, s2, s3)) :=
        toDoubled_inj (by rw [hd_eq, hd, htd])
      rw [hx_eq]
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨q, hq, List.mem_map.mpr ⟨(s0, s1, s2, s3), ?_, rfl⟩⟩
      rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;>
        rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl <;> decide

theorem octUnits240_closed_and_tower :
    octUnits240.length = 240 ∧ octUnits240.Nodup ∧
    (∀ x : OctInt, x ∈ octUnits240 ↔ octNorm x = 1) ∧
    (∀ u ∈ octUnits240, ∀ v ∈ octUnits240, octMul u v ∈ octUnits240) ∧
    (∀ u ∈ octUnits240, octConj u ∈ octUnits240 ∧
      octMul u (octConj u) = octOne ∧ octMul (octConj u) u = octOne) ∧
    (∃ u ∈ octUnits240, ∃ v ∈ octUnits240, ∃ w ∈ octUnits240,
      octMul (octMul u v) w ≠ octMul u (octMul v w)) ∧
    ((2 : ℕ) < 4 ∧ (4 : ℕ) < 6 ∧ (6 : ℕ) < 24 ∧ (24 : ℕ) < octUnits240.length) := by
  refine ⟨octUnits240_decide.1, octUnits240_decide.2.1, mem_octUnits240_iff, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv
    rw [mem_octUnits240_iff, octNorm_mul, (mem_octUnits240_iff u).mp hu,
      (mem_octUnits240_iff v).mp hv, mul_one]
  · intro u hu
    refine ⟨(mem_octUnits240_iff _).mpr (by rw [octNorm_conj, (mem_octUnits240_iff u).mp hu]), ?_, ?_⟩
    · rw [octMul_conj_self, (mem_octUnits240_iff u).mp hu]
      ext <;> dsimp [octScale, octOne]
    · rw [octConj_mul_self, (mem_octUnits240_iff u).mp hu]
      ext <;> dsimp [octScale, octOne]
  · exact ⟨octE1, by decide, octE2, by decide, octE4, by decide, octMul_non_associative.1⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    rw [octUnits240_decide.1]; norm_num

-- --- Norm-2 (π_2 = 1 + e_1), Norm-3 (π_3 = 1 - e_1 + e_2), & Norm-4 (2) Factorizations ---

private theorem octMul_pi2_conj_coords (x : OctInt) :
    let p := octMul x octPi2Conj
    p.c4 - (p.c0 + p.c1 + p.c2 + p.c3) =
      2 * (x.c1 * (-1) + x.c2 * 2 + x.c3 * 1 + x.c4 * 2 + x.c5 * 1 + x.c6 * 1 + x.c7 * (-1)) ∧
    p.c5 = 2 * (x.c3 + x.c5) ∧
    p.c6 = 2 * (-x.c7) ∧
    p.c7 - (p.c0 + p.c1 + p.c2 + p.c3) =
      2 * (x.c1 * (-1) + x.c2 * 1 + x.c3 * 1 + x.c4 * 1 + x.c5 * 1 + x.c6 * 1) := by
  dsimp [octMul, octPi2Conj]
  refine ⟨by ring, by ring, by ring, by ring⟩

private theorem octMul_pi3_conj_coords (x : OctInt) :
    let p := octMul x octPi3Conj
    p.c3 - (2 * p.c1 + 2 * p.c2) =
      3 * (-2 * x.c1 - 2 * x.c2 - x.c3 - 2 * x.c4 - x.c5 - x.c6) ∧
    p.c5 - (2 * p.c0 + 2 * p.c1 + p.c2 + p.c4) =
      3 * (-x.c0 - x.c1 - 2 * x.c2 - 5 * x.c3 - 2 * x.c4 - 2 * x.c5 - 3 * x.c6 - x.c7) ∧
    p.c6 - (p.c0 + 2 * p.c1 + 2 * p.c4) =
      3 * (-x.c0 - 3 * x.c3 - x.c4 - x.c5 - x.c6) ∧
    p.c7 - (2 * p.c0 + 2 * p.c2 + p.c4) =
      3 * (-2 * x.c2 - 2 * x.c3 - x.c4 - x.c6 + x.c7) := by
  dsimp [octMul, octPi3Conj]
  refine ⟨by ring, by ring, by ring, by ring⟩

private theorem octScale_cancel {k : ℤ} (hk : k ≠ 0) {a b : OctInt}
    (h : octScale k a = octScale k b) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  dsimp [octScale] at h
  have h0 : k * a0 = k * b0 := congrArg OctInt.c0 h
  have h1 : k * a1 = k * b1 := congrArg OctInt.c1 h
  have h2 : k * a2 = k * b2 := congrArg OctInt.c2 h
  have h3 : k * a3 = k * b3 := congrArg OctInt.c3 h
  have h4 : k * a4 = k * b4 := congrArg OctInt.c4 h
  have h5 : k * a5 = k * b5 := congrArg OctInt.c5 h
  have h6 : k * a6 = k * b6 := congrArg OctInt.c6 h
  have h7 : k * a7 = k * b7 := congrArg OctInt.c7 h
  ext <;> dsimp only <;> [
    exact mul_left_cancel₀ hk h0; exact mul_left_cancel₀ hk h1;
    exact mul_left_cancel₀ hk h2; exact mul_left_cancel₀ hk h3;
    exact mul_left_cancel₀ hk h4; exact mul_left_cancel₀ hk h5;
    exact mul_left_cancel₀ hk h6; exact mul_left_cancel₀ hk h7]

theorem octDvdR_pi2_iff (x : OctInt) :
    octDvdR octPi2 x ↔
      let p := octMul x octPi2Conj
      p.c0 % 2 = 0 ∧ p.c1 % 2 = 0 ∧ p.c2 % 2 = 0 ∧ p.c3 % 2 = 0 := by
  constructor
  · rintro ⟨q, hq⟩
    have hp : octMul x octPi2Conj = octScale 2 q := by
      rw [← hq, show octPi2Conj = octConj octPi2 by decide, octMul_assoc_conj_right]
      have hn : octNorm octPi2 = 2 := by decide
      rw [hn]
    rw [hp]
    dsimp [octScale]
    refine ⟨by omega, by omega, by omega, by omega⟩
  · rintro ⟨h0, h1, h2, h3⟩
    obtain ⟨hm4, hm5, hm6, hm7⟩ := octMul_pi2_conj_coords x
    generalize hp_eq : octMul x octPi2Conj = p at hm4 hm5 hm6 hm7 h0 h1 h2 h3
    have h4 : p.c4 % 2 = 0 := by omega
    have h5 : p.c5 % 2 = 0 := by omega
    have h6 : p.c6 % 2 = 0 := by omega
    have h7 : p.c7 % 2 = 0 := by omega
    let q : OctInt := ⟨p.c0 / 2, p.c1 / 2, p.c2 / 2, p.c3 / 2,
      p.c4 / 2, p.c5 / 2, p.c6 / 2, p.c7 / 2⟩
    have hsq : octScale 2 q = p := by
      ext <;> dsimp [octScale, q] <;> omega
    have h2eq : octScale 2 (octMul q octPi2) = octScale 2 x := by
      rw [← octScale_mul_left, hsq, ← hp_eq,
        show octPi2 = octConj octPi2Conj by decide, octMul_assoc_conj_right,
        show octNorm octPi2Conj = 2 by decide]
    exact ⟨q, octScale_cancel (by norm_num) h2eq⟩

theorem octDvdR_pi3_iff (x : OctInt) :
    octDvdR octPi3 x ↔
      let p := octMul x octPi3Conj
      p.c0 % 3 = 0 ∧ p.c1 % 3 = 0 ∧ p.c2 % 3 = 0 ∧ p.c4 % 3 = 0 := by
  constructor
  · rintro ⟨q, hq⟩
    have hp : octMul x octPi3Conj = octScale 3 q := by
      rw [← hq, show octPi3Conj = octConj octPi3 by decide, octMul_assoc_conj_right]
      have hn : octNorm octPi3 = 3 := by decide
      rw [hn]
    rw [hp]
    dsimp [octScale]
    refine ⟨by omega, by omega, by omega, by omega⟩
  · rintro ⟨h0, h1, h2, h4⟩
    obtain ⟨hm3, hm5, hm6, hm7⟩ := octMul_pi3_conj_coords x
    generalize hp_eq : octMul x octPi3Conj = p at hm3 hm5 hm6 hm7 h0 h1 h2 h4
    have h3 : p.c3 % 3 = 0 := by omega
    have h5 : p.c5 % 3 = 0 := by omega
    have h6 : p.c6 % 3 = 0 := by omega
    have h7 : p.c7 % 3 = 0 := by omega
    let q : OctInt := ⟨p.c0 / 3, p.c1 / 3, p.c2 / 3, p.c3 / 3,
      p.c4 / 3, p.c5 / 3, p.c6 / 3, p.c7 / 3⟩
    have hsq : octScale 3 q = p := by
      ext <;> dsimp [octScale, q] <;> omega
    have h3eq : octScale 3 (octMul q octPi3) = octScale 3 x := by
      rw [← octScale_mul_left, hsq, ← hp_eq,
        show octPi3 = octConj octPi3Conj by decide, octMul_assoc_conj_right,
        show octNorm octPi3Conj = 3 by decide]
    exact ⟨q, octScale_cancel (by norm_num) h3eq⟩

theorem octDvdR_two_iff (x : OctInt) :
    octDvdR octTwo x ↔
      x.c0 % 2 = 0 ∧ x.c1 % 2 = 0 ∧ x.c2 % 2 = 0 ∧ x.c3 % 2 = 0 ∧
      x.c4 % 2 = 0 ∧ x.c5 % 2 = 0 ∧ x.c6 % 2 = 0 ∧ x.c7 % 2 = 0 := by
  constructor
  · rintro ⟨q, hq⟩
    have h2 : octMul q octTwo = octScale 2 q := by
      ext <;> dsimp [octMul, octTwo, octScale] <;> ring
    rw [h2] at hq
    rw [← hq]; dsimp [octScale]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨⟨x.c0 / 2, x.c1 / 2, x.c2 / 2, x.c3 / 2, x.c4 / 2, x.c5 / 2, x.c6 / 2, x.c7 / 2⟩, ?_⟩
    have hmul : ∀ q : OctInt, octMul q octTwo = octScale 2 q := by
      intro q; ext <;> dsimp [octMul, octTwo, octScale] <;> ring
    rw [hmul]
    ext <;> dsimp [octScale] <;> omega

theorem octonion_primes_factorization :
    octNorm octPi2 = 2 ∧ octNorm octPi3 = 3 ∧ octNorm octTwo = 4 ∧
    octMul octPi2 octPi2Conj = octTwo ∧ octMul octPi2Conj octPi2 = octTwo ∧
    octMul octPi3 octPi3Conj = octThree ∧ octMul octPi3Conj octPi3 = octThree := by
  decide

end OctonionUnits240AndPrimes

-- ============================================================================
-- §3. Non-Associative Octonionic Collatz & Associator Bifurcation
-- ============================================================================

section OctonionCollatzAndAssociatorBifurcation

def cosetIdxPi2 (x : OctInt) : ℕ :=
  let p := octMul x octPi2Conj
  (p.c0 % 2).toNat * 8 + (p.c1 % 2).toNat * 4 + (p.c2 % 2).toNat * 2 + (p.c3 % 2).toNat

def cosetIdxPi3 (x : OctInt) : ℕ :=
  let p := octMul x octPi3Conj
  (p.c0 % 3).toNat * 27 + (p.c1 % 3).toNat * 9 + (p.c2 % 3).toNat * 3 + (p.c4 % 3).toNat

def cosetIdx2 (x : OctInt) : ℕ :=
  (x.c0 % 2).toNat * 128 + (x.c1 % 2).toNat * 64 + (x.c2 % 2).toNat * 32 +
    (x.c3 % 2).toNat * 16 + (x.c4 % 2).toNat * 8 + (x.c5 % 2).toNat * 4 +
    (x.c6 % 2).toNat * 2 + (x.c7 % 2).toNat

def remPi2At (idx : ℕ) : OctInt :=
  (if idx < 8 then
      (if idx < 4 then
        (if idx = 0 then ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ else if idx = 1 then ⟨-1, 0, 0, -1, 0, 1, 1, 0⟩ else if idx = 2 then ⟨-1, 0, -1, 0, 1, 0, 1, 0⟩ else ⟨-1, -1, 0, 0, 1, 1, 0, 0⟩)
      else
        (if idx = 4 then ⟨0, -1, 0, 0, 1, 0, -1, 1⟩ else if idx = 5 then ⟨0, 0, -1, 0, 1, -1, 0, 1⟩ else if idx = 6 then ⟨0, 0, 0, -1, 0, 0, 0, 1⟩ else ⟨1, 0, 1, 1, 0, -1, -1, 1⟩))
    else
      (if idx < 12 then
        (if idx = 8 then ⟨0, 0, 0, 0, 1, 0, -1, 1⟩ else if idx = 9 then ⟨0, 0, 0, 0, 1, -1, 0, 1⟩ else if idx = 10 then ⟨0, 0, 0, 0, 0, 0, 0, 1⟩ else ⟨1, 1, 1, 1, 0, -1, -1, 1⟩)
      else
        (if idx = 12 then ⟨2, 1, 1, 1, 0, -2, -2, 2⟩ else if idx = 13 then ⟨-1, -1, 0, -1, 0, 1, 1, 0⟩ else if idx = 14 then ⟨-1, -1, -1, 0, 1, 0, 1, 0⟩ else ⟨-1, -1, -1, 0, 1, 1, 0, 0⟩)))

def remPi3At (idx : ℕ) : OctInt :=
  (if idx < 40 then
      (if idx < 20 then
        (if idx < 10 then
          (if idx < 5 then
            (if idx < 2 then
              (if idx = 0 then ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ else ⟨-1, 0, 0, -1, -1, 1, 2, -1⟩)
            else
              (if idx = 2 then ⟨1, 0, 0, 1, 1, -1, -2, 1⟩ else if idx = 3 then ⟨0, 0, 0, 0, 1, -1, 0, 0⟩ else ⟨1, 1, 1, 0, -1, 0, -1, 0⟩))
          else
            (if idx < 7 then
              (if idx = 5 then ⟨-1, -1, -1, -1, 0, 1, 1, -1⟩ else ⟨0, 0, 0, 0, -1, 1, 0, 0⟩)
            else
              (if idx = 7 then ⟨1, 1, 1, 1, 0, -1, -1, 1⟩ else if idx = 8 then ⟨-1, -1, -1, 0, 1, 0, 1, 0⟩ else ⟨0, 0, 0, 0, 1, -1, 0, 1⟩)))
        else
          (if idx < 15 then
            (if idx < 12 then
              (if idx = 10 then ⟨1, 1, 1, 0, -1, 0, -1, 1⟩ else ⟨-1, -1, -1, -1, 0, 1, 1, 0⟩)
            else
              (if idx = 12 then ⟨0, 0, 0, -1, -1, 1, 0, 0⟩ else if idx = 13 then ⟨1, 1, 1, 0, 0, -1, -1, 1⟩ else ⟨-1, -1, -1, -1, 1, 0, 1, 0⟩))
          else
            (if idx < 17 then
              (if idx = 15 then ⟨0, 0, 0, -1, 0, 0, 0, 0⟩ else ⟨2, 1, 2, 1, -1, -1, -2, 1⟩)
            else
              (if idx = 17 then ⟨0, -1, 0, 0, 0, 0, 0, 0⟩ else if idx = 18 then ⟨0, 0, 0, 0, -1, 1, 0, -1⟩ else ⟨1, 1, 1, 1, 0, -1, -1, 0⟩))))
      else
        (if idx < 30 then
          (if idx < 25 then
            (if idx < 22 then
              (if idx = 20 then ⟨-1, -1, -1, 0, 1, 0, 1, -1⟩ else ⟨0, 0, 0, 1, 0, 0, 0, 0⟩)
            else
              (if idx = 22 then ⟨0, 1, 0, 0, 0, 0, 0, 0⟩ else if idx = 23 then ⟨-2, -1, -2, -1, 1, 1, 2, -1⟩ else ⟨0, 0, 0, 1, 1, -1, 0, 0⟩))
          else
            (if idx < 27 then
              (if idx = 25 then ⟨1, 1, 1, 1, -1, 0, -1, 0⟩ else ⟨-1, -1, -1, 0, 0, 1, 1, -1⟩)
            else
              (if idx = 27 then ⟨2, 1, 1, 1, -1, -1, -2, 1⟩ else if idx = 28 then ⟨1, 1, 1, 0, -2, 0, 0, 0⟩ else ⟨1, 0, 0, 1, 1, -2, -1, 1⟩)))
        else
          (if idx < 35 then
            (if idx < 32 then
              (if idx = 30 then ⟨-1, 0, -1, -1, 0, 0, 2, 0⟩ else ⟨1, 1, 1, 0, -1, -1, 0, 0⟩)
            else
              (if idx = 32 then ⟨0, 0, -1, 0, 1, -1, 0, 1⟩ else if idx = 33 then ⟨-1, -1, 0, 0, 1, 1, 0, -1⟩ else ⟨0, 1, 0, -1, -1, 0, 1, 0⟩))
          else
            (if idx < 37 then
              (if idx = 35 then ⟨1, 0, 0, 1, 0, -1, -1, 1⟩ else ⟨2, 1, 1, 1, 0, -2, -2, 2⟩)
            else
              (if idx = 37 then ⟨1, 1, 1, 0, -1, -1, 0, 1⟩ else if idx = 38 then ⟨0, 0, -1, 1, 1, -1, 0, 0⟩ else ⟨-1, -1, 0, 0, 1, 1, 0, 0⟩)))))
    else
      (if idx < 60 then
        (if idx < 50 then
          (if idx < 45 then
            (if idx < 42 then
              (if idx = 40 then ⟨0, 1, 0, 0, -1, 0, 1, -1⟩ else ⟨1, 0, 0, 0, 0, -1, -1, 1⟩)
            else
              (if idx = 42 then ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ else if idx = 43 then ⟨0, 0, 1, 0, 0, 1, -1, 0⟩ else ⟨-2, -2, -1, -1, 1, 2, 1, -1⟩))
          else
            (if idx < 47 then
              (if idx = 45 then ⟨-1, -1, 0, -1, 1, 1, 0, 0⟩ else ⟨0, 1, 0, 0, -1, 0, 1, 0⟩)
            else
              (if idx = 47 then ⟨1, 0, 0, 1, 0, -1, -1, 0⟩ else if idx = 48 then ⟨-1, 0, -1, -1, -1, 1, 2, -1⟩ else ⟨0, 1, 0, 0, 0, -1, 1, 0⟩)))
        else
          (if idx < 55 then
            (if idx < 52 then
              (if idx = 50 then ⟨0, 0, -1, 0, 0, 0, 0, 0⟩ else ⟨-1, -1, 0, -1, 0, 2, 0, 0⟩)
            else
              (if idx = 52 then ⟨1, 1, 1, 1, -1, -1, 0, 0⟩ else if idx = 53 then ⟨0, 0, -1, 0, 1, -1, 0, 0⟩ else ⟨-2, -1, -1, -1, 1, 1, 2, -1⟩))
          else
            (if idx < 57 then
              (if idx = 55 then ⟨-1, 0, 0, -1, -1, 2, 1, -1⟩ else ⟨-1, -1, -1, 0, 2, 0, 0, 0⟩)
            else
              (if idx = 57 then ⟨1, 1, 0, 0, -1, -1, 0, 1⟩ else if idx = 58 then ⟨-1, 0, 0, -1, 0, 1, 1, -1⟩ else ⟨0, -1, 0, 1, 1, 0, -1, 0⟩))))
      else
        (if idx < 70 then
          (if idx < 65 then
            (if idx < 62 then
              (if idx = 60 then ⟨1, 0, 1, 1, 0, 0, -2, 0⟩ else ⟨0, 0, 1, 0, -1, 1, 0, -1⟩)
            else
              (if idx = 62 then ⟨-1, -1, -1, 0, 1, 1, 0, 0⟩ else if idx = 63 then ⟨1, 1, 0, 1, -1, -1, 0, 0⟩ else ⟨-1, 0, 0, -1, 0, 1, 1, 0⟩))
          else
            (if idx < 67 then
              (if idx = 65 then ⟨0, -1, 0, 0, 1, 0, -1, 0⟩ else ⟨1, 1, 0, 1, 0, -2, 0, 0⟩)
            else
              (if idx = 67 then ⟨0, 0, 1, 0, -1, 1, 0, 0⟩ else if idx = 68 then ⟨-1, -1, -1, -1, 1, 1, 0, 0⟩ else ⟨1, 0, 1, 1, 1, -1, -2, 1⟩)))
        else
          (if idx < 75 then
            (if idx < 72 then
              (if idx = 70 then ⟨0, 0, 1, 0, 0, 0, 0, 0⟩ else ⟨0, -1, 0, 0, 0, 1, -1, 0⟩)
            else
              (if idx = 72 then ⟨-2, -1, -1, -1, 0, 2, 2, -2⟩ else if idx = 73 then ⟨0, 0, 1, -1, -1, 1, 0, 0⟩ else ⟨-1, -1, -1, 0, 1, 1, 0, -1⟩))
          else
            (if idx < 78 then
              (if idx = 75 then ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩ else if idx = 76 then ⟨2, 2, 1, 1, -1, -2, -1, 1⟩ else ⟨0, 0, -1, 0, 0, -1, 1, 0⟩)
            else
              (if idx = 78 then ⟨1, 1, 0, 0, -1, -1, 0, 0⟩ else if idx = 79 then ⟨-1, 0, 0, 0, 0, 1, 1, -1⟩ else ⟨0, -1, 0, 0, 1, 0, -1, 1⟩))))))

def rem2At (idx : ℕ) : OctInt :=
  (if idx < 128 then
      (if idx < 64 then
        (if idx < 32 then
          (if idx < 16 then
            (if idx < 8 then
              (if idx < 4 then
                (if idx = 0 then ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ else if idx = 1 then ⟨0, 0, 0, 0, 0, 0, 0, 1⟩ else if idx = 2 then ⟨0, 0, 0, 0, 0, 0, 1, 0⟩ else ⟨0, 0, 0, 0, 0, 0, -1, 1⟩)
              else
                (if idx = 4 then ⟨0, 0, 0, 0, 0, 1, 0, 0⟩ else if idx = 5 then ⟨0, 0, 0, 0, 0, -1, 0, 1⟩ else if idx = 6 then ⟨0, 0, 0, 0, 0, -1, 1, 0⟩ else ⟨0, 0, 0, 0, 0, -1, -1, 1⟩))
            else
              (if idx < 12 then
                (if idx = 8 then ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ else if idx = 9 then ⟨0, 0, 0, 0, -1, 0, 0, -1⟩ else if idx = 10 then ⟨0, 0, 0, 0, -1, 0, 1, 0⟩ else ⟨0, 0, 0, 0, 1, 0, -1, 1⟩)
              else
                (if idx = 12 then ⟨0, 0, 0, 0, -1, 1, 0, 0⟩ else if idx = 13 then ⟨0, 0, 0, 0, 1, -1, 0, 1⟩ else if idx = 14 then ⟨0, 0, 0, 0, -1, -1, 1, 0⟩ else ⟨0, 0, 0, 0, 1, -1, -1, 1⟩)))
          else
            (if idx < 24 then
              (if idx < 20 then
                (if idx = 16 then ⟨0, 0, 0, -1, 0, 0, 0, 0⟩ else if idx = 17 then ⟨0, 0, 0, -1, 0, 0, 0, 1⟩ else if idx = 18 then ⟨0, 0, 0, -1, 0, 0, 1, 0⟩ else ⟨-2, -2, 0, -1, 0, 2, 1, -1⟩)
              else
                (if idx = 20 then ⟨0, 0, 0, -1, 0, 1, 0, 0⟩ else if idx = 21 then ⟨0, 0, 0, -1, 0, -1, 0, 1⟩ else if idx = 22 then ⟨0, 0, 0, 1, 0, -1, -1, 0⟩ else ⟨0, 0, 0, 1, 0, -1, -1, 1⟩))
            else
              (if idx < 28 then
                (if idx = 24 then ⟨0, 0, 0, -1, -1, 0, 0, 0⟩ else if idx = 25 then ⟨0, 0, 0, -1, -1, 0, 0, 1⟩ else if idx = 26 then ⟨0, 0, 0, -1, -1, 0, 1, 0⟩ else ⟨0, 0, 0, 1, 1, -2, -1, 1⟩)
              else
                (if idx = 28 then ⟨0, 0, 0, -1, -1, 1, 0, 0⟩ else if idx = 29 then ⟨0, 0, 0, 1, 1, -1, -2, 1⟩ else if idx = 30 then ⟨0, 0, 0, -1, -1, 1, 1, 0⟩ else ⟨0, 0, 0, 1, 1, -1, -1, 1⟩))))
        else
          (if idx < 48 then
            (if idx < 40 then
              (if idx < 36 then
                (if idx = 32 then ⟨0, 0, -1, 0, 0, 0, 0, 0⟩ else if idx = 33 then ⟨0, 0, 1, 0, 0, 0, -2, 1⟩ else if idx = 34 then ⟨0, 0, -1, 0, 0, 0, 1, 0⟩ else ⟨0, 0, 1, 0, 0, 0, -1, 1⟩)
              else
                (if idx = 36 then ⟨0, 0, -1, 0, 0, -1, 0, 0⟩ else if idx = 37 then ⟨0, 0, -1, 0, 0, -1, 0, 1⟩ else if idx = 38 then ⟨0, 0, -1, 0, 0, -1, 1, 0⟩ else ⟨0, 0, 1, 0, 0, -1, -1, 1⟩))
            else
              (if idx < 44 then
                (if idx = 40 then ⟨0, 0, -1, 0, 1, 0, 0, 0⟩ else if idx = 41 then ⟨0, 0, -1, 0, 1, -2, 0, 1⟩ else if idx = 42 then ⟨0, 0, 1, 0, -1, 0, -1, 0⟩ else ⟨0, 0, 1, 0, -1, 0, -1, 1⟩)
              else
                (if idx = 44 then ⟨0, 0, 1, 0, -1, 1, 0, 0⟩ else if idx = 45 then ⟨0, 0, -1, 0, 1, -1, 0, 1⟩ else if idx = 46 then ⟨0, 0, -1, 0, 1, -1, 1, 0⟩ else ⟨-2, -2, -1, 0, 1, 1, 1, -1⟩)))
          else
            (if idx < 56 then
              (if idx < 52 then
                (if idx = 48 then ⟨0, 0, 1, 1, 0, 0, -2, 0⟩ else if idx = 49 then ⟨-2, 0, -1, -1, 0, 0, 2, -1⟩ else if idx = 50 then ⟨0, 0, -1, -1, 0, 0, 1, 0⟩ else ⟨-2, -2, -1, -1, 0, 2, 1, -1⟩)
              else
                (if idx = 52 then ⟨0, 0, -1, 1, 0, -1, 0, 0⟩ else if idx = 53 then ⟨-2, 0, -1, -1, 0, 1, 2, -1⟩ else if idx = 54 then ⟨0, 0, 1, 1, 0, -1, -1, 0⟩ else ⟨0, 0, 1, 1, 0, -1, -1, 1⟩))
            else
              (if idx < 60 then
                (if idx = 56 then ⟨0, 0, -1, 1, 1, -2, 0, 0⟩ else if idx = 57 then ⟨-2, -2, -1, -1, 1, 2, 0, -1⟩ else if idx = 58 then ⟨0, 0, 1, 1, -1, 0, -1, 0⟩ else ⟨2, 2, 1, 1, -1, -2, -1, 1⟩)
              else
                (if idx = 60 then ⟨0, 0, 1, -1, -1, 1, 0, 0⟩ else if idx = 61 then ⟨-2, 0, -1, -1, -1, 1, 2, -1⟩ else if idx = 62 then ⟨-2, -2, -1, -1, 1, 1, 1, 0⟩ else ⟨-2, -2, -1, -1, 1, 1, 1, -1⟩)))))
      else
        (if idx < 96 then
          (if idx < 80 then
            (if idx < 72 then
              (if idx < 68 then
                (if idx = 64 then ⟨0, -1, 0, 0, 0, 0, 0, 0⟩ else if idx = 65 then ⟨0, 1, 0, 0, 0, -2, 0, 1⟩ else if idx = 66 then ⟨0, -1, 0, 0, 0, 0, -1, 0⟩ else ⟨0, -1, 0, 0, 0, 0, -1, 1⟩)
              else
                (if idx = 68 then ⟨0, -1, 0, 0, 0, 1, 0, 0⟩ else if idx = 69 then ⟨0, 1, 0, 0, 0, -1, 0, 1⟩ else if idx = 70 then ⟨0, 1, 0, 0, 0, -1, 1, 0⟩ else ⟨-2, -1, 0, 0, 0, 1, 1, -1⟩))
            else
              (if idx < 76 then
                (if idx = 72 then ⟨0, -1, 0, 0, 1, 0, 0, 0⟩ else if idx = 73 then ⟨0, -1, 0, 0, 1, 0, -2, 1⟩ else if idx = 74 then ⟨0, 1, 0, 0, -1, 0, 1, 0⟩ else ⟨0, -1, 0, 0, 1, 0, -1, 1⟩)
              else
                (if idx = 76 then ⟨0, 1, 0, 0, -1, -1, 0, 0⟩ else if idx = 77 then ⟨0, 1, 0, 0, -1, -1, 0, 1⟩ else if idx = 78 then ⟨0, 1, 0, 0, -1, -1, 1, 0⟩ else ⟨0, -1, 0, 0, 1, -1, -1, 1⟩)))
          else
            (if idx < 88 then
              (if idx < 84 then
                (if idx = 80 then ⟨0, 1, 0, 1, 0, -2, 0, 0⟩ else if idx = 81 then ⟨-2, -1, 0, -1, 0, 2, 0, -1⟩ else if idx = 82 then ⟨0, -1, 0, 1, 0, 0, -1, 0⟩ else ⟨2, 1, 0, 1, 0, -2, -1, 1⟩)
              else
                (if idx = 84 then ⟨0, -1, 0, -1, 0, 1, 0, 0⟩ else if idx = 85 then ⟨-2, -1, -2, -1, 0, 1, 2, -1⟩ else if idx = 86 then ⟨-2, -1, 0, -1, 0, 1, 1, 0⟩ else ⟨-2, -1, 0, -1, 0, 1, 1, -1⟩))
            else
              (if idx < 92 then
                (if idx = 88 then ⟨0, -1, 0, 1, 1, 0, -2, 0⟩ else if idx = 89 then ⟨-2, -1, -2, -1, 1, 0, 2, -1⟩ else if idx = 90 then ⟨0, 1, 0, -1, -1, 0, 1, 0⟩ else ⟨-2, -1, 0, -1, -1, 2, 1, -1⟩)
              else
                (if idx = 92 then ⟨0, 1, 0, 1, -1, -1, 0, 0⟩ else if idx = 93 then ⟨-2, -1, -2, -1, 1, 1, 2, -1⟩ else if idx = 94 then ⟨0, -1, 0, 1, 1, -1, -1, 0⟩ else ⟨0, -1, 0, 1, 1, -1, -1, 1⟩))))
        else
          (if idx < 112 then
            (if idx < 104 then
              (if idx < 100 then
                (if idx = 96 then ⟨0, 1, 1, 0, -2, 0, 0, 0⟩ else if idx = 97 then ⟨-2, -1, -1, -2, 0, 2, 2, -1⟩ else if idx = 98 then ⟨0, -1, 1, 0, 0, 0, -1, 0⟩ else ⟨0, -1, 1, 0, 0, 0, -1, 1⟩)
              else
                (if idx = 100 then ⟨0, -1, 1, 0, 0, 1, -2, 0⟩ else if idx = 101 then ⟨-2, -1, -1, -2, 0, 1, 2, -1⟩ else if idx = 102 then ⟨0, 1, -1, 0, 0, -1, 1, 0⟩ else ⟨-2, -1, -1, 0, 0, 1, 1, -1⟩))
            else
              (if idx < 108 then
                (if idx = 104 then ⟨0, -1, -1, 0, 1, 0, 0, 0⟩ else if idx = 105 then ⟨-2, -1, -1, -2, -1, 2, 2, -1⟩ else if idx = 106 then ⟨-2, -1, -1, 0, 1, 0, 1, 0⟩ else ⟨-2, -1, -1, 0, 1, 0, 1, -1⟩)
              else
                (if idx = 108 then ⟨-2, -1, -1, 0, 1, 1, 0, 0⟩ else if idx = 109 then ⟨-2, -1, -1, 0, 1, 1, 0, -1⟩ else if idx = 110 then ⟨0, -1, 1, 0, -1, 1, -1, 0⟩ else ⟨2, 1, 1, 0, -1, -1, -1, 1⟩)))
          else
            (if idx < 120 then
              (if idx < 116 then
                (if idx = 112 then ⟨-2, -1, -1, -1, 0, 2, 2, -2⟩ else if idx = 113 then ⟨-2, -1, -1, -1, 0, 2, 2, -1⟩ else if idx = 114 then ⟨0, -1, 1, 1, 0, 0, -1, 0⟩ else ⟨2, 1, 1, 1, 0, -2, -1, 1⟩)
              else
                (if idx = 116 then ⟨-2, -1, -1, -1, 0, 1, 2, -2⟩ else if idx = 117 then ⟨-2, -1, -1, -1, 0, 1, 2, -1⟩ else if idx = 118 then ⟨-2, -1, -1, -1, 0, 1, 1, 0⟩ else ⟨-2, -1, -1, -1, 0, 1, 1, -1⟩))
            else
              (if idx < 124 then
                (if idx = 120 then ⟨-2, -1, -1, -1, -1, 2, 2, -2⟩ else if idx = 121 then ⟨2, 1, 1, 1, -1, -2, -2, 1⟩ else if idx = 122 then ⟨-2, -1, -1, -1, 1, 0, 1, 0⟩ else ⟨2, 1, 1, 1, -1, -2, -1, 1⟩)
              else
                (if idx = 124 then ⟨-2, -1, -1, -1, 1, 1, 0, 0⟩ else if idx = 125 then ⟨-2, -1, -1, -1, 1, 1, 2, -1⟩ else if idx = 126 then ⟨-2, -1, -1, -1, 1, 1, 1, 0⟩ else ⟨2, 1, 1, 1, -1, -1, -1, 1⟩))))))
    else
      (if idx < 192 then
        (if idx < 160 then
          (if idx < 144 then
            (if idx < 136 then
              (if idx < 132 then
                (if idx = 128 then ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ else if idx = 129 then ⟨-1, 0, 0, 0, 0, 0, 0, -1⟩ else if idx = 130 then ⟨-1, 0, 0, 0, 0, 0, 1, 0⟩ else ⟨1, 0, 0, 0, 0, 0, -1, 1⟩)
              else
                (if idx = 132 then ⟨-1, 0, 0, 0, 0, 1, 0, 0⟩ else if idx = 133 then ⟨1, 0, 0, 0, 0, -1, 0, 1⟩ else if idx = 134 then ⟨-1, 0, 0, 0, 0, -1, 1, 0⟩ else ⟨1, 0, 0, 0, 0, -1, -1, 1⟩))
            else
              (if idx < 140 then
                (if idx = 136 then ⟨-1, 0, 0, 0, 1, 0, 0, 0⟩ else if idx = 137 then ⟨-3, -2, -2, -2, 1, 2, 2, -1⟩ else if idx = 138 then ⟨-1, 0, 0, 0, -1, 0, 1, 0⟩ else ⟨-1, 0, 0, 0, -1, 0, 1, -1⟩)
              else
                (if idx = 140 then ⟨-1, 0, 0, 0, -1, 1, 0, 0⟩ else if idx = 141 then ⟨-1, 0, 0, 0, -1, 1, 0, -1⟩ else if idx = 142 then ⟨-1, -2, 0, 0, 1, 1, -1, 0⟩ else ⟨1, 0, 0, 0, 1, -1, -1, 1⟩)))
          else
            (if idx < 152 then
              (if idx < 148 then
                (if idx = 144 then ⟨-1, 0, 0, -1, 0, 0, 0, 0⟩ else if idx = 145 then ⟨-1, 0, 0, -1, 0, 0, 0, 1⟩ else if idx = 146 then ⟨-1, 0, 0, -1, 0, 0, 1, 0⟩ else ⟨1, 0, 0, 1, 0, -2, -1, 1⟩)
              else
                (if idx = 148 then ⟨-1, 0, 0, -1, 0, 1, 0, 0⟩ else if idx = 149 then ⟨1, 0, 0, 1, 0, -1, -2, 1⟩ else if idx = 150 then ⟨-1, 0, 0, -1, 0, 1, 1, 0⟩ else ⟨1, 0, 0, 1, 0, -1, -1, 1⟩))
            else
              (if idx < 156 then
                (if idx = 152 then ⟨-3, -2, -2, -1, 1, 2, 2, -2⟩ else if idx = 153 then ⟨1, 0, 0, 1, 1, -2, -2, 1⟩ else if idx = 154 then ⟨-1, 0, 0, -1, -1, 0, 1, 0⟩ else ⟨1, 0, 0, 1, 1, -2, -1, 1⟩)
              else
                (if idx = 156 then ⟨-1, 0, 0, -1, -1, 1, 0, 0⟩ else if idx = 157 then ⟨-1, 0, 0, -1, -1, 1, 2, -1⟩ else if idx = 158 then ⟨-1, 0, 0, -1, -1, 1, 1, 0⟩ else ⟨1, 0, 0, 1, 1, -1, -1, 1⟩))))
        else
          (if idx < 176 then
            (if idx < 168 then
              (if idx < 164 then
                (if idx = 160 then ⟨-1, 0, -1, 0, 0, 0, 0, 0⟩ else if idx = 161 then ⟨-1, 0, -1, 0, 0, 0, 2, -1⟩ else if idx = 162 then ⟨-1, 0, -1, 0, 0, 0, 1, 0⟩ else ⟨1, 0, 1, 0, 0, 0, -1, 1⟩)
              else
                (if idx = 164 then ⟨-3, -2, -1, -2, 0, 3, 2, -2⟩ else if idx = 165 then ⟨1, 0, 1, 0, 0, -1, -2, 1⟩ else if idx = 166 then ⟨-1, 0, -1, 0, 0, -1, 1, 0⟩ else ⟨1, 0, 1, 0, 0, -1, -1, 1⟩))
            else
              (if idx < 172 then
                (if idx = 168 then ⟨-1, 0, -1, 0, 1, 0, 0, 0⟩ else if idx = 169 then ⟨1, 0, 1, 0, -1, 0, -2, 1⟩ else if idx = 170 then ⟨-1, 0, -1, 0, 1, 0, 1, 0⟩ else ⟨1, 0, 1, 0, -1, 0, -1, 1⟩)
              else
                (if idx = 172 then ⟨-1, 0, -1, 0, 1, -1, 0, 0⟩ else if idx = 173 then ⟨-1, 0, -1, 0, 1, -1, 0, 1⟩ else if idx = 174 then ⟨-1, 0, -1, 0, 1, -1, 1, 0⟩ else ⟨1, 0, 1, 0, -1, -1, -1, 1⟩)))
          else
            (if idx < 184 then
              (if idx < 180 then
                (if idx = 176 then ⟨1, 0, 1, 1, 0, 0, -2, 0⟩ else if idx = 177 then ⟨-1, 0, -1, -1, 0, 0, 2, -1⟩ else if idx = 178 then ⟨-1, 0, -1, -1, 0, 0, 1, 0⟩ else ⟨1, 0, 1, 1, 0, -2, -1, 1⟩)
              else
                (if idx = 180 then ⟨1, 0, 1, 1, 0, -1, -2, 0⟩ else if idx = 181 then ⟨-1, 0, -1, -1, 0, 1, 2, -1⟩ else if idx = 182 then ⟨-1, 0, -1, -1, 0, 1, 1, 0⟩ else ⟨1, 0, 1, 1, 0, -1, -1, 1⟩))
            else
              (if idx < 188 then
                (if idx = 184 then ⟨1, 0, 1, 1, -1, 0, -2, 0⟩ else if idx = 185 then ⟨-1, 0, -1, -1, -1, 0, 2, -1⟩ else if idx = 186 then ⟨-1, 0, -1, -1, 1, 0, 1, 0⟩ else ⟨-3, -2, -1, -1, 1, 2, 1, -1⟩)
              else
                (if idx = 188 then ⟨-1, 0, -1, 1, 1, -1, 0, 0⟩ else if idx = 189 then ⟨-1, 0, -1, -1, -1, 1, 2, -1⟩ else if idx = 190 then ⟨1, 0, 1, 1, -1, -1, -1, 0⟩ else ⟨1, 0, 1, 1, -1, -1, -1, 1⟩)))))
      else
        (if idx < 224 then
          (if idx < 208 then
            (if idx < 200 then
              (if idx < 196 then
                (if idx = 192 then ⟨-1, -1, 0, 0, 0, 0, 0, 0⟩ else if idx = 193 then ⟨1, 1, 0, 0, 0, -2, 0, 1⟩ else if idx = 194 then ⟨-1, -1, 0, 0, 0, 0, 1, 0⟩ else ⟨-1, -1, 0, 0, 0, 0, 1, -1⟩)
              else
                (if idx = 196 then ⟨-1, -1, 0, 0, 0, 1, 0, 0⟩ else if idx = 197 then ⟨1, 1, 0, 0, 0, -1, 0, 1⟩ else if idx = 198 then ⟨-1, -1, 0, 0, 0, 1, -1, 0⟩ else ⟨1, 1, 0, 0, 0, -1, -1, 1⟩))
            else
              (if idx < 204 then
                (if idx = 200 then ⟨-1, -1, 0, 0, 1, 0, 0, 0⟩ else if idx = 201 then ⟨1, 1, 0, 0, -1, -2, 0, 1⟩ else if idx = 202 then ⟨-1, -1, 0, 0, 1, 0, -1, 0⟩ else ⟨-1, -1, 0, 0, 1, 0, -1, 1⟩)
              else
                (if idx = 204 then ⟨-1, -1, 0, 0, 1, 1, 0, 0⟩ else if idx = 205 then ⟨1, 1, 0, 0, -1, -1, 0, 1⟩ else if idx = 206 then ⟨1, 1, 0, 0, -1, -1, 1, 0⟩ else ⟨-1, -1, 0, 0, -1, 1, 1, -1⟩)))
          else
            (if idx < 216 then
              (if idx < 212 then
                (if idx = 208 then ⟨1, 1, 0, 1, 0, -2, 0, 0⟩ else if idx = 209 then ⟨1, 1, 0, 1, 0, -2, 0, 1⟩ else if idx = 210 then ⟨-1, -1, 0, -1, 0, 0, 1, 0⟩ else ⟨1, 1, 0, 1, 0, -2, -1, 1⟩)
              else
                (if idx = 212 then ⟨-1, -1, 0, -1, 0, 1, 0, 0⟩ else if idx = 213 then ⟨-1, -1, 0, -1, 0, 1, 0, -1⟩ else if idx = 214 then ⟨-1, -1, 0, -1, 0, 1, 1, 0⟩ else ⟨1, 1, 0, 1, 0, -1, -1, 1⟩))
            else
              (if idx < 220 then
                (if idx = 216 then ⟨1, 1, 0, 1, -1, -2, 0, 0⟩ else if idx = 217 then ⟨-1, -1, 0, -1, -1, 2, 0, -1⟩ else if idx = 218 then ⟨-1, -1, 0, 1, 1, 0, -1, 0⟩ else ⟨1, 1, 0, 1, 1, -2, -1, 1⟩)
              else
                (if idx = 220 then ⟨-1, -1, 0, -1, 1, 1, 0, 0⟩ else if idx = 221 then ⟨-3, -1, -2, -1, 1, 1, 2, -1⟩ else if idx = 222 then ⟨-1, -1, 0, -1, -1, 1, 1, 0⟩ else ⟨-1, -1, 0, -1, -1, 1, 1, -1⟩))))
        else
          (if idx < 240 then
            (if idx < 232 then
              (if idx < 228 then
                (if idx = 224 then ⟨1, 1, 1, 0, -2, 0, 0, 0⟩ else if idx = 225 then ⟨-3, -1, -1, -2, 0, 2, 2, -1⟩ else if idx = 226 then ⟨-1, -1, -1, 0, 0, 0, 1, 0⟩ else ⟨-1, -1, -1, 0, 0, 0, 1, -1⟩)
              else
                (if idx = 228 then ⟨-1, -1, -1, 0, 0, 1, 0, 0⟩ else if idx = 229 then ⟨-1, -1, -1, 0, 0, 1, 0, -1⟩ else if idx = 230 then ⟨-1, -1, 1, 0, 0, 1, -1, 0⟩ else ⟨1, 1, 1, 0, 0, -1, -1, 1⟩))
            else
              (if idx < 236 then
                (if idx = 232 then ⟨-1, -1, -1, 0, 1, 0, 0, 0⟩ else if idx = 233 then ⟨-1, -1, -1, 0, 1, 0, 0, -1⟩ else if idx = 234 then ⟨-1, -1, -1, 0, 1, 0, 1, 0⟩ else ⟨1, 1, 1, 0, -1, 0, -1, 1⟩)
              else
                (if idx = 236 then ⟨-1, -1, -1, 0, 1, 1, 0, 0⟩ else if idx = 237 then ⟨1, 1, 1, 0, -1, -1, 0, 1⟩ else if idx = 238 then ⟨-1, -1, -1, 0, 1, -1, 1, 0⟩ else ⟨1, 1, 1, 0, -1, -1, -1, 1⟩)))
          else
            (if idx < 248 then
              (if idx < 244 then
                (if idx = 240 then ⟨-3, -1, -1, -1, 0, 2, 2, -2⟩ else if idx = 241 then ⟨1, 1, 1, 1, 0, -2, -2, 1⟩ else if idx = 242 then ⟨-1, -1, -1, -1, 0, 0, 1, 0⟩ else ⟨1, 1, 1, 1, 0, -2, -1, 1⟩)
              else
                (if idx = 244 then ⟨-1, -1, -1, -1, 0, 1, 0, 0⟩ else if idx = 245 then ⟨-1, -1, -1, -1, 0, 1, 2, -1⟩ else if idx = 246 then ⟨-1, -1, -1, -1, 0, 1, 1, 0⟩ else ⟨1, 1, 1, 1, 0, -1, -1, 1⟩))
            else
              (if idx < 252 then
                (if idx = 248 then ⟨-1, -1, -1, -1, 1, 0, 0, 0⟩ else if idx = 249 then ⟨-1, -1, -1, -1, 1, 0, 0, 1⟩ else if idx = 250 then ⟨-1, -1, -1, -1, 1, 0, 1, 0⟩ else ⟨1, 1, 1, 1, -1, -2, -1, 1⟩)
              else
                (if idx = 252 then ⟨-1, -1, -1, -1, 1, 1, 0, 0⟩ else if idx = 253 then ⟨1, 1, 1, 1, -1, -1, -2, 1⟩ else if idx = 254 then ⟨-1, -1, -1, -1, 1, 1, 1, 0⟩ else ⟨1, 1, 1, 1, -1, -1, -1, 1⟩)))))))

def remPi2 (x : OctInt) : OctInt := remPi2At (cosetIdxPi2 x)
def remPi3 (x : OctInt) : OctInt := remPi3At (cosetIdxPi3 x)
def rem2 (x : OctInt) : OctInt := rem2At (cosetIdx2 x)

def signedRemPi2 (x : OctInt) : OctInt :=
  let r := remPi2 x
  if octDoubledDot x r < 0 then octNeg r else r

def signedRem2 (x : OctInt) : OctInt :=
  let r := rem2 x
  if octDoubledDot x r < 0 then octNeg r else r

def octIsDivPi2 (x : OctInt) : Bool :=
  let p := octMul x octPi2Conj
  decide (p.c0 % 2 = 0 ∧ p.c1 % 2 = 0 ∧ p.c2 % 2 = 0 ∧ p.c3 % 2 = 0)

def octIsDivPi3 (x : OctInt) : Bool :=
  let p := octMul x octPi3Conj
  decide (p.c0 % 3 = 0 ∧ p.c1 % 3 = 0 ∧ p.c2 % 3 = 0 ∧ p.c4 % 3 = 0)

def octIsDivTwo (x : OctInt) : Bool :=
  decide (x.c0 % 2 = 0 ∧ x.c1 % 2 = 0 ∧ x.c2 % 2 = 0 ∧ x.c3 % 2 = 0 ∧
    x.c4 % 2 = 0 ∧ x.c5 % 2 = 0 ∧ x.c6 % 2 = 0 ∧ x.c7 % 2 = 0)

def octDivPi2R (x : OctInt) : OctInt :=
  let p := octMul x octPi2Conj
  ⟨p.c0 / 2, p.c1 / 2, p.c2 / 2, p.c3 / 2, p.c4 / 2, p.c5 / 2, p.c6 / 2, p.c7 / 2⟩

def octDivPi3R (x : OctInt) : OctInt :=
  let p := octMul x octPi3Conj
  ⟨p.c0 / 3, p.c1 / 3, p.c2 / 3, p.c3 / 3, p.c4 / 3, p.c5 / 3, p.c6 / 3, p.c7 / 3⟩

def octDivTwoR (x : OctInt) : OctInt :=
  ⟨x.c0 / 2, x.c1 / 2, x.c2 / 2, x.c3 / 2, x.c4 / 2, x.c5 / 2, x.c6 / 2, x.c7 / 2⟩

private theorem remPi2At_check :
    allLt 16 (fun i =>
      let r := remPi2At i
      decide (octNorm r ≤ 1 ∧ cosetIdxPi2 r = i)) = true := by
  decide

private theorem remPi3At_check :
    allLt 81 (fun i =>
      let r := remPi3At i
      decide (octNorm r ≤ 1 ∧ cosetIdxPi3 r = i)) = true := by
  decide

private def rem2RowPred (hi lo : ℕ) : Bool :=
  let i := 16 * hi + lo
  let r := rem2At i
  decide (octNorm r ≤ 2 ∧ cosetIdx2 r = i)

private theorem rem2At_check :
    allLt 16 (fun hi => allLt 16 (fun lo => rem2RowPred hi lo)) = true := by
  decide

private theorem rem2At_spec_of_lt {i : ℕ} (hi : i < 256) :
    octNorm (rem2At i) ≤ 2 ∧ cosetIdx2 (rem2At i) = i := by
  have h1 : allLt 16 (fun lo => rem2RowPred (i / 16) lo) = true :=
    allLt_sound rem2At_check (i / 16) (by omega)
  have h2 : rem2RowPred (i / 16) (i % 16) = true :=
    allLt_sound h1 (i % 16) (by omega)
  dsimp [rem2RowPred] at h2
  rw [show 16 * (i / 16) + i % 16 = i by omega] at h2
  exact of_decide_eq_true h2

private def checkUnits240 (P : OctInt → Bool) : Bool :=
  axialUnits16.all P &&
    hammingSupports14.all fun q =>
      signQuads16.all fun s => P (fromDoubled (halfUnitDoubled q s))

private theorem checkUnits240_sound {P : OctInt → Bool} (h : checkUnits240 P = true) :
    ∀ u ∈ octUnits240, P u = true := by
  have hpair := Bool.and_eq_true_iff.mp h
  intro u hu
  rw [octUnits240, List.mem_append] at hu
  rcases hu with hax | hhm
  · exact List.all_eq_true.mp hpair.1 u hax
  · rw [List.mem_flatMap] at hhm
    obtain ⟨q, hq, hsm⟩ := hhm
    rw [List.mem_map] at hsm
    obtain ⟨s, hs, rfl⟩ := hsm
    exact List.all_eq_true.mp (List.all_eq_true.mp hpair.2 q hq) s hs

private theorem rem2_units_norm_check :
    checkUnits240 (fun u => decide (octNorm (rem2 u) = 1)) = true := by
  decide

theorem cosetIdxPi2_lt (x : OctInt) : cosetIdxPi2 x < 16 := by
  dsimp [cosetIdxPi2]; omega

theorem cosetIdxPi3_lt (x : OctInt) : cosetIdxPi3 x < 81 := by
  dsimp [cosetIdxPi3]; omega

theorem cosetIdx2_lt (x : OctInt) : cosetIdx2 x < 256 := by
  dsimp [cosetIdx2]; omega

theorem remPi2_spec (x : OctInt) :
    octNorm (remPi2 x) ≤ 1 ∧ octDvdR octPi2 (octSub x (remPi2 x)) := by
  have hc := of_decide_eq_true (allLt_sound remPi2At_check (cosetIdxPi2 x) (cosetIdxPi2_lt x))
  refine ⟨hc.1, ?_⟩
  rw [octDvdR_pi2_iff]
  have hsub : octMul (octSub x (remPi2 x)) octPi2Conj =
      octSub (octMul x octPi2Conj) (octMul (remPi2 x) octPi2Conj) := octSub_mul _ _ _
  rw [hsub]
  have hidx : cosetIdxPi2 (remPi2 x) = cosetIdxPi2 x := hc.2
  dsimp [cosetIdxPi2] at hidx
  dsimp [octSub]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem signedRemPi2_spec (x : OctInt) :
    octNorm (signedRemPi2 x) ≤ 1 ∧ 0 ≤ octDoubledDot x (signedRemPi2 x) ∧
    octDvdR octPi2 (octSub x (signedRemPi2 x)) := by
  have hs := remPi2_spec x
  dsimp [signedRemPi2]
  by_cases hneg : octDoubledDot x (remPi2 x) < 0
  · simp only [hneg, ↓reduceIte]
    have hdot : octDoubledDot x (octNeg (remPi2 x)) = -octDoubledDot x (remPi2 x) := by
      dsimp [octDoubledDot, toDoubled, octNeg]; ring
    refine ⟨by rw [octNorm_neg]; exact hs.1, by linarith, ?_⟩
    obtain ⟨q, hq⟩ := hs.2
    have hneg_r : octNeg (remPi2 x) = octSub (remPi2 x) (octScale 2 (remPi2 x)) := by
      ext <;> dsimp [octNeg, octSub, octScale] <;> ring
    have h2 : octScale 2 (remPi2 x) = octMul (octMul (remPi2 x) octPi2Conj) octPi2 := by
      rw [← show octConj octPi2Conj = octPi2 by decide, octMul_assoc_conj_right,
        show octNorm octPi2Conj = 2 by decide]
    refine ⟨octAdd q (octMul (remPi2 x) octPi2Conj), ?_⟩
    rw [octAdd_mul, hq, ← h2]
    ext <;> dsimp [octAdd, octSub, octScale, octNeg] <;> ring
  · simp only [hneg, ↓reduceIte]
    exact ⟨hs.1, by omega, hs.2⟩

theorem remPi3_spec (x : OctInt) :
    octNorm (remPi3 x) ≤ 1 ∧ octDvdR octPi3 (octSub x (remPi3 x)) := by
  have hc := of_decide_eq_true (allLt_sound remPi3At_check (cosetIdxPi3 x) (cosetIdxPi3_lt x))
  refine ⟨hc.1, ?_⟩
  rw [octDvdR_pi3_iff]
  have hsub : octMul (octSub x (remPi3 x)) octPi3Conj =
      octSub (octMul x octPi3Conj) (octMul (remPi3 x) octPi3Conj) := octSub_mul _ _ _
  rw [hsub]
  have hidx : cosetIdxPi3 (remPi3 x) = cosetIdxPi3 x := hc.2
  dsimp [cosetIdxPi3] at hidx
  dsimp [octSub]
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem bit_pair_eq {a b x y : ℕ} (ha : a < 2) (hb : b < 2)
    (h : 2 * x + a = 2 * y + b) : a = b ∧ x = y := by omega

private theorem octSub_mod2_of_idx_eq
    {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℤ}
    (h : (a0 % 2).toNat * 128 + (a1 % 2).toNat * 64 + (a2 % 2).toNat * 32 +
      (a3 % 2).toNat * 16 + (a4 % 2).toNat * 8 + (a5 % 2).toNat * 4 +
      (a6 % 2).toNat * 2 + (a7 % 2).toNat =
      (b0 % 2).toNat * 128 + (b1 % 2).toNat * 64 + (b2 % 2).toNat * 32 +
      (b3 % 2).toNat * 16 + (b4 % 2).toNat * 8 + (b5 % 2).toNat * 4 +
      (b6 % 2).toNat * 2 + (b7 % 2).toNat) :
    (b0 - a0) % 2 = 0 ∧ (b1 - a1) % 2 = 0 ∧ (b2 - a2) % 2 = 0 ∧ (b3 - a3) % 2 = 0 ∧
    (b4 - a4) % 2 = 0 ∧ (b5 - a5) % 2 = 0 ∧ (b6 - a6) % 2 = 0 ∧ (b7 - a7) % 2 = 0 := by
  have hb : ∀ z : ℤ, (z % 2).toNat < 2 := by intro z; omega
  have heq_of_bit : ∀ u v : ℤ, (u % 2).toNat = (v % 2).toNat → (v - u) % 2 = 0 := by
    intro u v huv; omega
  set u0 := (a0 % 2).toNat; set u1 := (a1 % 2).toNat; set u2 := (a2 % 2).toNat; set u3 := (a3 % 2).toNat
  set u4 := (a4 % 2).toNat; set u5 := (a5 % 2).toNat; set u6 := (a6 % 2).toNat; set u7 := (a7 % 2).toNat
  set v0 := (b0 % 2).toNat; set v1 := (b1 % 2).toNat; set v2 := (b2 % 2).toNat; set v3 := (b3 % 2).toNat
  set v4 := (b4 % 2).toNat; set v5 := (b5 % 2).toNat; set v6 := (b6 % 2).toNat; set v7 := (b7 % 2).toNat
  have h1 : 2 * (u0 * 64 + u1 * 32 + u2 * 16 + u3 * 8 + u4 * 4 + u5 * 2 + u6) + u7 =
      2 * (v0 * 64 + v1 * 32 + v2 * 16 + v3 * 8 + v4 * 4 + v5 * 2 + v6) + v7 := by omega
  obtain ⟨e7, h2⟩ := bit_pair_eq (hb a7) (hb b7) h1
  have h2' : 2 * (u0 * 32 + u1 * 16 + u2 * 8 + u3 * 4 + u4 * 2 + u5) + u6 =
      2 * (v0 * 32 + v1 * 16 + v2 * 8 + v3 * 4 + v4 * 2 + v5) + v6 := by omega
  obtain ⟨e6, h3⟩ := bit_pair_eq (hb a6) (hb b6) h2'
  have h3' : 2 * (u0 * 16 + u1 * 8 + u2 * 4 + u3 * 2 + u4) + u5 =
      2 * (v0 * 16 + v1 * 8 + v2 * 4 + v3 * 2 + v4) + v5 := by omega
  obtain ⟨e5, h4⟩ := bit_pair_eq (hb a5) (hb b5) h3'
  have h4' : 2 * (u0 * 8 + u1 * 4 + u2 * 2 + u3) + u4 =
      2 * (v0 * 8 + v1 * 4 + v2 * 2 + v3) + v4 := by omega
  obtain ⟨e4, h5⟩ := bit_pair_eq (hb a4) (hb b4) h4'
  have h5' : 2 * (u0 * 4 + u1 * 2 + u2) + u3 =
      2 * (v0 * 4 + v1 * 2 + v2) + v3 := by omega
  obtain ⟨e3, h6⟩ := bit_pair_eq (hb a3) (hb b3) h5'
  have h6' : 2 * (u0 * 2 + u1) + u2 = 2 * (v0 * 2 + v1) + v2 := by omega
  obtain ⟨e2, h7⟩ := bit_pair_eq (hb a2) (hb b2) h6'
  have h7' : 2 * u0 + u1 = 2 * v0 + v1 := by omega
  obtain ⟨e1, e0⟩ := bit_pair_eq (hb a1) (hb b1) h7'
  exact ⟨heq_of_bit a0 b0 e0, heq_of_bit a1 b1 e1, heq_of_bit a2 b2 e2, heq_of_bit a3 b3 e3,
    heq_of_bit a4 b4 e4, heq_of_bit a5 b5 e5, heq_of_bit a6 b6 e6, heq_of_bit a7 b7 e7⟩

theorem rem2_spec (x : OctInt) :
    octNorm (rem2 x) ≤ 2 ∧ octDvdR octTwo (octSub x (rem2 x)) := by
  have hc := rem2At_spec_of_lt (cosetIdx2_lt x)
  change octNorm (rem2 x) ≤ 2 ∧ cosetIdx2 (rem2 x) = cosetIdx2 x at hc
  refine ⟨hc.1, ?_⟩
  rw [octDvdR_two_iff]
  have hidx := hc.2
  generalize rem2 x = r at hidx ⊢
  dsimp [cosetIdx2] at hidx
  dsimp [octSub]
  exact octSub_mod2_of_idx_eq hidx

theorem signedRem2_spec (x : OctInt) :
    octNorm (signedRem2 x) ≤ 2 ∧ 0 ≤ octDoubledDot x (signedRem2 x) ∧
    octDvdR octTwo (octSub x (signedRem2 x)) := by
  have hs := rem2_spec x
  dsimp [signedRem2]
  by_cases hneg : octDoubledDot x (rem2 x) < 0
  · simp only [hneg, ↓reduceIte]
    have hdot : octDoubledDot x (octNeg (rem2 x)) = -octDoubledDot x (rem2 x) := by
      dsimp [octDoubledDot, toDoubled, octNeg]; ring
    refine ⟨by rw [octNorm_neg]; exact hs.1, by linarith, ?_⟩
    rw [octDvdR_two_iff] at hs ⊢
    rcases hs.2 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    dsimp [octSub, octNeg] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · simp only [hneg, ↓reduceIte]
    exact ⟨hs.1, by omega, hs.2⟩

theorem signedRem2_unit_norm {x : OctInt} (hx : octNorm x = 1) :
    octNorm (signedRem2 x) = 1 := by
  have hmem := (mem_octUnits240_iff x).mpr hx
  have h1 := of_decide_eq_true (checkUnits240_sound rem2_units_norm_check x hmem)
  dsimp [signedRem2]
  by_cases hneg : octDoubledDot x (rem2 x) < 0
  · simp only [hneg, ↓reduceIte]; rw [octNorm_neg, h1]
  · simp only [hneg, ↓reduceIte]; exact h1

private theorem octNorm_divPi2 {y : OctInt} (hy : octDvdR octPi2 y) :
    2 * octNorm (octDivPi2R y) = octNorm y := by
  obtain ⟨q, hq⟩ := hy
  have hp : octMul y octPi2Conj = octScale 2 q := by
    rw [← hq, show octPi2Conj = octConj octPi2 by decide, octMul_assoc_conj_right]
    have hn : octNorm octPi2 = 2 := by decide
    rw [hn]
  have hdiv : octDivPi2R y = q := by
    dsimp [octDivPi2R]; rw [hp]
    ext <;> dsimp [octScale] <;> omega
  rw [hdiv, ← hq, octNorm_mul, show octNorm octPi2 = 2 by decide]; ring

private theorem octNorm_divPi3 {y : OctInt} (hy : octDvdR octPi3 y) :
    3 * octNorm (octDivPi3R y) = octNorm y := by
  obtain ⟨q, hq⟩ := hy
  have hp : octMul y octPi3Conj = octScale 3 q := by
    rw [← hq, show octPi3Conj = octConj octPi3 by decide, octMul_assoc_conj_right]
    have hn : octNorm octPi3 = 3 := by decide
    rw [hn]
  have hdiv : octDivPi3R y = q := by
    dsimp [octDivPi3R]; rw [hp]
    ext <;> dsimp [octScale] <;> omega
  rw [hdiv, ← hq, octNorm_mul, show octNorm octPi3 = 3 by decide]; ring

private theorem octNorm_divTwo {y : OctInt} (hy : octDvdR octTwo y) :
    4 * octNorm (octDivTwoR y) = octNorm y := by
  obtain ⟨q, hq⟩ := hy
  have h2 : octMul q octTwo = octScale 2 q := by
    ext <;> dsimp [octMul, octTwo, octScale] <;> ring
  rw [h2] at hq
  have hdiv : octDivTwoR y = q := by
    dsimp [octDivTwoR]; rw [← hq]
    ext <;> dsimp [octScale] <;> omega
  rw [hdiv, ← hq, h2.symm, octNorm_mul, show octNorm octTwo = 4 by decide]; ring

private theorem octMul_pi2Conj_add_mul (a b : OctInt) :
    octMul (octAdd a (octMul b octPi2)) octPi2Conj = octAdd (octMul a octPi2Conj) (octScale 2 b) := by
  rw [octAdd_mul, show octPi2Conj = octConj octPi2 by decide, octMul_assoc_conj_right,
    show octNorm octPi2 = 2 by decide]

private theorem octMul_pi3Conj_add_mul (a b : OctInt) :
    octMul (octAdd a (octMul b octPi3)) octPi3Conj = octAdd (octMul a octPi3Conj) (octScale 3 b) := by
  rw [octAdd_mul, show octPi3Conj = octConj octPi3 by decide, octMul_assoc_conj_right,
    show octNorm octPi3 = 3 by decide]

private def mulPi2ConjFast (x : OctInt) : OctInt :=
  ⟨x.c0 + x.c1 - x.c2 - x.c3 + x.c7,
   -x.c0 + x.c1 - x.c2 - x.c3 - x.c4 - x.c5 - x.c6,
   -x.c4 + x.c7,
   -x.c5,
   2 * x.c2 + 2 * x.c4 + x.c6,
   2 * x.c3 + 2 * x.c5,
   -2 * x.c7,
   x.c6 + 2 * x.c7⟩

private theorem mulPi2ConjFast_eq (x : OctInt) : octMul x octPi2Conj = mulPi2ConjFast x := by
  ext <;> dsimp [octMul, octPi2Conj, mulPi2ConjFast] <;> ring

private def mulPi3ConjFast (x : OctInt) : OctInt :=
  ⟨x.c0 + 2 * x.c2 + 3 * x.c3 + x.c4 + x.c5 + 2 * x.c6,
   x.c0 + 2 * x.c1 + x.c2 + 2 * x.c3 + 2 * x.c4 + 2 * x.c5 + 2 * x.c6 + x.c7,
   -x.c0 + x.c1 + 2 * x.c2 + x.c3 + x.c4 - x.c7,
   3 * x.c3 + x.c5 + x.c6,
   -2 * x.c1 - 2 * x.c2 - x.c4 - x.c5 - x.c6,
   -4 * x.c3 - x.c5 - 2 * x.c6 - 2 * x.c7,
   -2 * x.c3 + x.c6 + 2 * x.c7,
   2 * x.c3 + x.c5 + x.c7⟩

private theorem mulPi3ConjFast_eq (x : OctInt) : octMul x octPi3Conj = mulPi3ConjFast x := by
  ext <;> dsimp [octMul, octPi3Conj, mulPi3ConjFast] <;> ring

-- --- Collatz Step Definitions (`mod π_2`, `mod π_3`, `mod 2`, & Associator Variants) ---

def octStepPi2 (m x : OctInt) : OctInt :=
  if octIsDivPi2 x then octDivPi2R x
  else
    let y := octMul m x
    octDivPi2R (octSub y (signedRemPi2 y))

def octStepPi3 (m x : OctInt) : OctInt :=
  if octIsDivPi3 x then octDivPi3R x
  else
    let y := octMul m x
    octDivPi3R (octSub y (remPi3 y))

def octStepTwo (m x : OctInt) : OctInt :=
  if octIsDivTwo x then octDivTwoR x
  else
    let y := octMul m x
    octDivTwoR (octSub y (signedRem2 y))

def octStepPi2AssocL (u x : OctInt) : OctInt :=
  if octIsDivPi2 x then octDivPi2R x
  else
    let y := octMul u x
    if octIsDivPi2 (octAdd y octOne) && decide (0 ≤ octDoubledDot y (octNeg octOne)) then
      octDivPi2R (octAdd y octOne)
    else
      octDivPi2R (octSub y (signedRemPi2 y))

def octStepPi2AssocR (u x : OctInt) : OctInt :=
  if octIsDivPi2 x then octDivPi2R x
  else
    let uinv := octConj u
    if octIsDivPi2 (octAdd x uinv) && decide (0 ≤ octDoubledDot x (octNeg uinv)) then
      octMul u (octDivPi2R (octAdd x uinv))
    else
      octMul u (octDivPi2R (octSub x (signedRemPi2 x)))

def octStepPi3RightMul (u x : OctInt) : OctInt :=
  if octIsDivPi3 x then octDivPi3R x
  else
    let y := octMul x u
    octDivPi3R (octSub y (remPi3 y))

-- --- Universal Norm Contraction (`octNorm_step_lt`) for ALL 240 Units ---

theorem octNorm_stepPi2_lt {u : OctInt} (hu : octNorm u = 1) :
    (∀ x : OctInt, 1 < octNorm x → octNorm (octStepPi2 u x) < octNorm x) ∧
    (∀ x : OctInt, octNorm x ≤ 1 → octNorm (octStepPi2 u x) ≤ 1) := by
  have hstep : ∀ x : OctInt, 2 * octNorm (octStepPi2 u x) ≤ octNorm x + 1 := by
    intro x
    by_cases hdiv : octIsDivPi2 x = true
    · unfold octStepPi2
      simp only [hdiv, ↓reduceIte]
      have hd : octDvdR octPi2 x := (octDvdR_pi2_iff x).mpr (of_decide_eq_true (by simpa [octIsDivPi2] using hdiv))
      rw [octNorm_divPi2 hd]
      have := octNorm_nonneg x; omega
    · have hf : octIsDivPi2 x = false := Bool.eq_false_iff.mpr hdiv
      unfold octStepPi2
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      set y := octMul u x
      obtain ⟨hr_le, hdot, hd⟩ := signedRemPi2_spec y
      rw [octNorm_divPi2 hd]
      have hsub := octDot_sub_norm y (signedRemPi2 y)
      have hy : octNorm y = octNorm x := by rw [octNorm_mul, hu, one_mul]
      linarith
  refine ⟨fun x hx => by have := hstep x; omega, fun x hx => by have := hstep x; omega⟩

theorem octNorm_stepPi2AssocL_lt {u : OctInt} (hu : octNorm u = 1) :
    (∀ x : OctInt, 1 < octNorm x → octNorm (octStepPi2AssocL u x) < octNorm x) ∧
    (∀ x : OctInt, octNorm x ≤ 1 → octNorm (octStepPi2AssocL u x) ≤ 1) := by
  have hstep : ∀ x : OctInt, 2 * octNorm (octStepPi2AssocL u x) ≤ octNorm x + 1 := by
    intro x
    by_cases hdiv : octIsDivPi2 x = true
    · unfold octStepPi2AssocL
      simp only [hdiv, ↓reduceIte]
      have hd : octDvdR octPi2 x := (octDvdR_pi2_iff x).mpr (of_decide_eq_true (by simpa [octIsDivPi2] using hdiv))
      rw [octNorm_divPi2 hd]
      have := octNorm_nonneg x; omega
    · have hf : octIsDivPi2 x = false := Bool.eq_false_iff.mpr hdiv
      unfold octStepPi2AssocL
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      set y := octMul u x
      by_cases hplus : (octIsDivPi2 (octAdd y octOne) && decide (0 ≤ octDoubledDot y (octNeg octOne))) = true
      · simp only [hplus, ↓reduceIte]
        have ⟨hp1, hp2⟩ := Bool.and_eq_true_iff.mp hplus
        have hd : octDvdR octPi2 (octAdd y octOne) :=
          (octDvdR_pi2_iff _).mpr (of_decide_eq_true (by simpa [octIsDivPi2] using hp1))
        have hdot : 0 ≤ octDoubledDot y (octNeg octOne) := of_decide_eq_true hp2
        rw [octNorm_divPi2 hd]
        have heq : octAdd y octOne = octSub y (octNeg octOne) := by
          ext <;> dsimp [octAdd, octSub, octNeg, octOne] <;> ring
        rw [heq]
        have hsub := octDot_sub_norm y (octNeg octOne)
        have hnone : octNorm (octNeg octOne) = 1 := by decide
        have hy : octNorm y = octNorm x := by rw [octNorm_mul, hu, one_mul]
        linarith
      · have hpf : (octIsDivPi2 (octAdd y octOne) && decide (0 ≤ octDoubledDot y (octNeg octOne))) = false :=
          Bool.eq_false_iff.mpr hplus
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hr_le, hdot, hd⟩ := signedRemPi2_spec y
        rw [octNorm_divPi2 hd]
        have hsub := octDot_sub_norm y (signedRemPi2 y)
        have hy : octNorm y = octNorm x := by rw [octNorm_mul, hu, one_mul]
        linarith
  refine ⟨fun x hx => by have := hstep x; omega, fun x hx => by have := hstep x; omega⟩

theorem octNorm_stepPi2AssocR_lt {u : OctInt} (hu : octNorm u = 1) :
    (∀ x : OctInt, 1 < octNorm x → octNorm (octStepPi2AssocR u x) < octNorm x) ∧
    (∀ x : OctInt, octNorm x ≤ 1 → octNorm (octStepPi2AssocR u x) ≤ 1) := by
  have hstep : ∀ x : OctInt, 2 * octNorm (octStepPi2AssocR u x) ≤ octNorm x + 1 := by
    intro x
    by_cases hdiv : octIsDivPi2 x = true
    · unfold octStepPi2AssocR
      simp only [hdiv, ↓reduceIte]
      have hd : octDvdR octPi2 x := (octDvdR_pi2_iff x).mpr (of_decide_eq_true (by simpa [octIsDivPi2] using hdiv))
      rw [octNorm_divPi2 hd]
      have := octNorm_nonneg x; omega
    · have hf : octIsDivPi2 x = false := Bool.eq_false_iff.mpr hdiv
      unfold octStepPi2AssocR
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      by_cases hplus : (octIsDivPi2 (octAdd x (octConj u)) &&
          decide (0 ≤ octDoubledDot x (octNeg (octConj u)))) = true
      · simp only [hplus, ↓reduceIte]
        have ⟨hp1, hp2⟩ := Bool.and_eq_true_iff.mp hplus
        have hd : octDvdR octPi2 (octAdd x (octConj u)) :=
          (octDvdR_pi2_iff _).mpr (of_decide_eq_true (by simpa [octIsDivPi2] using hp1))
        have hdot : 0 ≤ octDoubledDot x (octNeg (octConj u)) := of_decide_eq_true hp2
        rw [octNorm_mul, hu, one_mul, octNorm_divPi2 hd]
        have heq : octAdd x (octConj u) = octSub x (octNeg (octConj u)) := by
          ext <;> dsimp [octAdd, octSub, octNeg] <;> ring
        rw [heq]
        have hsub := octDot_sub_norm x (octNeg (octConj u))
        have hnu : octNorm (octNeg (octConj u)) = 1 := by rw [octNorm_neg, octNorm_conj, hu]
        linarith
      · have hpf : (octIsDivPi2 (octAdd x (octConj u)) &&
            decide (0 ≤ octDoubledDot x (octNeg (octConj u)))) = false :=
          Bool.eq_false_iff.mpr hplus
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hr_le, hdot, hd⟩ := signedRemPi2_spec x
        rw [octNorm_mul, hu, one_mul, octNorm_divPi2 hd]
        have hsub := octDot_sub_norm x (signedRemPi2 x)
        linarith
  refine ⟨fun x hx => by have := hstep x; omega, fun x hx => by have := hstep x; omega⟩

private theorem octNorm_sub_pi3_bound (y r : OctInt) (hr : octNorm r ≤ 1) :
    24 * octNorm (octSub y r) ≤ 40 * octNorm y + 60 := by
  have hsos : 0 ≤ (2 * (toDoubled y).d0 + 3 * (toDoubled r).d0) ^ 2 +
      (2 * (toDoubled y).d1 + 3 * (toDoubled r).d1) ^ 2 +
      (2 * (toDoubled y).d2 + 3 * (toDoubled r).d2) ^ 2 +
      (2 * (toDoubled y).d3 + 3 * (toDoubled r).d3) ^ 2 +
      (2 * (toDoubled y).d4 + 3 * (toDoubled r).d4) ^ 2 +
      (2 * (toDoubled y).d5 + 3 * (toDoubled r).d5) ^ 2 +
      (2 * (toDoubled y).d6 + 3 * (toDoubled r).d6) ^ 2 +
      (2 * (toDoubled y).d7 + 3 * (toDoubled r).d7) ^ 2 := by positivity
  have hid : (2 * (toDoubled y).d0 + 3 * (toDoubled r).d0) ^ 2 +
      (2 * (toDoubled y).d1 + 3 * (toDoubled r).d1) ^ 2 +
      (2 * (toDoubled y).d2 + 3 * (toDoubled r).d2) ^ 2 +
      (2 * (toDoubled y).d3 + 3 * (toDoubled r).d3) ^ 2 +
      (2 * (toDoubled y).d4 + 3 * (toDoubled r).d4) ^ 2 +
      (2 * (toDoubled y).d5 + 3 * (toDoubled r).d5) ^ 2 +
      (2 * (toDoubled y).d6 + 3 * (toDoubled r).d6) ^ 2 +
      (2 * (toDoubled y).d7 + 3 * (toDoubled r).d7) ^ 2 =
      16 * octNorm y + 12 * octDoubledDot y r + 36 * octNorm r := by
    have h4y := four_mul_octNorm y
    have h4r := four_mul_octNorm r
    dsimp [fanoNorm, octDoubledDot] at h4y h4r ⊢
    linarith
  have hsub := octDot_sub_norm y r
  have hy_nn := octNorm_nonneg y
  have hpos : 0 ≤ 16 * octNorm y + 12 * octDoubledDot y r + 36 * octNorm r := by linarith
  linarith

theorem octNorm_stepPi3_lt {u : OctInt} (hu : octNorm u = 1) :
    (∀ x : OctInt, 1 < octNorm x → octNorm (octStepPi3 u x) < octNorm x) ∧
    (∀ x : OctInt, octNorm x ≤ 1 → octNorm (octStepPi3 u x) ≤ 1) := by
  have hstep : ∀ x : OctInt, 18 * octNorm (octStepPi3 u x) ≤ 10 * octNorm x + 15 := by
    intro x
    by_cases hdiv : octIsDivPi3 x = true
    · unfold octStepPi3
      simp only [hdiv, ↓reduceIte]
      have hd : octDvdR octPi3 x := (octDvdR_pi3_iff x).mpr (of_decide_eq_true (by simpa [octIsDivPi3] using hdiv))
      have hd3 := octNorm_divPi3 hd
      have := octNorm_nonneg x; omega
    · have hf : octIsDivPi3 x = false := Bool.eq_false_iff.mpr hdiv
      unfold octStepPi3
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      set y := octMul u x
      obtain ⟨hr_le, hd⟩ := remPi3_spec y
      have hd3 := octNorm_divPi3 hd
      have hb := octNorm_sub_pi3_bound y (remPi3 y) hr_le
      have hy : octNorm y = octNorm x := by rw [octNorm_mul, hu, one_mul]
      linarith
  refine ⟨fun x hx => by have := hstep x; omega, fun x hx => by have := hstep x; omega⟩

theorem octNorm_stepPi3RightMul_lt {u : OctInt} (hu : octNorm u = 1) :
    (∀ x : OctInt, 1 < octNorm x → octNorm (octStepPi3RightMul u x) < octNorm x) ∧
    (∀ x : OctInt, octNorm x ≤ 1 → octNorm (octStepPi3RightMul u x) ≤ 1) := by
  have hstep : ∀ x : OctInt, 18 * octNorm (octStepPi3RightMul u x) ≤ 10 * octNorm x + 15 := by
    intro x
    by_cases hdiv : octIsDivPi3 x = true
    · unfold octStepPi3RightMul
      simp only [hdiv, ↓reduceIte]
      have hd : octDvdR octPi3 x := (octDvdR_pi3_iff x).mpr (of_decide_eq_true (by simpa [octIsDivPi3] using hdiv))
      have hd3 := octNorm_divPi3 hd
      have := octNorm_nonneg x; omega
    · have hf : octIsDivPi3 x = false := Bool.eq_false_iff.mpr hdiv
      unfold octStepPi3RightMul
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      set y := octMul x u
      obtain ⟨hr_le, hd⟩ := remPi3_spec y
      have hd3 := octNorm_divPi3 hd
      have hb := octNorm_sub_pi3_bound y (remPi3 y) hr_le
      have hy : octNorm y = octNorm x := by rw [octNorm_mul, hu, mul_one]
      linarith
  refine ⟨fun x hx => by have := hstep x; omega, fun x hx => by have := hstep x; omega⟩

theorem octNorm_stepTwo_lt {u : OctInt} (hu : octNorm u = 1) :
    ∀ x : OctInt, 0 < octNorm x → octNorm (octStepTwo u x) < octNorm x := by
  intro x hpos
  by_cases hdiv : octIsDivTwo x = true
  · unfold octStepTwo
    simp only [hdiv, ↓reduceIte]
    have hd : octDvdR octTwo x := (octDvdR_two_iff x).mpr (of_decide_eq_true (by simpa [octIsDivTwo] using hdiv))
    have hd4 := octNorm_divTwo hd; omega
  · have hf : octIsDivTwo x = false := Bool.eq_false_iff.mpr hdiv
    unfold octStepTwo
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    set y := octMul u x
    obtain ⟨hr_le, hdot, hd⟩ := signedRem2_spec y
    have hd4 := octNorm_divTwo hd
    have hsub := octDot_sub_norm y (signedRem2 y)
    have hy : octNorm y = octNorm x := by rw [octNorm_mul, hu, one_mul]
    by_cases hx1 : octNorm x = 1
    · have hr1 := signedRem2_unit_norm (by rw [hy, hx1])
      linarith
    · have hx2 : 2 ≤ octNorm x := by omega
      linarith

theorem octStepTwo_global_zero :
    ∀ u ∈ octUnits240, ∀ x : OctInt, ∃ k : ℕ, (octStepTwo u)^[k] x = octZero := by
  intro u hu
  have hnu := (mem_octUnits240_iff u).mp hu
  exact orbit_reaches_zero_of_norm_drop (octStepTwo u) octNorm octZero octNorm_nonneg
    (fun z hz => (octNorm_eq_zero_iff z).mp hz) (octNorm_stepTwo_lt hnu)

-- --- Finite Attractor Classifications (`mod π_2`, `mod π_3`, Associator Bifurcation) ---

def att_pi2_1 : List OctInt := [⟨-2, -1, -1, -1, 0, 2, 2, -1⟩, ⟨-2, -1, -1, -1, 1, 1, 2, -1⟩, ⟨-1, 0, -1, -1, 0, 0, 2, 0⟩, ⟨-1, 0, -1, 0, 0, 0, 2, -1⟩, ⟨-1, 0, 0, -1, -1, 1, 2, -1⟩, ⟨-1, 0, 0, 0, -1, 1, 1, -1⟩, ⟨-1, 0, 0, 0, 0, 0, 1, -1⟩, ⟨-1, 0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, -1, 1, 1, -1⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1, -1⟩, ⟨0, 0, 0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 1, 1, -1, 0, 0⟩, ⟨0, 1, 0, 0, -1, -1, 1, 0⟩, ⟨1, 1, 0, 0, -1, -1, 1, 0⟩, ⟨1, 1, 1, 1, -1, -1, 0, 0⟩]
def att_pi2_e1 : List OctInt := [⟨-1, -1, -1, 0, 0, 1, 1, -1⟩, ⟨-1, -1, 0, -1, 0, 1, 1, -1⟩, ⟨-1, 0, -1, 0, 0, 1, 1, -1⟩, ⟨-1, 0, 0, -1, 0, 1, 1, -1⟩, ⟨0, 0, -1, 0, 0, -1, 1, 0⟩, ⟨0, 0, 0, -1, -1, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 1, -1, 0, 0, -1, 1, 0⟩, ⟨0, 1, 0, -1, -1, 0, 1, 0⟩, ⟨1, 0, 1, 1, -1, 0, -1, 0⟩, ⟨1, 0, 1, 1, 0, -1, -1, 0⟩, ⟨1, 1, 1, 1, -1, 0, -1, 0⟩, ⟨1, 1, 1, 1, 0, -1, -1, 0⟩]
def att_pi2_e4 : List OctInt := [⟨-2, -1, -2, -1, 1, 1, 2, -1⟩, ⟨-1, 0, -1, -1, 0, 0, 2, 0⟩, ⟨0, 0, 0, 0, -1, 1, 0, -1⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨1, 1, 1, 0, -2, 0, 0, 0⟩]
def att_pi2_e6 : List OctInt := [⟨0, 0, 0, 0, 0, 0, 0, 0⟩]
def att_pi2_w : List OctInt := [⟨-2, -1, -1, -1, 0, 2, 2, -1⟩, ⟨-2, -1, -1, 0, 1, 1, 1, -1⟩, ⟨-1, -1, 0, 0, 0, 1, 0, -1⟩, ⟨-1, 0, -1, -1, -1, 1, 2, -1⟩, ⟨-1, 0, -1, -1, 0, 0, 2, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0, -1⟩, ⟨0, 0, 1, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, -1, 0, 1, 0⟩, ⟨1, 0, 1, 1, 0, -1, -1, 0⟩, ⟨1, 1, 0, 0, -1, -1, 1, 0⟩, ⟨1, 1, 0, 1, 0, -2, 0, 0⟩]
def att_pi2_h : List OctInt := [⟨-1, -1, -1, 0, 0, 1, 1, -1⟩, ⟨0, 0, 0, 0, -1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 1, -1⟩, ⟨1, 1, 1, 0, -1, -1, 0, 0⟩]
def att_pi2_assocL : List OctInt := [⟨0, 0, 0, 0, 0, 0, 0, 0⟩]
def att_pi2_assocR : List OctInt := [⟨0, -1, -1, 0, 1, 0, 0, 0⟩, ⟨0, -1, 0, -1, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨1, 1, 0, 1, 0, -2, 0, 1⟩, ⟨1, 1, 1, 0, -1, -1, 0, 1⟩]
def att_pi3_1 : List OctInt := [⟨-2, -1, -1, -2, 0, 2, 2, -1⟩, ⟨-2, -1, -1, -1, 0, 2, 2, -1⟩, ⟨-1, -1, -1, 0, 1, 0, 0, 0⟩, ⟨-1, -1, 0, -1, 0, 2, 0, -1⟩, ⟨-1, -1, 0, 0, 0, 2, 0, -1⟩, ⟨-1, -1, 0, 0, 1, 0, 0, 0⟩, ⟨-1, 0, -1, -1, 0, 0, 2, -1⟩, ⟨-1, 0, -1, 0, 0, 0, 2, -1⟩, ⟨-1, 0, -1, 0, 1, 0, 0, 0⟩, ⟨-1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨0, -1, -1, 0, 1, 0, 0, 0⟩, ⟨0, -1, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, -1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, -1, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, -1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, -1⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0, -1⟩, ⟨0, 0, 1, 0, -1, 0, 0, 0⟩, ⟨0, 1, 0, 0, -1, 0, 0, 0⟩, ⟨0, 1, 1, 0, -1, 0, 0, 0⟩, ⟨1, 0, 0, 0, -1, 0, 0, 0⟩, ⟨1, 0, 1, 0, -1, 0, 0, 0⟩, ⟨1, 0, 1, 0, 0, 0, -2, 1⟩, ⟨1, 0, 1, 1, 0, 0, -2, 1⟩, ⟨1, 1, 0, 0, -1, 0, 0, 0⟩, ⟨1, 1, 0, 0, 0, -2, 0, 1⟩, ⟨1, 1, 0, 1, 0, -2, 0, 1⟩, ⟨1, 1, 1, 0, -1, 0, 0, 0⟩, ⟨2, 1, 1, 1, 0, -2, -2, 1⟩, ⟨2, 1, 1, 2, 0, -2, -2, 1⟩]
def att_pi3_e4 : List OctInt := [⟨-2, -1, -1, -2, 0, 2, 2, -1⟩, ⟨-2, -1, -1, -1, 0, 2, 2, -1⟩, ⟨-1, -1, -1, -1, 0, 1, 1, 0⟩, ⟨-1, -1, -1, 0, 1, 0, 0, 0⟩, ⟨-1, -1, 0, -1, 0, 2, 0, -1⟩, ⟨-1, -1, 0, 0, 0, 2, 0, -1⟩, ⟨-1, -1, 0, 0, 1, 0, 0, 0⟩, ⟨-1, 0, -1, -1, 0, 0, 2, -1⟩, ⟨-1, 0, -1, 0, 0, 0, 2, -1⟩, ⟨-1, 0, -1, 0, 1, 0, 0, 0⟩, ⟨-1, 0, 0, -1, 0, 1, 1, 0⟩, ⟨-1, 0, 0, 0, 1, 0, 0, 0⟩, ⟨0, -1, -1, 0, 1, 0, 0, 0⟩, ⟨0, -1, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, -1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, -1, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, -1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, -1⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 1, 0, 0, 0, -1⟩, ⟨0, 0, 1, 0, -1, 0, 0, 0⟩, ⟨0, 1, 0, 0, -1, 0, 0, 0⟩, ⟨0, 1, 1, 0, -1, 0, 0, 0⟩, ⟨1, 0, 0, 0, -1, 0, 0, 0⟩, ⟨1, 0, 0, 1, 0, -1, -1, 0⟩, ⟨1, 0, 1, 0, -1, 0, 0, 0⟩, ⟨1, 0, 1, 0, 0, 0, -2, 1⟩, ⟨1, 0, 1, 1, 0, 0, -2, 1⟩, ⟨1, 1, 0, 0, -1, 0, 0, 0⟩, ⟨1, 1, 0, 0, 0, -2, 0, 1⟩, ⟨1, 1, 0, 1, 0, -2, 0, 1⟩, ⟨1, 1, 1, 0, -1, 0, 0, 0⟩, ⟨1, 1, 1, 1, 0, -1, -1, 0⟩, ⟨2, 1, 1, 1, 0, -2, -2, 1⟩, ⟨2, 1, 1, 2, 0, -2, -2, 1⟩]
def att_pi3_h : List OctInt := [⟨-2, -1, -1, -2, 0, 2, 2, -1⟩, ⟨-1, -1, -1, -1, 0, 1, 1, 0⟩, ⟨-1, -1, 0, 0, 1, 1, -1, 0⟩, ⟨-1, -1, 0, 0, 1, 1, 0, 0⟩, ⟨-1, 0, 0, -1, 0, 1, 1, -1⟩, ⟨0, 0, -1, 0, 1, -1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, -1, 1, 0, 0⟩, ⟨1, 0, 0, 1, 0, -1, -1, 1⟩, ⟨1, 1, 0, 0, -1, -1, 0, 0⟩, ⟨1, 1, 0, 0, -1, -1, 1, 0⟩, ⟨1, 1, 1, 1, 0, -1, -1, 0⟩, ⟨2, 1, 1, 2, 0, -2, -2, 1⟩]
def att_pi3_h_rmul : List OctInt := [⟨-2, -1, -1, -2, 0, 2, 2, -1⟩, ⟨-2, -1, -1, -1, 0, 2, 2, -1⟩, ⟨-2, -1, -1, -1, 1, 1, 1, 0⟩, ⟨-2, -1, -1, -1, 1, 2, 1, -1⟩, ⟨-1, -1, -1, 0, 0, 1, 1, -1⟩, ⟨-1, -1, -1, 0, 1, 0, 1, -1⟩, ⟨-1, -1, 0, -1, 0, 2, 0, -1⟩, ⟨-1, -1, 0, 0, 1, 0, 0, 0⟩, ⟨-1, -1, 0, 0, 1, 1, -1, 0⟩, ⟨-1, 0, -1, -1, 1, 0, 1, 0⟩, ⟨-1, 0, -1, 0, 0, 0, 1, -1⟩, ⟨-1, 0, -1, 0, 1, -1, 1, 0⟩, ⟨-1, 0, -1, 0, 1, 0, 1, 0⟩, ⟨-1, 0, 0, 0, -1, 1, 1, -1⟩, ⟨-1, 0, 0, 0, 0, 1, 1, -1⟩, ⟨0, -1, -1, 0, 1, 0, 0, 0⟩, ⟨0, -1, 0, 0, 1, 0, 0, 0⟩, ⟨0, 0, -1, 0, 1, -1, 0, 0⟩, ⟨0, 0, -1, 0, 1, 0, 0, 0⟩, ⟨0, 0, 0, -1, -1, 0, 1, 0⟩, ⟨0, 0, 0, -1, -1, 1, 1, -1⟩, ⟨0, 0, 0, 0, -1, 1, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, -1, 1⟩, ⟨0, 0, 0, 0, 0, 0, 0, -1⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 0, 0, 0, 1, -1⟩, ⟨0, 0, 0, 0, 1, -1, 0, 0⟩, ⟨0, 0, 0, 1, 1, -1, -1, 1⟩, ⟨0, 0, 0, 1, 1, 0, -1, 0⟩, ⟨0, 0, 1, 0, -1, 0, 0, 0⟩, ⟨0, 0, 1, 0, -1, 1, 0, 0⟩, ⟨0, 1, 0, 0, -1, 0, 0, 0⟩, ⟨0, 1, 1, 0, -1, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0, -1, -1, 1⟩, ⟨1, 0, 0, 0, 1, -1, -1, 1⟩, ⟨1, 0, 1, 0, -1, 0, -1, 0⟩, ⟨1, 0, 1, 0, -1, 1, -1, 0⟩, ⟨1, 0, 1, 0, 0, 0, -1, 1⟩, ⟨1, 0, 1, 1, -1, 0, -1, 0⟩, ⟨1, 1, 0, 0, -1, -1, 1, 0⟩, ⟨1, 1, 0, 0, -1, 0, 0, 0⟩, ⟨1, 1, 0, 1, 0, -2, 0, 1⟩, ⟨1, 1, 1, 0, -1, 0, -1, 1⟩, ⟨1, 1, 1, 0, 0, -1, -1, 1⟩, ⟨2, 1, 1, 1, -1, -2, -1, 1⟩, ⟨2, 1, 1, 1, -1, -1, -1, 0⟩, ⟨2, 1, 1, 1, 0, -2, -2, 1⟩, ⟨2, 1, 1, 2, 0, -2, -2, 1⟩]

private def all241 (f : ℕ → Bool) : Bool :=
  f 0 && allLt 15 (fun hi => allLt 16 (fun lo => f (1 + 16 * hi + lo)))

private theorem all241_sound {f : ℕ → Bool} (h : all241 f = true) :
    ∀ i : ℕ, i < 241 → f i = true := by
  have hp := Bool.and_eq_true_iff.mp h
  intro i hi
  by_cases h0 : i = 0
  · subst h0; exact hp.1
  · have h1 := allLt_sound hp.2 ((i - 1) / 16) (by omega)
    have h2 := allLt_sound h1 ((i - 1) % 16) (by omega)
    rw [show 1 + 16 * ((i - 1) / 16) + (i - 1) % 16 = i by omega] at h2
    exact h2

private def ball1At (idx : ℕ) : OctInt :=
  (if idx < 120 then
      (if idx < 60 then
        (if idx < 30 then
          (if idx < 15 then
            (if idx < 7 then
              (if idx < 3 then
                (if idx = 0 then ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ else if idx = 1 then ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩ else ⟨1, 0, 0, 0, 0, 0, 0, 0⟩)
              else
                (if idx = 3 then ⟨0, -1, 0, 0, 0, 0, 0, 0⟩ else if idx = 4 then ⟨0, 1, 0, 0, 0, 0, 0, 0⟩ else if idx = 5 then ⟨0, 0, -1, 0, 0, 0, 0, 0⟩ else ⟨0, 0, 1, 0, 0, 0, 0, 0⟩))
            else
              (if idx < 11 then
                (if idx = 7 then ⟨1, 1, 1, 0, -2, 0, 0, 0⟩ else if idx = 8 then ⟨-1, -1, -1, 0, 2, 0, 0, 0⟩ else if idx = 9 then ⟨0, 0, 0, -1, 0, 0, 0, 0⟩ else ⟨0, 0, 0, 1, 0, 0, 0, 0⟩)
              else
                (if idx = 11 then ⟨1, 1, 0, 1, 0, -2, 0, 0⟩ else if idx = 12 then ⟨-1, -1, 0, -1, 0, 2, 0, 0⟩ else if idx = 13 then ⟨-2, -1, -1, -1, 0, 2, 2, -2⟩ else ⟨2, 1, 1, 1, 0, -2, -2, 2⟩)))
          else
            (if idx < 22 then
              (if idx < 18 then
                (if idx = 15 then ⟨1, 0, 1, 1, 0, 0, -2, 0⟩ else if idx = 16 then ⟨-1, 0, -1, -1, 0, 0, 2, 0⟩ else ⟨0, 0, 0, 0, 0, 0, 0, 1⟩)
              else
                (if idx = 18 then ⟨1, 0, 1, 1, 0, 0, -2, 1⟩ else if idx = 19 then ⟨-2, -1, -1, -1, 0, 2, 2, -1⟩ else if idx = 20 then ⟨-1, -1, 0, 0, 0, 2, 0, -1⟩ else ⟨1, 1, 0, 1, 0, -2, 0, 1⟩))
            else
              (if idx < 26 then
                (if idx = 22 then ⟨2, 1, 1, 2, 0, -2, -2, 1⟩ else if idx = 23 then ⟨-1, 0, -1, 0, 0, 0, 2, -1⟩ else if idx = 24 then ⟨0, 0, 0, 1, 0, 0, 0, -1⟩ else ⟨0, 0, 0, -1, 0, 0, 0, 1⟩)
              else
                (if idx = 26 then ⟨1, 0, 1, 0, 0, 0, -2, 1⟩ else if idx = 27 then ⟨-2, -1, -1, -2, 0, 2, 2, -1⟩ else if idx = 28 then ⟨-1, -1, 0, -1, 0, 2, 0, -1⟩ else ⟨1, 1, 0, 0, 0, -2, 0, 1⟩))))
        else
          (if idx < 45 then
            (if idx < 37 then
              (if idx < 33 then
                (if idx = 30 then ⟨2, 1, 1, 1, 0, -2, -2, 1⟩ else if idx = 31 then ⟨-1, 0, -1, -1, 0, 0, 2, -1⟩ else ⟨0, 0, 0, 0, 0, 0, 0, -1⟩)
              else
                (if idx = 33 then ⟨0, 0, 0, 0, 1, -1, 0, 1⟩ else if idx = 34 then ⟨1, 0, 1, 1, 1, -1, -2, 1⟩ else if idx = 35 then ⟨-2, -1, -1, -1, 1, 1, 2, -1⟩ else ⟨-1, -1, 0, 0, 1, 1, 0, -1⟩))
            else
              (if idx < 41 then
                (if idx = 37 then ⟨1, 1, 1, 0, -1, -1, 0, 1⟩ else if idx = 38 then ⟨2, 1, 2, 1, -1, -1, -2, 1⟩ else if idx = 39 then ⟨-1, 0, 0, -1, -1, 1, 2, -1⟩ else ⟨0, 0, 1, 0, -1, 1, 0, -1⟩)
              else
                (if idx = 41 then ⟨0, 0, -1, 0, 1, -1, 0, 1⟩ else if idx = 42 then ⟨1, 0, 0, 1, 1, -1, -2, 1⟩ else if idx = 43 then ⟨-2, -1, -2, -1, 1, 1, 2, -1⟩ else ⟨-1, -1, -1, 0, 1, 1, 0, -1⟩)))
          else
            (if idx < 52 then
              (if idx < 48 then
                (if idx = 45 then ⟨1, 1, 0, 0, -1, -1, 0, 1⟩ else if idx = 46 then ⟨2, 1, 1, 1, -1, -1, -2, 1⟩ else ⟨-1, 0, -1, -1, -1, 1, 2, -1⟩)
              else
                (if idx = 48 then ⟨0, 0, 0, 0, -1, 1, 0, -1⟩ else if idx = 49 then ⟨-1, -1, 0, 0, 1, 1, 0, 0⟩ else if idx = 50 then ⟨0, 0, 0, 1, 1, -1, 0, 0⟩ else ⟨-1, -1, 0, -1, 1, 1, 0, 0⟩))
            else
              (if idx < 56 then
                (if idx = 52 then ⟨0, 0, 0, 0, 1, -1, 0, 0⟩ else if idx = 53 then ⟨0, 0, 1, 0, -1, 1, 0, 0⟩ else if idx = 54 then ⟨1, 1, 1, 1, -1, -1, 0, 0⟩ else ⟨0, 0, 1, -1, -1, 1, 0, 0⟩)
              else
                (if idx = 56 then ⟨1, 1, 1, 0, -1, -1, 0, 0⟩ else if idx = 57 then ⟨-1, -1, -1, 0, 1, 1, 0, 0⟩ else if idx = 58 then ⟨0, 0, -1, 1, 1, -1, 0, 0⟩ else ⟨-1, -1, -1, -1, 1, 1, 0, 0⟩)))))
      else
        (if idx < 90 then
          (if idx < 75 then
            (if idx < 67 then
              (if idx < 63 then
                (if idx = 60 then ⟨0, 0, -1, 0, 1, -1, 0, 0⟩ else if idx = 61 then ⟨0, 0, 0, 0, -1, 1, 0, 0⟩ else ⟨1, 1, 0, 1, -1, -1, 0, 0⟩)
              else
                (if idx = 63 then ⟨0, 0, 0, -1, -1, 1, 0, 0⟩ else if idx = 64 then ⟨1, 1, 0, 0, -1, -1, 0, 0⟩ else if idx = 65 then ⟨0, 0, 0, 0, 1, 0, -1, 1⟩ else ⟨-2, -1, -1, -1, 1, 2, 1, -1⟩))
            else
              (if idx < 71 then
                (if idx = 67 then ⟨1, 1, 0, 1, 1, -2, -1, 1⟩ else if idx = 68 then ⟨-1, 0, -1, 0, 1, 0, 1, -1⟩ else if idx = 69 then ⟨1, 1, 1, 0, -1, 0, -1, 1⟩ else ⟨-1, 0, 0, -1, -1, 2, 1, -1⟩)
              else
                (if idx = 71 then ⟨2, 2, 1, 1, -1, -2, -1, 1⟩ else if idx = 72 then ⟨0, 1, 0, 0, -1, 0, 1, -1⟩ else if idx = 73 then ⟨0, -1, 0, 0, 1, 0, -1, 1⟩ else ⟨-2, -2, -1, -1, 1, 2, 1, -1⟩)))
          else
            (if idx < 82 then
              (if idx < 78 then
                (if idx = 75 then ⟨1, 0, 0, 1, 1, -2, -1, 1⟩ else if idx = 76 then ⟨-1, -1, -1, 0, 1, 0, 1, -1⟩ else ⟨1, 0, 1, 0, -1, 0, -1, 1⟩)
              else
                (if idx = 78 then ⟨-1, -1, 0, -1, -1, 2, 1, -1⟩ else if idx = 79 then ⟨2, 1, 1, 1, -1, -2, -1, 1⟩ else if idx = 80 then ⟨0, 0, 0, 0, -1, 0, 1, -1⟩ else ⟨-1, 0, -1, 0, 1, 0, 1, 0⟩))
            else
              (if idx < 86 then
                (if idx = 82 then ⟨0, 0, 0, 1, 1, 0, -1, 0⟩ else if idx = 83 then ⟨-1, 0, -1, -1, 1, 0, 1, 0⟩ else if idx = 84 then ⟨0, 0, 0, 0, 1, 0, -1, 0⟩ else ⟨0, 1, 0, 0, -1, 0, 1, 0⟩)
              else
                (if idx = 86 then ⟨1, 1, 1, 1, -1, 0, -1, 0⟩ else if idx = 87 then ⟨0, 1, 0, -1, -1, 0, 1, 0⟩ else if idx = 88 then ⟨1, 1, 1, 0, -1, 0, -1, 0⟩ else ⟨-1, -1, -1, 0, 1, 0, 1, 0⟩))))
        else
          (if idx < 105 then
            (if idx < 97 then
              (if idx < 93 then
                (if idx = 90 then ⟨0, -1, 0, 1, 1, 0, -1, 0⟩ else if idx = 91 then ⟨-1, -1, -1, -1, 1, 0, 1, 0⟩ else ⟨0, -1, 0, 0, 1, 0, -1, 0⟩)
              else
                (if idx = 93 then ⟨0, 0, 0, 0, -1, 0, 1, 0⟩ else if idx = 94 then ⟨1, 0, 1, 1, -1, 0, -1, 0⟩ else if idx = 95 then ⟨0, 0, 0, -1, -1, 0, 1, 0⟩ else ⟨1, 0, 1, 0, -1, 0, -1, 0⟩))
            else
              (if idx < 101 then
                (if idx = 97 then ⟨-1, 0, 0, -1, 0, 1, 1, 0⟩ else if idx = 98 then ⟨0, 0, 1, 0, 0, 1, -1, 0⟩ else if idx = 99 then ⟨0, 1, 0, 0, 0, -1, 1, 0⟩ else ⟨1, 1, 1, 1, 0, -1, -1, 0⟩)
              else
                (if idx = 101 then ⟨-1, 0, -1, -1, 0, 1, 1, 0⟩ else if idx = 102 then ⟨0, 0, 0, 0, 0, 1, -1, 0⟩ else if idx = 103 then ⟨0, 1, -1, 0, 0, -1, 1, 0⟩ else ⟨1, 1, 0, 1, 0, -1, -1, 0⟩)))
          else
            (if idx < 112 then
              (if idx < 108 then
                (if idx = 105 then ⟨-1, -1, 0, -1, 0, 1, 1, 0⟩ else if idx = 106 then ⟨0, -1, 1, 0, 0, 1, -1, 0⟩ else ⟨0, 0, 0, 0, 0, -1, 1, 0⟩)
              else
                (if idx = 108 then ⟨1, 0, 1, 1, 0, -1, -1, 0⟩ else if idx = 109 then ⟨-1, -1, -1, -1, 0, 1, 1, 0⟩ else if idx = 110 then ⟨0, -1, 0, 0, 0, 1, -1, 0⟩ else ⟨0, 0, -1, 0, 0, -1, 1, 0⟩))
            else
              (if idx < 116 then
                (if idx = 112 then ⟨1, 0, 0, 1, 0, -1, -1, 0⟩ else if idx = 113 then ⟨1, 1, 1, 1, 0, -1, -1, 1⟩ else if idx = 114 then ⟨-1, 0, 0, 0, 0, 1, 1, -1⟩ else ⟨1, 1, 1, 0, 0, -1, -1, 1⟩)
              else
                (if idx = 116 then ⟨-1, 0, 0, -1, 0, 1, 1, -1⟩ else if idx = 117 then ⟨1, 1, 0, 1, 0, -1, -1, 1⟩ else if idx = 118 then ⟨-1, 0, -1, 0, 0, 1, 1, -1⟩ else ⟨1, 1, 0, 0, 0, -1, -1, 1⟩))))))
    else
      (if idx < 180 then
        (if idx < 150 then
          (if idx < 135 then
            (if idx < 127 then
              (if idx < 123 then
                (if idx = 120 then ⟨-1, 0, -1, -1, 0, 1, 1, -1⟩ else if idx = 121 then ⟨1, 0, 1, 1, 0, -1, -1, 1⟩ else ⟨-1, -1, 0, 0, 0, 1, 1, -1⟩)
              else
                (if idx = 123 then ⟨1, 0, 1, 0, 0, -1, -1, 1⟩ else if idx = 124 then ⟨-1, -1, 0, -1, 0, 1, 1, -1⟩ else if idx = 125 then ⟨1, 0, 0, 1, 0, -1, -1, 1⟩ else ⟨-1, -1, -1, 0, 0, 1, 1, -1⟩))
            else
              (if idx < 131 then
                (if idx = 127 then ⟨1, 0, 0, 0, 0, -1, -1, 1⟩ else if idx = 128 then ⟨-1, -1, -1, -1, 0, 1, 1, -1⟩ else if idx = 129 then ⟨-1, -1, -1, -1, 1, 1, 1, 0⟩ else ⟨0, -1, 0, 0, 1, 1, -1, 0⟩)
              else
                (if idx = 131 then ⟨0, 0, -1, 0, 1, -1, 1, 0⟩ else if idx = 132 then ⟨1, 0, 0, 1, 1, -1, -1, 0⟩ else if idx = 133 then ⟨0, 0, 0, -1, -1, 1, 1, 0⟩ else ⟨1, 0, 1, 0, -1, 1, -1, 0⟩)))
          else
            (if idx < 142 then
              (if idx < 138 then
                (if idx = 135 then ⟨1, 1, 0, 0, -1, -1, 1, 0⟩ else if idx = 136 then ⟨2, 1, 1, 1, -1, -1, -1, 0⟩ else ⟨-2, -1, -1, -1, 1, 1, 1, 0⟩)
              else
                (if idx = 138 then ⟨-1, -1, 0, 0, 1, 1, -1, 0⟩ else if idx = 139 then ⟨-1, 0, -1, 0, 1, -1, 1, 0⟩ else if idx = 140 then ⟨0, 0, 0, 1, 1, -1, -1, 0⟩ else ⟨-1, 0, 0, -1, -1, 1, 1, 0⟩))
            else
              (if idx < 146 then
                (if idx = 142 then ⟨0, 0, 1, 0, -1, 1, -1, 0⟩ else if idx = 143 then ⟨0, 1, 0, 0, -1, -1, 1, 0⟩ else if idx = 144 then ⟨1, 1, 1, 1, -1, -1, -1, 0⟩ else ⟨1, 0, 0, 1, 1, -1, -1, 1⟩)
              else
                (if idx = 146 then ⟨-1, -1, -1, 0, 1, 1, 1, -1⟩ else if idx = 147 then ⟨1, 0, 0, 0, 1, -1, -1, 1⟩ else if idx = 148 then ⟨-1, -1, -1, -1, 1, 1, 1, -1⟩ else ⟨2, 1, 1, 1, -1, -1, -1, 1⟩))))
        else
          (if idx < 165 then
            (if idx < 157 then
              (if idx < 153 then
                (if idx = 150 then ⟨0, 0, 0, 0, -1, 1, 1, -1⟩ else if idx = 151 then ⟨2, 1, 1, 0, -1, -1, -1, 1⟩ else ⟨0, 0, 0, -1, -1, 1, 1, -1⟩)
              else
                (if idx = 153 then ⟨0, 0, 0, 1, 1, -1, -1, 1⟩ else if idx = 154 then ⟨-2, -1, -1, 0, 1, 1, 1, -1⟩ else if idx = 155 then ⟨0, 0, 0, 0, 1, -1, -1, 1⟩ else ⟨-2, -1, -1, -1, 1, 1, 1, -1⟩))
            else
              (if idx < 161 then
                (if idx = 157 then ⟨1, 1, 1, 1, -1, -1, -1, 1⟩ else if idx = 158 then ⟨-1, 0, 0, 0, -1, 1, 1, -1⟩ else if idx = 159 then ⟨1, 1, 1, 0, -1, -1, -1, 1⟩ else ⟨-1, 0, 0, -1, -1, 1, 1, -1⟩)
              else
                (if idx = 161 then ⟨1, 0, 1, 0, 0, 0, -1, 1⟩ else if idx = 162 then ⟨-1, -1, 0, -1, 0, 2, 1, -1⟩ else if idx = 163 then ⟨2, 1, 1, 1, 0, -2, -1, 1⟩ else ⟨0, 0, 0, 0, 0, 0, 1, -1⟩)))
          else
            (if idx < 172 then
              (if idx < 168 then
                (if idx = 165 then ⟨1, 0, 0, 0, 0, 0, -1, 1⟩ else if idx = 166 then ⟨-1, -1, -1, -1, 0, 2, 1, -1⟩ else ⟨2, 1, 0, 1, 0, -2, -1, 1⟩)
              else
                (if idx = 168 then ⟨0, 0, -1, 0, 0, 0, 1, -1⟩ else if idx = 169 then ⟨0, 0, 1, 0, 0, 0, -1, 1⟩ else if idx = 170 then ⟨-2, -1, 0, -1, 0, 2, 1, -1⟩ else ⟨1, 1, 1, 1, 0, -2, -1, 1⟩))
            else
              (if idx < 176 then
                (if idx = 172 then ⟨-1, 0, 0, 0, 0, 0, 1, -1⟩ else if idx = 173 then ⟨0, 0, 0, 0, 0, 0, -1, 1⟩ else if idx = 174 then ⟨-2, -1, -1, -1, 0, 2, 1, -1⟩ else ⟨1, 1, 0, 1, 0, -2, -1, 1⟩)
              else
                (if idx = 176 then ⟨-1, 0, -1, 0, 0, 0, 1, -1⟩ else if idx = 177 then ⟨0, 0, 0, 0, 0, 0, 1, 0⟩ else if idx = 178 then ⟨1, 0, 1, 1, 0, 0, -1, 0⟩ else ⟨0, 0, 0, -1, 0, 0, 1, 0⟩)))))
      else
        (if idx < 210 then
          (if idx < 195 then
            (if idx < 187 then
              (if idx < 183 then
                (if idx = 180 then ⟨1, 0, 1, 0, 0, 0, -1, 0⟩ else if idx = 181 then ⟨0, 0, -1, 0, 0, 0, 1, 0⟩ else ⟨1, 0, 0, 1, 0, 0, -1, 0⟩)
              else
                (if idx = 183 then ⟨0, 0, -1, -1, 0, 0, 1, 0⟩ else if idx = 184 then ⟨1, 0, 0, 0, 0, 0, -1, 0⟩ else if idx = 185 then ⟨-1, 0, 0, 0, 0, 0, 1, 0⟩ else ⟨0, 0, 1, 1, 0, 0, -1, 0⟩))
            else
              (if idx < 191 then
                (if idx = 187 then ⟨-1, 0, 0, -1, 0, 0, 1, 0⟩ else if idx = 188 then ⟨0, 0, 1, 0, 0, 0, -1, 0⟩ else if idx = 189 then ⟨-1, 0, -1, 0, 0, 0, 1, 0⟩ else ⟨0, 0, 0, 1, 0, 0, -1, 0⟩)
              else
                (if idx = 191 then ⟨-1, 0, -1, -1, 0, 0, 1, 0⟩ else if idx = 192 then ⟨0, 0, 0, 0, 0, 0, -1, 0⟩ else if idx = 193 then ⟨1, 1, 0, 0, 0, -1, 0, 1⟩ else ⟨2, 1, 1, 1, 0, -1, -2, 1⟩)))
          else
            (if idx < 202 then
              (if idx < 198 then
                (if idx = 195 then ⟨-1, 0, -1, -1, 0, 1, 2, -1⟩ else if idx = 196 then ⟨0, 0, 0, 0, 0, 1, 0, -1⟩ else ⟨1, 0, 0, 0, 0, -1, 0, 1⟩)
              else
                (if idx = 198 then ⟨2, 0, 1, 1, 0, -1, -2, 1⟩ else if idx = 199 then ⟨-1, -1, -1, -1, 0, 1, 2, -1⟩ else if idx = 200 then ⟨0, -1, 0, 0, 0, 1, 0, -1⟩ else ⟨0, 1, 0, 0, 0, -1, 0, 1⟩))
            else
              (if idx < 206 then
                (if idx = 202 then ⟨1, 1, 1, 1, 0, -1, -2, 1⟩ else if idx = 203 then ⟨-2, 0, -1, -1, 0, 1, 2, -1⟩ else if idx = 204 then ⟨-1, 0, 0, 0, 0, 1, 0, -1⟩ else ⟨0, 0, 0, 0, 0, -1, 0, 1⟩)
              else
                (if idx = 206 then ⟨1, 0, 1, 1, 0, -1, -2, 1⟩ else if idx = 207 then ⟨-2, -1, -1, -1, 0, 1, 2, -1⟩ else if idx = 208 then ⟨-1, -1, 0, 0, 0, 1, 0, -1⟩ else ⟨0, 0, 0, 0, 0, 1, 0, 0⟩))))
        else
          (if idx < 225 then
            (if idx < 217 then
              (if idx < 213 then
                (if idx = 210 then ⟨1, 1, 0, 1, 0, -1, 0, 0⟩ else if idx = 211 then ⟨0, 0, 0, -1, 0, 1, 0, 0⟩ else ⟨1, 1, 0, 0, 0, -1, 0, 0⟩)
              else
                (if idx = 213 then ⟨0, -1, 0, 0, 0, 1, 0, 0⟩ else if idx = 214 then ⟨1, 0, 0, 1, 0, -1, 0, 0⟩ else if idx = 215 then ⟨0, -1, 0, -1, 0, 1, 0, 0⟩ else ⟨1, 0, 0, 0, 0, -1, 0, 0⟩))
            else
              (if idx < 221 then
                (if idx = 217 then ⟨-1, 0, 0, 0, 0, 1, 0, 0⟩ else if idx = 218 then ⟨0, 1, 0, 1, 0, -1, 0, 0⟩ else if idx = 219 then ⟨-1, 0, 0, -1, 0, 1, 0, 0⟩ else ⟨0, 1, 0, 0, 0, -1, 0, 0⟩)
              else
                (if idx = 221 then ⟨-1, -1, 0, 0, 0, 1, 0, 0⟩ else if idx = 222 then ⟨0, 0, 0, 1, 0, -1, 0, 0⟩ else if idx = 223 then ⟨-1, -1, 0, -1, 0, 1, 0, 0⟩ else ⟨0, 0, 0, 0, 0, -1, 0, 0⟩)))
          else
            (if idx < 233 then
              (if idx < 229 then
                (if idx = 225 then ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ else if idx = 226 then ⟨1, 1, 1, 0, -1, 0, 0, 0⟩ else if idx = 227 then ⟨0, 0, -1, 0, 1, 0, 0, 0⟩ else ⟨1, 1, 0, 0, -1, 0, 0, 0⟩)
              else
                (if idx = 229 then ⟨0, -1, 0, 0, 1, 0, 0, 0⟩ else if idx = 230 then ⟨1, 0, 1, 0, -1, 0, 0, 0⟩ else if idx = 231 then ⟨0, -1, -1, 0, 1, 0, 0, 0⟩ else ⟨1, 0, 0, 0, -1, 0, 0, 0⟩))
            else
              (if idx < 237 then
                (if idx = 233 then ⟨-1, 0, 0, 0, 1, 0, 0, 0⟩ else if idx = 234 then ⟨0, 1, 1, 0, -1, 0, 0, 0⟩ else if idx = 235 then ⟨-1, 0, -1, 0, 1, 0, 0, 0⟩ else ⟨0, 1, 0, 0, -1, 0, 0, 0⟩)
              else
                (if idx = 237 then ⟨-1, -1, 0, 0, 1, 0, 0, 0⟩ else if idx = 238 then ⟨0, 0, 1, 0, -1, 0, 0, 0⟩ else if idx = 239 then ⟨-1, -1, -1, 0, 1, 0, 0, 0⟩ else ⟨0, 0, 0, 0, -1, 0, 0, 0⟩)))))))

private theorem ball1_zero_eq : ball1At 0 = octZero := by decide

private theorem ball1_axial_ok :
    allLt 16 (fun i =>
      match axialUnits16[i]? with
      | some u => decide (u = ball1At (1 + i))
      | none => false) = true := by
  decide

private theorem ball1_hamming_ok :
    allLt 14 (fun qi => allLt 16 fun si =>
      match hammingSupports14[qi]?, signQuads16[si]? with
      | some q, some s => decide (fromDoubled (halfUnitDoubled q s) = ball1At (17 + 16 * qi + si))
      | _, _ => false) = true := by
  decide

private theorem ball1At_surj (x : OctInt) (hx : octNorm x ≤ 1) :
    ∃ i : ℕ, i < 241 ∧ x = ball1At i := by
  have hnn := octNorm_nonneg x
  have h01 : octNorm x = 0 ∨ octNorm x = 1 := by omega
  rcases h01 with h0 | h1
  · exact ⟨0, by decide, by rw [(octNorm_eq_zero_iff x).mp h0, ball1_zero_eq]⟩
  · have hmem := (mem_octUnits240_iff x).mpr h1
    rw [octUnits240, List.mem_append] at hmem
    rcases hmem with hax | hhm
    · obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hax
      have hlt16 : i < 16 := by simpa [axialUnits16] using hi
      have hchk := allLt_sound ball1_axial_ok i hlt16
      rw [List.getElem?_eq_getElem hi] at hchk
      dsimp at hchk
      exact ⟨1 + i, by omega, heq.symm.trans (of_decide_eq_true hchk)⟩
    · rw [List.mem_flatMap] at hhm
      obtain ⟨q, hq, hsm⟩ := hhm
      rw [List.mem_map] at hsm
      obtain ⟨s, hs, rfl⟩ := hsm
      obtain ⟨qi, hqi, rfl⟩ := List.mem_iff_getElem.mp hq
      obtain ⟨si, hsi, rfl⟩ := List.mem_iff_getElem.mp hs
      have hqi14 : qi < 14 := by simpa [hammingSupports14] using hqi
      have hsi16 : si < 16 := by simpa [signQuads16] using hsi
      have hchk := allLt_sound (allLt_sound ball1_hamming_ok qi hqi14) si hsi16
      rw [List.getElem?_eq_getElem hqi, List.getElem?_eq_getElem hsi] at hchk
      dsimp at hchk
      exact ⟨17 + 16 * qi + si, by omega, of_decide_eq_true hchk⟩

private theorem iterate_ball1_of_tab
    {step : OctInt → OctInt} {tab : ℕ → ℕ}
    (htab : all241 (fun i => decide (tab i < 241 ∧ step (ball1At i) = ball1At (tab i))) = true)
    (k : ℕ) :
    ∀ i : ℕ, i < 241 → (tab^[k]) i < 241 ∧ (step^[k]) (ball1At i) = ball1At ((tab^[k]) i) := by
  induction k with
  | zero => intro i hi; exact ⟨hi, rfl⟩
  | succ m ih =>
    intro i hi
    have hstep := of_decide_eq_true (all241_sound htab i hi)
    obtain ⟨hlt, heq⟩ := ih (tab i) hstep.1
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep.2]
    exact ⟨hlt, heq⟩

private theorem ball1_conv_of_tab
    {step : OctInt → OctInt} {tab : ℕ → ℕ} {att : List OctInt} {maxk : ℕ}
    (htab : all241 (fun i => decide (tab i < 241 ∧ step (ball1At i) = ball1At (tab i))) = true)
    (hreach : all241 (fun i => reachesPred tab (fun j => decide (ball1At j ∈ att)) i maxk) = true)
    (x : OctInt) (hx : octNorm x ≤ 1) :
    ∃ k : ℕ, (step^[k]) x ∈ att := by
  obtain ⟨i, hi, rfl⟩ := ball1At_surj x hx
  have hr := all241_sound hreach i hi
  obtain ⟨k, hk⟩ := reachesPred_sound tab (fun j => decide (ball1At j ∈ att)) maxk i hr
  have hit := (iterate_ball1_of_tab htab k i hi).2
  exact ⟨k, by rw [hit]; exact of_decide_eq_true hk⟩

private def octIsDivPi2Fast (x : OctInt) : Bool :=
  let p := mulPi2ConjFast x
  decide (p.c0 % 2 = 0 ∧ p.c1 % 2 = 0 ∧ p.c2 % 2 = 0 ∧ p.c3 % 2 = 0)

private theorem octIsDivPi2Fast_eq (x : OctInt) : octIsDivPi2Fast x = octIsDivPi2 x := by
  simp only [octIsDivPi2Fast, octIsDivPi2, mulPi2ConjFast_eq]

private def octDivPi2RFast (x : OctInt) : OctInt :=
  let p := mulPi2ConjFast x
  ⟨p.c0 / 2, p.c1 / 2, p.c2 / 2, p.c3 / 2, p.c4 / 2, p.c5 / 2, p.c6 / 2, p.c7 / 2⟩

private theorem octDivPi2RFast_eq (x : OctInt) : octDivPi2RFast x = octDivPi2R x := by
  simp only [octDivPi2RFast, octDivPi2R, mulPi2ConjFast_eq]

private def signedRemPi2Fast (x : OctInt) : OctInt :=
  let p := mulPi2ConjFast x
  let r := remPi2At ((p.c0 % 2).toNat * 8 + (p.c1 % 2).toNat * 4 + (p.c2 % 2).toNat * 2 + (p.c3 % 2).toNat)
  if octDoubledDot x r < 0 then octNeg r else r

private theorem signedRemPi2Fast_eq (x : OctInt) : signedRemPi2Fast x = signedRemPi2 x := by
  simp only [signedRemPi2Fast, signedRemPi2, remPi2, cosetIdxPi2, mulPi2ConjFast_eq]

private def octStepPi2Fast (m x : OctInt) : OctInt :=
  if octIsDivPi2Fast x then octDivPi2RFast x
  else
    let y := octMul m x
    octDivPi2RFast (octSub y (signedRemPi2Fast y))

private theorem octStepPi2Fast_eq (m x : OctInt) : octStepPi2Fast m x = octStepPi2 m x := by
  simp only [octStepPi2Fast, octStepPi2, octIsDivPi2Fast_eq, octDivPi2RFast_eq, signedRemPi2Fast_eq]

private def octStepPi2AssocLFast (u x : OctInt) : OctInt :=
  if octIsDivPi2Fast x then octDivPi2RFast x
  else
    let y := octMul u x
    if octIsDivPi2Fast (octAdd y octOne) && decide (0 ≤ octDoubledDot y (octNeg octOne)) then
      octDivPi2RFast (octAdd y octOne)
    else
      octDivPi2RFast (octSub y (signedRemPi2Fast y))

private theorem octStepPi2AssocLFast_eq (u x : OctInt) : octStepPi2AssocLFast u x = octStepPi2AssocL u x := by
  simp only [octStepPi2AssocLFast, octStepPi2AssocL, octIsDivPi2Fast_eq, octDivPi2RFast_eq, signedRemPi2Fast_eq]

private def octStepPi2AssocRFast (u x : OctInt) : OctInt :=
  if octIsDivPi2Fast x then octDivPi2RFast x
  else
    let uinv := octConj u
    if octIsDivPi2Fast (octAdd x uinv) && decide (0 ≤ octDoubledDot x (octNeg uinv)) then
      octMul u (octDivPi2RFast (octAdd x uinv))
    else
      octMul u (octDivPi2RFast (octSub x (signedRemPi2Fast x)))

private theorem octStepPi2AssocRFast_eq (u x : OctInt) : octStepPi2AssocRFast u x = octStepPi2AssocR u x := by
  simp only [octStepPi2AssocRFast, octStepPi2AssocR, octIsDivPi2Fast_eq, octDivPi2RFast_eq, signedRemPi2Fast_eq]

private def octIsDivPi3Fast (x : OctInt) : Bool :=
  let p := mulPi3ConjFast x
  decide (p.c0 % 3 = 0 ∧ p.c1 % 3 = 0 ∧ p.c2 % 3 = 0 ∧ p.c4 % 3 = 0)

private theorem octIsDivPi3Fast_eq (x : OctInt) : octIsDivPi3Fast x = octIsDivPi3 x := by
  simp only [octIsDivPi3Fast, octIsDivPi3, mulPi3ConjFast_eq]

private def octDivPi3RFast (x : OctInt) : OctInt :=
  let p := mulPi3ConjFast x
  ⟨p.c0 / 3, p.c1 / 3, p.c2 / 3, p.c3 / 3, p.c4 / 3, p.c5 / 3, p.c6 / 3, p.c7 / 3⟩

private theorem octDivPi3RFast_eq (x : OctInt) : octDivPi3RFast x = octDivPi3R x := by
  simp only [octDivPi3RFast, octDivPi3R, mulPi3ConjFast_eq]

private def remPi3Fast (x : OctInt) : OctInt :=
  let p := mulPi3ConjFast x
  remPi3At ((p.c0 % 3).toNat * 27 + (p.c1 % 3).toNat * 9 + (p.c2 % 3).toNat * 3 + (p.c4 % 3).toNat)

private theorem remPi3Fast_eq (x : OctInt) : remPi3Fast x = remPi3 x := by
  simp only [remPi3Fast, remPi3, cosetIdxPi3, mulPi3ConjFast_eq]

private def octStepPi3Fast (m x : OctInt) : OctInt :=
  if octIsDivPi3Fast x then octDivPi3RFast x
  else
    let y := octMul m x
    octDivPi3RFast (octSub y (remPi3Fast y))

private theorem octStepPi3Fast_eq (m x : OctInt) : octStepPi3Fast m x = octStepPi3 m x := by
  simp only [octStepPi3Fast, octStepPi3, octIsDivPi3Fast_eq, octDivPi3RFast_eq, remPi3Fast_eq]

private def octStepPi3RightMulFast (u x : OctInt) : OctInt :=
  if octIsDivPi3Fast x then octDivPi3RFast x
  else
    let y := octMul x u
    octDivPi3RFast (octSub y (remPi3Fast y))

private theorem octStepPi3RightMulFast_eq (u x : OctInt) : octStepPi3RightMulFast u x = octStepPi3RightMul u x := by
  simp only [octStepPi3RightMulFast, octStepPi3RightMul, octIsDivPi3Fast_eq, octDivPi3RFast_eq, remPi3Fast_eq]

private def tab_pi2_1 (idx : ℕ) : ℕ :=
  (if idx < 120 then
      (if idx < 60 then
        (if idx < 30 then
          (if idx < 15 then
            (if idx < 7 then
              (if idx < 3 then
                (if idx = 0 then 0 else if idx = 1 then 203 else 199)
              else
                (if idx = 3 then 207 else if idx = 4 then 195 else if idx = 5 then 47 else 35))
            else
              (if idx < 11 then
                (if idx = 7 then 39 else if idx = 8 then 43 else if idx = 9 then 31 else 19)
              else
                (if idx = 11 then 23 else if idx = 12 then 27 else if idx = 13 then 0 else 0)))
          else
            (if idx < 22 then
              (if idx < 18 then
                (if idx = 15 then 13 else if idx = 16 then 16 else 0)
              else
                (if idx = 18 then 20 else if idx = 19 then 19 else if idx = 20 then 13 else 10))
            else
              (if idx < 26 then
                (if idx = 22 then 24 else if idx = 23 then 23 else if idx = 24 then 0 else 0)
              else
                (if idx = 26 then 32 else if idx = 27 then 31 else if idx = 28 then 13 else 11))))
        else
          (if idx < 45 then
            (if idx < 37 then
              (if idx < 33 then
                (if idx = 30 then 24 else if idx = 31 then 23 else 0)
              else
                (if idx = 33 then 0 else if idx = 34 then 36 else if idx = 35 then 35 else 13))
            else
              (if idx < 41 then
                (if idx = 37 then 6 else if idx = 38 then 40 else if idx = 39 then 39 else 0)
              else
                (if idx = 41 then 0 else if idx = 42 then 48 else if idx = 43 then 47 else 13)))
          else
            (if idx < 52 then
              (if idx < 48 then
                (if idx = 45 then 7 else if idx = 46 then 40 else 39)
              else
                (if idx = 48 then 0 else if idx = 49 then 0 else if idx = 50 then 50 else 52))
            else
              (if idx < 56 then
                (if idx = 52 then 11 else if idx = 53 then 6 else if idx = 54 then 54 else 56)
              else
                (if idx = 56 then 0 else if idx = 57 then 0 else if idx = 58 then 62 else 64)))))
      else
        (if idx < 90 then
          (if idx < 75 then
            (if idx < 67 then
              (if idx < 63 then
                (if idx = 60 then 11 else if idx = 61 then 7 else 54)
              else
                (if idx = 63 then 56 else if idx = 64 then 0 else if idx = 65 then 0 else 195))
            else
              (if idx < 71 then
                (if idx = 67 then 210 else if idx = 68 then 23 else if idx = 69 then 226 else 39)
              else
                (if idx = 71 then 54 else if idx = 72 then 0 else if idx = 73 then 0 else 207)))
          else
            (if idx < 82 then
              (if idx < 78 then
                (if idx = 75 then 222 else if idx = 76 then 23 else 238)
              else
                (if idx = 78 then 39 else if idx = 79 then 54 else if idx = 80 then 0 else 0))
            else
              (if idx < 86 then
                (if idx = 82 then 196 else if idx = 83 then 212 else if idx = 84 then 32 else 226)
              else
                (if idx = 86 then 40 else if idx = 87 then 56 else if idx = 88 then 0 else 0))))
        else
          (if idx < 105 then
            (if idx < 97 then
              (if idx < 93 then
                (if idx = 90 then 208 else if idx = 91 then 224 else 32)
              else
                (if idx = 93 then 238 else if idx = 94 then 40 else if idx = 95 then 56 else 0))
            else
              (if idx < 101 then
                (if idx = 97 then 0 else if idx = 98 then 196 else if idx = 99 then 210 else 24)
              else
                (if idx = 101 then 228 else if idx = 102 then 48 else if idx = 103 then 62 else 0)))
          else
            (if idx < 112 then
              (if idx < 108 then
                (if idx = 105 then 0 else if idx = 106 then 208 else 222)
              else
                (if idx = 108 then 24 else if idx = 109 then 240 else if idx = 110 then 48 else 62))
            else
              (if idx < 116 then
                (if idx = 112 then 0 else if idx = 113 then 0 else if idx = 114 then 195 else 212)
              else
                (if idx = 116 then 31 else if idx = 117 then 228 else if idx = 118 then 47 else 64))))))
    else
      (if idx < 180 then
        (if idx < 150 then
          (if idx < 135 then
            (if idx < 127 then
              (if idx < 123 then
                (if idx = 120 then 0 else if idx = 121 then 0 else 207)
              else
                (if idx = 123 then 224 else if idx = 124 then 31 else if idx = 125 then 240 else 47))
            else
              (if idx < 131 then
                (if idx = 127 then 64 else if idx = 128 then 0 else if idx = 129 then 183 else 128)
              else
                (if idx = 131 then 111 else if idx = 132 then 168 else if idx = 133 then 95 else 152)))
          else
            (if idx < 142 then
              (if idx < 138 then
                (if idx = 135 then 135 else if idx = 136 then 80 else 191)
              else
                (if idx = 138 then 120 else if idx = 139 then 103 else if idx = 140 then 176 else 87))
            else
              (if idx < 146 then
                (if idx = 142 then 160 else if idx = 143 then 143 else if idx = 144 then 72 else 182)
              else
                (if idx = 146 then 126 else if idx = 147 then 112 else if idx = 148 then 168 else 94))))
        else
          (if idx < 165 then
            (if idx < 157 then
              (if idx < 153 then
                (if idx = 150 then 150 else if idx = 151 then 136 else 80)
              else
                (if idx = 153 then 190 else if idx = 154 then 118 else if idx = 155 then 104 else 176))
            else
              (if idx < 161 then
                (if idx = 157 then 86 else if idx = 158 then 158 else if idx = 159 then 144 else 72)
              else
                (if idx = 161 then 180 else if idx = 162 then 124 else if idx = 163 then 108 else 164)))
          else
            (if idx < 172 then
              (if idx < 168 then
                (if idx = 165 then 96 else if idx = 166 then 152 else 136)
              else
                (if idx = 168 then 80 else if idx = 169 then 188 else if idx = 170 then 116 else 100))
            else
              (if idx < 176 then
                (if idx = 172 then 172 else if idx = 173 then 88 else if idx = 174 then 160 else 144)
              else
                (if idx = 176 then 72 else if idx = 177 then 177 else if idx = 178 then 122 else 107)))))
      else
        (if idx < 210 then
          (if idx < 195 then
            (if idx < 187 then
              (if idx < 183 then
                (if idx = 180 then 164 else if idx = 181 then 93 else 150)
              else
                (if idx = 183 then 135 else if idx = 184 then 80 else if idx = 185 then 185 else 114))
            else
              (if idx < 191 then
                (if idx = 187 then 99 else if idx = 188 then 172 else if idx = 189 then 85 else 158)
              else
                (if idx = 191 then 143 else if idx = 192 then 72 else if idx = 193 then 163 else 136)))
          else
            (if idx < 202 then
              (if idx < 198 then
                (if idx = 195 then 135 else if idx = 196 then 164 else 79)
              else
                (if idx = 198 then 108 else if idx = 199 then 107 else if idx = 200 then 80 else 71))
            else
              (if idx < 206 then
                (if idx = 202 then 100 else if idx = 203 then 99 else if idx = 204 then 72 else 171)
              else
                (if idx = 206 then 144 else if idx = 207 then 143 else if idx = 208 then 172 else 162))))
        else
          (if idx < 225 then
            (if idx < 217 then
              (if idx < 213 then
                (if idx = 210 then 150 else if idx = 211 then 152 else 164)
              else
                (if idx = 213 then 78 else if idx = 214 then 122 else if idx = 215 then 124 else 80))
            else
              (if idx < 221 then
                (if idx = 217 then 70 else if idx = 218 then 114 else if idx = 219 then 116 else 72)
              else
                (if idx = 221 then 170 else if idx = 222 then 158 else if idx = 223 then 160 else 172)))
          else
            (if idx < 233 then
              (if idx < 229 then
                (if idx = 225 then 146 else if idx = 226 then 164 else if idx = 227 then 168 else 150)
              else
                (if idx = 229 then 76 else if idx = 230 then 122 else if idx = 231 then 126 else 80))
            else
              (if idx < 237 then
                (if idx = 233 then 68 else if idx = 234 then 114 else if idx = 235 then 118 else 72)
              else
                (if idx = 237 then 154 else if idx = 238 then 172 else if idx = 239 then 176 else 158)))))))

private theorem step_tab_pi2_1_ok :
    all241 (fun i => decide (tab_pi2_1 i < 241 ∧ octStepPi2Fast octOne (ball1At i) = ball1At (tab_pi2_1 i))) = true := by
  decide

private theorem reach_tab_pi2_1_ok :
    all241 (fun i => reachesPred tab_pi2_1 (fun j => decide (ball1At j ∈ att_pi2_1)) i 4) = true := by
  decide

private theorem check_pi2_1_conv : ∀ x : OctInt, octNorm x ≤ 1 → ∃ k : ℕ, ((octStepPi2 octOne)^[k]) x ∈ att_pi2_1 :=
  by
    have hs : all241 (fun i => decide (tab_pi2_1 i < 241 ∧ octStepPi2 octOne (ball1At i) = ball1At (tab_pi2_1 i))) = true := by
      simpa only [octStepPi2Fast_eq] using step_tab_pi2_1_ok
    exact ball1_conv_of_tab hs reach_tab_pi2_1_ok

private def tab_pi2_e1 (idx : ℕ) : ℕ :=
  (if idx < 120 then
      (if idx < 60 then
        (if idx < 30 then
          (if idx < 15 then
            (if idx < 7 then
              (if idx < 3 then
                (if idx = 0 then 0 else if idx = 1 then 207 else 195)
              else
                (if idx = 3 then 199 else if idx = 4 then 203 else if idx = 5 then 39 else 43))
            else
              (if idx < 11 then
                (if idx = 7 then 35 else if idx = 8 then 47 else if idx = 9 then 23 else 27)
              else
                (if idx = 11 then 19 else if idx = 12 then 31 else if idx = 13 then 16 else 13)))
          else
            (if idx < 22 then
              (if idx < 18 then
                (if idx = 15 then 0 else if idx = 16 then 0 else 32)
              else
                (if idx = 18 then 13 else if idx = 19 then 0 else if idx = 20 then 31 else 20))
            else
              (if idx < 26 then
                (if idx = 22 then 13 else if idx = 23 then 0 else if idx = 24 then 19 else 24)
              else
                (if idx = 26 then 0 else if idx = 27 then 11 else if idx = 28 then 23 else 24))))
        else
          (if idx < 45 then
            (if idx < 37 then
              (if idx < 33 then
                (if idx = 30 then 0 else if idx = 31 then 10 else 23)
              else
                (if idx = 33 then 48 else if idx = 34 then 13 else if idx = 35 then 0 else 47))
            else
              (if idx < 41 then
                (if idx = 37 then 36 else if idx = 38 then 13 else if idx = 39 then 0 else 35)
              else
                (if idx = 41 then 40 else if idx = 42 then 0 else if idx = 43 then 7 else 39)))
          else
            (if idx < 52 then
              (if idx < 48 then
                (if idx = 45 then 40 else if idx = 46 then 0 else 6)
              else
                (if idx = 48 then 39 else if idx = 49 then 64 else if idx = 50 then 0 else 11))
            else
              (if idx < 56 then
                (if idx = 52 then 62 else if idx = 53 then 52 else if idx = 54 then 0 else 11)
              else
                (if idx = 56 then 50 else if idx = 57 then 56 else if idx = 58 then 7 else 0)))))
      else
        (if idx < 90 then
          (if idx < 75 then
            (if idx < 67 then
              (if idx < 63 then
                (if idx = 60 then 54 else if idx = 61 then 56 else 6)
              else
                (if idx = 63 then 0 else if idx = 64 then 54 else if idx = 65 then 72 else 143))
            else
              (if idx < 71 then
                (if idx = 67 then 158 else if idx = 68 then 85 else if idx = 69 then 172 else 99)
              else
                (if idx = 71 then 114 else if idx = 72 then 185 else if idx = 73 then 80 else 135)))
          else
            (if idx < 82 then
              (if idx < 78 then
                (if idx = 75 then 150 else if idx = 76 then 93 else 164)
              else
                (if idx = 78 then 107 else if idx = 79 then 122 else if idx = 80 then 177 else 88))
            else
              (if idx < 86 then
                (if idx = 82 then 160 else if idx = 83 then 144 else if idx = 84 then 72 else 188)
              else
                (if idx = 86 then 116 else if idx = 87 then 100 else if idx = 88 then 172 else 96))))
        else
          (if idx < 105 then
            (if idx < 97 then
              (if idx < 93 then
                (if idx = 90 then 152 else if idx = 91 then 136 else 80)
              else
                (if idx = 93 then 180 else if idx = 94 then 124 else if idx = 95 then 108 else 164))
            else
              (if idx < 101 then
                (if idx = 97 then 104 else if idx = 98 then 176 else if idx = 99 then 190 else 118)
              else
                (if idx = 101 then 144 else if idx = 102 then 72 else if idx = 103 then 86 else 158)))
          else
            (if idx < 112 then
              (if idx < 108 then
                (if idx = 105 then 112 else if idx = 106 then 168 else 182)
              else
                (if idx = 108 then 126 else if idx = 109 then 136 else if idx = 110 then 80 else 94))
            else
              (if idx < 116 then
                (if idx = 112 then 150 else if idx = 113 then 120 else if idx = 114 then 191 else 176)
              else
                (if idx = 116 then 103 else if idx = 117 then 160 else if idx = 118 then 87 else 72))))))
    else
      (if idx < 180 then
        (if idx < 150 then
          (if idx < 135 then
            (if idx < 127 then
              (if idx < 123 then
                (if idx = 120 then 143 else if idx = 121 then 128 else 183)
              else
                (if idx = 123 then 168 else if idx = 124 then 111 else if idx = 125 then 152 else 95))
            else
              (if idx < 131 then
                (if idx = 127 then 80 else if idx = 128 then 135 else if idx = 129 then 64 else 0)
              else
                (if idx = 131 then 228 else if idx = 132 then 47 else if idx = 133 then 212 else 31)))
          else
            (if idx < 142 then
              (if idx < 138 then
                (if idx = 135 then 0 else if idx = 136 then 195 else 64)
              else
                (if idx = 138 then 0 else if idx = 139 then 240 else if idx = 140 then 47 else 224))
            else
              (if idx < 146 then
                (if idx = 142 then 31 else if idx = 143 then 0 else if idx = 144 then 207 else 48)
              else
                (if idx = 146 then 228 else if idx = 147 then 0 else if idx = 148 then 62 else 196))))
        else
          (if idx < 165 then
            (if idx < 157 then
              (if idx < 153 then
                (if idx = 150 then 0 else if idx = 151 then 24 else 210)
              else
                (if idx = 153 then 48 else if idx = 154 then 240 else if idx = 155 then 0 else 62))
            else
              (if idx < 161 then
                (if idx = 157 then 208 else if idx = 158 then 0 else if idx = 159 then 24 else 222)
              else
                (if idx = 161 then 32 else if idx = 162 then 212 else if idx = 163 then 196 else 0)))
          else
            (if idx < 172 then
              (if idx < 168 then
                (if idx = 165 then 0 else if idx = 166 then 56 else 40)
              else
                (if idx = 168 then 226 else if idx = 169 then 32 else if idx = 170 then 224 else 208))
            else
              (if idx < 176 then
                (if idx = 172 then 0 else if idx = 173 then 0 else if idx = 174 then 56 else 40)
              else
                (if idx = 176 then 238 else if idx = 177 then 0 else if idx = 178 then 195 else 210)))))
      else
        (if idx < 210 then
          (if idx < 195 then
            (if idx < 187 then
              (if idx < 183 then
                (if idx = 180 then 23 else if idx = 181 then 226 else 39)
              else
                (if idx = 183 then 54 else if idx = 184 then 0 else if idx = 185 then 0 else 207))
            else
              (if idx < 191 then
                (if idx = 187 then 222 else if idx = 188 then 23 else if idx = 189 then 238 else 39)
              else
                (if idx = 191 then 54 else if idx = 192 then 0 else if idx = 193 then 100 else 72)))
          else
            (if idx < 202 then
              (if idx < 198 then
                (if idx = 195 then 71 else if idx = 196 then 99 else 136)
              else
                (if idx = 198 then 164 else if idx = 199 then 163 else if idx = 200 then 135 else 144))
            else
              (if idx < 206 then
                (if idx = 202 then 172 else if idx = 203 then 171 else if idx = 204 then 143 else 108)
              else
                (if idx = 206 then 80 else if idx = 207 then 79 else if idx = 208 then 107 else 116))))
        else
          (if idx < 225 then
            (if idx < 217 then
              (if idx < 213 then
                (if idx = 210 then 70 else if idx = 211 then 72 else 114)
              else
                (if idx = 213 then 152 else if idx = 214 then 162 else if idx = 215 then 164 else 150))
            else
              (if idx < 221 then
                (if idx = 217 then 160 else if idx = 218 then 170 else if idx = 219 then 172 else 158)
              else
                (if idx = 221 then 124 else if idx = 222 then 78 else if idx = 223 then 80 else 122)))
          else
            (if idx < 233 then
              (if idx < 229 then
                (if idx = 225 then 118 else if idx = 226 then 68 else if idx = 227 then 72 else 114)
              else
                (if idx = 229 then 168 else if idx = 230 then 146 else if idx = 231 then 150 else 164))
            else
              (if idx < 237 then
                (if idx = 233 then 176 else if idx = 234 then 154 else if idx = 235 then 158 else 172)
              else
                (if idx = 237 then 126 else if idx = 238 then 76 else if idx = 239 then 80 else 122)))))))

private theorem step_tab_pi2_e1_ok :
    all241 (fun i => decide (tab_pi2_e1 i < 241 ∧ octStepPi2Fast octE1 (ball1At i) = ball1At (tab_pi2_e1 i))) = true := by
  decide

private theorem reach_tab_pi2_e1_ok :
    all241 (fun i => reachesPred tab_pi2_e1 (fun j => decide (ball1At j ∈ att_pi2_e1)) i 7) = true := by
  decide

private theorem check_pi2_e1_conv : ∀ x : OctInt, octNorm x ≤ 1 → ∃ k : ℕ, ((octStepPi2 octE1)^[k]) x ∈ att_pi2_e1 :=
  by
    have hs : all241 (fun i => decide (tab_pi2_e1 i < 241 ∧ octStepPi2 octE1 (ball1At i) = ball1At (tab_pi2_e1 i))) = true := by
      simpa only [octStepPi2Fast_eq] using step_tab_pi2_e1_ok
    exact ball1_conv_of_tab hs reach_tab_pi2_e1_ok

private def tab_pi2_e4 (idx : ℕ) : ℕ :=
  (if idx < 120 then
      (if idx < 60 then
        (if idx < 30 then
          (if idx < 15 then
            (if idx < 7 then
              (if idx < 3 then
                (if idx = 0 then 0 else if idx = 1 then 31 else 19)
              else
                (if idx = 3 then 27 else if idx = 4 then 23 else if idx = 5 then 0 else 0))
            else
              (if idx < 11 then
                (if idx = 7 then 16 else if idx = 8 then 13 else if idx = 9 then 199 else 203)
              else
                (if idx = 11 then 207 else if idx = 12 then 195 else if idx = 13 then 47 else 35)))
          else
            (if idx < 22 then
              (if idx < 18 then
                (if idx = 15 then 39 else if idx = 16 then 43 else 68)
              else
                (if idx = 18 then 114 else if idx = 19 then 118 else if idx = 20 then 72 else 154))
            else
              (if idx < 26 then
                (if idx = 22 then 172 else if idx = 23 then 176 else if idx = 24 then 158 else 146)
              else
                (if idx = 26 then 164 else if idx = 27 then 168 else if idx = 28 then 150 else 76))))
        else
          (if idx < 45 then
            (if idx < 37 then
              (if idx < 33 then
                (if idx = 30 then 122 else if idx = 31 then 126 else 80)
              else
                (if idx = 33 then 13 else if idx = 34 then 0 else if idx = 35 then 13 else 0))
            else
              (if idx < 41 then
                (if idx = 37 then 35 else if idx = 38 then 39 else if idx = 39 then 47 else 39)
              else
                (if idx = 41 then 36 else if idx = 42 then 40 else if idx = 43 then 48 else 40)))
          else
            (if idx < 52 then
              (if idx < 48 then
                (if idx = 45 then 0 else if idx = 46 then 6 else 0)
              else
                (if idx = 48 then 7 else if idx = 49 then 72 else if idx = 50 then 172 else 164))
            else
              (if idx < 56 then
                (if idx = 52 then 80 else if idx = 53 then 99 else if idx = 54 then 143 else 135)
              else
                (if idx = 56 then 107 else if idx = 57 then 100 else if idx = 58 then 144 else 136)))))
      else
        (if idx < 90 then
          (if idx < 75 then
            (if idx < 67 then
              (if idx < 63 then
                (if idx = 60 then 108 else if idx = 61 then 71 else 171)
              else
                (if idx = 63 then 163 else if idx = 64 then 79 else if idx = 65 then 24 else 0))
            else
              (if idx < 71 then
                (if idx = 67 then 24 else if idx = 68 then 0 else if idx = 69 then 210 else 62)
              else
                (if idx = 71 then 222 else if idx = 72 then 62 else if idx = 73 then 196 else 48)))
          else
            (if idx < 82 then
              (if idx < 78 then
                (if idx = 75 then 208 else if idx = 76 then 48 else 0)
              else
                (if idx = 78 then 228 else if idx = 79 then 0 else if idx = 80 then 240 else 176))
            else
              (if idx < 86 then
                (if idx = 82 then 72 else if idx = 83 then 168 else if idx = 84 then 80 else 103)
              else
                (if idx = 86 then 143 else if idx = 87 then 111 else if idx = 88 then 135 else 120))))
        else
          (if idx < 105 then
            (if idx < 97 then
              (if idx < 93 then
                (if idx = 90 then 160 else if idx = 91 then 128 else 152)
              else
                (if idx = 93 then 191 else if idx = 94 then 87 else if idx = 95 then 183 else 95))
            else
              (if idx < 101 then
                (if idx = 97 then 23 else if idx = 98 then 0 else if idx = 99 then 23 else 0)
              else
                (if idx = 101 then 210 else if idx = 102 then 54 else if idx = 103 then 222 else 54)))
          else
            (if idx < 112 then
              (if idx < 108 then
                (if idx = 105 then 195 else if idx = 106 then 39 else 207)
              else
                (if idx = 108 then 39 else if idx = 109 then 0 else if idx = 110 then 226 else 0))
            else
              (if idx < 116 then
                (if idx = 112 then 238 else if idx = 113 then 172 else if idx = 114 then 72 else 164)
              else
                (if idx = 116 then 80 else if idx = 117 then 100 else if idx = 118 then 144 else 108))))))
    else
      (if idx < 180 then
        (if idx < 150 then
          (if idx < 135 then
            (if idx < 127 then
              (if idx < 123 then
                (if idx = 120 then 136 else if idx = 121 then 116 else 160)
              else
                (if idx = 123 then 124 else if idx = 124 then 152 else if idx = 125 then 188 else 88))
            else
              (if idx < 131 then
                (if idx = 127 then 180 else if idx = 128 then 96 else if idx = 129 then 196 else 40)
              else
                (if idx = 131 then 208 else if idx = 132 then 40 else if idx = 133 then 0 else 226)))
          else
            (if idx < 142 then
              (if idx < 138 then
                (if idx = 135 then 0 else if idx = 136 then 238 else 32)
              else
                (if idx = 138 then 0 else if idx = 139 then 32 else if idx = 140 then 0 else 212))
            else
              (if idx < 146 then
                (if idx = 142 then 56 else if idx = 143 then 224 else if idx = 144 then 56 else 114)
              else
                (if idx = 146 then 158 else if idx = 147 then 122 else if idx = 148 then 150 else 185))))
        else
          (if idx < 165 then
            (if idx < 157 then
              (if idx < 153 then
                (if idx = 150 then 85 else if idx = 151 then 177 else 93)
              else
                (if idx = 153 then 172 else if idx = 154 then 72 else if idx = 155 then 164 else 80))
            else
              (if idx < 161 then
                (if idx = 157 then 99 else if idx = 158 then 143 else if idx = 159 then 107 else 135)
              else
                (if idx = 161 then 195 else if idx = 162 then 47 else if idx = 163 then 207 else 47)))
          else
            (if idx < 172 then
              (if idx < 168 then
                (if idx = 165 then 0 else if idx = 166 then 228 else 0)
              else
                (if idx = 168 then 240 else if idx = 169 then 31 else if idx = 170 then 0 else 31))
            else
              (if idx < 176 then
                (if idx = 172 then 0 else if idx = 173 then 212 else if idx = 174 then 64 else 224)
              else
                (if idx = 176 then 64 else if idx = 177 then 118 else if idx = 178 then 158 else 126)))))
      else
        (if idx < 210 then
          (if idx < 195 then
            (if idx < 187 then
              (if idx < 183 then
                (if idx = 180 then 150 else if idx = 181 then 190 else 86)
              else
                (if idx = 183 then 182 else if idx = 184 then 94 else if idx = 185 then 176 else 72))
            else
              (if idx < 191 then
                (if idx = 187 then 168 else if idx = 188 then 80 else if idx = 189 then 104 else 144)
              else
                (if idx = 191 then 112 else if idx = 192 then 136 else if idx = 193 then 50 else 54)))
          else
            (if idx < 202 then
              (if idx < 198 then
                (if idx = 195 then 62 else if idx = 196 then 54 else 0)
              else
                (if idx = 198 then 6 else if idx = 199 then 0 else if idx = 200 then 7 else 11))
            else
              (if idx < 206 then
                (if idx = 202 then 0 else if idx = 203 then 11 else if idx = 204 then 0 else 52)
              else
                (if idx = 206 then 56 else if idx = 207 then 64 else if idx = 208 then 56 else 114))))
        else
          (if idx < 225 then
            (if idx < 217 then
              (if idx < 213 then
                (if idx = 210 then 158 else if idx = 211 then 150 else 122)
              else
                (if idx = 213 then 70 else if idx = 214 then 170 else if idx = 215 then 162 else 78))
            else
              (if idx < 221 then
                (if idx = 217 then 72 else if idx = 218 then 172 else if idx = 219 then 164 else 80)
              else
                (if idx = 221 then 116 else if idx = 222 then 160 else if idx = 223 then 152 else 124)))
          else
            (if idx < 233 then
              (if idx < 229 then
                (if idx = 225 then 0 else if idx = 226 then 23 else if idx = 227 then 24 else 10)
              else
                (if idx = 229 then 13 else if idx = 230 then 19 else if idx = 231 then 20 else 0))
            else
              (if idx < 237 then
                (if idx = 233 then 0 else if idx = 234 then 23 else if idx = 235 then 24 else 11)
              else
                (if idx = 237 then 13 else if idx = 238 then 31 else if idx = 239 then 32 else 0)))))))

private theorem step_tab_pi2_e4_ok :
    all241 (fun i => decide (tab_pi2_e4 i < 241 ∧ octStepPi2Fast octE4 (ball1At i) = ball1At (tab_pi2_e4 i))) = true := by
  decide

private theorem reach_tab_pi2_e4_ok :
    all241 (fun i => reachesPred tab_pi2_e4 (fun j => decide (ball1At j ∈ att_pi2_e4)) i 19) = true := by
  decide

private theorem check_pi2_e4_conv : ∀ x : OctInt, octNorm x ≤ 1 → ∃ k : ℕ, ((octStepPi2 octE4)^[k]) x ∈ att_pi2_e4 :=
  by
    have hs : all241 (fun i => decide (tab_pi2_e4 i < 241 ∧ octStepPi2 octE4 (ball1At i) = ball1At (tab_pi2_e4 i))) = true := by
      simpa only [octStepPi2Fast_eq] using step_tab_pi2_e4_ok
    exact ball1_conv_of_tab hs reach_tab_pi2_e4_ok

private def tab_pi2_e6 (idx : ℕ) : ℕ :=
  (if idx < 120 then
      (if idx < 60 then
        (if idx < 30 then
          (if idx < 15 then
            (if idx < 7 then
              (if idx < 3 then
                (if idx = 0 then 0 else if idx = 1 then 0 else 0)
              else
                (if idx = 3 then 13 else if idx = 4 then 16 else if idx = 5 then 31 else 19))
            else
              (if idx < 11 then
                (if idx = 7 then 27 else if idx = 8 then 23 else if idx = 9 then 35 else 47)
              else
                (if idx = 11 then 39 else if idx = 12 then 43 else if idx = 13 then 199 else 203)))
          else
            (if idx < 22 then
              (if idx < 18 then
                (if idx = 15 then 195 else if idx = 16 then 207 else 176)
              else
                (if idx = 18 then 118 else if idx = 19 then 126 else if idx = 20 then 168 else 158))
            else
              (if idx < 26 then
                (if idx = 22 then 72 else if idx = 23 then 80 else if idx = 24 then 150 else 154)
              else
                (if idx = 26 then 68 else if idx = 27 then 76 else if idx = 28 then 146 else 172))))
        else
          (if idx < 45 then
            (if idx < 37 then
              (if idx < 33 then
                (if idx = 30 then 114 else if idx = 31 then 122 else 164)
              else
                (if idx = 33 then 158 else if idx = 34 then 114 else if idx = 35 then 122 else 150))
            else
              (if idx < 41 then
                (if idx = 37 then 170 else if idx = 38 then 70 else if idx = 39 then 78 else 162)
              else
                (if idx = 41 then 172 else if idx = 42 then 72 else if idx = 43 then 80 else 164)))
          else
            (if idx < 52 then
              (if idx < 48 then
                (if idx = 45 then 160 else if idx = 46 then 116 else 124)
              else
                (if idx = 48 then 152 else if idx = 49 then 62 else if idx = 50 then 54 else 50))
            else
              (if idx < 56 then
                (if idx = 52 then 54 else if idx = 53 then 0 else if idx = 54 then 7 else 0)
              else
                (if idx = 56 then 6 else if idx = 57 then 11 else if idx = 58 then 0 else 11)))))
      else
        (if idx < 90 then
          (if idx < 75 then
            (if idx < 67 then
              (if idx < 63 then
                (if idx = 60 then 0 else if idx = 61 then 64 else 56)
              else
                (if idx = 63 then 52 else if idx = 64 then 56 else if idx = 65 then 103 else 111))
            else
              (if idx < 71 then
                (if idx = 67 then 143 else if idx = 68 then 135 else if idx = 69 then 191 else 183)
              else
                (if idx = 71 then 87 else if idx = 72 then 95 else if idx = 73 then 176 else 168)))
          else
            (if idx < 82 then
              (if idx < 78 then
                (if idx = 75 then 72 else if idx = 76 then 80 else 120)
              else
                (if idx = 78 then 128 else if idx = 79 then 160 else if idx = 80 then 152 else 62))
            else
              (if idx < 86 then
                (if idx = 82 then 62 else if idx = 83 then 222 else if idx = 84 then 210 else 240)
              else
                (if idx = 86 then 228 else if idx = 87 then 0 else if idx = 88 then 0 else 0))))
        else
          (if idx < 105 then
            (if idx < 97 then
              (if idx < 93 then
                (if idx = 90 then 0 else if idx = 91 then 24 else 24)
              else
                (if idx = 93 then 48 else if idx = 94 then 48 else if idx = 95 then 208 else 196))
            else
              (if idx < 101 then
                (if idx = 97 then 0 else if idx = 98 then 0 else if idx = 99 then 238 else 226)
              else
                (if idx = 101 then 224 else if idx = 102 then 212 else if idx = 103 then 56 else 56)))
          else
            (if idx < 112 then
              (if idx < 108 then
                (if idx = 105 then 208 else if idx = 106 then 196 else 40)
              else
                (if idx = 108 then 40 else if idx = 109 then 32 else if idx = 110 then 32 else 0))
            else
              (if idx < 116 then
                (if idx = 112 then 0 else if idx = 113 then 85 else if idx = 114 then 93 else 185)
              else
                (if idx = 116 then 177 else if idx = 117 then 143 else if idx = 118 then 135 else 99))))))
    else
      (if idx < 180 then
        (if idx < 150 then
          (if idx < 135 then
            (if idx < 127 then
              (if idx < 123 then
                (if idx = 120 then 107 else if idx = 121 then 158 else 150)
              else
                (if idx = 123 then 114 else if idx = 124 then 122 else if idx = 125 then 72 else 80))
            else
              (if idx < 131 then
                (if idx = 127 then 172 else if idx = 128 then 164 else if idx = 129 then 222 else 210)
              else
                (if idx = 131 then 54 else if idx = 132 then 54 else if idx = 133 then 0 else 0)))
          else
            (if idx < 142 then
              (if idx < 138 then
                (if idx = 135 then 238 else if idx = 136 then 226 else 23)
              else
                (if idx = 138 then 23 else if idx = 139 then 0 else if idx = 140 then 0 else 207))
            else
              (if idx < 146 then
                (if idx = 142 then 195 else if idx = 143 then 39 else if idx = 144 then 39 else 144)
              else
                (if idx = 146 then 136 else if idx = 147 then 100 else if idx = 148 then 108 else 88))))
        else
          (if idx < 165 then
            (if idx < 157 then
              (if idx < 153 then
                (if idx = 150 then 96 else if idx = 151 then 188 else 180)
              else
                (if idx = 153 then 72 else if idx = 154 then 80 else if idx = 155 then 172 else 164))
            else
              (if idx < 161 then
                (if idx = 157 then 160 else if idx = 158 then 152 else if idx = 159 then 116 else 124)
              else
                (if idx = 161 then 190 else if idx = 162 then 182 else if idx = 163 then 86 else 94)))
          else
            (if idx < 172 then
              (if idx < 168 then
                (if idx = 165 then 104 else if idx = 166 then 112 else 144)
              else
                (if idx = 168 then 136 else if idx = 169 then 118 else if idx = 170 then 126 else 158))
            else
              (if idx < 176 then
                (if idx = 172 then 150 else if idx = 173 then 176 else if idx = 174 then 168 else 72)
              else
                (if idx = 176 then 80 else if idx = 177 then 240 else if idx = 178 then 228 else 0)))))
      else
        (if idx < 210 then
          (if idx < 195 then
            (if idx < 187 then
              (if idx < 183 then
                (if idx = 180 then 0 else if idx = 181 then 64 else 64)
              else
                (if idx = 183 then 224 else if idx = 184 then 212 else if idx = 185 then 47 else 47))
            else
              (if idx < 191 then
                (if idx = 187 then 207 else if idx = 188 then 195 else if idx = 189 then 0 else 0)
              else
                (if idx = 191 then 31 else if idx = 192 then 31 else if idx = 193 then 171 else 71)))
          else
            (if idx < 202 then
              (if idx < 198 then
                (if idx = 195 then 79 else if idx = 196 then 163 else 144)
              else
                (if idx = 198 then 100 else if idx = 199 then 108 else if idx = 200 then 136 else 143))
            else
              (if idx < 206 then
                (if idx = 202 then 99 else if idx = 203 then 107 else if idx = 204 then 135 else 172)
              else
                (if idx = 206 then 72 else if idx = 207 then 80 else if idx = 208 then 164 else 0))))
        else
          (if idx < 225 then
            (if idx < 217 then
              (if idx < 213 then
                (if idx = 210 then 7 else if idx = 211 then 0 else 6)
              else
                (if idx = 213 then 48 else if idx = 214 then 40 else if idx = 215 then 36 else 40))
            else
              (if idx < 221 then
                (if idx = 217 then 47 else if idx = 218 then 39 else if idx = 219 then 35 else 39)
              else
                (if idx = 221 then 13 else if idx = 222 then 0 else if idx = 223 then 13 else 0)))
          else
            (if idx < 233 then
              (if idx < 229 then
                (if idx = 225 then 10 else if idx = 226 then 0 else if idx = 227 then 11 else 0)
              else
                (if idx = 229 then 24 else if idx = 230 then 20 else if idx = 231 then 24 else 32))
            else
              (if idx < 237 then
                (if idx = 233 then 23 else if idx = 234 then 19 else if idx = 235 then 23 else 31)
              else
                (if idx = 237 then 0 else if idx = 238 then 13 else if idx = 239 then 0 else 13)))))))

private theorem step_tab_pi2_e6_ok :
    all241 (fun i => decide (tab_pi2_e6 i < 241 ∧ octStepPi2Fast octE6 (ball1At i) = ball1At (tab_pi2_e6 i))) = true := by
  decide

private theorem reach_tab_pi2_e6_ok :
    all241 (fun i => reachesPred tab_pi2_e6 (fun j => decide (ball1At j ∈ att_pi2_e6)) i 18) = true := by
  decide

private theorem check_pi2_e6_conv : ∀ x : OctInt, octNorm x ≤ 1 → ∃ k : ℕ, ((octStepPi2 octE6)^[k]) x ∈ att_pi2_e6 :=
  by
    have hs : all241 (fun i => decide (tab_pi2_e6 i < 241 ∧ octStepPi2 octE6 (ball1At i) = ball1At (tab_pi2_e6 i))) = true := by
      simpa only [octStepPi2Fast_eq] using step_tab_pi2_e6_ok
    exact ball1_conv_of_tab hs reach_tab_pi2_e6_ok

private def tab_pi2_w (idx : ℕ) : ℕ :=
  (if idx < 120 then
      (if idx < 60 then
        (if idx < 30 then
          (if idx < 15 then
            (if idx < 7 then
              (if idx < 3 then
                (if idx = 0 then 0 else if idx = 1 then 158 else 146)
              else
                (if idx = 3 then 126 else if idx = 4 then 114 else if idx = 5 then 150 else 154))
            else
              (if idx < 11 then
                (if idx = 7 then 122 else if idx = 8 then 118 else if idx = 9 then 0 else 0)
              else
                (if idx = 11 then 24 else if idx = 12 then 31 else if idx = 13 then 23 else 32)))
          else
            (if idx < 22 then
              (if idx < 18 then
                (if idx = 15 then 13 else if idx = 16 then 11 else 0)
              else
                (if idx = 18 then 27 else if idx = 19 then 16 else if idx = 20 then 19 else 0))
            else
              (if idx < 26 then
                (if idx = 22 then 20 else if idx = 23 then 10 else if idx = 24 then 19 else 31)
              else
                (if idx = 26 then 13 else if idx = 27 then 23 else if idx = 28 then 0 else 24))))
        else
          (if idx < 45 then
            (if idx < 37 then
              (if idx < 33 then
                (if idx = 30 then 13 else if idx = 31 then 23 else 0)
              else
                (if idx = 33 then 104 else if idx = 34 then 120 else if idx = 35 then 103 else 118))
            else
              (if idx < 41 then
                (if idx = 37 then 224 else if idx = 38 then 208 else if idx = 39 then 222 else 207)
              else
                (if idx = 41 then 64 else if idx = 42 then 48 else if idx = 43 then 62 else 47)))
          else
            (if idx < 52 then
              (if idx < 48 then
                (if idx = 45 then 136 else if idx = 46 then 152 else 135)
              else
                (if idx = 48 then 150 else if idx = 49 then 191 else if idx = 50 then 190 else 176))
            else
              (if idx < 56 then
                (if idx = 52 then 176 else if idx = 53 then 0 else if idx = 54 then 0 else 31)
              else
                (if idx = 56 then 24 else if idx = 57 then 228 else if idx = 58 then 228 else 0)))))
      else
        (if idx < 90 then
          (if idx < 75 then
            (if idx < 67 then
              (if idx < 63 then
                (if idx = 60 then 0 else if idx = 61 then 95 else 94)
              else
                (if idx = 63 then 80 else if idx = 64 then 80 else if idx = 65 then 116 else 99))
            else
              (if idx < 71 then
                (if idx = 67 then 100 else if idx = 68 then 114 else if idx = 69 then 56 else 39)
              else
                (if idx = 71 then 40 else if idx = 72 then 54 else if idx = 73 then 64 else 47)))
          else
            (if idx < 82 then
              (if idx < 78 then
                (if idx = 75 then 48 else if idx = 76 then 62 else 124)
              else
                (if idx = 78 then 107 else if idx = 79 then 108 else if idx = 80 then 122 else 71))
            else
              (if idx < 86 then
                (if idx = 82 then 70 else if idx = 83 then 72 else if idx = 84 then 72 else 6)
              else
                (if idx = 86 then 6 else if idx = 87 then 0 else if idx = 88 then 0 else 0))))
        else
          (if idx < 105 then
            (if idx < 97 then
              (if idx < 93 then
                (if idx = 90 then 0 else if idx = 91 then 11 else 13)
              else
                (if idx = 93 then 79 else if idx = 94 then 78 else if idx = 95 then 80 else 80))
            else
              (if idx < 101 then
                (if idx = 97 then 99 else if idx = 98 then 116 else if idx = 99 then 100 else 114)
              else
                (if idx = 101 then 56 else if idx = 102 then 39 else if idx = 103 then 54 else 40)))
          else
            (if idx < 112 then
              (if idx < 108 then
                (if idx = 105 then 224 else if idx = 106 then 207 else 222)
              else
                (if idx = 108 then 208 else if idx = 109 then 135 else if idx = 110 then 152 else 136))
            else
              (if idx < 116 then
                (if idx = 112 then 150 else if idx = 113 then 188 else if idx = 114 then 185 else 172)
              else
                (if idx = 116 then 172 else if idx = 117 then 226 else if idx = 118 then 226 else 0))))))
    else
      (if idx < 180 then
        (if idx < 150 then
          (if idx < 135 then
            (if idx < 127 then
              (if idx < 123 then
                (if idx = 120 then 0 else if idx = 121 then 0 else 0)
              else
                (if idx = 123 then 32 else if idx = 124 then 23 else if idx = 125 then 96 else 93))
            else
              (if idx < 131 then
                (if idx = 127 then 80 else if idx = 128 then 80 else if idx = 129 then 212 else 195)
              else
                (if idx = 131 then 210 else if idx = 132 then 196 else if idx = 133 then 107 else 124)))
          else
            (if idx < 142 then
              (if idx < 138 then
                (if idx = 135 then 108 else if idx = 136 then 122 else 143)
              else
                (if idx = 138 then 160 else if idx = 139 then 144 else if idx = 140 then 158 else 56))
            else
              (if idx < 146 then
                (if idx = 142 then 39 else if idx = 143 then 54 else if idx = 144 then 40 else 0)
              else
                (if idx = 146 then 0 else if idx = 147 then 32 else if idx = 148 then 23 else 180))))
        else
          (if idx < 165 then
            (if idx < 157 then
              (if idx < 153 then
                (if idx = 150 then 177 else if idx = 151 then 164 else 164)
              else
                (if idx = 153 then 88 else if idx = 154 then 85 else if idx = 155 then 72 else 72))
            else
              (if idx < 161 then
                (if idx = 157 then 238 else if idx = 158 then 238 else if idx = 159 then 0 else 0)
              else
                (if idx = 161 then 52 else if idx = 162 then 35 else if idx = 163 then 36 else 50)))
          else
            (if idx < 172 then
              (if idx < 168 then
                (if idx = 165 then 152 else if idx = 166 then 135 else 136)
              else
                (if idx = 168 then 150 else if idx = 169 then 160 else if idx = 170 then 143 else 144))
            else
              (if idx < 176 then
                (if idx = 172 then 158 else if idx = 173 then 56 else if idx = 174 then 39 else 40)
              else
                (if idx = 176 then 54 else if idx = 177 then 0 else if idx = 178 then 0 else 11)))))
      else
        (if idx < 210 then
          (if idx < 195 then
            (if idx < 187 then
              (if idx < 183 then
                (if idx = 180 then 13 else if idx = 181 then 163 else 162)
              else
                (if idx = 183 then 164 else if idx = 184 then 164 else if idx = 185 then 171 else 170))
            else
              (if idx < 191 then
                (if idx = 187 then 172 else if idx = 188 then 172 else if idx = 189 then 7 else 7)
              else
                (if idx = 191 then 0 else if idx = 192 then 0 else if idx = 193 then 212 else 196)))
          else
            (if idx < 202 then
              (if idx < 198 then
                (if idx = 195 then 210 else if idx = 196 then 195 else 112)
              else
                (if idx = 198 then 128 else if idx = 199 then 111 else if idx = 200 then 126 else 144))
            else
              (if idx < 206 then
                (if idx = 202 then 160 else if idx = 203 then 143 else if idx = 204 then 158 else 64)
              else
                (if idx = 206 then 48 else if idx = 207 then 62 else if idx = 208 then 47 else 0))))
        else
          (if idx < 225 then
            (if idx < 217 then
              (if idx < 213 then
                (if idx = 210 then 0 else if idx = 211 then 31 else 24)
              else
                (if idx = 213 then 183 else if idx = 214 then 182 else if idx = 215 then 168 else 168))
            else
              (if idx < 221 then
                (if idx = 217 then 87 else if idx = 218 then 86 else if idx = 219 then 72 else 72)
              else
                (if idx = 221 then 240 else if idx = 222 then 240 else if idx = 223 then 0 else 0)))
          else
            (if idx < 233 then
              (if idx < 229 then
                (if idx = 225 then 68 else if idx = 226 then 35 else if idx = 227 then 195 else 164)
              else
                (if idx = 229 then 43 else if idx = 230 then 76 else if idx = 231 then 168 else 199))
            else
              (if idx < 237 then
                (if idx = 233 then 203 else if idx = 234 then 172 else if idx = 235 then 72 else 39)
              else
                (if idx = 237 then 176 else if idx = 238 then 207 else if idx = 239 then 47 else 80)))))))

private theorem step_tab_pi2_w_ok :
    all241 (fun i => decide (tab_pi2_w i < 241 ∧ octStepPi2Fast octW (ball1At i) = ball1At (tab_pi2_w i))) = true := by
  decide

private theorem reach_tab_pi2_w_ok :
    all241 (fun i => reachesPred tab_pi2_w (fun j => decide (ball1At j ∈ att_pi2_w)) i 17) = true := by
  decide

private theorem check_pi2_w_conv : ∀ x : OctInt, octNorm x ≤ 1 → ∃ k : ℕ, ((octStepPi2 octW)^[k]) x ∈ att_pi2_w :=
  by
    have hs : all241 (fun i => decide (tab_pi2_w i < 241 ∧ octStepPi2 octW (ball1At i) = ball1At (tab_pi2_w i))) = true := by
      simpa only [octStepPi2Fast_eq] using step_tab_pi2_w_ok
    exact ball1_conv_of_tab hs reach_tab_pi2_w_ok

private def tab_pi2_h (idx : ℕ) : ℕ :=
  (if idx < 120 then
      (if idx < 60 then
        (if idx < 30 then
          (if idx < 15 then
            (if idx < 7 then
              (if idx < 3 then
                (if idx = 0 then 0 else if idx = 1 then 172 else 162)
              else
                (if idx = 3 then 124 else if idx = 4 then 114 else if idx = 5 then 7 else 13))
            else
              (if idx < 11 then
                (if idx = 7 then 39 else if idx = 8 then 48 else if idx = 9 then 164 else 170)
              else
                (if idx = 11 then 122 else if idx = 12 then 116 else if idx = 13 then 47 else 40)))
          else
            (if idx < 22 then
              (if idx < 18 then
                (if idx = 15 then 0 else if idx = 16 then 0 else 188)
              else
                (if idx = 18 then 160 else if idx = 19 then 191 else if idx = 20 then 160 else 0))
            else
              (if idx < 26 then
                (if idx = 22 then 40 else if idx = 23 then 0 else if idx = 24 then 47 else 212)
              else
                (if idx = 26 then 0 else if idx = 27 then 212 else if idx = 28 then 0 else 108))))
        else
          (if idx < 45 then
            (if idx < 37 then
              (if idx < 33 then
                (if idx = 30 then 80 else if idx = 31 then 111 else 80)
              else
                (if idx = 33 then 36 else if idx = 34 then 13 else if idx = 35 then 43 else 13))
            else
              (if idx < 41 then
                (if idx = 37 then 35 else if idx = 38 then 0 else if idx = 39 then 35 else 0)
              else
                (if idx = 41 then 0 else if idx = 42 then 40 else if idx = 43 then 0 else 47)))
          else
            (if idx < 52 then
              (if idx < 48 then
                (if idx = 45 then 6 else if idx = 46 then 39 else 16)
              else
                (if idx = 48 then 39 else if idx = 49 then 120 else if idx = 50 then 208 else 32))
            else
              (if idx < 56 then
                (if idx = 52 then 168 else if idx = 53 then 116 else if idx = 54 then 207 else 31)
              else
                (if idx = 56 then 164 else if idx = 57 then 88 else if idx = 58 then 240 else 64)))))
      else
        (if idx < 90 then
          (if idx < 75 then
            (if idx < 67 then
              (if idx < 63 then
                (if idx = 60 then 136 else if idx = 61 then 87 else 238)
              else
                (if idx = 63 then 56 else if idx = 64 then 135 else if idx = 65 then 100 else 118))
            else
              (if idx < 71 then
                (if idx = 67 then 24 else if idx = 68 then 62 else if idx = 69 then 114 else 99)
              else
                (if idx = 71 then 54 else if idx = 72 then 23 else if idx = 73 then 32 else 64)))
          else
            (if idx < 82 then
              (if idx < 78 then
                (if idx = 75 then 108 else if idx = 76 then 126 else 56)
              else
                (if idx = 78 then 31 else if idx = 79 then 122 else if idx = 80 then 107 else 190))
            else
              (if idx < 86 then
                (if idx = 82 then 158 else if idx = 83 then 210 else if idx = 84 then 0 else 185)
              else
                (if idx = 86 then 158 else if idx = 87 then 210 else if idx = 88 then 0 else 0))))
        else
          (if idx < 105 then
            (if idx < 97 then
              (if idx < 93 then
                (if idx = 90 then 48 else if idx = 91 then 112 else 80)
              else
                (if idx = 93 then 0 else if idx = 94 then 39 else if idx = 95 then 107 else 80))
            else
              (if idx < 101 then
                (if idx = 97 then 68 else if idx = 98 then 72 else if idx = 99 then 50 else 0)
              else
                (if idx = 101 then 71 else if idx = 102 then 72 else if idx = 103 then 10 else 54)))
          else
            (if idx < 112 then
              (if idx < 108 then
                (if idx = 105 then 52 else if idx = 106 then 13 else 76)
              else
                (if idx = 108 then 80 else if idx = 109 then 0 else if idx = 110 then 56 else 79))
            else
              (if idx < 116 then
                (if idx = 112 then 80 else if idx = 113 then 114 else if idx = 114 then 118 else 24)
              else
                (if idx = 116 then 23 else if idx = 117 then 86 else if idx = 118 then 85 else 54))))))
    else
      (if idx < 180 then
        (if idx < 150 then
          (if idx < 135 then
            (if idx < 127 then
              (if idx < 123 then
                (if idx = 120 then 62 else if idx = 121 then 208 else 207)
              else
                (if idx = 123 then 164 else if idx = 124 then 168 else if idx = 125 then 238 else 240))
            else
              (if idx < 131 then
                (if idx = 127 then 136 else if idx = 128 then 135 else if idx = 129 then 0 else 48)
              else
                (if idx = 131 then 182 else if idx = 132 then 150 else if idx = 133 then 0 else 39)))
          else
            (if idx < 142 then
              (if idx < 138 then
                (if idx = 135 then 177 else if idx = 136 then 150 else 104)
              else
                (if idx = 138 then 72 else if idx = 139 then 222 else if idx = 140 then 0 else 99))
            else
              (if idx < 146 then
                (if idx = 142 then 72 else if idx = 143 then 222 else if idx = 144 then 0 else 20)
              else
                (if idx = 146 then 0 else if idx = 147 then 136 else if idx = 148 then 168 else 6))))
        else
          (if idx < 165 then
            (if idx < 157 then
              (if idx < 153 then
                (if idx = 150 then 19 else if idx = 151 then 164 else 135)
              else
                (if idx = 153 then 144 else if idx = 154 then 176 else if idx = 155 then 24 else 11))
            else
              (if idx < 161 then
                (if idx = 157 then 172 else if idx = 158 then 143 else if idx = 159 then 0 else 23)
              else
                (if idx = 161 then 196 else if idx = 162 then 195 else if idx = 163 then 122 else 126)))
          else
            (if idx < 172 then
              (if idx < 168 then
                (if idx = 165 then 226 else if idx = 166 then 228 else 94)
              else
                (if idx = 168 then 93 else if idx = 169 then 172 else if idx = 170 then 176 else 24))
            else
              (if idx < 176 then
                (if idx = 172 then 23 else if idx = 173 then 144 else if idx = 174 then 143 else 54)
              else
                (if idx = 176 then 62 else if idx = 177 then 0 else if idx = 178 then 13 else 146)))))
      else
        (if idx < 210 then
          (if idx < 195 then
            (if idx < 187 then
              (if idx < 183 then
                (if idx = 180 then 164 else if idx = 181 then 0 else 7)
              else
                (if idx = 183 then 163 else if idx = 184 then 150 else if idx = 185 then 154 else 172))
            else
              (if idx < 191 then
                (if idx = 187 then 11 else if idx = 188 then 0 else if idx = 189 then 171 else 158)
              else
                (if idx = 191 then 11 else if idx = 192 then 0 else if idx = 193 then 0 else 40)))
          else
            (if idx < 202 then
              (if idx < 198 then
                (if idx = 195 then 0 else if idx = 196 then 47 else 180)
              else
                (if idx = 198 then 152 else if idx = 199 then 183 else if idx = 200 then 152 else 100))
            else
              (if idx < 206 then
                (if idx = 202 then 72 else if idx = 203 then 103 else if idx = 204 then 72 else 224)
              else
                (if idx = 206 then 0 else if idx = 207 then 224 else if idx = 208 then 0 else 70))))
        else
          (if idx < 225 then
            (if idx < 217 then
              (if idx < 213 then
                (if idx = 210 then 19 else if idx = 211 then 195 else 150)
              else
                (if idx = 213 then 27 else if idx = 214 then 78 else if idx = 215 then 152 else 199))
            else
              (if idx < 221 then
                (if idx = 217 then 203 else if idx = 218 then 158 else if idx = 219 then 72 else 23)
              else
                (if idx = 221 then 160 else if idx = 222 then 207 else if idx = 223 then 31 else 80)))
          else
            (if idx < 233 then
              (if idx < 229 then
                (if idx = 225 then 196 else if idx = 226 then 195 else if idx = 227 then 228 else 226)
              else
                (if idx = 229 then 128 else if idx = 230 then 124 else if idx = 231 then 96 else 95))
            else
              (if idx < 237 then
                (if idx = 233 then 176 else if idx = 234 then 172 else if idx = 235 then 144 else 143)
              else
                (if idx = 237 then 32 else if idx = 238 then 31 else if idx = 239 then 64 else 56)))))))

private theorem step_tab_pi2_h_ok :
    all241 (fun i => decide (tab_pi2_h i < 241 ∧ octStepPi2Fast octH (ball1At i) = ball1At (tab_pi2_h i))) = true := by
  decide

private theorem reach_tab_pi2_h_ok :
    all241 (fun i => reachesPred tab_pi2_h (fun j => decide (ball1At j ∈ att_pi2_h)) i 18) = true := by
  decide

private theorem check_pi2_h_conv : ∀ x : OctInt, octNorm x ≤ 1 → ∃ k : ℕ, ((octStepPi2 octH)^[k]) x ∈ att_pi2_h :=
  by
    have hs : all241 (fun i => decide (tab_pi2_h i < 241 ∧ octStepPi2 octH (ball1At i) = ball1At (tab_pi2_h i))) = true := by
      simpa only [octStepPi2Fast_eq] using step_tab_pi2_h_ok
    exact ball1_conv_of_tab hs reach_tab_pi2_h_ok

private def tab_pi2_assocL (idx : ℕ) : ℕ :=
  (if idx < 120 then
      (if idx < 60 then
        (if idx < 30 then
          (if idx < 15 then
            (if idx < 7 then
              (if idx < 3 then
                (if idx = 0 then 0 else if idx = 1 then 40 else 35)
              else
                (if idx = 3 then 0 else if idx = 4 then 0 else if idx = 5 then 150 else 160))
            else
              (if idx < 11 then
                (if idx = 7 then 80 else if idx = 8 then 70 else if idx = 9 then 13 else 6)
              else
                (if idx = 11 then 36 else if idx = 12 then 39 else if idx = 13 then 158 else 152)))
          else
            (if idx < 22 then
              (if idx < 18 then
                (if idx = 15 then 78 else if idx = 16 then 72 else 56)
              else
                (if idx = 18 then 95 else if idx = 19 then 143 else if idx = 20 then 238 else 212))
            else
              (if idx < 26 then
                (if idx = 22 then 180 else if idx = 23 then 100 else if idx = 24 then 0 else 0)
              else
                (if idx = 26 then 152 else if idx = 27 then 72 else if idx = 28 then 47 else 32))))
        else
          (if idx < 45 then
            (if idx < 37 then
              (if idx < 33 then
                (if idx = 30 then 128 else if idx = 31 then 176 else 208)
              else
                (if idx = 33 then 116 else if idx = 34 then 215 else if idx = 35 then 0 else 170))
            else
              (if idx < 41 then
                (if idx = 37 then 216 else if idx = 38 then 124 else if idx = 39 then 172 else 3)
              else
                (if idx = 41 then 2 else if idx = 42 then 162 else if idx = 43 then 114 else 213)))
          else
            (if idx < 52 then
              (if idx < 48 then
                (if idx = 45 then 164 else if idx = 46 then 199 else 214)
              else
                (if idx = 48 then 122 else if idx = 49 then 87 else if idx = 50 then 188 else 160))
            else
              (if idx < 56 then
                (if idx = 52 then 120 else if idx = 53 then 56 else if idx = 54 then 224 else 0)
              else
                (if idx = 56 then 32 else if idx = 57 then 226 else if idx = 58 then 0 else 47)))))
      else
        (if idx < 90 then
          (if idx < 75 then
            (if idx < 67 then
              (if idx < 63 then
                (if idx = 60 then 196 else if idx = 61 then 135 else 108)
              else
                (if idx = 63 then 80 else if idx = 64 then 168 else if idx = 65 then 39 else 158))
            else
              (if idx < 71 then
                (if idx = 67 then 196 else if idx = 68 then 114 else if idx = 69 then 80 else 0)
              else
                (if idx = 71 then 164 else if idx = 72 then 24 else if idx = 73 then 228 else 85)))
          else
            (if idx < 82 then
              (if idx < 78 then
                (if idx = 75 then 0 else if idx = 76 then 190 else 135)
              else
                (if idx = 78 then 62 else if idx = 79 then 112 else if idx = 80 then 222 else 114))
            else
              (if idx < 86 then
                (if idx = 82 then 6 else if idx = 83 then 72 else if idx = 84 then 13 else 0)
              else
                (if idx = 86 then 122 else if idx = 87 then 0 else if idx = 88 then 80 else 71))))
        else
          (if idx < 105 then
            (if idx < 97 then
              (if idx < 93 then
                (if idx = 90 then 0 else if idx = 91 then 118 else 0)
              else
                (if idx = 93 then 11 else if idx = 94 then 79 else if idx = 95 then 11 else 126))
            else
              (if idx < 101 then
                (if idx = 97 then 72 else if idx = 98 then 39 else if idx = 99 then 172 else 208)
              else
                (if idx = 101 then 0 else if idx = 102 then 150 else if idx = 103 then 24 else 122)))
          else
            (if idx < 112 then
              (if idx < 108 then
                (if idx = 105 then 143 else if idx = 106 then 240 else 104)
              else
                (if idx = 108 then 0 else if idx = 109 then 62 else if idx = 110 then 93 else 210))
            else
              (if idx < 116 then
                (if idx = 112 then 182 else if idx = 113 then 56 else if idx = 114 then 172 else 13)
              else
                (if idx = 116 then 172 else if idx = 117 then 164 else if idx = 118 then 54 else 164))))))
    else
      (if idx < 180 then
        (if idx < 150 then
          (if idx < 135 then
            (if idx < 127 then
              (if idx < 123 then
                (if idx = 120 then 0 else if idx = 121 then 0 else 171)
              else
                (if idx = 123 then 64 else if idx = 124 then 176 else if idx = 125 then 163 else 10))
            else
              (if idx < 131 then
                (if idx = 127 then 168 else if idx = 128 then 62 else if idx = 129 then 99 else 19)
              else
                (if idx = 131 then 68 else if idx = 132 then 0 else if idx = 133 then 23 else 107)))
          else
            (if idx < 142 then
              (if idx < 138 then
                (if idx = 135 then 11 else if idx = 136 then 76 else 72)
              else
                (if idx = 138 then 7 else if idx = 139 then 100 else if idx = 140 then 20 else 0))
            else
              (if idx < 146 then
                (if idx = 142 then 80 else if idx = 143 then 24 else if idx = 144 then 108 else 0)
              else
                (if idx = 146 then 185 else if idx = 147 then 195 else if idx = 148 then 118 else 107))))
        else
          (if idx < 165 then
            (if idx < 157 then
              (if idx < 153 then
                (if idx = 150 then 222 else if idx = 151 then 168 else 23)
              else
                (if idx = 153 then 226 else if idx = 154 then 86 else if idx = 155 then 48 else 158))
            else
              (if idx < 161 then
                (if idx = 157 then 136 else if idx = 158 then 54 else if idx = 159 then 80 else 0)
              else
                (if idx = 161 then 31 else if idx = 162 then 143 else if idx = 163 then 52 else 154)))
          else
            (if idx < 172 then
              (if idx < 168 then
                (if idx = 165 then 135 else if idx = 166 then 23 else 146)
              else
                (if idx = 168 then 50 else if idx = 169 then 56 else if idx = 170 then 158 else 32))
            else
              (if idx < 176 then
                (if idx = 172 then 144 else if idx = 173 then 150 else if idx = 174 then 54 else 136)
              else
                (if idx = 176 then 24 else if idx = 177 then 99 else if idx = 178 then 0 else 176)))))
      else
        (if idx < 210 then
          (if idx < 195 then
            (if idx < 187 then
              (if idx < 183 then
                (if idx = 180 then 207 else if idx = 181 then 210 else 177)
              else
                (if idx = 183 then 23 else if idx = 184 then 126 else if idx = 185 then 144 else 238))
            else
              (if idx < 191 then
                (if idx = 187 then 72 else if idx = 188 then 48 else if idx = 189 then 54 else 94)
              else
                (if idx = 191 then 0 else if idx = 192 then 150 else if idx = 193 then 31 else 124)))
          else
            (if idx < 202 then
              (if idx < 198 then
                (if idx = 195 then 172 else if idx = 196 then 207 else 212)
              else
                (if idx = 198 then 183 else if idx = 199 then 103 else if idx = 200 then 0 else 0))
            else
              (if idx < 206 then
                (if idx = 202 then 152 else if idx = 203 then 72 else if idx = 204 then 40 else 64)
              else
                (if idx = 206 then 96 else if idx = 207 then 144 else if idx = 208 then 240 else 39))))
        else
          (if idx < 225 then
            (if idx < 217 then
              (if idx < 213 then
                (if idx = 210 then 229 else if idx = 211 then 199 else 13)
              else
                (if idx = 213 then 197 else if idx = 214 then 0 else if idx = 215 then 47 else 231))
            else
              (if idx < 221 then
                (if idx = 217 then 230 else if idx = 218 then 40 else if idx = 219 then 0 else 200)
              else
                (if idx = 221 then 7 else if idx = 222 then 198 else if idx = 223 then 232 else 48)))
          else
            (if idx < 233 then
              (if idx < 229 then
                (if idx = 225 then 116 else if idx = 226 then 31 else if idx = 227 then 195 else 164)
              else
                (if idx = 229 then 191 else if idx = 230 then 224 else if idx = 231 then 0 else 111))
            else
              (if idx < 237 then
                (if idx = 233 then 160 else if idx = 234 then 0 else if idx = 235 then 40 else 80)
              else
                (if idx = 237 then 88 else if idx = 238 then 64 else if idx = 239 then 228 else 136)))))))

private theorem step_tab_pi2_assocL_ok :
    all241 (fun i => decide (tab_pi2_assocL i < 241 ∧ octStepPi2AssocLFast octUAssoc (ball1At i) = ball1At (tab_pi2_assocL i))) = true := by
  decide

private theorem reach_tab_pi2_assocL_ok :
    all241 (fun i => reachesPred tab_pi2_assocL (fun j => decide (ball1At j ∈ att_pi2_assocL)) i 26) = true := by
  decide

private theorem check_pi2_assocL_conv : ∀ x : OctInt, octNorm x ≤ 1 → ∃ k : ℕ, ((octStepPi2AssocL octUAssoc)^[k]) x ∈ att_pi2_assocL :=
  by
    have hs : all241 (fun i => decide (tab_pi2_assocL i < 241 ∧ octStepPi2AssocL octUAssoc (ball1At i) = ball1At (tab_pi2_assocL i))) = true := by
      simpa only [octStepPi2AssocLFast_eq] using step_tab_pi2_assocL_ok
    exact ball1_conv_of_tab hs reach_tab_pi2_assocL_ok

private def tab_pi2_assocR (idx : ℕ) : ℕ :=
  (if idx < 120 then
      (if idx < 60 then
        (if idx < 30 then
          (if idx < 15 then
            (if idx < 7 then
              (if idx < 3 then
                (if idx = 0 then 0 else if idx = 1 then 144 else 139)
              else
                (if idx = 3 then 175 else if idx = 4 then 172 else if idx = 5 then 11 else 1))
            else
              (if idx < 11 then
                (if idx = 7 then 224 else if idx = 8 then 218 else if idx = 9 then 140 else 143)
              else
                (if idx = 11 then 171 else if idx = 12 then 176 else if idx = 13 then 0 else 0)))
          else
            (if idx < 22 then
              (if idx < 18 then
                (if idx = 15 then 222 else if idx = 16 then 220 else 0)
              else
                (if idx = 18 then 93 else if idx = 19 then 143 else if idx = 20 then 222 else 37))
            else
              (if idx < 26 then
                (if idx = 22 then 121 else if idx = 23 then 171 else if idx = 24 then 0 else 0)
              else
                (if idx = 26 then 90 else if idx = 27 then 140 else if idx = 28 then 222 else 34))))
        else
          (if idx < 45 then
            (if idx < 37 then
              (if idx < 33 then
                (if idx = 30 then 121 else if idx = 31 then 171 else 0)
              else
                (if idx = 33 then 0 else if idx = 34 then 213 else if idx = 35 then 0 else 222))
            else
              (if idx < 41 then
                (if idx = 37 then 215 else if idx = 38 then 3 else if idx = 39 then 224 else 3)
              else
                (if idx = 41 then 2 else if idx = 42 then 214 else if idx = 43 then 11 else 214)))
          else
            (if idx < 52 then
              (if idx < 48 then
                (if idx = 45 then 216 else if idx = 46 then 3 else 216)
              else
                (if idx = 48 then 0 else if idx = 49 then 0 else if idx = 50 then 169 else 138))
            else
              (if idx < 56 then
                (if idx = 52 then 34 else if idx = 53 then 223 else if idx = 54 then 123 else 92)
              else
                (if idx = 56 then 0 else if idx = 57 then 0 else if idx = 58 then 163 else 132)))))
      else
        (if idx < 90 then
          (if idx < 75 then
            (if idx < 67 then
              (if idx < 63 then
                (if idx = 60 then 34 else if idx = 61 then 216 else 123)
              else
                (if idx = 63 then 92 else if idx = 64 then 0 else if idx = 65 then 0 else 172))
            else
              (if idx < 71 then
                (if idx = 67 then 6 else if idx = 68 then 171 else if idx = 69 then 124 else 224)
              else
                (if idx = 71 then 123 else if idx = 72 then 0 else if idx = 73 then 0 else 175)))
          else
            (if idx < 82 then
              (if idx < 78 then
                (if idx = 75 then 14 else if idx = 76 then 171 else 127)
              else
                (if idx = 78 then 224 else if idx = 79 then 123 else if idx = 80 then 0 else 0))
            else
              (if idx < 86 then
                (if idx = 82 then 122 else if idx = 83 then 36 else if idx = 84 then 90 else 124)
              else
                (if idx = 86 then 3 else if idx = 87 then 92 else if idx = 88 then 0 else 0))))
        else
          (if idx < 105 then
            (if idx < 97 then
              (if idx < 93 then
                (if idx = 90 then 125 else if idx = 91 then 42 else 90)
              else
                (if idx = 93 then 127 else if idx = 94 then 3 else if idx = 95 then 92 else 0))
            else
              (if idx < 101 then
                (if idx = 97 then 0 else if idx = 98 then 122 else if idx = 99 then 6 else 121)
              else
                (if idx = 101 then 164 else if idx = 102 then 214 else if idx = 103 then 163 else 0)))
          else
            (if idx < 112 then
              (if idx < 108 then
                (if idx = 105 then 0 else if idx = 106 then 125 else 14)
              else
                (if idx = 108 then 121 else if idx = 109 then 167 else if idx = 110 then 214 else 163))
            else
              (if idx < 116 then
                (if idx = 112 then 0 else if idx = 113 then 0 else if idx = 114 then 172 else 36)
              else
                (if idx = 116 then 140 else if idx = 117 then 164 else if idx = 118 then 11 else 132))))))
    else
      (if idx < 180 then
        (if idx < 150 then
          (if idx < 135 then
            (if idx < 127 then
              (if idx < 123 then
                (if idx = 120 then 0 else if idx = 121 then 0 else 175)
              else
                (if idx = 123 then 42 else if idx = 124 then 140 else if idx = 125 then 167 else 11))
            else
              (if idx < 131 then
                (if idx = 127 then 132 else if idx = 128 then 0 else if idx = 129 then 68 else 58)
              else
                (if idx = 131 then 67 else if idx = 132 then 50 else if idx = 133 then 60 else 76)))
          else
            (if idx < 142 then
              (if idx < 138 then
                (if idx = 135 then 52 else if idx = 136 then 75 else 104)
              else
                (if idx = 138 then 24 else if idx = 139 then 100 else if idx = 140 then 22 else 32))
            else
              (if idx < 146 then
                (if idx = 142 then 112 else if idx = 143 then 30 else if idx = 144 then 108 else 177)
              else
                (if idx = 146 then 21 else if idx = 147 then 145 else if idx = 148 then 50 else 197))))
        else
          (if idx < 165 then
            (if idx < 157 then
              (if idx < 153 then
                (if idx = 150 then 107 else if idx = 151 then 229 else 75)
              else
                (if idx = 153 then 149 else if idx = 154 then 54 else if idx = 155 then 178 else 22))
            else
              (if idx < 161 then
                (if idx = 157 then 230 else if idx = 158 then 79 else if idx = 159 then 198 else 108)
              else
                (if idx = 161 then 74 else if idx = 162 then 239 else if idx = 163 then 73 else 237)))
          else
            (if idx < 172 then
              (if idx < 168 then
                (if idx = 165 then 231 else if idx = 166 then 76 else 229)
              else
                (if idx = 168 then 75 else if idx = 169 then 110 else if idx = 170 then 208 else 106))
            else
              (if idx < 176 then
                (if idx = 172 then 206 else if idx = 173 then 200 else if idx = 174 then 112 else 198)
              else
                (if idx = 176 then 108 else if idx = 177 then 187 else if idx = 178 then 205 else 155)))))
      else
        (if idx < 210 then
          (if idx < 195 then
            (if idx < 187 then
              (if idx < 183 then
                (if idx = 180 then 237 else if idx = 181 then 29 else 107)
              else
                (if idx = 183 then 52 else if idx = 184 then 75 else if idx = 185 then 159 else 238))
            else
              (if idx < 191 then
                (if idx = 187 then 188 else if idx = 188 then 206 else if idx = 189 then 56 else 79)
              else
                (if idx = 191 then 30 else if idx = 192 then 108 else if idx = 193 then 51 else 229)))
          else
            (if idx < 202 then
              (if idx < 198 then
                (if idx = 195 then 52 else if idx = 196 then 237 else 147)
              else
                (if idx = 198 then 73 else if idx = 199 then 155 else if idx = 200 then 75 else 180))
            else
              (if idx < 206 then
                (if idx = 202 then 106 else if idx = 203 then 188 else if idx = 204 then 108 else 26)
              else
                (if idx = 206 then 198 else if idx = 207 then 30 else if idx = 208 then 206 else 199))))
        else
          (if idx < 225 then
            (if idx < 217 then
              (if idx < 213 then
                (if idx = 210 then 107 else if idx = 211 then 76 else 229)
              else
                (if idx = 213 then 111 else if idx = 214 then 197 else if idx = 215 then 231 else 75))
            else
              (if idx < 221 then
                (if idx = 217 then 80 else if idx = 218 then 230 else if idx = 219 then 200 else 108)
              else
                (if idx = 221 then 232 else if idx = 222 then 79 else if idx = 223 then 112 else 198)))
          else
            (if idx < 233 then
              (if idx < 229 then
                (if idx = 225 then 185 else if idx = 226 then 237 else if idx = 227 then 50 else 107)
              else
                (if idx = 229 then 153 else if idx = 230 then 205 else if idx = 231 then 21 else 75))
            else
              (if idx < 237 then
                (if idx = 233 then 186 else if idx = 234 then 238 else if idx = 235 then 54 else 108)
              else
                (if idx = 237 then 157 else if idx = 238 then 206 else if idx = 239 then 22 else 79)))))))

private theorem step_tab_pi2_assocR_ok :
    all241 (fun i => decide (tab_pi2_assocR i < 241 ∧ octStepPi2AssocRFast octUAssoc (ball1At i) = ball1At (tab_pi2_assocR i))) = true := by
  decide

private theorem reach_tab_pi2_assocR_ok :
    all241 (fun i => reachesPred tab_pi2_assocR (fun j => decide (ball1At j ∈ att_pi2_assocR)) i 22) = true := by
  decide

private theorem check_pi2_assocR_conv : ∀ x : OctInt, octNorm x ≤ 1 → ∃ k : ℕ, ((octStepPi2AssocR octUAssoc)^[k]) x ∈ att_pi2_assocR :=
  by
    have hs : all241 (fun i => decide (tab_pi2_assocR i < 241 ∧ octStepPi2AssocR octUAssoc (ball1At i) = ball1At (tab_pi2_assocR i))) = true := by
      simpa only [octStepPi2AssocRFast_eq] using step_tab_pi2_assocR_ok
    exact ball1_conv_of_tab hs reach_tab_pi2_assocR_ok

private def tab_pi3_1 (idx : ℕ) : ℕ :=
  (if idx < 120 then
      (if idx < 60 then
        (if idx < 30 then
          (if idx < 15 then
            (if idx < 7 then
              (if idx < 3 then
                (if idx = 0 then 0 else if idx = 1 then 0 else 0)
              else
                (if idx = 3 then 0 else if idx = 4 then 0 else if idx = 5 then 0 else 0))
            else
              (if idx < 11 then
                (if idx = 7 then 0 else if idx = 8 then 0 else if idx = 9 then 0 else 0)
              else
                (if idx = 11 then 0 else if idx = 12 then 0 else if idx = 13 then 0 else 0)))
          else
            (if idx < 22 then
              (if idx < 18 then
                (if idx = 15 then 0 else if idx = 16 then 0 else 21)
              else
                (if idx = 18 then 17 else if idx = 19 then 23 else if idx = 20 then 18 else 29))
            else
              (if idx < 26 then
                (if idx = 22 then 30 else if idx = 23 then 24 else if idx = 24 then 22 else 27)
              else
                (if idx = 26 then 25 else if idx = 27 then 19 else if idx = 28 then 20 else 31))))
        else
          (if idx < 45 then
            (if idx < 37 then
              (if idx < 33 then
                (if idx = 30 then 26 else if idx = 31 then 32 else 28)
              else
                (if idx = 33 then 0 else if idx = 34 then 0 else if idx = 35 then 0 else 0))
            else
              (if idx < 41 then
                (if idx = 37 then 0 else if idx = 38 then 0 else if idx = 39 then 0 else 0)
              else
                (if idx = 41 then 0 else if idx = 42 then 0 else if idx = 43 then 0 else 0)))
          else
            (if idx < 52 then
              (if idx < 48 then
                (if idx = 45 then 0 else if idx = 46 then 0 else 0)
              else
                (if idx = 48 then 0 else if idx = 49 then 0 else if idx = 50 then 0 else 0))
            else
              (if idx < 56 then
                (if idx = 52 then 0 else if idx = 53 then 0 else if idx = 54 then 0 else 0)
              else
                (if idx = 56 then 0 else if idx = 57 then 0 else if idx = 58 then 0 else 0)))))
      else
        (if idx < 90 then
          (if idx < 75 then
            (if idx < 67 then
              (if idx < 63 then
                (if idx = 60 then 0 else if idx = 61 then 0 else 0)
              else
                (if idx = 63 then 0 else if idx = 64 then 0 else if idx = 65 then 97 else 114))
            else
              (if idx < 71 then
                (if idx = 67 then 115 else if idx = 68 then 100 else if idx = 69 then 0 else 0)
              else
                (if idx = 71 then 0 else if idx = 72 then 0 else if idx = 73 then 0 else 0)))
          else
            (if idx < 82 then
              (if idx < 78 then
                (if idx = 75 then 0 else if idx = 76 then 0 else 109)
              else
                (if idx = 78 then 126 else if idx = 79 then 127 else if idx = 80 then 112 else 99))
            else
              (if idx < 86 then
                (if idx = 82 then 113 else if idx = 83 then 116 else if idx = 84 then 98 else 0)
              else
                (if idx = 86 then 0 else if idx = 87 then 0 else if idx = 88 then 0 else 0))))
        else
          (if idx < 105 then
            (if idx < 97 then
              (if idx < 93 then
                (if idx = 90 then 0 else if idx = 91 then 0 else 0)
              else
                (if idx = 93 then 111 else if idx = 94 then 125 else if idx = 95 then 128 else 110))
            else
              (if idx < 101 then
                (if idx = 97 then 0 else if idx = 98 then 0 else if idx = 99 then 0 else 0)
              else
                (if idx = 101 then 189 else if idx = 102 then 173 else if idx = 103 then 176 else 192)))
          else
            (if idx < 112 then
              (if idx < 108 then
                (if idx = 105 then 177 else if idx = 106 then 161 else 164)
              else
                (if idx = 108 then 180 else if idx = 109 then 0 else if idx = 110 then 0 else 0))
            else
              (if idx < 116 then
                (if idx = 112 then 0 else if idx = 113 then 0 else if idx = 114 then 0 else 0)
              else
                (if idx = 116 then 0 else if idx = 117 then 175 else if idx = 118 then 190 else 191))))))
    else
      (if idx < 180 then
        (if idx < 150 then
          (if idx < 135 then
            (if idx < 127 then
              (if idx < 123 then
                (if idx = 120 then 174 else if idx = 121 then 163 else 178)
              else
                (if idx = 123 then 179 else if idx = 124 then 162 else if idx = 125 then 0 else 0))
            else
              (if idx < 131 then
                (if idx = 127 then 0 else if idx = 128 then 0 else if idx = 129 then 81 else 65)
              else
                (if idx = 131 then 68 else if idx = 132 then 84 else if idx = 133 then 47 else 61)))
          else
            (if idx < 142 then
              (if idx < 138 then
                (if idx = 135 then 64 else if idx = 136 then 46 else 35)
              else
                (if idx = 138 then 49 else if idx = 139 then 52 else if idx = 140 then 34 else 93))
            else
              (if idx < 146 then
                (if idx = 142 then 77 else if idx = 143 then 80 else if idx = 144 then 96 else 67)
              else
                (if idx = 146 then 82 else if idx = 147 then 83 else if idx = 148 then 66 else 45))))
        else
          (if idx < 165 then
            (if idx < 157 then
              (if idx < 153 then
                (if idx = 150 then 62 else if idx = 151 then 63 else 48)
              else
                (if idx = 153 then 33 else if idx = 154 then 50 else if idx = 155 then 51 else 36))
            else
              (if idx < 161 then
                (if idx = 157 then 79 else if idx = 158 then 94 else if idx = 159 then 95 else 78)
              else
                (if idx = 161 then 133 else if idx = 162 then 150 else if idx = 163 then 151 else 136)))
          else
            (if idx < 172 then
              (if idx < 168 then
                (if idx = 165 then 41 else if idx = 166 then 57 else 60)
              else
                (if idx = 168 then 44 else if idx = 169 then 37 else if idx = 170 then 53 else 56))
            else
              (if idx < 176 then
                (if idx = 172 then 40 else if idx = 173 then 137 else if idx = 174 then 154 else 155)
              else
                (if idx = 176 then 140 else if idx = 177 then 135 else if idx = 178 then 149 else 152)))))
      else
        (if idx < 210 then
          (if idx < 195 then
            (if idx < 187 then
              (if idx < 183 then
                (if idx = 180 then 134 else if idx = 181 then 58 else 42)
              else
                (if idx = 183 then 43 else if idx = 184 then 59 else if idx = 185 then 54 else 38))
            else
              (if idx < 191 then
                (if idx = 187 then 39 else if idx = 188 then 55 else if idx = 189 then 139 else 153)
              else
                (if idx = 191 then 156 else if idx = 192 then 138 else if idx = 193 then 87 else 69)))
          else
            (if idx < 202 then
              (if idx < 198 then
                (if idx = 195 then 72 else if idx = 196 then 86 else 131)
              else
                (if idx = 198 then 147 else if idx = 199 then 146 else if idx = 200 then 130 else 143))
            else
              (if idx < 206 then
                (if idx = 202 then 159 else if idx = 203 then 158 else if idx = 204 then 142 else 91)
              else
                (if idx = 206 then 73 else if idx = 207 then 76 else if idx = 208 then 90 else 85))))
        else
          (if idx < 225 then
            (if idx < 217 then
              (if idx < 213 then
                (if idx = 210 then 71 else if idx = 211 then 70 else 88)
              else
                (if idx = 213 then 145 else if idx = 214 then 132 else if idx = 215 then 129 else 148))
            else
              (if idx < 221 then
                (if idx = 217 then 157 else if idx = 218 then 144 else if idx = 219 then 141 else 160)
              else
                (if idx = 221 then 89 else if idx = 222 then 75 else if idx = 223 then 74 else 92)))
          else
            (if idx < 233 then
              (if idx < 229 then
                (if idx = 225 then 226 else if idx = 226 then 228 else if idx = 227 then 235 else 236)
              else
                (if idx = 229 then 225 else if idx = 230 then 232 else if idx = 231 then 227 else 231))
            else
              (if idx < 237 then
                (if idx = 233 then 234 else if idx = 234 then 238 else if idx = 235 then 233 else 240)
              else
                (if idx = 237 then 229 else if idx = 238 then 230 else if idx = 239 then 237 else 239)))))))

private theorem step_tab_pi3_1_ok :
    all241 (fun i => decide (tab_pi3_1 i < 241 ∧ octStepPi3Fast octOne (ball1At i) = ball1At (tab_pi3_1 i))) = true := by
  decide

private theorem reach_tab_pi3_1_ok :
    all241 (fun i => reachesPred tab_pi3_1 (fun j => decide (ball1At j ∈ att_pi3_1)) i 4) = true := by
  decide

private theorem check_pi3_1_conv : ∀ x : OctInt, octNorm x ≤ 1 → ∃ k : ℕ, ((octStepPi3 octOne)^[k]) x ∈ att_pi3_1 :=
  by
    have hs : all241 (fun i => decide (tab_pi3_1 i < 241 ∧ octStepPi3 octOne (ball1At i) = ball1At (tab_pi3_1 i))) = true := by
      simpa only [octStepPi3Fast_eq] using step_tab_pi3_1_ok
    exact ball1_conv_of_tab hs reach_tab_pi3_1_ok

private def tab_pi3_e4 (idx : ℕ) : ℕ :=
  (if idx < 120 then
      (if idx < 60 then
        (if idx < 30 then
          (if idx < 15 then
            (if idx < 7 then
              (if idx < 3 then
                (if idx = 0 then 0 else if idx = 1 then 0 else 0)
              else
                (if idx = 3 then 0 else if idx = 4 then 0 else if idx = 5 then 0 else 0))
            else
              (if idx < 11 then
                (if idx = 7 then 0 else if idx = 8 then 0 else if idx = 9 then 0 else 0)
              else
                (if idx = 11 then 0 else if idx = 12 then 0 else if idx = 13 then 0 else 0)))
          else
            (if idx < 22 then
              (if idx < 18 then
                (if idx = 15 then 0 else if idx = 16 then 0 else 234)
              else
                (if idx = 18 then 238 else if idx = 19 then 233 else if idx = 20 then 240 else 229))
            else
              (if idx < 26 then
                (if idx = 22 then 230 else if idx = 23 then 237 else if idx = 24 then 239 else 226)
              else
                (if idx = 26 then 228 else if idx = 27 then 235 else if idx = 28 then 236 else 225))))
        else
          (if idx < 45 then
            (if idx < 37 then
              (if idx < 33 then
                (if idx = 30 then 232 else if idx = 31 then 227 else 231)
              else
                (if idx = 33 then 0 else if idx = 34 then 0 else if idx = 35 then 0 else 0))
            else
              (if idx < 41 then
                (if idx = 37 then 0 else if idx = 38 then 0 else if idx = 39 then 0 else 0)
              else
                (if idx = 41 then 0 else if idx = 42 then 0 else if idx = 43 then 0 else 0)))
          else
            (if idx < 52 then
              (if idx < 48 then
                (if idx = 45 then 0 else if idx = 46 then 0 else 0)
              else
                (if idx = 48 then 0 else if idx = 49 then 142 else if idx = 50 then 90 else 86))
            else
              (if idx < 56 then
                (if idx = 52 then 130 else if idx = 53 then 158 else if idx = 54 then 76 else 72)
              else
                (if idx = 56 then 146 else if idx = 57 then 159 else if idx = 58 then 73 else 69)))))
      else
        (if idx < 90 then
          (if idx < 75 then
            (if idx < 67 then
              (if idx < 63 then
                (if idx = 60 then 147 else if idx = 61 then 143 else 91)
              else
                (if idx = 63 then 87 else if idx = 64 then 131 else if idx = 65 then 0 else 192))
            else
              (if idx < 71 then
                (if idx = 67 then 180 else if idx = 68 then 0 else if idx = 69 then 0 else 176)
              else
                (if idx = 71 then 164 else if idx = 72 then 0 else if idx = 73 then 0 else 173)))
          else
            (if idx < 82 then
              (if idx < 78 then
                (if idx = 75 then 161 else if idx = 76 then 0 else 0)
              else
                (if idx = 78 then 189 else if idx = 79 then 177 else if idx = 80 then 0 else 34))
            else
              (if idx < 86 then
                (if idx = 82 then 96 else if idx = 83 then 84 else if idx = 84 then 46 else 52)
              else
                (if idx = 86 then 80 else if idx = 87 then 68 else if idx = 88 then 64 else 49))))
        else
          (if idx < 105 then
            (if idx < 97 then
              (if idx < 93 then
                (if idx = 90 then 77 else if idx = 91 then 65 else 61)
              else
                (if idx = 93 then 35 else if idx = 94 then 93 else if idx = 95 then 81 else 47))
            else
              (if idx < 101 then
                (if idx = 97 then 100 else if idx = 98 then 0 else if idx = 99 then 0 else 112)
              else
                (if idx = 101 then 115 else if idx = 102 then 0 else if idx = 103 then 0 else 127)))
          else
            (if idx < 112 then
              (if idx < 108 then
                (if idx = 105 then 114 else if idx = 106 then 0 else 0)
              else
                (if idx = 108 then 126 else if idx = 109 then 97 else if idx = 110 then 0 else 0))
            else
              (if idx < 116 then
                (if idx = 112 then 109 else if idx = 113 then 40 else if idx = 114 then 140 else 136)
              else
                (if idx = 116 then 44 else if idx = 117 then 56 else if idx = 118 then 155 else 151))))))
    else
      (if idx < 180 then
        (if idx < 150 then
          (if idx < 135 then
            (if idx < 127 then
              (if idx < 123 then
                (if idx = 120 then 60 else if idx = 121 then 53 else 154)
              else
                (if idx = 123 then 150 else if idx = 124 then 57 else if idx = 125 then 37 else 137))
            else
              (if idx < 131 then
                (if idx = 127 then 133 else if idx = 128 then 41 else if idx = 129 then 113 else 0)
              else
                (if idx = 131 then 0 else if idx = 132 then 125 else if idx = 133 then 99 else 0)))
          else
            (if idx < 142 then
              (if idx < 138 then
                (if idx = 135 then 0 else if idx = 136 then 111 else 98)
              else
                (if idx = 138 then 0 else if idx = 139 then 0 else if idx = 140 then 110 else 116))
            else
              (if idx < 146 then
                (if idx = 142 then 0 else if idx = 143 then 0 else if idx = 144 then 128 else 38)
              else
                (if idx = 146 then 153 else if idx = 147 then 149 else if idx = 148 then 42 else 54))))
        else
          (if idx < 165 then
            (if idx < 157 then
              (if idx < 153 then
                (if idx = 150 then 139 else if idx = 151 then 135 else 58)
              else
                (if idx = 153 then 55 else if idx = 154 then 138 else if idx = 155 then 134 else 59))
            else
              (if idx < 161 then
                (if idx = 157 then 39 else if idx = 158 then 156 else if idx = 159 then 152 else 43)
              else
                (if idx = 161 then 0 else if idx = 162 then 190 else if idx = 163 then 178 else 0)))
          else
            (if idx < 172 then
              (if idx < 168 then
                (if idx = 165 then 0 else if idx = 166 then 175 else 163)
              else
                (if idx = 168 then 0 else if idx = 169 then 0 else if idx = 170 then 174 else 162))
            else
              (if idx < 176 then
                (if idx = 172 then 0 else if idx = 173 then 0 else if idx = 174 then 191 else 179)
              else
                (if idx = 176 then 0 else if idx = 177 then 50 else if idx = 178 then 94 else 82)))))
      else
        (if idx < 210 then
          (if idx < 195 then
            (if idx < 187 then
              (if idx < 183 then
                (if idx = 180 then 62 else if idx = 181 then 33 else 79)
              else
                (if idx = 183 then 67 else if idx = 184 then 45 else if idx = 185 then 36 else 78))
            else
              (if idx < 191 then
                (if idx = 187 then 66 else if idx = 188 then 48 else if idx = 189 then 51 else 95)
              else
                (if idx = 191 then 83 else if idx = 192 then 63 else if idx = 193 then 0 else 0)))
          else
            (if idx < 202 then
              (if idx < 198 then
                (if idx = 195 then 0 else if idx = 196 then 0 else 0)
              else
                (if idx = 198 then 0 else if idx = 199 then 0 else if idx = 200 then 0 else 0))
            else
              (if idx < 206 then
                (if idx = 202 then 0 else if idx = 203 then 0 else if idx = 204 then 0 else 0)
              else
                (if idx = 206 then 0 else if idx = 207 then 0 else if idx = 208 then 0 else 144))))
        else
          (if idx < 225 then
            (if idx < 217 then
              (if idx < 213 then
                (if idx = 210 then 75 else if idx = 211 then 71 else 132)
              else
                (if idx = 213 then 157 else if idx = 214 then 89 else if idx = 215 then 85 else 145))
            else
              (if idx < 221 then
                (if idx = 217 then 160 else if idx = 218 then 92 else if idx = 219 then 88 else 148)
              else
                (if idx = 221 then 141 else if idx = 222 then 74 else if idx = 223 then 70 else 129)))
          else
            (if idx < 233 then
              (if idx < 229 then
                (if idx = 225 then 22 else if idx = 226 then 24 else if idx = 227 then 30 else 29)
              else
                (if idx = 229 then 18 else if idx = 230 then 23 else if idx = 231 then 17 else 21))
            else
              (if idx < 237 then
                (if idx = 233 then 28 else if idx = 234 then 32 else if idx = 235 then 26 else 31)
              else
                (if idx = 237 then 20 else if idx = 238 then 19 else if idx = 239 then 25 else 27)))))))

private theorem step_tab_pi3_e4_ok :
    all241 (fun i => decide (tab_pi3_e4 i < 241 ∧ octStepPi3Fast octE4 (ball1At i) = ball1At (tab_pi3_e4 i))) = true := by
  decide

private theorem reach_tab_pi3_e4_ok :
    all241 (fun i => reachesPred tab_pi3_e4 (fun j => decide (ball1At j ∈ att_pi3_e4)) i 6) = true := by
  decide

private theorem check_pi3_e4_conv : ∀ x : OctInt, octNorm x ≤ 1 → ∃ k : ℕ, ((octStepPi3 octE4)^[k]) x ∈ att_pi3_e4 :=
  by
    have hs : all241 (fun i => decide (tab_pi3_e4 i < 241 ∧ octStepPi3 octE4 (ball1At i) = ball1At (tab_pi3_e4 i))) = true := by
      simpa only [octStepPi3Fast_eq] using step_tab_pi3_e4_ok
    exact ball1_conv_of_tab hs reach_tab_pi3_e4_ok

private def tab_pi3_h (idx : ℕ) : ℕ :=
  (if idx < 120 then
      (if idx < 60 then
        (if idx < 30 then
          (if idx < 15 then
            (if idx < 7 then
              (if idx < 3 then
                (if idx = 0 then 0 else if idx = 1 then 92 else 85)
              else
                (if idx = 3 then 129 else if idx = 4 then 144 else if idx = 5 then 0 else 0))
            else
              (if idx < 11 then
                (if idx = 7 then 0 else if idx = 8 then 0 else if idx = 9 then 88 else 89)
              else
                (if idx = 11 then 132 else if idx = 12 then 141 else if idx = 13 then 0 else 0)))
          else
            (if idx < 22 then
              (if idx < 18 then
                (if idx = 15 then 0 else if idx = 16 then 0 else 37)
              else
                (if idx = 18 then 77 else if idx = 19 then 35 else if idx = 20 then 154 else 163))
            else
              (if idx < 26 then
                (if idx = 22 then 125 else if idx = 23 then 0 else if idx = 24 then 0 else 0)
              else
                (if idx = 26 then 0 else if idx = 27 then 116 else if idx = 28 then 174 else 151))))
        else
          (if idx < 45 then
            (if idx < 37 then
              (if idx < 33 then
                (if idx = 30 then 46 else if idx = 31 then 68 else 44)
              else
                (if idx = 33 then 0 else if idx = 34 then 0 else if idx = 35 then 0 else 0))
            else
              (if idx < 41 then
                (if idx = 37 then 0 else if idx = 38 then 0 else if idx = 39 then 0 else 0)
              else
                (if idx = 41 then 0 else if idx = 42 then 0 else if idx = 43 then 0 else 0)))
          else
            (if idx < 52 then
              (if idx < 48 then
                (if idx = 45 then 0 else if idx = 46 then 0 else 0)
              else
                (if idx = 48 then 0 else if idx = 49 then 49 else if idx = 50 then 0 else 98))
            else
              (if idx < 56 then
                (if idx = 52 then 84 else if idx = 53 then 53 else if idx = 54 then 178 else 0)
              else
                (if idx = 56 then 136 else if idx = 57 then 137 else if idx = 58 then 0 else 191)))))
      else
        (if idx < 90 then
          (if idx < 75 then
            (if idx < 67 then
              (if idx < 63 then
                (if idx = 60 then 60 else if idx = 61 then 93 else 111)
              else
                (if idx = 63 then 0 else if idx = 64 then 64 else if idx = 65 then 159 else 233))
            else
              (if idx < 71 then
                (if idx = 67 then 30 else if idx = 68 then 0 else if idx = 69 then 238 else 158)
              else
                (if idx = 71 then 0 else if idx = 72 then 24 else if idx = 73 then 25 else 0)))
          else
            (if idx < 82 then
              (if idx < 78 then
                (if idx = 75 then 147 else if idx = 76 then 227 else 0)
              else
                (if idx = 78 then 19 else if idx = 79 then 232 else if idx = 80 then 146 else 33))
            else
              (if idx < 86 then
                (if idx = 82 then 153 else if idx = 83 then 115 else if idx = 84 then 192 else 54)
              else
                (if idx = 86 then 94 else if idx = 87 then 0 else if idx = 88 then 0 else 0))))
        else
          (if idx < 105 then
            (if idx < 97 then
              (if idx < 93 then
                (if idx = 90 then 0 else if idx = 91 then 83 else 59)
              else
                (if idx = 93 then 177 else if idx = 94 then 126 else if idx = 95 then 152 else 48))
            else
              (if idx < 101 then
                (if idx = 97 then 234 else if idx = 98 then 142 else if idx = 99 then 0 else 22)
              else
                (if idx = 101 then 143 else if idx = 102 then 240 else if idx = 103 then 29 else 0)))
          else
            (if idx < 112 then
              (if idx < 108 then
                (if idx = 105 then 0 else if idx = 106 then 20 else 225)
              else
                (if idx = 108 then 130 else if idx = 109 then 27 else if idx = 110 then 0 else 131))
            else
              (if idx < 116 then
                (if idx = 112 then 231 else if idx = 113 then 38 else if idx = 114 then 50 else 0)
              else
                (if idx = 116 then 100 else if idx = 117 then 79 else if idx = 118 then 139 else 0))))))
    else
      (if idx < 180 then
        (if idx < 150 then
          (if idx < 135 then
            (if idx < 127 then
              (if idx < 123 then
                (if idx = 120 then 176 else if idx = 121 then 161 else 0)
              else
                (if idx = 123 then 134 else if idx = 124 then 66 else if idx = 125 then 109 else 0))
            else
              (if idx < 131 then
                (if idx = 127 then 63 else if idx = 128 then 43 else if idx = 129 then 97 else 173)
              else
                (if idx = 131 then 67 else if idx = 132 then 42 else if idx = 133 then 0 else 0)))
          else
            (if idx < 142 then
              (if idx < 138 then
                (if idx = 135 then 135 else if idx = 136 then 62 else 51)
              else
                (if idx = 138 then 138 else if idx = 139 then 0 else if idx = 140 then 0 else 39))
            else
              (if idx < 146 then
                (if idx = 142 then 78 else if idx = 143 then 164 else if idx = 144 then 112 else 17)
              else
                (if idx = 146 then 0 else if idx = 147 then 69 else if idx = 148 then 235 else 0))))
        else
          (if idx < 165 then
            (if idx < 157 then
              (if idx < 153 then
                (if idx = 150 then 23 else if idx = 151 then 228 else 72)
              else
                (if idx = 153 then 73 else if idx = 154 then 237 else if idx = 155 then 26 else 0))
            else
              (if idx < 161 then
                (if idx = 157 then 230 else if idx = 158 then 76 else if idx = 159 then 0 else 32)
              else
                (if idx = 161 then 0 else if idx = 162 then 114 else if idx = 163 then 149 else 82)))
          else
            (if idx < 172 then
              (if idx < 168 then
                (if idx = 165 then 0 else if idx = 166 then 189 else 45)
              else
                (if idx = 168 then 58 else if idx = 169 then 55 else if idx = 170 then 36 else 180))
            else
              (if idx < 176 then
                (if idx = 172 then 0 else if idx = 173 then 95 else if idx = 174 then 156 else 127)
              else
                (if idx = 176 then 0 else if idx = 177 then 0 else if idx = 178 then 18 else 226)))))
      else
        (if idx < 210 then
          (if idx < 195 then
            (if idx < 187 then
              (if idx < 183 then
                (if idx = 180 then 86 else if idx = 181 then 21 else 0)
              else
                (if idx = 183 then 87 else if idx = 184 then 236 else if idx = 185 then 229 else 90))
            else
              (if idx < 191 then
                (if idx = 187 then 0 else if idx = 188 then 28 else if idx = 189 then 91 else 239)
              else
                (if idx = 191 then 31 else if idx = 192 then 0 else if idx = 193 then 0 else 0)))
          else
            (if idx < 202 then
              (if idx < 198 then
                (if idx = 195 then 99 else if idx = 196 then 190 else 133)
              else
                (if idx = 198 then 61 else if idx = 199 then 81 else if idx = 200 then 57 else 56))
            else
              (if idx < 206 then
                (if idx = 202 then 96 else if idx = 203 then 52 else if idx = 204 then 140 else 179)
              else
                (if idx = 206 then 110 else if idx = 207 then 0 else if idx = 208 then 0 else 157))))
        else
          (if idx < 225 then
            (if idx < 217 then
              (if idx < 213 then
                (if idx = 210 then 0 else if idx = 211 then 0 else 71)
              else
                (if idx = 213 then 0 else if idx = 214 then 145 else if idx = 215 then 70 else 0))
            else
              (if idx < 221 then
                (if idx = 217 then 0 else if idx = 218 then 75 else if idx = 219 then 160 else 0)
              else
                (if idx = 221 then 74 else if idx = 222 then 0 else if idx = 223 then 0 else 148)))
          else
            (if idx < 233 then
              (if idx < 229 then
                (if idx = 225 then 113 else if idx = 226 then 0 else if idx = 227 then 175 else 0)
              else
                (if idx = 229 then 65 else if idx = 230 then 150 else if idx = 231 then 41 else 47))
            else
              (if idx < 237 then
                (if idx = 233 then 34 else if idx = 234 then 40 else if idx = 235 then 155 else 80)
              else
                (if idx = 237 then 0 else if idx = 238 then 162 else if idx = 239 then 0 else 128)))))))

private theorem step_tab_pi3_h_ok :
    all241 (fun i => decide (tab_pi3_h i < 241 ∧ octStepPi3Fast octH (ball1At i) = ball1At (tab_pi3_h i))) = true := by
  decide

private theorem reach_tab_pi3_h_ok :
    all241 (fun i => reachesPred tab_pi3_h (fun j => decide (ball1At j ∈ att_pi3_h)) i 9) = true := by
  decide

private theorem check_pi3_h_conv : ∀ x : OctInt, octNorm x ≤ 1 → ∃ k : ℕ, ((octStepPi3 octH)^[k]) x ∈ att_pi3_h :=
  by
    have hs : all241 (fun i => decide (tab_pi3_h i < 241 ∧ octStepPi3 octH (ball1At i) = ball1At (tab_pi3_h i))) = true := by
      simpa only [octStepPi3Fast_eq] using step_tab_pi3_h_ok
    exact ball1_conv_of_tab hs reach_tab_pi3_h_ok

private def tab_pi3_h_rmul (idx : ℕ) : ℕ :=
  (if idx < 120 then
      (if idx < 60 then
        (if idx < 30 then
          (if idx < 15 then
            (if idx < 7 then
              (if idx < 3 then
                (if idx = 0 then 0 else if idx = 1 then 92 else 85)
              else
                (if idx = 3 then 132 else if idx = 4 then 141 else if idx = 5 then 0 else 0))
            else
              (if idx < 11 then
                (if idx = 7 then 0 else if idx = 8 then 0 else if idx = 9 then 129 else 144)
              else
                (if idx = 11 then 88 else if idx = 12 then 89 else if idx = 13 then 0 else 0)))
          else
            (if idx < 22 then
              (if idx < 18 then
                (if idx = 15 then 0 else if idx = 16 then 0 else 139)
              else
                (if idx = 18 then 33 else if idx = 19 then 94 else if idx = 20 then 38 else 176))
            else
              (if idx < 26 then
                (if idx = 22 then 115 else if idx = 23 then 0 else if idx = 24 then 0 else 0)
              else
                (if idx = 26 then 0 else if idx = 27 then 126 else if idx = 28 then 161 else 43))))
        else
          (if idx < 45 then
            (if idx < 37 then
              (if idx < 33 then
                (if idx = 30 then 83 else if idx = 31 then 48 else 134)
              else
                (if idx = 33 then 0 else if idx = 34 then 0 else if idx = 35 then 0 else 0))
            else
              (if idx < 41 then
                (if idx = 37 then 0 else if idx = 38 then 0 else if idx = 39 then 0 else 0)
              else
                (if idx = 41 then 0 else if idx = 42 then 0 else if idx = 43 then 0 else 0)))
          else
            (if idx < 52 then
              (if idx < 48 then
                (if idx = 45 then 0 else if idx = 46 then 0 else 0)
              else
                (if idx = 48 then 0 else if idx = 49 then 54 else if idx = 50 then 0 else 177))
            else
              (if idx < 56 then
                (if idx = 52 then 152 else if idx = 53 then 79 else if idx = 54 then 0 else 109)
              else
                (if idx = 56 then 63 else if idx = 57 then 50 else if idx = 58 then 100 else 0)))))
      else
        (if idx < 90 then
          (if idx < 75 then
            (if idx < 67 then
              (if idx < 63 then
                (if idx = 60 then 66 else if idx = 61 then 153 else 192)
              else
                (if idx = 63 then 0 else if idx = 64 then 59 else if idx = 65 then 35 else 53))
            else
              (if idx < 71 then
                (if idx = 67 then 116 else if idx = 68 then 0 else if idx = 69 then 137 else 77)
              else
                (if idx = 71 then 191 else if idx = 72 then 0 else if idx = 73 then 0 else 178)))
          else
            (if idx < 82 then
              (if idx < 78 then
                (if idx = 75 then 68 else if idx = 76 then 136 else 0)
              else
                (if idx = 78 then 125 else if idx = 79 then 60 else if idx = 80 then 46 else 158))
            else
              (if idx < 86 then
                (if idx = 82 then 234 else if idx = 83 then 19 else if idx = 84 then 0 else 240)
              else
                (if idx = 86 then 159 else if idx = 87 then 0 else if idx = 88 then 25 else 24))))
        else
          (if idx < 105 then
            (if idx < 97 then
              (if idx < 93 then
                (if idx = 90 then 0 else if idx = 91 then 146 else 225)
              else
                (if idx = 93 then 0 else if idx = 94 then 30 else if idx = 95 then 231 else 147))
            else
              (if idx < 101 then
                (if idx = 97 then 93 else if idx = 98 then 37 else if idx = 99 then 0 else 0)
              else
                (if idx = 101 then 154 else if idx = 102 then 49 else if idx = 103 then 174 else 98)))
          else
            (if idx < 112 then
              (if idx < 108 then
                (if idx = 105 then 111 else if idx = 106 then 163 else 64)
              else
                (if idx = 108 then 151 else if idx = 109 then 0 else if idx = 110 then 0 else 44))
            else
              (if idx < 116 then
                (if idx = 112 then 84 else if idx = 113 then 143 else if idx = 114 then 238 else 27)
              else
                (if idx = 116 then 0 else if idx = 117 then 233 else if idx = 118 then 142 else 0))))))
    else
      (if idx < 180 then
        (if idx < 150 then
          (if idx < 135 then
            (if idx < 127 then
              (if idx < 123 then
                (if idx = 120 then 20 else if idx = 121 then 29 else 0)
              else
                (if idx = 123 then 131 else if idx = 124 then 232 else if idx = 125 then 0 else 22))
            else
              (if idx < 131 then
                (if idx = 127 then 227 else if idx = 128 then 130 else if idx = 129 then 23 else 0)
              else
                (if idx = 131 then 72 else if idx = 132 then 226 else if idx = 133 then 0 else 17)))
          else
            (if idx < 142 then
              (if idx < 138 then
                (if idx = 135 then 236 else if idx = 136 then 69 else 76)
              else
                (if idx = 138 then 229 else if idx = 139 then 32 else if idx = 140 then 0 else 239))
            else
              (if idx < 146 then
                (if idx = 142 then 73 else if idx = 143 then 0 else if idx = 144 then 26 else 99)
              else
                (if idx = 146 then 0 else if idx = 147 then 81 else if idx = 148 then 150 else 175))))
        else
          (if idx < 165 then
            (if idx < 157 then
              (if idx < 153 then
                (if idx = 150 then 0 else if idx = 151 then 41 else 61)
              else
                (if idx = 153 then 52 else if idx = 154 then 40 else if idx = 155 then 0 else 162))
            else
              (if idx < 161 then
                (if idx = 157 then 155 else if idx = 158 then 96 else if idx = 159 then 0 else 110)
              else
                (if idx = 161 then 21 else if idx = 162 then 0 else if idx = 163 then 87 else 228)))
          else
            (if idx < 172 then
              (if idx < 168 then
                (if idx = 165 then 0 else if idx = 166 then 18 else 235)
              else
                (if idx = 168 then 86 else if idx = 169 then 91 else if idx = 170 then 230 else 31))
            else
              (if idx < 176 then
                (if idx = 172 then 0 else if idx = 173 then 237 else if idx = 174 then 90 else 0)
              else
                (if idx = 176 then 28 else if idx = 177 then 0 else if idx = 178 then 0 else 47)))))
      else
        (if idx < 210 then
          (if idx < 195 then
            (if idx < 187 then
              (if idx < 183 then
                (if idx = 180 then 133 else if idx = 181 then 190 else 113)
              else
                (if idx = 183 then 57 else if idx = 184 then 65 else if idx = 185 then 80 else 56))
            else
              (if idx < 191 then
                (if idx = 187 then 128 else if idx = 188 then 179 else if idx = 189 then 140 else 34)
              else
                (if idx = 191 then 0 else if idx = 192 then 0 else if idx = 193 then 189 else 97)))
          else
            (if idx < 202 then
              (if idx < 198 then
                (if idx = 195 then 0 else if idx = 196 then 0 else 58)
              else
                (if idx = 198 then 67 else if idx = 199 then 62 else if idx = 200 then 149 else 156))
            else
              (if idx < 206 then
                (if idx = 202 then 51 else if idx = 203 then 78 else if idx = 204 then 55 else 0)
              else
                (if idx = 206 then 0 else if idx = 207 then 112 else if idx = 208 then 180 else 157))))
        else
          (if idx < 225 then
            (if idx < 217 then
              (if idx < 213 then
                (if idx = 210 then 0 else if idx = 211 then 0 else 70)
              else
                (if idx = 213 then 0 else if idx = 214 then 71 else if idx = 215 then 145 else 0))
            else
              (if idx < 221 then
                (if idx = 217 then 0 else if idx = 218 then 160 else if idx = 219 then 74 else 0)
              else
                (if idx = 221 then 75 else if idx = 222 then 0 else if idx = 223 then 0 else 148)))
          else
            (if idx < 233 then
              (if idx < 229 then
                (if idx = 225 then 0 else if idx = 226 then 0 else if idx = 227 then 114 else 173)
              else
                (if idx = 229 then 135 else if idx = 230 then 45 else if idx = 231 then 82 else 42))
            else
              (if idx < 237 then
                (if idx = 233 then 39 else if idx = 234 then 95 else if idx = 235 then 36 else 138)
              else
                (if idx = 237 then 164 else if idx = 238 then 127 else if idx = 239 then 0 else 0)))))))

private theorem step_tab_pi3_h_rmul_ok :
    all241 (fun i => decide (tab_pi3_h_rmul i < 241 ∧ octStepPi3RightMulFast octH (ball1At i) = ball1At (tab_pi3_h_rmul i))) = true := by
  decide

private theorem reach_tab_pi3_h_rmul_ok :
    all241 (fun i => reachesPred tab_pi3_h_rmul (fun j => decide (ball1At j ∈ att_pi3_h_rmul)) i 3) = true := by
  decide

private theorem check_pi3_h_rmul_conv : ∀ x : OctInt, octNorm x ≤ 1 → ∃ k : ℕ, ((octStepPi3RightMul octH)^[k]) x ∈ att_pi3_h_rmul :=
  by
    have hs : all241 (fun i => decide (tab_pi3_h_rmul i < 241 ∧ octStepPi3RightMul octH (ball1At i) = ball1At (tab_pi3_h_rmul i))) = true := by
      simpa only [octStepPi3RightMulFast_eq] using step_tab_pi3_h_rmul_ok
    exact ball1_conv_of_tab hs reach_tab_pi3_h_rmul_ok

theorem octStepPi2_unit_classifications :
    (att_pi2_1.length = 16 ∧ att_pi2_1.Nodup ∧
      (∀ u ∈ att_pi2_1, octStepPi2 octOne u = u) ∧
      (∀ x : OctInt, ∃ k : ℕ, (octStepPi2 octOne)^[k] x ∈ att_pi2_1)) ∧
    (att_pi2_e1.length = 13 ∧ att_pi2_e1.Nodup ∧
      (∀ u ∈ att_pi2_e1, octStepPi2 octE1 u ∈ att_pi2_e1) ∧
      (∀ x : OctInt, ∃ k : ℕ, (octStepPi2 octE1)^[k] x ∈ att_pi2_e1)) ∧
    (∀ x : OctInt, ∃ k : ℕ, (octStepPi2 octE6)^[k] x = octZero) ∧
    (att_pi2_e4.length = 5 ∧ att_pi2_e4.Nodup ∧
      (∀ u ∈ att_pi2_e4, octStepPi2 octE4 u ∈ att_pi2_e4) ∧
      (∀ x : OctInt, ∃ k : ℕ, (octStepPi2 octE4)^[k] x ∈ att_pi2_e4)) ∧
    (att_pi2_w.length = 12 ∧ att_pi2_w.Nodup ∧
      (∀ u ∈ att_pi2_w, octStepPi2 octW u ∈ att_pi2_w) ∧
      (∀ x : OctInt, ∃ k : ℕ, (octStepPi2 octW)^[k] x ∈ att_pi2_w)) ∧
    (att_pi2_h.length = 5 ∧ att_pi2_h.Nodup ∧
      (∀ u ∈ att_pi2_h, octStepPi2 octH u ∈ att_pi2_h) ∧
      (∀ x : OctInt, ∃ k : ℕ, (octStepPi2 octH)^[k] x ∈ att_pi2_h)) := by
  have h1 : ∀ x : OctInt, ∃ k : ℕ, (octStepPi2 octOne)^[k] x ∈ att_pi2_1 :=
    orbit_reaches_of_norm_drop _ octNorm _ octNorm_nonneg
      (octNorm_stepPi2_lt (by decide)).1 check_pi2_1_conv
  have he1 : ∀ x : OctInt, ∃ k : ℕ, (octStepPi2 octE1)^[k] x ∈ att_pi2_e1 :=
    orbit_reaches_of_norm_drop _ octNorm _ octNorm_nonneg
      (octNorm_stepPi2_lt (by decide)).1 check_pi2_e1_conv
  have he6 : ∀ x : OctInt, ∃ k : ℕ, (octStepPi2 octE6)^[k] x = octZero := by
    have hb := orbit_reaches_of_norm_drop _ octNorm (fun y => y ∈ att_pi2_e6) octNorm_nonneg
      (octNorm_stepPi2_lt (by decide)).1 check_pi2_e6_conv
    intro x
    obtain ⟨k, hk⟩ := hb x
    have hmem : att_pi2_e6 = [octZero] := by decide
    rw [hmem, List.mem_singleton] at hk
    exact ⟨k, hk⟩
  have he4 : ∀ x : OctInt, ∃ k : ℕ, (octStepPi2 octE4)^[k] x ∈ att_pi2_e4 :=
    orbit_reaches_of_norm_drop _ octNorm _ octNorm_nonneg
      (octNorm_stepPi2_lt (by decide)).1 check_pi2_e4_conv
  have hw : ∀ x : OctInt, ∃ k : ℕ, (octStepPi2 octW)^[k] x ∈ att_pi2_w :=
    orbit_reaches_of_norm_drop _ octNorm _ octNorm_nonneg
      (octNorm_stepPi2_lt (by decide)).1 check_pi2_w_conv
  have hh : ∀ x : OctInt, ∃ k : ℕ, (octStepPi2 octH)^[k] x ∈ att_pi2_h :=
    orbit_reaches_of_norm_drop _ octNorm _ octNorm_nonneg
      (octNorm_stepPi2_lt (by decide)).1 check_pi2_h_conv
  exact ⟨⟨by decide, by decide, by decide, h1⟩,
    ⟨by decide, by decide, by decide, he1⟩,
    he6,
    ⟨by decide, by decide, by decide, he4⟩,
    ⟨by decide, by decide, by decide, hw⟩,
    ⟨by decide, by decide, by decide, hh⟩⟩

theorem octStepPi3_unit_classifications :
    (att_pi3_1.length = 33 ∧ att_pi3_1.Nodup ∧
      (∀ u ∈ att_pi3_1, octStepPi3 octOne u ∈ att_pi3_1) ∧
      (∀ x : OctInt, ∃ k : ℕ, (octStepPi3 octOne)^[k] x ∈ att_pi3_1)) ∧
    (att_pi3_e4.length = 37 ∧ att_pi3_e4.Nodup ∧
      (∀ u ∈ att_pi3_e4, octStepPi3 octE4 u ∈ att_pi3_e4) ∧
      (∀ x : OctInt, ∃ k : ℕ, (octStepPi3 octE4)^[k] x ∈ att_pi3_e4)) ∧
    (att_pi3_h.length = 13 ∧ att_pi3_h.Nodup ∧
      (∀ u ∈ att_pi3_h, octStepPi3 octH u ∈ att_pi3_h) ∧
      (∀ x : OctInt, ∃ k : ℕ, (octStepPi3 octH)^[k] x ∈ att_pi3_h)) ∧
    (att_pi3_h_rmul.length = 49 ∧ att_pi3_h_rmul.Nodup ∧
      (∀ u ∈ att_pi3_h_rmul, octStepPi3RightMul octH u ∈ att_pi3_h_rmul) ∧
      (∀ x : OctInt, ∃ k : ℕ, (octStepPi3RightMul octH)^[k] x ∈ att_pi3_h_rmul)) := by
  have h1 : ∀ x : OctInt, ∃ k : ℕ, (octStepPi3 octOne)^[k] x ∈ att_pi3_1 :=
    orbit_reaches_of_norm_drop _ octNorm _ octNorm_nonneg
      (octNorm_stepPi3_lt (by decide)).1 check_pi3_1_conv
  have he4 : ∀ x : OctInt, ∃ k : ℕ, (octStepPi3 octE4)^[k] x ∈ att_pi3_e4 :=
    orbit_reaches_of_norm_drop _ octNorm _ octNorm_nonneg
      (octNorm_stepPi3_lt (by decide)).1 check_pi3_e4_conv
  have hh : ∀ x : OctInt, ∃ k : ℕ, (octStepPi3 octH)^[k] x ∈ att_pi3_h :=
    orbit_reaches_of_norm_drop _ octNorm _ octNorm_nonneg
      (octNorm_stepPi3_lt (by decide)).1 check_pi3_h_conv
  have hhr : ∀ x : OctInt, ∃ k : ℕ, (octStepPi3RightMul octH)^[k] x ∈ att_pi3_h_rmul :=
    orbit_reaches_of_norm_drop _ octNorm _ octNorm_nonneg
      (octNorm_stepPi3RightMul_lt (by decide)).1 check_pi3_h_rmul_conv
  exact ⟨⟨by decide, by decide, by decide, h1⟩,
    ⟨by decide, by decide, by decide, he4⟩,
    ⟨by decide, by decide, by decide, hh⟩,
    ⟨by decide, by decide, by decide, hhr⟩⟩

-- --- Associator Bifurcation & Non-Conjugacy ---

theorem oct_associator_bifurcation :
    let x0 : OctInt := ⟨1, 1, 1, 0, -1, -1, 0, 1⟩
    let p4 : OctInt := ⟨0, -1, -1, 0, 1, 0, 0, 0⟩
    (octIsDivPi2 x0 = false ∧
      octIsDivPi2 (octAdd (octMul octUAssoc x0) octOne) = true ∧
      0 ≤ octDoubledDot (octMul octUAssoc x0) (octNeg octOne) ∧
      octIsDivPi2 (octAdd x0 (octConj octUAssoc)) = true ∧
      0 ≤ octDoubledDot x0 (octNeg (octConj octUAssoc)) ∧
      octStepPi2AssocL octUAssoc x0 ≠ octStepPi2AssocR octUAssoc x0) ∧
    (∀ x : OctInt, ∃ k : ℕ, (octStepPi2AssocL octUAssoc)^[k] x = octZero) ∧
    (att_pi2_assocR.length = 5 ∧ att_pi2_assocR.Nodup ∧
      (∀ u ∈ att_pi2_assocR, octStepPi2AssocR octUAssoc u ∈ att_pi2_assocR) ∧
      (∀ x : OctInt, ∃ k : ℕ, (octStepPi2AssocR octUAssoc)^[k] x ∈ att_pi2_assocR) ∧
      p4 ≠ octZero ∧ (octStepPi2AssocR octUAssoc)^[4] p4 = p4 ∧
      octStepPi2AssocR octUAssoc octZero = octZero) ∧
    (¬ ∃ φ : OctInt → OctInt, Function.Bijective φ ∧
      ∀ x : OctInt, φ (octStepPi2AssocL octUAssoc x) = octStepPi2AssocR octUAssoc (φ x)) := by
  have hnu : octNorm octUAssoc = 1 := by decide
  have hL : ∀ x : OctInt, ∃ k : ℕ, (octStepPi2AssocL octUAssoc)^[k] x = octZero := by
    have hb := orbit_reaches_of_norm_drop _ octNorm (fun y => y ∈ att_pi2_assocL) octNorm_nonneg
      (octNorm_stepPi2AssocL_lt hnu).1 check_pi2_assocL_conv
    intro x
    obtain ⟨k, hk⟩ := hb x
    have hmem : att_pi2_assocL = [octZero] := by decide
    rw [hmem, List.mem_singleton] at hk
    exact ⟨k, hk⟩
  have hR : ∀ x : OctInt, ∃ k : ℕ, (octStepPi2AssocR octUAssoc)^[k] x ∈ att_pi2_assocR :=
    orbit_reaches_of_norm_drop _ octNorm _ octNorm_nonneg
      (octNorm_stepPi2AssocR_lt hnu).1 check_pi2_assocR_conv
  have hnonconj : ¬ ∃ φ : OctInt → OctInt, Function.Bijective φ ∧
      ∀ x : OctInt, φ (octStepPi2AssocL octUAssoc x) = octStepPi2AssocR octUAssoc (φ x) := by
    rintro ⟨φ, hbij, hconj⟩
    have hiter : ∀ n x, φ ((octStepPi2AssocL octUAssoc)^[n] x) =
        (octStepPi2AssocR octUAssoc)^[n] (φ x) := by
      intro n; induction n with
      | zero => intro x; rfl
      | succ k ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hconj, ih]
    have hL0 : octStepPi2AssocL octUAssoc octZero = octZero := by decide
    have hLfixed_mul : ∀ m x, (octStepPi2AssocL octUAssoc)^[m] x = octZero →
        ∀ t, (octStepPi2AssocL octUAssoc)^[m + t] x = octZero := by
      intro m x hm t; induction t with
      | zero => exact hm
      | succ s ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hL0]
    have hL4_zero : ∀ x, (octStepPi2AssocL octUAssoc)^[4] x = x → x = octZero := by
      intro x hx4
      obtain ⟨k, hk⟩ := hL x
      have hpow : ∀ t, (octStepPi2AssocL octUAssoc)^[4 * t] x = x := by
        intro t; induction t with
        | zero => rfl
        | succ s ih => rw [Nat.mul_succ, Function.iterate_add_apply, hx4, ih]
      have h4k : (octStepPi2AssocL octUAssoc)^[4 * k] x = octZero := by
        rw [show 4 * k = k + 3 * k by omega]
        exact hLfixed_mul k x hk (3 * k)
      rw [hpow k] at h4k
      exact h4k
    have hR_per : ∀ y, (octStepPi2AssocR octUAssoc)^[4] y = y → y = φ octZero := by
      intro y hy
      obtain ⟨x, rfl⟩ := hbij.2 y
      rw [← hiter] at hy
      rw [hL4_zero x (hbij.1 hy)]
    have hsr_ok : all241 (fun i => decide (tab_pi2_assocR i < 241 ∧ octStepPi2AssocR octUAssoc (ball1At i) = ball1At (tab_pi2_assocR i))) = true := by
      simpa only [octStepPi2AssocRFast_eq] using step_tab_pi2_assocR_ok
    have hp0_iter : (octStepPi2AssocR octUAssoc)^[4] octZero = octZero := by
      have hb := (iterate_ball1_of_tab hsr_ok 4 0 (by decide)).2
      rw [ball1_zero_eq, show (tab_pi2_assocR^[4]) 0 = 0 by decide, ball1_zero_eq] at hb
      exact hb
    have hp0 := hR_per octZero hp0_iter
    have hp4_iter : (octStepPi2AssocR octUAssoc)^[4] ⟨0, -1, -1, 0, 1, 0, 0, 0⟩ = ⟨0, -1, -1, 0, 1, 0, 0, 0⟩ := by
      have hb := (iterate_ball1_of_tab hsr_ok 4 231 (by decide)).2
      rw [show ball1At 231 = ⟨0, -1, -1, 0, 1, 0, 0, 0⟩ by decide,
        show (tab_pi2_assocR^[4]) 231 = 231 by decide,
        show ball1At 231 = ⟨0, -1, -1, 0, 1, 0, 0, 0⟩ by decide] at hb
      exact hb
    have hp4 := hR_per ⟨0, -1, -1, 0, 1, 0, 0, 0⟩ hp4_iter
    have hne : (⟨0, -1, -1, 0, 1, 0, 0, 0⟩ : OctInt) ≠ octZero := by decide
    exact hne (hp4.trans hp0.symm)
  have hsr_ok : all241 (fun i => decide (tab_pi2_assocR i < 241 ∧ octStepPi2AssocR octUAssoc (ball1At i) = ball1At (tab_pi2_assocR i))) = true := by
    simpa only [octStepPi2AssocRFast_eq] using step_tab_pi2_assocR_ok
  have hp4_cyc : (octStepPi2AssocR octUAssoc)^[4] ⟨0, -1, -1, 0, 1, 0, 0, 0⟩ = ⟨0, -1, -1, 0, 1, 0, 0, 0⟩ := by
    have hb := (iterate_ball1_of_tab hsr_ok 4 231 (by decide)).2
    rw [show ball1At 231 = ⟨0, -1, -1, 0, 1, 0, 0, 0⟩ by decide,
      show (tab_pi2_assocR^[4]) 231 = 231 by decide,
      show ball1At 231 = ⟨0, -1, -1, 0, 1, 0, 0, 0⟩ by decide] at hb
    exact hb
  refine ⟨by decide, hL, ⟨by decide, by decide, by decide, hR, by decide, hp4_cyc, by decide⟩, hnonconj⟩

-- --- Supercritical Escapes (`N(m) > N(π)`) Across `mod π_2`, `mod π_3`, `mod 2` ---

private theorem isQuat_octPow_succR {a : OctInt} (ha : isQuat a) (n : ℕ) :
    octPow a (n + 1) = octMul (octPow a n) a := by
  induction n with
  | zero => simp [octPow, octOne_mul, octMul_one]
  | succ m ih =>
    conv_lhs => rw [octPow, ih, ← octMul_assoc_of_quat ha (isQuat_pow ha m) ha, ← octPow]

theorem octStepPi2_two_collapse (x : OctInt) (hx : octIsDivPi2 x = false) :
    octStepPi2 octTwo x = octMul x octPi2Conj := by
  unfold octStepPi2
  simp only [hx, Bool.false_eq_true, ↓reduceIte]
  have hm2 : octMul (octMul octTwo x) octPi2Conj = octScale 2 (octMul x octPi2Conj) := by
    have h2 : octMul octTwo x = octScale 2 x := by
      ext <;> dsimp [octMul, octTwo, octScale] <;> ring
    rw [h2, octScale_mul_left]
  have hr0 : remPi2 (octMul octTwo x) = octZero := by
    have hidx : cosetIdxPi2 (octMul octTwo x) = 0 := by
      dsimp [cosetIdxPi2]; rw [hm2]; dsimp [octScale]; omega
    dsimp [remPi2]; rw [hidx]; decide
  have hsr0 : signedRemPi2 (octMul octTwo x) = octZero := by
    dsimp [signedRemPi2]; rw [hr0]
    have hdot : octDoubledDot (octMul octTwo x) octZero = 0 := by
      dsimp [octDoubledDot, toDoubled, octZero]; ring
    simp [hdot]
  rw [hsr0]
  have hsub0 : octSub (octMul octTwo x) octZero = octMul octTwo x := by
    ext <;> dsimp [octSub, octZero] <;> ring
  rw [hsub0]
  dsimp [octDivPi2R]
  rw [hm2]
  ext <;> dsimp [octScale] <;> omega

theorem octStepPi2_pi3_supercritical_escape :
    (∀ k : ℕ, (octStepPi2 octPi3)^[k] (octAdd octE4 (octPow octPi2 k)) =
      octAdd octE4 (octPow octPi3 k) ∧
      octNorm (octAdd octE4 (octPow octPi3 k)) = 1 + 3 ^ k) ∧
    (∀ B : ℤ, ∃ k : ℕ, B < octNorm ((octStepPi2 octPi3)^[k] (octAdd octE4 (octPow octPi2 k)))) := by
  have he4c : octMul octE4 octPi2Conj = ⟨-1, -1, 0, 0, 0, 2, 0, 0⟩ := by decide
  have hdiv_false : ∀ q : OctInt, octIsDivPi2 (octAdd octE4 (octMul q octPi2)) = false := by
    intro q
    dsimp [octIsDivPi2]
    rw [octMul_pi2Conj_add_mul, he4c]
    dsimp [octAdd, octScale]
    exact decide_eq_false (by omega)
  have hstep : ∀ q : OctInt, isQuat q →
      octStepPi2 octPi3 (octAdd octE4 (octMul q octPi2)) =
        octAdd octE4 (octMul octPi3 q) := by
    intro q hq
    unfold octStepPi2
    simp only [hdiv_false q, Bool.false_eq_true, ↓reduceIte]
    have hmul_eq : octMul octPi3 (octAdd octE4 (octMul q octPi2)) =
        octAdd (octMul octPi3 octE4) (octMul (octMul octPi3 q) octPi2) := by
      rw [octMul_add, octMul_assoc_of_quat isQuat_pi3 hq isQuat_pi2]
    set z := octMul octPi3 q
    have hz : isQuat z := isQuat_mul isQuat_pi3 hq
    have hm2 : ∀ a b : ℤ, ((a + 2 * b) % 2).toNat = (a % 2).toNat := by intro a b; omega
    have hidx : cosetIdxPi2 (octAdd (octMul octPi3 octE4) (octMul z octPi2)) =
        cosetIdxPi2 (octMul octPi3 octE4) := by
      dsimp [cosetIdxPi2]
      rw [octMul_pi2Conj_add_mul]
      dsimp [octAdd, octScale]
      simp only [hm2]
    have hrem : remPi2 (octMul octPi3 (octAdd octE4 (octMul q octPi2))) = octE6 := by
      dsimp [remPi2]; rw [hmul_eq, hidx]; decide
    have hdot : octDoubledDot (octMul octPi3 (octAdd octE4 (octMul q octPi2))) octE6 = 4 := by
      rw [hmul_eq]
      have hdl : octDoubledDot (octAdd (octMul octPi3 octE4) (octMul z octPi2)) octE6 =
          octDoubledDot (octMul octPi3 octE4) octE6 + octDoubledDot (octMul z octPi2) octE6 := by
        dsimp [octDoubledDot, toDoubled, octAdd]; ring
      rw [hdl, octDoubledDot_quat_e6 (isQuat_mul hz isQuat_pi2), add_zero]
      decide
    have hsr : signedRemPi2 (octMul octPi3 (octAdd octE4 (octMul q octPi2))) = octE6 := by
      dsimp [signedRemPi2]; rw [hrem, hdot]; decide
    rw [hsr, hmul_eq]
    have hsub_eq : octSub (octAdd (octMul octPi3 octE4) (octMul z octPi2)) octE6 =
        octAdd (octSub (octMul octPi3 octE4) octE6) (octMul z octPi2) := by
      ext <;> dsimp [octSub, octAdd] <;> ring
    rw [hsub_eq]
    have hdiv_lin : ∀ a b : OctInt,
        octDivPi2R (octAdd a (octMul b octPi2)) = octAdd (octDivPi2R a) b := by
      intro a b
      dsimp [octDivPi2R]
      rw [octMul_pi2Conj_add_mul]
      ext <;> dsimp [octAdd, octScale] <;> omega
    rw [hdiv_lin, show octDivPi2R (octSub (octMul octPi3 octE4) octE6) = octE4 by decide]
  have horb : ∀ k : ℕ, (octStepPi2 octPi3)^[k] (octAdd octE4 (octPow octPi2 k)) =
      octAdd octE4 (octPow octPi3 k) := by
    suffices h : ∀ a b : ℕ,
        (octStepPi2 octPi3)^[b] (octAdd octE4 (octMul (octPow octPi3 a) (octPow octPi2 b))) =
          octAdd octE4 (octPow octPi3 (a + b)) by
      intro k; simpa [octPow, octOne_mul] using h 0 k
    intro a b
    induction b generalizing a with
    | zero => simp [octPow, octMul_one]
    | succ j ih =>
      rw [Function.iterate_succ_apply]
      have hpow2 : octPow octPi2 (j + 1) = octMul (octPow octPi2 j) octPi2 :=
        isQuat_octPow_succR isQuat_pi2 j
      have harg : octMul (octPow octPi3 a) (octPow octPi2 (j + 1)) =
          octMul (octMul (octPow octPi3 a) (octPow octPi2 j)) octPi2 := by
        rw [hpow2, ← octMul_assoc_of_quat (isQuat_pow isQuat_pi3 a) (isQuat_pow isQuat_pi2 j) isQuat_pi2]
      rw [harg, hstep _ (isQuat_mul (isQuat_pow isQuat_pi3 a) (isQuat_pow isQuat_pi2 j)),
        ← octMul_assoc_of_quat isQuat_pi3 (isQuat_pow isQuat_pi3 a) (isQuat_pow isQuat_pi2 j)]
      change (octStepPi2 octPi3)^[j] (octAdd octE4 (octMul (octPow octPi3 (a + 1)) (octPow octPi2 j))) =
        octAdd octE4 (octPow octPi3 (a + (j + 1)))
      rw [ih (a + 1), show a + 1 + j = a + (j + 1) by omega]
  have hnorm : ∀ k : ℕ, octNorm (octAdd octE4 (octPow octPi3 k)) = 1 + 3 ^ k := by
    intro k
    rw [octNorm_e4_add_quat (isQuat_pow isQuat_pi3 k), octNorm_pow, show octNorm octPi3 = 3 by decide]
  refine ⟨fun k => ⟨horb k, hnorm k⟩, ?_⟩
  intro B
  have hexp : ∀ n : ℕ, (n : ℤ) < 3 ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ k ih =>
      have hk : (1 : ℤ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
      have hp : (3 : ℤ) ^ (k + 1) = 3 * 3 ^ k := by ring
      omega
  refine ⟨B.natAbs, ?_⟩
  rw [(horb _), hnorm]
  have hp := hexp B.natAbs
  omega

theorem octStepPi3_two_supercritical_escape :
    (∀ k : ℕ, (octStepPi3 octTwo)^[6 * k] (octAdd octOne (octPow octPi3 (6 * k))) =
      octAdd octOne (octPow (octScale 16 octOne) k) ∧
      octNorm (octAdd octOne (octPow (octScale 16 octOne) k)) = (1 + 16 ^ k) ^ 2) ∧
    (∀ B : ℤ, ∃ k : ℕ, B < octNorm ((octStepPi3 octTwo)^[6 * k]
      (octAdd octOne (octPow octPi3 (6 * k))))) := by
  have hshift_div : ∀ x q : OctInt, octIsDivPi3 x = true →
      octStepPi3 octTwo (octAdd x (octMul q octPi3)) = octAdd (octStepPi3 octTwo x) q := by
    intro x q hx
    have hx' : octIsDivPi3 (octAdd x (octMul q octPi3)) = true := by
      dsimp [octIsDivPi3] at hx ⊢
      rw [octMul_pi3Conj_add_mul]
      have := of_decide_eq_true hx
      dsimp [octAdd, octScale] at this ⊢
      exact decide_eq_true (by omega)
    unfold octStepPi3
    simp only [hx, hx', ↓reduceIte]
    dsimp [octDivPi3R]
    rw [octMul_pi3Conj_add_mul]
    ext <;> dsimp [octAdd, octScale] <;> omega
  have hshift_ndiv : ∀ x q : OctInt, octIsDivPi3 x = false →
      octStepPi3 octTwo (octAdd x (octMul q octPi3)) =
        octAdd (octStepPi3 octTwo x) (octMul octTwo q) := by
    intro x q hx
    have hx' : octIsDivPi3 (octAdd x (octMul q octPi3)) = false := by
      dsimp [octIsDivPi3] at hx ⊢
      rw [octMul_pi3Conj_add_mul]
      have := of_decide_eq_false hx
      dsimp [octAdd, octScale] at this ⊢
      exact decide_eq_false (by omega)
    unfold octStepPi3
    simp only [hx, hx', Bool.false_eq_true, ↓reduceIte]
    have hmul : octMul octTwo (octAdd x (octMul q octPi3)) =
        octAdd (octMul octTwo x) (octMul (octMul octTwo q) octPi3) := by
      ext <;> dsimp [octMul, octTwo, octAdd] <;> ring
    rw [hmul]
    have hm3 : ∀ a b : ℤ, ((a + 3 * b) % 3).toNat = (a % 3).toNat := by intro a b; omega
    have hidx : cosetIdxPi3 (octAdd (octMul octTwo x) (octMul (octMul octTwo q) octPi3)) =
        cosetIdxPi3 (octMul octTwo x) := by
      dsimp [cosetIdxPi3]
      rw [octMul_pi3Conj_add_mul]
      dsimp [octAdd, octScale]
      simp only [hm3]
    have hrem : remPi3 (octAdd (octMul octTwo x) (octMul (octMul octTwo q) octPi3)) =
        remPi3 (octMul octTwo x) := by
      dsimp [remPi3]; rw [hidx]
    rw [hrem]
    have hsub : octSub (octAdd (octMul octTwo x) (octMul (octMul octTwo q) octPi3))
        (remPi3 (octMul octTwo x)) =
        octAdd (octSub (octMul octTwo x) (remPi3 (octMul octTwo x)))
          (octMul (octMul octTwo q) octPi3) := by
      ext <;> dsimp [octSub, octAdd] <;> ring
    rw [hsub]
    dsimp [octDivPi3R]
    rw [octMul_pi3Conj_add_mul]
    ext <;> dsimp [octAdd, octScale] <;> omega
  have h16_pow : ∀ a : ℕ, octPow (octScale 16 octOne) a = octScale (16 ^ a) octOne := by
    intro a; induction a with
    | zero => ext <;> dsimp [octPow, octScale, octOne]
    | succ j ih =>
      rw [octPow, ih, octScale_mul_left, octScale_mul_right, octOne_mul]
      ext <;> dsimp [octScale, octOne] <;> ring
  have hpi3_succR : ∀ n : ℕ, octPow octPi3 (n + 1) = octMul (octPow octPi3 n) octPi3 :=
    isQuat_octPow_succR isQuat_pi3
  have htwo_scale : ∀ c : ℤ, ∀ z : OctInt, octMul octTwo (octScale c z) = octScale (2 * c) z := by
    intro c z; rw [octScale_mul_right]
    ext <;> dsimp [octMul, octTwo, octScale] <;> ring
  have horb6 : ∀ a b : ℕ,
      (octStepPi3 octTwo)^[6 * b] (octAdd octOne (octScale (16 ^ a) (octPow octPi3 (6 * b)))) =
        octAdd octOne (octScale (16 ^ (a + b)) octOne) := by
    intro a b
    induction b generalizing a with
    | zero => simp [octPow]
    | succ j ih =>
      have h6 : 6 * (j + 1) = 6 * j + 6 := by ring
      rw [h6, Function.iterate_add_apply]
      have h6steps : (octStepPi3 octTwo)^[6]
          (octAdd octOne (octScale (16 ^ a) (octPow octPi3 (6 * j + 6)))) =
          octAdd octOne (octScale (16 ^ (a + 1)) (octPow octPi3 (6 * j))) := by
        let x0 : OctInt := octOne
        let x1 : OctInt := ⟨1, 1, -1, 0, 0, 0, 0, 0⟩
        let x2 : OctInt := ⟨-1, 1, -1, 0, 0, 0, 0, 0⟩
        let x3 : OctInt := ⟨-1, 0, 0, 0, 0, 0, 0, 0⟩
        let x4 : OctInt := ⟨-1, -1, 1, 0, 0, 0, 0, 0⟩
        let x5 : OctInt := ⟨1, -1, 1, 0, 0, 0, 0, 0⟩
        have hx0 : octIsDivPi3 x0 = false := by rw [← octIsDivPi3Fast_eq]; decide
        have hx1 : octIsDivPi3 x1 = false := by rw [← octIsDivPi3Fast_eq]; decide
        have hx2 : octIsDivPi3 x2 = true := by rw [← octIsDivPi3Fast_eq]; decide
        have hx3 : octIsDivPi3 x3 = false := by rw [← octIsDivPi3Fast_eq]; decide
        have hx4 : octIsDivPi3 x4 = false := by rw [← octIsDivPi3Fast_eq]; decide
        have hx5 : octIsDivPi3 x5 = true := by rw [← octIsDivPi3Fast_eq]; decide
        have hs0 : octStepPi3 octTwo x0 = x1 := by rw [← octStepPi3Fast_eq]; decide
        have hs1 : octStepPi3 octTwo x1 = x2 := by rw [← octStepPi3Fast_eq]; decide
        have hs2 : octStepPi3 octTwo x2 = x3 := by rw [← octStepPi3Fast_eq]; decide
        have hs3 : octStepPi3 octTwo x3 = x4 := by rw [← octStepPi3Fast_eq]; decide
        have hs4 : octStepPi3 octTwo x4 = x5 := by rw [← octStepPi3Fast_eq]; decide
        have hs5 : octStepPi3 octTwo x5 = octOne := by rw [← octStepPi3Fast_eq]; decide
        have hstep6 : (octStepPi3 octTwo)^[6]
            (octAdd x0 (octScale (16 ^ a) (octPow octPi3 (6 * j + 6)))) =
            octStepPi3 octTwo (octStepPi3 octTwo (octStepPi3 octTwo (octStepPi3 octTwo
              (octStepPi3 octTwo (octStepPi3 octTwo
                (octAdd x0 (octScale (16 ^ a) (octPow octPi3 (6 * j + 6))))))))) := by
          simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
        rw [hstep6]
        rw [show octScale (16 ^ a) (octPow octPi3 (6 * j + 6)) =
            octMul (octScale (16 ^ a) (octPow octPi3 (6 * j + 5))) octPi3 by
          rw [octScale_mul_left, ← hpi3_succR]]
        rw [hshift_ndiv x0 _ hx0, hs0, htwo_scale]
        rw [show octScale (2 * 16 ^ a) (octPow octPi3 (6 * j + 5)) =
            octMul (octScale (2 * 16 ^ a) (octPow octPi3 (6 * j + 4))) octPi3 by
          rw [octScale_mul_left, ← hpi3_succR]]
        rw [hshift_ndiv x1 _ hx1, hs1, htwo_scale]
        rw [show octScale (2 * (2 * 16 ^ a)) (octPow octPi3 (6 * j + 4)) =
            octMul (octScale (2 * (2 * 16 ^ a)) (octPow octPi3 (6 * j + 3))) octPi3 by
          rw [octScale_mul_left, ← hpi3_succR]]
        rw [hshift_div x2 _ hx2, hs2]
        rw [show octScale (2 * (2 * 16 ^ a)) (octPow octPi3 (6 * j + 3)) =
            octMul (octScale (2 * (2 * 16 ^ a)) (octPow octPi3 (6 * j + 2))) octPi3 by
          rw [octScale_mul_left, ← hpi3_succR]]
        rw [hshift_ndiv x3 _ hx3, hs3, htwo_scale]
        rw [show octScale (2 * (2 * (2 * 16 ^ a))) (octPow octPi3 (6 * j + 2)) =
            octMul (octScale (2 * (2 * (2 * 16 ^ a))) (octPow octPi3 (6 * j + 1))) octPi3 by
          rw [octScale_mul_left, ← hpi3_succR]]
        rw [hshift_ndiv x4 _ hx4, hs4, htwo_scale]
        rw [show octScale (2 * (2 * (2 * (2 * 16 ^ a)))) (octPow octPi3 (6 * j + 1)) =
            octMul (octScale (2 * (2 * (2 * (2 * 16 ^ a)))) (octPow octPi3 (6 * j))) octPi3 by
          rw [octScale_mul_left, ← hpi3_succR]]
        rw [hshift_div x5 _ hx5, hs5]
        rw [show (2 : ℤ) * (2 * (2 * (2 * 16 ^ a))) = 16 ^ (a + 1) by ring]
      rw [h6steps, ih (a + 1), show a + 1 + j = a + (j + 1) by omega]
  have hnorm : ∀ k : ℕ, octNorm (octAdd octOne (octPow (octScale 16 octOne) k)) = (1 + 16 ^ k) ^ 2 := by
    intro k
    rw [h16_pow]
    dsimp [octNorm, octAdd, octOne, octScale]; ring
  have hres : ∀ k : ℕ, (octStepPi3 octTwo)^[6 * k] (octAdd octOne (octPow octPi3 (6 * k))) =
      octAdd octOne (octPow (octScale 16 octOne) k) ∧
      octNorm (octAdd octOne (octPow (octScale 16 octOne) k)) = (1 + 16 ^ k) ^ 2 := by
    intro k
    have h0 := horb6 0 k
    have h1 : octScale ((16 : ℤ) ^ 0) (octPow octPi3 (6 * k)) = octPow octPi3 (6 * k) := by
      ext <;> dsimp [octScale] <;> ring
    rw [h1, Nat.zero_add, ← h16_pow] at h0
    exact ⟨h0, hnorm k⟩
  refine ⟨hres, ?_⟩
  intro B
  have hexp : ∀ n : ℕ, (n : ℤ) < 16 ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ k ih =>
      have hk : (1 : ℤ) ≤ 16 ^ k := one_le_pow₀ (by norm_num)
      have hp : (16 : ℤ) ^ (k + 1) = 16 * 16 ^ k := by ring
      omega
  refine ⟨B.natAbs, ?_⟩
  rw [(hres B.natAbs).1, (hres B.natAbs).2]
  have hp := hexp B.natAbs
  have hpos : (B.natAbs : ℤ) < (1 + (16 : ℤ) ^ B.natAbs) ^ 2 := by
    nlinarith [pow_nonneg (by norm_num : (0 : ℤ) ≤ 16) B.natAbs]
  omega

theorem octStepTwo_three_supercritical_escape :
    (∀ k : ℕ, (octStepTwo octThree)^[k] (octAdd octOne (octPow octTwo k)) =
      octAdd octOne (octPow octThree k) ∧
      octNorm (octAdd octOne (octPow octThree k)) = (1 + 3 ^ k) ^ 2) ∧
    (∀ B : ℤ, ∃ k : ℕ, B < octNorm ((octStepTwo octThree)^[k] (octAdd octOne (octPow octTwo k)))) := by
  have hpow2 : ∀ k : ℕ, octPow octTwo k = octScale (2 ^ k) octOne := by
    intro k; induction k with
    | zero => ext <;> dsimp [octPow, octScale, octOne]
    | succ j ih =>
      rw [octPow, ih, octScale_mul_right, octMul_one]
      ext <;> dsimp [octMul, octTwo, octScale, octOne] <;> ring
  have hpow3 : ∀ k : ℕ, octPow octThree k = octScale (3 ^ k) octOne := by
    intro k; induction k with
    | zero => ext <;> dsimp [octPow, octScale, octOne]
    | succ j ih =>
      rw [octPow, ih, octScale_mul_right, octMul_one]
      ext <;> dsimp [octMul, octThree, octScale, octOne] <;> ring
  have horb : ∀ j s : ℕ,
      (octStepTwo octThree)^[j] (octScale (1 + 2 ^ j * 3 ^ s) octOne) =
        octScale (1 + 3 ^ (s + j)) octOne := by
    intro j; induction j with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      rw [Function.iterate_succ_apply]
      have hstep : octStepTwo octThree (octScale (1 + 2 ^ (k + 1) * 3 ^ s) octOne) =
          octScale (1 + 2 ^ k * 3 ^ (s + 1)) octOne := by
        set M : ℤ := (2 : ℤ) ^ k * (3 : ℤ) ^ s
        have hM_nn : 0 ≤ M := by positivity
        have hM1 : (1 + (2 : ℤ) ^ (k + 1) * (3 : ℤ) ^ s) = 1 + 2 * M := by dsimp [M]; ring
        have hM2 : (1 + (2 : ℤ) ^ k * (3 : ℤ) ^ (s + 1)) = 1 + 3 * M := by dsimp [M]; ring
        rw [hM1, hM2]
        have hndiv : octIsDivTwo (octScale (1 + 2 * M) octOne) = false := by
          dsimp [octIsDivTwo, octScale, octOne]
          exact decide_eq_false (by omega)
        unfold octStepTwo
        simp only [hndiv, Bool.false_eq_true, ↓reduceIte]
        have hy : octMul octThree (octScale (1 + 2 * M) octOne) =
            octScale (3 + 6 * M) octOne := by
          rw [octScale_mul_right, octMul_one]
          ext <;> dsimp [octThree, octScale, octOne] <;> ring
        rw [hy]
        have hidx : cosetIdx2 (octScale (3 + 6 * M) octOne) = 128 := by
          dsimp [cosetIdx2, octScale, octOne]; omega
        have hrem : rem2 (octScale (3 + 6 * M) octOne) = octOne := by
          dsimp [rem2]; rw [hidx]; decide
        have hdot : octDoubledDot (octScale (3 + 6 * M) octOne) octOne = 12 + 24 * M := by
          dsimp [octDoubledDot, toDoubled, octScale, octOne]; ring
        have hsr : signedRem2 (octScale (3 + 6 * M) octOne) = octOne := by
          dsimp [signedRem2]; rw [hrem, hdot]
          have hnn : ¬ (12 + 24 * M < 0) := by omega
          simp only [hnn, ↓reduceIte]
        rw [hsr]
        ext <;> dsimp [octDivTwoR, octSub, octScale, octOne] <;> omega
      rw [hstep, ih (s + 1), show s + 1 + k = s + (k + 1) by omega]
  have h1add : ∀ a : ℤ, octAdd octOne (octScale a octOne) = octScale (1 + a) octOne := by
    intro a; ext <;> dsimp [octAdd, octScale, octOne] <;> ring
  have hnorm : ∀ a : ℤ, octNorm (octScale a octOne) = a ^ 2 := by
    intro a; dsimp [octNorm, octScale, octOne]; ring
  have hres : ∀ k : ℕ, (octStepTwo octThree)^[k] (octAdd octOne (octPow octTwo k)) =
      octAdd octOne (octPow octThree k) ∧
      octNorm (octAdd octOne (octPow octThree k)) = (1 + 3 ^ k) ^ 2 := by
    intro k
    rw [hpow2, h1add, hpow3, h1add]
    refine ⟨?_, hnorm _⟩
    simpa using horb k 0
  refine ⟨hres, ?_⟩
  intro B
  have hexp : ∀ n : ℕ, (n : ℤ) < 3 ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ k ih =>
      have hk : (1 : ℤ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
      have hp : (3 : ℤ) ^ (k + 1) = 3 * 3 ^ k := by ring
      omega
  refine ⟨B.natAbs, ?_⟩
  rw [(hres B.natAbs).1, (hres B.natAbs).2]
  have hp := hexp B.natAbs
  have hpos : (B.natAbs : ℤ) < (1 + (3 : ℤ) ^ B.natAbs) ^ 2 := by
    nlinarith [pow_nonneg (by norm_num : (0 : ℤ) ≤ 3) B.natAbs]
  omega

end OctonionCollatzAndAssociatorBifurcation

-- ============================================================================
-- §4. Master Capstone
-- ============================================================================

section OctonionE8Master

/-- Master theorem for the non-associative `E_8` integral octonion tower `𝕆_ℤ`. -/
theorem octonion_e8_integral_lattice_and_non_associative_master :
    (∀ x y : OctInt, octNorm (octMul x y) = octNorm x * octNorm y) ∧
    (∀ x y : OctInt, octMul (octMul x x) y = octMul x (octMul x y)) ∧
    (∀ x y : OctInt, octMul (octMul y x) x = octMul y (octMul x x)) ∧
    (∀ x y : OctInt, octMul (octMul x y) x = octMul x (octMul y x)) ∧
    (octMul (octMul octE1 octE2) octE4 ≠ octMul octE1 (octMul octE2 octE4)) ∧
    (octUnits240.length = 240 ∧ octUnits240.Nodup ∧
      (∀ x : OctInt, x ∈ octUnits240 ↔ octNorm x = 1) ∧
      (∀ u ∈ octUnits240, ∀ v ∈ octUnits240, octMul u v ∈ octUnits240)) ∧
    (octNorm octPi2 = 2 ∧ octNorm octPi3 = 3 ∧ octNorm octTwo = 4) ∧
    (∀ u ∈ octUnits240, ∀ x : OctInt, ∃ k : ℕ, (octStepTwo u)^[k] x = octZero) ∧
    (∀ x : OctInt, ∃ k : ℕ, (octStepPi2 octE6)^[k] x = octZero) ∧
    (∀ x : OctInt, ∃ k : ℕ, (octStepPi3 octOne)^[k] x ∈ att_pi3_1) ∧
    (∀ B : ℤ, ∃ k : ℕ, B < octNorm ((octStepPi2 octPi3)^[k] (octAdd octE4 (octPow octPi2 k)))) ∧
    (∀ B : ℤ, ∃ k : ℕ, B < octNorm ((octStepPi3 octTwo)^[6 * k]
      (octAdd octOne (octPow octPi3 (6 * k))))) ∧
    (∀ B : ℤ, ∃ k : ℕ, B < octNorm ((octStepTwo octThree)^[k] (octAdd octOne (octPow octTwo k)))) ∧
    (¬ ∃ φ : OctInt → OctInt, Function.Bijective φ ∧
      ∀ x : OctInt, φ (octStepPi2AssocL octUAssoc x) = octStepPi2AssocR octUAssoc (φ x)) := by
  exact ⟨octNorm_mul, octLeftAlt, octRightAlt, octMiddleMoufang, octMul_non_associative.1,
    ⟨octUnits240_closed_and_tower.1, octUnits240_closed_and_tower.2.1,
      octUnits240_closed_and_tower.2.2.1, octUnits240_closed_and_tower.2.2.2.1⟩,
    ⟨octonion_primes_factorization.1, octonion_primes_factorization.2.1,
      octonion_primes_factorization.2.2.1⟩,
    octStepTwo_global_zero,
    octStepPi2_unit_classifications.2.2.1,
    octStepPi3_unit_classifications.1.2.2.2,
    octStepPi2_pi3_supercritical_escape.2,
    octStepPi3_two_supercritical_escape.2,
    octStepTwo_three_supercritical_escape.2,
    oct_associator_bifurcation.2.2.2⟩

end OctonionE8Master

end Collatz.OctonionE8IntegralLatticeAndNonAssociativeCollatz
end
