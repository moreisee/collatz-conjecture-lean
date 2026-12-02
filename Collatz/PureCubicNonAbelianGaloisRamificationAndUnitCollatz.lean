module

public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pure Cubic Non-Abelian `S_3` Collatz on `ℤ[∛2]` and `ℤ[∛3]`

This standalone module contrasts abelian cyclotomic fields against the **non-abelian `S_3`
pure cubic number fields** `ℚ(∛2)` and `ℚ(∛3)` (`X^3 - 2 = 0` and `X^3 - 3 = 0`, signature
`(r_1, r_2) = (1, 1)`, rank-`1` unit group):

1. **§1 Pure Cubic Rings `ℤ[∛2]` & `ℤ[∛3]`, Non-Abelian `S_3` Norms, Trace-Gram, & Units**:
   - `Cubic2` (`a + b ∛2 + c ∛4`) and `Cubic3` (`a + b ∛3 + c ∛9`) over `ℤ`, exact ring
     arithmetic, multiplicative norms `cubic2Norm` and `cubic3Norm`, infinite-descent
     zero characterization and cancellation, and positive-definite trace-gram forms
     `cubic2TrPos` and `cubic3TrPos`.
   - Fundamental units `ε_2 = 1 + ∛2 + ∛4` (`(∛2 - 1) ε_2 = 1`) and
     `ε_3 = 4 + 3 ∛3 + 2 ∛9` (`(∛9 - 2) ε_3 = 1`) with unbounded exponential trace growth.
   - Real and complex conjugate embeddings (`cubic2Sigma1`, `cubic2Sigma2Sq`, `cubic3Sigma1`,
     `cubic3Sigma2Sq`), showing `X^3 - 2` and `X^3 - 3` have unique roots inside `ℤ[∛2]` and
     `ℤ[∛3]` (non-Galois extensions, `S_3` Galois closure).
2. **§2 Total Ramification vs Splitting & Contractive-Conjugate Criterion**:
   - In `ℤ[∛2]`, both `(2) = (∛2)^3` (`N(∛2) = 2`) and `(3) = (1 + ∛2)^3` (`N(1 + ∛2) = 3`)
     totally ramify, with all `3` conjugates strictly outside the unit circle (`> 1`).
   - In `ℤ[∛3]`, `(3) = (∛3)^3` (`N(∛3) = 3`) totally ramifies (all `3` conjugates `> 1`),
     whereas **`(2) = (∛3 - 1)(1 + ∛3 + ∛9)` splits asymmetrically** into `𝔭_2` (`N = 2`) and
     `𝔮_4` (`N = 4`), with real conjugate **`0 < ∛3 - 1 < 1/2 < 1`**.
3. **§3 Complete `mod ∛2`, `mod (1 + ∛2)`, `mod ∛3`, & `mod (∛3 - 1)` Collatz**:
   - Global convergence for `±1` vs unit and supercritical escape in `ℤ[∛2] mod ∛2`,
     `ℤ[∛2] mod (1 + ∛2)`, and `ℤ[∛3] mod ∛3` (including `N = 2 < 3` complex-conjugate
     escape for `m = ∛3 - 1` mod `∛3`).
   - Direct Archimedean blowup in `ℤ[∛3] mod (∛3 - 1)` (`N = 2`) even for **`m = 1, -1, 2`**
     driven by `0 < ∛3 - 1 < 1/2`.
4. **§4 Master Capstone (`pure_cubic_non_abelian_galois_ramification_master`)**.
-/

@[expose] public section

namespace Collatz.PureCubicNonAbelianGaloisRamificationAndUnitCollatz

-- ============================================================================
-- §0. FINITE-BOX EXHAUSTION & WELL-FOUNDED DESCENT HELPERS
-- ============================================================================

section FiniteBoxHelpers

def checkRange (lo : ℤ) (w : ℕ) (f : ℤ → Bool) : Bool :=
  match w with
  | 0 => true
  | k + 1 => f lo && checkRange (lo + 1) k f

theorem checkRange_sound :
    ∀ (w : ℕ) (lo : ℤ) (f : ℤ → Bool),
      checkRange lo w f = true →
      ∀ z : ℤ, lo ≤ z → z < lo + (w : ℤ) → f z = true
  | 0, lo, f, _, z, h1, h2 => by omega
  | k + 1, lo, f, h, z, h1, h2 => by
    simp only [checkRange, Bool.and_eq_true] at h
    rcases Int.lt_or_eq_of_le h1 with hlt | heq
    · exact checkRange_sound k (lo + 1) f h.2 z (by omega) (by omega)
    · subst heq; exact h.1

def checkBox3 (a0 : ℤ) (wa : ℕ) (b0 : ℤ) (wb : ℕ) (c0 : ℤ) (wc : ℕ)
    (f : ℤ × ℤ × ℤ → Bool) : Bool :=
  checkRange a0 wa fun a =>
    checkRange b0 wb fun b =>
      checkRange c0 wc fun c => f (a, b, c)

theorem checkBox3_sound (a0 : ℤ) (wa : ℕ) (b0 : ℤ) (wb : ℕ) (c0 : ℤ) (wc : ℕ)
    (f : ℤ × ℤ × ℤ → Bool)
    (h : checkBox3 a0 wa b0 wb c0 wc f = true) :
    ∀ a b c : ℤ,
      a0 ≤ a → a < a0 + (wa : ℤ) →
      b0 ≤ b → b < b0 + (wb : ℤ) →
      c0 ≤ c → c < c0 + (wc : ℤ) →
      f (a, b, c) = true := by
  intro a b c ha1 ha2 hb1 hb2 hc1 hc2
  have ha := checkRange_sound wa a0 _ h a ha1 ha2
  have hb := checkRange_sound wb b0 _ ha b hb1 hb2
  exact checkRange_sound wc c0 _ hb c hc1 hc2

def reachesPred {α : Type*} (step : α → α) (p : α → Bool) (x : α) : ℕ → Bool
  | 0 => p x
  | k + 1 => p x || reachesPred step p (step x) k

theorem reachesPred_sound {α : Type*} (step : α → α) (p : α → Bool) :
    ∀ (k : ℕ) (x : α), reachesPred step p x k = true →
      ∃ j : ℕ, p ((step^[j]) x) = true
  | 0, x, h => ⟨0, by simpa [reachesPred] using h⟩
  | k + 1, x, h => by
    simp only [reachesPred, Bool.or_eq_true] at h
    rcases h with hx | hnext
    · exact ⟨0, hx⟩
    · obtain ⟨j, hj⟩ := reachesPred_sound step p k (step x) hnext
      exact ⟨j + 1, by simpa [Function.iterate_succ_apply] using hj⟩

def dropIn3 {α : Type*} (step : α → α) (tr : α → ℤ) (x : α) : Bool :=
  let t0 := tr x
  let x1 := step x
  if decide (tr x1 < t0) then true
  else
    let x2 := step x1
    if decide (tr x2 < t0) then true
    else decide (tr (step x2) < t0)

theorem dropIn3_sound {α : Type*} (step : α → α) (tr : α → ℤ) (x : α)
    (h : dropIn3 step tr x = true) :
    ∃ j : ℕ, tr ((step^[j]) x) < tr x := by
  dsimp [dropIn3] at h
  by_cases h1 : tr (step x) < tr x
  · exact ⟨1, by simpa using h1⟩
  · have hb1 : decide (tr (step x) < tr x) = false := decide_eq_false h1
    simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : tr (step (step x)) < tr x
    · exact ⟨2, by simpa [Function.iterate_succ_apply] using h2⟩
    · have hb2 : decide (tr (step (step x)) < tr x) = false := decide_eq_false h2
      simp only [hb2, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
      exact ⟨3, by simpa [Function.iterate_succ_apply] using h⟩

theorem orbit_reaches_of_tr_drop {α : Type*} (step : α → α) (tr : α → ℤ) (P : α → Prop)
    (B : ℤ) (htr : ∀ x, 0 ≤ tr x)
    (hdrop : ∀ x, B < tr x → ∃ j : ℕ, tr ((step^[j]) x) < tr x)
    (hbase : ∀ x, tr x ≤ B → ∃ k : ℕ, P ((step^[k]) x)) :
    ∀ x : α, ∃ k : ℕ, P ((step^[k]) x) := by
  suffices h : ∀ n : ℕ, ∀ x : α, (tr x).toNat = n → ∃ k : ℕ, P ((step^[k]) x) from
    fun x => h (tr x).toNat x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hnx
    by_cases hle : tr x ≤ B
    · exact hbase x hle
    · have hgt : B < tr x := Int.lt_of_not_ge hle
      obtain ⟨j, hj⟩ := hdrop x hgt
      have hlt_nat : (tr ((step^[j]) x)).toNat < n := by
        have h0 := htr ((step^[j]) x)
        omega
      obtain ⟨k, hk⟩ := ih _ hlt_nat ((step^[j]) x) rfl
      exact ⟨k + j, by simpa [Function.iterate_add_apply] using hk⟩

theorem int_sq_le_interval (w : ℤ) (hw : 0 < w) (B : ℤ) (lo : ℤ) (wid : ℕ)
    (hlo0 : lo - 1 ≤ 0) (hhi0 : 0 ≤ lo + (wid : ℤ))
    (hlo : B < w * (lo - 1) ^ 2) (hhi : B < w * (lo + (wid : ℤ)) ^ 2)
    (a : ℤ) (ha : w * a ^ 2 ≤ B) :
    lo ≤ a ∧ a < lo + (wid : ℤ) := by
  constructor
  · by_contra hlt
    have hale : a ≤ lo - 1 := by omega
    have h1 : (lo - 1) ^ 2 ≤ a ^ 2 := by nlinarith
    have h2 : w * (lo - 1) ^ 2 ≤ w * a ^ 2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hw)
    omega
  · by_contra hge
    have hale : lo + (wid : ℤ) ≤ a := by omega
    have h1 : (lo + (wid : ℤ)) ^ 2 ≤ a ^ 2 := by nlinarith
    have h2 : w * (lo + (wid : ℤ)) ^ 2 ≤ w * a ^ 2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hw)
    omega

end FiniteBoxHelpers

-- ============================================================================
-- §1. PURE CUBIC RINGS `ℤ[∛2]` & `ℤ[∛3]`, NORMS, TRACE-GRAM, & UNITS
-- ============================================================================

section PureCubicRingsAndUnits

abbrev Cubic2 := ℤ × ℤ × ℤ
abbrev Cubic3 := ℤ × ℤ × ℤ

def cubic2Zero : Cubic2 := (0, 0, 0)
def cubic2One : Cubic2 := (1, 0, 0)
def cubic2Cbrt2 : Cubic2 := (0, 1, 0)
def cubic2Cbrt4 : Cubic2 := (0, 0, 1)
def cubic2Pi3 : Cubic2 := (1, 1, 0)
def cubic2Eps : Cubic2 := (1, 1, 1)
def cubic2EpsInv : Cubic2 := (-1, 1, 0)

def cubic2Add (x y : Cubic2) : Cubic2 := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
def cubic2Neg (x : Cubic2) : Cubic2 := (-x.1, -x.2.1, -x.2.2)
def cubic2Sub (x y : Cubic2) : Cubic2 := (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2)
def cubic2Scale (k : ℤ) (x : Cubic2) : Cubic2 := (k * x.1, k * x.2.1, k * x.2.2)

def cubic2Mul (x y : Cubic2) : Cubic2 :=
  (x.1 * y.1 + 2 * (x.2.1 * y.2.2 + x.2.2 * y.2.1),
   x.1 * y.2.1 + x.2.1 * y.1 + 2 * x.2.2 * y.2.2,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1)

def cubic2Pow (x : Cubic2) : ℕ → Cubic2
  | 0 => cubic2One
  | k + 1 => cubic2Mul x (cubic2Pow x k)

def cubic2Dvd (d x : Cubic2) : Prop := ∃ q : Cubic2, cubic2Mul d q = x

def cubic2Norm (x : Cubic2) : ℤ :=
  x.1 ^ 3 + 2 * x.2.1 ^ 3 + 4 * x.2.2 ^ 3 - 6 * x.1 * x.2.1 * x.2.2

def cubic2TrPos (x : Cubic2) : ℤ :=
  5 * x.1 ^ 2 + 8 * x.2.1 ^ 2 + 13 * x.2.2 ^ 2

theorem cubic2Add_zero (x : Cubic2) : cubic2Add x cubic2Zero = x := by
  rcases x with ⟨a, b, c⟩; dsimp [cubic2Add, cubic2Zero]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem cubic2Zero_add (x : Cubic2) : cubic2Add cubic2Zero x = x := by
  rcases x with ⟨a, b, c⟩; dsimp [cubic2Add, cubic2Zero]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem cubic2Add_comm (x y : Cubic2) : cubic2Add x y = cubic2Add y x := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨u, v, w⟩; dsimp [cubic2Add]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem cubic2Add_assoc (x y z : Cubic2) :
    cubic2Add (cubic2Add x y) z = cubic2Add x (cubic2Add y z) := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨u, v, w⟩; rcases z with ⟨p, q, r⟩
  dsimp [cubic2Add]; exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem cubic2Mul_one (x : Cubic2) : cubic2Mul x cubic2One = x := by
  rcases x with ⟨a, b, c⟩; dsimp [cubic2Mul, cubic2One]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem cubic2One_mul (x : Cubic2) : cubic2Mul cubic2One x = x := by
  rcases x with ⟨a, b, c⟩; dsimp [cubic2Mul, cubic2One]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem cubic2Mul_comm (x y : Cubic2) : cubic2Mul x y = cubic2Mul y x := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨u, v, w⟩; dsimp [cubic2Mul]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem cubic2Mul_assoc (x y z : Cubic2) :
    cubic2Mul (cubic2Mul x y) z = cubic2Mul x (cubic2Mul y z) := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨u, v, w⟩; rcases z with ⟨p, q, r⟩
  dsimp [cubic2Mul]; exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem cubic2Mul_add (x y z : Cubic2) :
    cubic2Mul x (cubic2Add y z) = cubic2Add (cubic2Mul x y) (cubic2Mul x z) := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨u, v, w⟩; rcases z with ⟨p, q, r⟩
  dsimp [cubic2Mul, cubic2Add]; exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem cubic2Add_mul (x y z : Cubic2) :
    cubic2Mul (cubic2Add x y) z = cubic2Add (cubic2Mul x z) (cubic2Mul y z) := by
  rw [cubic2Mul_comm, cubic2Mul_add, cubic2Mul_comm z x, cubic2Mul_comm z y]

theorem cubic2Mul_sub (x y z : Cubic2) :
    cubic2Mul x (cubic2Sub y z) = cubic2Sub (cubic2Mul x y) (cubic2Mul x z) := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨u, v, w⟩; rcases z with ⟨p, q, r⟩
  dsimp [cubic2Mul, cubic2Sub]; exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem cubic2Pow_succ' (x : Cubic2) (n : ℕ) :
    cubic2Pow x (n + 1) = cubic2Mul (cubic2Pow x n) x := by
  induction n with
  | zero => simp [cubic2Pow, cubic2Mul_one, cubic2One_mul]
  | succ k ih =>
    change cubic2Mul x (cubic2Pow x (k + 1)) = cubic2Mul (cubic2Mul x (cubic2Pow x k)) x
    rw [ih, cubic2Mul_assoc]

theorem cubic2Pow_add (x : Cubic2) (m n : ℕ) :
    cubic2Pow x (m + n) = cubic2Mul (cubic2Pow x m) (cubic2Pow x n) := by
  induction m with
  | zero => simp [cubic2Pow, cubic2One_mul]
  | succ k ih => simp [Nat.succ_add, cubic2Pow, ih, cubic2Mul_assoc]

theorem cubic2Norm_mul (x y : Cubic2) :
    cubic2Norm (cubic2Mul x y) = cubic2Norm x * cubic2Norm y := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨u, v, w⟩
  dsimp [cubic2Norm, cubic2Mul]; ring

private theorem even_of_cube_eq_two_mul (a k : ℤ) (h : a ^ 3 = 2 * k) : a % 2 = 0 := by
  have hdiv : a = 2 * (a / 2) + a % 2 := by omega
  rcases Int.emod_two_eq_zero_or_one a with ha | ha
  · exact ha
  · have h3 : (2 * (a / 2) + 1) ^ 3 = 2 * k := by rw [← ha, ← hdiv]; exact h
    have hlin : 2 * (4 * (a / 2) ^ 3 + 6 * (a / 2) ^ 2 + 3 * (a / 2) - k) + 1 = 0 := by linarith
    omega

private theorem dvd3_of_cube_eq_three_mul (a k : ℤ) (h : a ^ 3 = 3 * k) : a % 3 = 0 := by
  have hdiv : a = 3 * (a / 3) + a % 3 := by omega
  have hmod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hmod with ha | ha | ha
  · exact ha
  · have h3 : (3 * (a / 3) + 1) ^ 3 = 3 * k := by rw [← ha, ← hdiv]; exact h
    have hlin : 3 * (9 * (a / 3) ^ 3 + 9 * (a / 3) ^ 2 + 3 * (a / 3) - k) + 1 = 0 := by linarith
    omega
  · have h3 : (3 * (a / 3) + 2) ^ 3 = 3 * k := by rw [← ha, ← hdiv]; exact h
    have hlin : 3 * (9 * (a / 3) ^ 3 + 18 * (a / 3) ^ 2 + 12 * (a / 3) + 2 - k) + 2 = 0 := by
      linarith
    omega

theorem cubic2Norm_eq_zero_iff (x : Cubic2) : cubic2Norm x = 0 ↔ x = cubic2Zero := by
  constructor
  · suffices h : ∀ n : ℕ, ∀ y : Cubic2,
        y.1.natAbs + y.2.1.natAbs + y.2.2.natAbs = n →
        cubic2Norm y = 0 → y = cubic2Zero from fun hx => h _ x rfl hx
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro ⟨a, b, c⟩ hn hnorm
      dsimp [cubic2Norm] at hnorm
      by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0
      · rcases h0 with ⟨rfl, rfl, rfl⟩; rfl
      · have ha : a % 2 = 0 := even_of_cube_eq_two_mul a (3 * a * b * c - b ^ 3 - 2 * c ^ 3)
          (by linarith)
        obtain ⟨a', ha'⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
        subst ha'
        have hb : b % 2 = 0 := even_of_cube_eq_two_mul b (3 * a' * b * c - 2 * a' ^ 3 - c ^ 3)
          (by have : 2 * (b ^ 3 - 2 * (3 * a' * b * c - 2 * a' ^ 3 - c ^ 3)) = 0 := by linear_combination hnorm
              linarith)
        obtain ⟨b', hb'⟩ : ∃ b', b = 2 * b' := ⟨b / 2, by omega⟩
        subst hb'
        have hc : c % 2 = 0 := even_of_cube_eq_two_mul c (3 * a' * b' * c - a' ^ 3 - 2 * b' ^ 3)
          (by have : 4 * (c ^ 3 - 2 * (3 * a' * b' * c - a' ^ 3 - 2 * b' ^ 3)) = 0 := by linear_combination hnorm
              linarith)
        obtain ⟨c', hc'⟩ : ∃ c', c = 2 * c' := ⟨c / 2, by omega⟩
        subst hc'
        have hnorm' : cubic2Norm (a', b', c') = 0 := by
          dsimp [cubic2Norm]; linarith
        have hlt : a'.natAbs + b'.natAbs + c'.natAbs < n := by
          dsimp only at hn
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at hn
          have h2abs : (2 : ℤ).natAbs = 2 := by decide
          rw [h2abs] at hn
          have hpos : 0 < a'.natAbs + b'.natAbs + c'.natAbs := by
            by_contra hzero
            have hz0 : a' = 0 ∧ b' = 0 ∧ c' = 0 := by omega
            exact h0 ⟨by omega, by omega, by omega⟩
          omega
        have hy := ih _ hlt (a', b', c') rfl hnorm'
        change (a', b', c') = (0, 0, 0) at hy
        rcases Prod.mk.inj hy with ⟨ha0, hy2⟩
        rcases Prod.mk.inj hy2 with ⟨hb0, hc0⟩
        exact False.elim (h0 ⟨by omega, by omega, by omega⟩)
  · rintro rfl; decide

theorem cubic2Mul_left_cancel {a x y : Cubic2} (ha : a ≠ cubic2Zero)
    (h : cubic2Mul a x = cubic2Mul a y) : x = y := by
  have hsub : cubic2Mul a (cubic2Sub x y) = cubic2Zero := by
    rw [cubic2Mul_sub, h]; rcases cubic2Mul a y with ⟨u, v, w⟩
    dsimp [cubic2Sub, cubic2Zero]; exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have hnorm : cubic2Norm a * cubic2Norm (cubic2Sub x y) = 0 := by
    rw [← cubic2Norm_mul, hsub]; decide
  have hna : cubic2Norm a ≠ 0 := fun hz => ha ((cubic2Norm_eq_zero_iff a).mp hz)
  have hnz : cubic2Norm (cubic2Sub x y) = 0 := (mul_eq_zero.mp hnorm).resolve_left hna
  have hz := (cubic2Norm_eq_zero_iff _).mp hnz
  rcases x with ⟨x0, x1, x2⟩; rcases y with ⟨y0, y1, y2⟩
  change (x0 - y0, x1 - y1, x2 - y2) = (0, 0, 0) at hz
  rcases Prod.mk.inj hz with ⟨h0, hz2⟩
  rcases Prod.mk.inj hz2 with ⟨h1, h2⟩
  simp only [Prod.mk.injEq]
  exact ⟨by omega, by omega, by omega⟩

theorem cubic2TrPos_nonneg (x : Cubic2) : 0 ≤ cubic2TrPos x := by
  dsimp [cubic2TrPos]; positivity

theorem cubic2TrPos_eq_zero_iff (x : Cubic2) : cubic2TrPos x = 0 ↔ x = cubic2Zero := by
  constructor
  · intro h
    rcases x with ⟨a, b, c⟩; dsimp [cubic2TrPos, cubic2Zero] at h ⊢
    have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    have hc : c = 0 := by nlinarith
    subst ha; subst hb; subst hc; rfl
  · rintro rfl; decide

theorem cubic2TrPos_coord_bounds (x : Cubic2) (B : ℤ) (h : cubic2TrPos x ≤ B) :
    5 * x.1 ^ 2 ≤ B ∧ 8 * x.2.1 ^ 2 ≤ B ∧ 13 * x.2.2 ^ 2 ≤ B := by
  dsimp [cubic2TrPos] at h
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem cubic2_fundamental_unit :
    cubic2Mul cubic2EpsInv cubic2Eps = cubic2One ∧
    cubic2Mul cubic2Eps cubic2EpsInv = cubic2One ∧
    cubic2Norm cubic2Eps = 1 ∧
    cubic2Norm cubic2EpsInv = 1 := by
  decide

private theorem cubic2Eps_pow_coords_nonneg : ∀ n : ℕ,
    let u := cubic2Pow cubic2Eps n
    0 ≤ u.1 ∧ 0 ≤ u.2.1 ∧ 0 ≤ u.2.2 ∧ (3 : ℤ) ^ n ≤ u.1 + u.2.1 + u.2.2
  | 0 => by simp [cubic2Pow, cubic2One]
  | k + 1 => by
    have ih := cubic2Eps_pow_coords_nonneg k
    rcases heq : cubic2Pow cubic2Eps k with ⟨a, b, c⟩
    rw [heq] at ih; dsimp at ih
    change 0 ≤ (cubic2Mul cubic2Eps (cubic2Pow cubic2Eps k)).1 ∧
      0 ≤ (cubic2Mul cubic2Eps (cubic2Pow cubic2Eps k)).2.1 ∧
      0 ≤ (cubic2Mul cubic2Eps (cubic2Pow cubic2Eps k)).2.2 ∧
      (3 : ℤ) ^ (k + 1) ≤ (cubic2Mul cubic2Eps (cubic2Pow cubic2Eps k)).1 +
        (cubic2Mul cubic2Eps (cubic2Pow cubic2Eps k)).2.1 +
        (cubic2Mul cubic2Eps (cubic2Pow cubic2Eps k)).2.2
    rw [heq]; dsimp [cubic2Eps, cubic2Mul]
    have hpow : (3 : ℤ) ^ (k + 1) = 3 * (3 : ℤ) ^ k := by ring
    refine ⟨by omega, by omega, by omega, by omega⟩

theorem cubic2Eps_height_explosion :
    (∀ n : ℕ, cubic2Norm (cubic2Pow cubic2Eps n) = 1 ∧
      (9 : ℤ) ^ n ≤ cubic2TrPos (cubic2Pow cubic2Eps n)) ∧
    (∀ B : ℤ, ∃ n : ℕ, B < cubic2TrPos (cubic2Pow cubic2Eps n)) := by
  have hnorm : ∀ n : ℕ, cubic2Norm (cubic2Pow cubic2Eps n) = 1 := by
    intro n; induction n with
    | zero => decide
    | succ k ih =>
      rw [cubic2Pow, cubic2Norm_mul, ih]
      decide
  have hgrow : ∀ n : ℕ, (9 : ℤ) ^ n ≤ cubic2TrPos (cubic2Pow cubic2Eps n) := by
    intro n
    have h3 := cubic2Eps_pow_coords_nonneg n
    rcases heq : cubic2Pow cubic2Eps n with ⟨a, b, c⟩
    rw [heq] at h3; dsimp at h3
    dsimp [cubic2TrPos]
    have hcs : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    have h9 : (9 : ℤ) ^ n = ((3 : ℤ) ^ n) ^ 2 := by
      rw [show (9 : ℤ) = 3 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    have hsq : ((3 : ℤ) ^ n) ^ 2 ≤ (a + b + c) ^ 2 := by
      have hp : (0 : ℤ) ≤ (3 : ℤ) ^ n := pow_nonneg (by norm_num) n
      nlinarith [h3.2.2.2]
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  refine ⟨fun n => ⟨hnorm n, hgrow n⟩, ?_⟩
  intro B
  have hexp : ∀ n : ℕ, (n : ℤ) < (9 : ℤ) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ k ih =>
      have hk : (1 : ℤ) ≤ (9 : ℤ) ^ k := one_le_pow₀ (by norm_num)
      have hpow : (9 : ℤ) ^ (k + 1) = 9 * (9 : ℤ) ^ k := by ring
      omega
  refine ⟨(Int.natAbs B + 1), ?_⟩
  have h1 := hgrow (Int.natAbs B + 1)
  have h2 := hexp (Int.natAbs B + 1)
  omega

-- --- Pure Cubic Ring `Cubic3 = ℤ[∛3]` (`β^3 = 3`) ---

def cubic3Zero : Cubic3 := (0, 0, 0)
def cubic3One : Cubic3 := (1, 0, 0)
def cubic3Cbrt3 : Cubic3 := (0, 1, 0)
def cubic3Cbrt9 : Cubic3 := (0, 0, 1)
def cubic3Pi2 : Cubic3 := (-1, 1, 0)
def cubic3Q4 : Cubic3 := (1, 1, 1)
def cubic3Eps : Cubic3 := (4, 3, 2)
def cubic3EpsInv : Cubic3 := (-2, 0, 1)

def cubic3Add (x y : Cubic3) : Cubic3 := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
def cubic3Neg (x : Cubic3) : Cubic3 := (-x.1, -x.2.1, -x.2.2)
def cubic3Sub (x y : Cubic3) : Cubic3 := (x.1 - y.1, x.2.1 - y.2.1, x.2.2 - y.2.2)
def cubic3Scale (k : ℤ) (x : Cubic3) : Cubic3 := (k * x.1, k * x.2.1, k * x.2.2)

def cubic3Mul (x y : Cubic3) : Cubic3 :=
  (x.1 * y.1 + 3 * (x.2.1 * y.2.2 + x.2.2 * y.2.1),
   x.1 * y.2.1 + x.2.1 * y.1 + 3 * x.2.2 * y.2.2,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1)

def cubic3Pow (x : Cubic3) : ℕ → Cubic3
  | 0 => cubic3One
  | k + 1 => cubic3Mul x (cubic3Pow x k)

def cubic3Dvd (d x : Cubic3) : Prop := ∃ q : Cubic3, cubic3Mul d q = x

def cubic3Norm (x : Cubic3) : ℤ :=
  x.1 ^ 3 + 3 * x.2.1 ^ 3 + 9 * x.2.2 ^ 3 - 9 * x.1 * x.2.1 * x.2.2

def cubic3TrPos (x : Cubic3) : ℤ :=
  x.1 ^ 2 + 2 * x.2.1 ^ 2 + 4 * x.2.2 ^ 2

theorem cubic3Add_zero (x : Cubic3) : cubic3Add x cubic3Zero = x := by
  rcases x with ⟨a, b, c⟩; dsimp [cubic3Add, cubic3Zero]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem cubic3Add_comm (x y : Cubic3) : cubic3Add x y = cubic3Add y x := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨u, v, w⟩; dsimp [cubic3Add]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem cubic3Mul_one (x : Cubic3) : cubic3Mul x cubic3One = x := by
  rcases x with ⟨a, b, c⟩; dsimp [cubic3Mul, cubic3One]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem cubic3One_mul (x : Cubic3) : cubic3Mul cubic3One x = x := by
  rcases x with ⟨a, b, c⟩; dsimp [cubic3Mul, cubic3One]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem cubic3Mul_comm (x y : Cubic3) : cubic3Mul x y = cubic3Mul y x := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨u, v, w⟩; dsimp [cubic3Mul]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem cubic3Mul_assoc (x y z : Cubic3) :
    cubic3Mul (cubic3Mul x y) z = cubic3Mul x (cubic3Mul y z) := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨u, v, w⟩; rcases z with ⟨p, q, r⟩
  dsimp [cubic3Mul]; exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem cubic3Mul_add (x y z : Cubic3) :
    cubic3Mul x (cubic3Add y z) = cubic3Add (cubic3Mul x y) (cubic3Mul x z) := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨u, v, w⟩; rcases z with ⟨p, q, r⟩
  dsimp [cubic3Mul, cubic3Add]; exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem cubic3Add_mul (x y z : Cubic3) :
    cubic3Mul (cubic3Add x y) z = cubic3Add (cubic3Mul x z) (cubic3Mul y z) := by
  rw [cubic3Mul_comm, cubic3Mul_add, cubic3Mul_comm z x, cubic3Mul_comm z y]

theorem cubic3Mul_sub (x y z : Cubic3) :
    cubic3Mul x (cubic3Sub y z) = cubic3Sub (cubic3Mul x y) (cubic3Mul x z) := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨u, v, w⟩; rcases z with ⟨p, q, r⟩
  dsimp [cubic3Mul, cubic3Sub]; exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

theorem cubic3Pow_succ' (x : Cubic3) (n : ℕ) :
    cubic3Pow x (n + 1) = cubic3Mul (cubic3Pow x n) x := by
  induction n with
  | zero => simp [cubic3Pow, cubic3Mul_one, cubic3One_mul]
  | succ k ih =>
    change cubic3Mul x (cubic3Pow x (k + 1)) = cubic3Mul (cubic3Mul x (cubic3Pow x k)) x
    rw [ih, cubic3Mul_assoc]

theorem cubic3Pow_add (x : Cubic3) (m n : ℕ) :
    cubic3Pow x (m + n) = cubic3Mul (cubic3Pow x m) (cubic3Pow x n) := by
  induction m with
  | zero => simp [cubic3Pow, cubic3One_mul]
  | succ k ih => simp [Nat.succ_add, cubic3Pow, ih, cubic3Mul_assoc]

theorem cubic3Norm_mul (x y : Cubic3) :
    cubic3Norm (cubic3Mul x y) = cubic3Norm x * cubic3Norm y := by
  rcases x with ⟨a, b, c⟩; rcases y with ⟨u, v, w⟩
  dsimp [cubic3Norm, cubic3Mul]; ring

theorem cubic3Norm_eq_zero_iff (x : Cubic3) : cubic3Norm x = 0 ↔ x = cubic3Zero := by
  constructor
  · suffices h : ∀ n : ℕ, ∀ y : Cubic3,
        y.1.natAbs + y.2.1.natAbs + y.2.2.natAbs = n →
        cubic3Norm y = 0 → y = cubic3Zero from fun hx => h _ x rfl hx
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro ⟨a, b, c⟩ hn hnorm
      dsimp [cubic3Norm] at hnorm
      by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0
      · rcases h0 with ⟨rfl, rfl, rfl⟩; rfl
      · have ha : a % 3 = 0 := dvd3_of_cube_eq_three_mul a (3 * a * b * c - b ^ 3 - 3 * c ^ 3)
          (by linarith)
        obtain ⟨a', ha'⟩ : ∃ a', a = 3 * a' := ⟨a / 3, by omega⟩
        subst ha'
        have hb : b % 3 = 0 := dvd3_of_cube_eq_three_mul b (3 * a' * b * c - 3 * a' ^ 3 - c ^ 3)
          (by have : 3 * (b ^ 3 - 3 * (3 * a' * b * c - 3 * a' ^ 3 - c ^ 3)) = 0 := by
                linear_combination hnorm
              linarith)
        obtain ⟨b', hb'⟩ : ∃ b', b = 3 * b' := ⟨b / 3, by omega⟩
        subst hb'
        have hc : c % 3 = 0 := dvd3_of_cube_eq_three_mul c (3 * a' * b' * c - a' ^ 3 - 3 * b' ^ 3)
          (by have : 9 * (c ^ 3 - 3 * (3 * a' * b' * c - a' ^ 3 - 3 * b' ^ 3)) = 0 := by
                linear_combination hnorm
              linarith)
        obtain ⟨c', hc'⟩ : ∃ c', c = 3 * c' := ⟨c / 3, by omega⟩
        subst hc'
        have hnorm' : cubic3Norm (a', b', c') = 0 := by
          dsimp [cubic3Norm]; linarith
        have hlt : a'.natAbs + b'.natAbs + c'.natAbs < n := by
          dsimp only at hn
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at hn
          have h3abs : (3 : ℤ).natAbs = 3 := by decide
          rw [h3abs] at hn
          have hpos : 0 < a'.natAbs + b'.natAbs + c'.natAbs := by
            by_contra hzero
            have hz0 : a' = 0 ∧ b' = 0 ∧ c' = 0 := by omega
            exact h0 ⟨by omega, by omega, by omega⟩
          omega
        have hy := ih _ hlt (a', b', c') rfl hnorm'
        change (a', b', c') = (0, 0, 0) at hy
        rcases Prod.mk.inj hy with ⟨ha0, hy2⟩
        rcases Prod.mk.inj hy2 with ⟨hb0, hc0⟩
        exact False.elim (h0 ⟨by omega, by omega, by omega⟩)
  · rintro rfl; decide

theorem cubic3Mul_left_cancel {a x y : Cubic3} (ha : a ≠ cubic3Zero)
    (h : cubic3Mul a x = cubic3Mul a y) : x = y := by
  have hsub : cubic3Mul a (cubic3Sub x y) = cubic3Zero := by
    rw [cubic3Mul_sub, h]; rcases cubic3Mul a y with ⟨u, v, w⟩
    dsimp [cubic3Sub, cubic3Zero]; exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have hnorm : cubic3Norm a * cubic3Norm (cubic3Sub x y) = 0 := by
    rw [← cubic3Norm_mul, hsub]; decide
  have hna : cubic3Norm a ≠ 0 := fun hz => ha ((cubic3Norm_eq_zero_iff a).mp hz)
  have hnz : cubic3Norm (cubic3Sub x y) = 0 := (mul_eq_zero.mp hnorm).resolve_left hna
  have hz := (cubic3Norm_eq_zero_iff _).mp hnz
  rcases x with ⟨x0, x1, x2⟩; rcases y with ⟨y0, y1, y2⟩
  change (x0 - y0, x1 - y1, x2 - y2) = (0, 0, 0) at hz
  rcases Prod.mk.inj hz with ⟨h0, hz2⟩
  rcases Prod.mk.inj hz2 with ⟨h1, h2⟩
  simp only [Prod.mk.injEq]
  exact ⟨by omega, by omega, by omega⟩

theorem cubic3TrPos_nonneg (x : Cubic3) : 0 ≤ cubic3TrPos x := by
  dsimp [cubic3TrPos]; positivity

theorem cubic3TrPos_eq_zero_iff (x : Cubic3) : cubic3TrPos x = 0 ↔ x = cubic3Zero := by
  constructor
  · intro h
    rcases x with ⟨a, b, c⟩; dsimp [cubic3TrPos, cubic3Zero] at h ⊢
    have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    have hc : c = 0 := by nlinarith
    subst ha; subst hb; subst hc; rfl
  · rintro rfl; decide

theorem cubic3TrPos_coord_bounds (x : Cubic3) (B : ℤ) (h : cubic3TrPos x ≤ B) :
    x.1 ^ 2 ≤ B ∧ 2 * x.2.1 ^ 2 ≤ B ∧ 4 * x.2.2 ^ 2 ≤ B := by
  dsimp [cubic3TrPos] at h
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem cubic3_fundamental_unit :
    cubic3Mul cubic3EpsInv cubic3Eps = cubic3One ∧
    cubic3Mul cubic3Eps cubic3EpsInv = cubic3One ∧
    cubic3Norm cubic3Eps = 1 ∧
    cubic3Norm cubic3EpsInv = 1 := by
  decide

private theorem cubic3Eps_pow_coords_nonneg : ∀ n : ℕ,
    let u := cubic3Pow cubic3Eps n
    0 ≤ u.1 ∧ 0 ≤ u.2.1 ∧ 0 ≤ u.2.2 ∧ (9 : ℤ) ^ n ≤ u.1 + u.2.1 + u.2.2
  | 0 => by simp [cubic3Pow, cubic3One]
  | k + 1 => by
    have ih := cubic3Eps_pow_coords_nonneg k
    rcases heq : cubic3Pow cubic3Eps k with ⟨a, b, c⟩
    rw [heq] at ih; dsimp at ih
    change 0 ≤ (cubic3Mul cubic3Eps (cubic3Pow cubic3Eps k)).1 ∧
      0 ≤ (cubic3Mul cubic3Eps (cubic3Pow cubic3Eps k)).2.1 ∧
      0 ≤ (cubic3Mul cubic3Eps (cubic3Pow cubic3Eps k)).2.2 ∧
      (9 : ℤ) ^ (k + 1) ≤ (cubic3Mul cubic3Eps (cubic3Pow cubic3Eps k)).1 +
        (cubic3Mul cubic3Eps (cubic3Pow cubic3Eps k)).2.1 +
        (cubic3Mul cubic3Eps (cubic3Pow cubic3Eps k)).2.2
    rw [heq]; dsimp [cubic3Eps, cubic3Mul]
    have hpow : (9 : ℤ) ^ (k + 1) = 9 * (9 : ℤ) ^ k := by ring
    refine ⟨by omega, by omega, by omega, by omega⟩

theorem cubic3Eps_height_explosion :
    (∀ n : ℕ, cubic3Norm (cubic3Pow cubic3Eps n) = 1 ∧
      (27 : ℤ) ^ n ≤ cubic3TrPos (cubic3Pow cubic3Eps n)) ∧
    (∀ B : ℤ, ∃ n : ℕ, B < cubic3TrPos (cubic3Pow cubic3Eps n)) := by
  have hnorm : ∀ n : ℕ, cubic3Norm (cubic3Pow cubic3Eps n) = 1 := by
    intro n; induction n with
    | zero => decide
    | succ k ih =>
      rw [cubic3Pow, cubic3Norm_mul, ih]
      decide
  have hgrow : ∀ n : ℕ, (27 : ℤ) ^ n ≤ cubic3TrPos (cubic3Pow cubic3Eps n) := by
    intro n
    cases n with
    | zero => decide
    | succ k =>
      have h9 := cubic3Eps_pow_coords_nonneg (k + 1)
      rcases heq : cubic3Pow cubic3Eps (k + 1) with ⟨a, b, c⟩
      rw [heq] at h9; dsimp at h9
      dsimp [cubic3TrPos]
      have hcs : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + 2 * b ^ 2 + 4 * c ^ 2) := by
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      have h81 : ((9 : ℤ) ^ (k + 1)) ^ 2 ≤ (a + b + c) ^ 2 := by
        have hp : (0 : ℤ) ≤ (9 : ℤ) ^ (k + 1) := pow_nonneg (by norm_num) _
        nlinarith [h9.2.2.2]
      have h27 : 3 * (27 : ℤ) ^ (k + 1) ≤ ((9 : ℤ) ^ (k + 1)) ^ 2 := by
        have hp1 : (1 : ℤ) ≤ (3 : ℤ) ^ k := one_le_pow₀ (by norm_num)
        have h3 : (3 : ℤ) ≤ (3 : ℤ) ^ (k + 1) := by
          have hpow : (3 : ℤ) ^ (k + 1) = 3 * (3 : ℤ) ^ k := by ring
          linarith
        have h81p : ((9 : ℤ) ^ (k + 1)) ^ 2 =
            (3 : ℤ) ^ (k + 1) * (27 : ℤ) ^ (k + 1) := by
          rw [show (9 : ℤ) = 3 ^ 2 by norm_num, show (27 : ℤ) = 3 ^ 3 by norm_num]
          simp only [← pow_mul, ← pow_add]
          congr 1; ring
        have hp2 : (0 : ℤ) ≤ (27 : ℤ) ^ (k + 1) := pow_nonneg (by norm_num) _
        have hmul : 3 * (27 : ℤ) ^ (k + 1) ≤ (3 : ℤ) ^ (k + 1) * (27 : ℤ) ^ (k + 1) := by
          nlinarith
        linarith
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  refine ⟨fun n => ⟨hnorm n, hgrow n⟩, ?_⟩
  intro B
  have hexp : ∀ n : ℕ, (n : ℤ) < (27 : ℤ) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ k ih =>
      have hk : (1 : ℤ) ≤ (27 : ℤ) ^ k := one_le_pow₀ (by norm_num)
      have hpow : (27 : ℤ) ^ (k + 1) = 27 * (27 : ℤ) ^ k := by ring
      omega
  refine ⟨(Int.natAbs B + 1), ?_⟩
  have h1 := hgrow (Int.natAbs B + 1)
  have h2 := hexp (Int.natAbs B + 1)
  omega

-- --- Real & Complex Conjugate Embeddings (`(r_1, r_2) = (1, 1)`, Non-Galois `S_3`) ---

noncomputable def cubic2Sigma1 (α : ℝ) (x : Cubic2) : ℝ :=
  (x.1 : ℝ) + (x.2.1 : ℝ) * α + (x.2.2 : ℝ) * α ^ 2

noncomputable def cubic2Sigma2Sq (α : ℝ) (x : Cubic2) : ℝ :=
  ((x.1 : ℝ) - ((x.2.1 : ℝ) * α + (x.2.2 : ℝ) * α ^ 2) / 2) ^ 2 +
    3 / 4 * ((x.2.1 : ℝ) * α - (x.2.2 : ℝ) * α ^ 2) ^ 2

noncomputable def cubic3Sigma1 (β : ℝ) (x : Cubic3) : ℝ :=
  (x.1 : ℝ) + (x.2.1 : ℝ) * β + (x.2.2 : ℝ) * β ^ 2

noncomputable def cubic3Sigma2Sq (β : ℝ) (x : Cubic3) : ℝ :=
  ((x.1 : ℝ) - ((x.2.1 : ℝ) * β + (x.2.2 : ℝ) * β ^ 2) / 2) ^ 2 +
    3 / 4 * ((x.2.1 : ℝ) * β - (x.2.2 : ℝ) * β ^ 2) ^ 2

theorem real_cbrt2_bounds {α : ℝ} (hα : α ^ 3 = 2) : 1 < α ∧ α < 2 := by
  have h1 : (α - 1) * ((α + 1 / 2) ^ 2 + 3 / 4) = 1 := by linear_combination hα
  have h2 : (2 - α) * ((α + 1) ^ 2 + 3) = 6 := by linear_combination -hα
  have hp1 : 0 < (α + 1 / 2) ^ 2 + 3 / 4 := by positivity
  have hp2 : 0 < (α + 1) ^ 2 + 3 := by positivity
  constructor <;> nlinarith

theorem real_cbrt3_bounds {β : ℝ} (hβ : β ^ 3 = 3) :
    (4 : ℝ) / 3 < β ∧ β < 3 / 2 ∧ 0 < β - 1 ∧ β - 1 < 1 / 2 := by
  have h1 : (β - 4 / 3) * ((β + 2 / 3) ^ 2 + 4 / 3) = 17 / 27 := by linear_combination hβ
  have h2 : (3 / 2 - β) * ((β + 3 / 4) ^ 2 + 27 / 16) = 3 / 8 := by linear_combination -hβ
  have hp1 : 0 < (β + 2 / 3) ^ 2 + 4 / 3 := by positivity
  have hp2 : 0 < (β + 3 / 4) ^ 2 + 27 / 16 := by positivity
  have hl : (4 : ℝ) / 3 < β := by nlinarith
  have hu : β < 3 / 2 := by nlinarith
  exact ⟨hl, hu, by linarith, by linarith⟩

theorem real_cbrt2_and_cbrt3_exist :
    ∃ α β : ℝ, α ^ 3 = 2 ∧ β ^ 3 = 3 ∧
      1 < α ∧ α < 2 ∧ (4 : ℝ) / 3 < β ∧ β < 3 / 2 ∧ 0 < β - 1 ∧ β - 1 < 1 / 2 := by
  have hc : ContinuousOn (fun t : ℝ => t ^ 3) (Set.Icc 1 2) := (continuous_pow 3).continuousOn
  have hm2 : (2 : ℝ) ∈ Set.Icc ((1 : ℝ) ^ 3) ((2 : ℝ) ^ 3) := by norm_num
  have hm3 : (3 : ℝ) ∈ Set.Icc ((1 : ℝ) ^ 3) ((2 : ℝ) ^ 3) := by norm_num
  obtain ⟨α, _, hα⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc hm2
  obtain ⟨β, _, hβ⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc hm3
  obtain ⟨ha1, ha2⟩ := real_cbrt2_bounds hα
  obtain ⟨hb1, hb2, hb3, hb4⟩ := real_cbrt3_bounds hβ
  exact ⟨α, β, hα, hβ, ha1, ha2, hb1, hb2, hb3, hb4⟩

theorem cubic2Sigma_mul {α : ℝ} (hα : α ^ 3 = 2) (x y : Cubic2) :
    cubic2Sigma1 α (cubic2Mul x y) = cubic2Sigma1 α x * cubic2Sigma1 α y ∧
    cubic2Sigma2Sq α (cubic2Mul x y) = cubic2Sigma2Sq α x * cubic2Sigma2Sq α y := by
  rcases x with ⟨xa, xb, xc⟩; rcases y with ⟨yu, yv, yw⟩
  dsimp [cubic2Sigma1, cubic2Sigma2Sq, cubic2Mul]
  push_cast
  let a : ℝ := xa; let b : ℝ := xb; let c : ℝ := xc
  let u : ℝ := yu; let v : ℝ := yv; let w : ℝ := yw
  change (a * u + 2 * (b * w + c * v) + (a * v + b * u + 2 * c * w) * α +
      (a * w + b * v + c * u) * α ^ 2 =
      (a + b * α + c * α ^ 2) * (u + v * α + w * α ^ 2)) ∧
    (((a * u + 2 * (b * w + c * v) -
        ((a * v + b * u + 2 * c * w) * α + (a * w + b * v + c * u) * α ^ 2) / 2) ^ 2 +
      3 / 4 * ((a * v + b * u + 2 * c * w) * α - (a * w + b * v + c * u) * α ^ 2) ^ 2) =
      ((a - (b * α + c * α ^ 2) / 2) ^ 2 + 3 / 4 * (b * α - c * α ^ 2) ^ 2) *
      ((u - (v * α + w * α ^ 2) / 2) ^ 2 + 3 / 4 * (v * α - w * α ^ 2) ^ 2))
  constructor
  · linear_combination (-b * w - c * v - c * w * α) * hα
  · linear_combination
      (-2 * a * b * u * w + a * b * v * w * α + a * b * w ^ 2 * α ^ 2 -
        2 * a * c * u * v + a * c * u * w * α + a * c * v ^ 2 * α -
        a * c * v * w * α ^ 2 + a * c * w ^ 2 * α ^ 3 + b ^ 2 * u * w * α +
        b ^ 2 * v * w * α ^ 2 - b ^ 2 * w ^ 2 * 2 - b ^ 2 * w ^ 2 * α ^ 3 +
        b * c * u * v * α - b * c * u * w * α ^ 2 + b * c * v ^ 2 * α ^ 2 -
        2 * b * c * v * w * 2 - b * c * v * w * α ^ 3 + b * c * w ^ 2 * 2 * α +
        b * c * w ^ 2 * α ^ 4 + c ^ 2 * u * v * α ^ 2 + c ^ 2 * u * w * α ^ 3 -
        c ^ 2 * v ^ 2 * 2 - c ^ 2 * v ^ 2 * α ^ 3 + c ^ 2 * v * w * 2 * α +
        c ^ 2 * v * w * α ^ 4 - c ^ 2 * w ^ 2 * 2 * α ^ 2 - c ^ 2 * w ^ 2 * α ^ 5) * hα

theorem cubic3Sigma_mul {β : ℝ} (hβ : β ^ 3 = 3) (x y : Cubic3) :
    cubic3Sigma1 β (cubic3Mul x y) = cubic3Sigma1 β x * cubic3Sigma1 β y ∧
    cubic3Sigma2Sq β (cubic3Mul x y) = cubic3Sigma2Sq β x * cubic3Sigma2Sq β y := by
  rcases x with ⟨xa, xb, xc⟩; rcases y with ⟨yu, yv, yw⟩
  dsimp [cubic3Sigma1, cubic3Sigma2Sq, cubic3Mul]
  push_cast
  let a : ℝ := xa; let b : ℝ := xb; let c : ℝ := xc
  let u : ℝ := yu; let v : ℝ := yv; let w : ℝ := yw
  change (a * u + 3 * (b * w + c * v) + (a * v + b * u + 3 * c * w) * β +
      (a * w + b * v + c * u) * β ^ 2 =
      (a + b * β + c * β ^ 2) * (u + v * β + w * β ^ 2)) ∧
    (((a * u + 3 * (b * w + c * v) -
        ((a * v + b * u + 3 * c * w) * β + (a * w + b * v + c * u) * β ^ 2) / 2) ^ 2 +
      3 / 4 * ((a * v + b * u + 3 * c * w) * β - (a * w + b * v + c * u) * β ^ 2) ^ 2) =
      ((a - (b * β + c * β ^ 2) / 2) ^ 2 + 3 / 4 * (b * β - c * β ^ 2) ^ 2) *
      ((u - (v * β + w * β ^ 2) / 2) ^ 2 + 3 / 4 * (v * β - w * β ^ 2) ^ 2))
  constructor
  · linear_combination (-b * w - c * v - c * w * β) * hβ
  · linear_combination
      (-2 * a * b * u * w + a * b * v * w * β + a * b * w ^ 2 * β ^ 2 -
        2 * a * c * u * v + a * c * u * w * β + a * c * v ^ 2 * β -
        a * c * v * w * β ^ 2 + a * c * w ^ 2 * β ^ 3 + b ^ 2 * u * w * β +
        b ^ 2 * v * w * β ^ 2 - b ^ 2 * w ^ 2 * 3 - b ^ 2 * w ^ 2 * β ^ 3 +
        b * c * u * v * β - b * c * u * w * β ^ 2 + b * c * v ^ 2 * β ^ 2 -
        2 * b * c * v * w * 3 - b * c * v * w * β ^ 3 + b * c * w ^ 2 * 3 * β +
        b * c * w ^ 2 * β ^ 4 + c ^ 2 * u * v * β ^ 2 + c ^ 2 * u * w * β ^ 3 -
        c ^ 2 * v ^ 2 * 3 - c ^ 2 * v ^ 2 * β ^ 3 + c ^ 2 * v * w * 3 * β +
        c ^ 2 * v * w * β ^ 4 - c ^ 2 * w ^ 2 * 3 * β ^ 2 - c ^ 2 * w ^ 2 * β ^ 5) * hβ

theorem cubic2Sigma_pow {α : ℝ} (hα : α ^ 3 = 2) (x : Cubic2) (n : ℕ) :
    cubic2Sigma1 α (cubic2Pow x n) = (cubic2Sigma1 α x) ^ n ∧
    cubic2Sigma2Sq α (cubic2Pow x n) = (cubic2Sigma2Sq α x) ^ n := by
  induction n with
  | zero =>
    dsimp [cubic2Pow, cubic2One, cubic2Sigma1, cubic2Sigma2Sq]
    norm_num
  | succ k ih =>
    have hm := cubic2Sigma_mul hα x (cubic2Pow x k)
    change cubic2Sigma1 α (cubic2Mul x (cubic2Pow x k)) = _ ∧
      cubic2Sigma2Sq α (cubic2Mul x (cubic2Pow x k)) = _
    rw [hm.1, hm.2, ih.1, ih.2]
    exact ⟨by ring, by ring⟩

theorem cubic3Sigma_pow {β : ℝ} (hβ : β ^ 3 = 3) (x : Cubic3) (n : ℕ) :
    cubic3Sigma1 β (cubic3Pow x n) = (cubic3Sigma1 β x) ^ n ∧
    cubic3Sigma2Sq β (cubic3Pow x n) = (cubic3Sigma2Sq β x) ^ n := by
  induction n with
  | zero =>
    dsimp [cubic3Pow, cubic3One, cubic3Sigma1, cubic3Sigma2Sq]
    norm_num
  | succ k ih =>
    have hm := cubic3Sigma_mul hβ x (cubic3Pow x k)
    change cubic3Sigma1 β (cubic3Mul x (cubic3Pow x k)) = _ ∧
      cubic3Sigma2Sq β (cubic3Mul x (cubic3Pow x k)) = _
    rw [hm.1, hm.2, ih.1, ih.2]
    exact ⟨by ring, by ring⟩

theorem cubic2Norm_eq_sigma_prod {α : ℝ} (hα : α ^ 3 = 2) (x : Cubic2) :
    (cubic2Norm x : ℝ) = cubic2Sigma1 α x * cubic2Sigma2Sq α x := by
  rcases x with ⟨xa, xb, xc⟩
  dsimp [cubic2Norm, cubic2Sigma1, cubic2Sigma2Sq]
  push_cast
  let a : ℝ := xa; let b : ℝ := xb; let c : ℝ := xc
  change a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c =
    (a + b * α + c * α ^ 2) *
      ((a - (b * α + c * α ^ 2) / 2) ^ 2 + 3 / 4 * (b * α - c * α ^ 2) ^ 2)
  linear_combination (3 * a * b * c - b ^ 3 - 2 * c ^ 3 - c ^ 3 * α ^ 3) * hα

theorem cubic3Norm_eq_sigma_prod {β : ℝ} (hβ : β ^ 3 = 3) (x : Cubic3) :
    (cubic3Norm x : ℝ) = cubic3Sigma1 β x * cubic3Sigma2Sq β x := by
  rcases x with ⟨xa, xb, xc⟩
  dsimp [cubic3Norm, cubic3Sigma1, cubic3Sigma2Sq]
  push_cast
  let a : ℝ := xa; let b : ℝ := xb; let c : ℝ := xc
  change a ^ 3 + 3 * b ^ 3 + 9 * c ^ 3 - 9 * a * b * c =
    (a + b * β + c * β ^ 2) *
      ((a - (b * β + c * β ^ 2) / 2) ^ 2 + 3 / 4 * (b * β - c * β ^ 2) ^ 2)
  linear_combination (3 * a * b * c - b ^ 3 - 3 * c ^ 3 - c ^ 3 * β ^ 3) * hβ

theorem cubic2Sigma_le_trPos {α : ℝ} (hα : α ^ 3 = 2) (x : Cubic2) :
    cubic2Sigma1 α x ^ 2 ≤ 4 * (cubic2TrPos x : ℝ) ∧
    2 * cubic2Sigma2Sq α x ≤ 4 * (cubic2TrPos x : ℝ) := by
  obtain ⟨ha1, ha2⟩ := real_cbrt2_bounds hα
  rcases x with ⟨xa, xb, xc⟩
  dsimp [cubic2Sigma1, cubic2Sigma2Sq, cubic2TrPos]
  push_cast
  have hid : (xa + xb * α + xc * α ^ 2) ^ 2 +
      2 * ((xa - (xb * α + xc * α ^ 2) / 2) ^ 2 + 3 / 4 * (xb * α - xc * α ^ 2) ^ 2) =
      3 * ((xa : ℝ) ^ 2 + α ^ 2 * (xb : ℝ) ^ 2 + α ^ 4 * (xc : ℝ) ^ 2) := by
    ring
  have ha2_lt : α ^ 2 < 4 := by nlinarith
  have ha4_lt : α ^ 4 < 16 := by nlinarith
  have hsum : 3 * ((xa : ℝ) ^ 2 + α ^ 2 * (xb : ℝ) ^ 2 + α ^ 4 * (xc : ℝ) ^ 2) ≤
      4 * (5 * (xa : ℝ) ^ 2 + 8 * (xb : ℝ) ^ 2 + 13 * (xc : ℝ) ^ 2) := by
    nlinarith [sq_nonneg (xa : ℝ), sq_nonneg (xb : ℝ), sq_nonneg (xc : ℝ)]
  have hsq1 : 0 ≤ (xa + xb * α + xc * α ^ 2) ^ 2 := by positivity
  have hsq2 : 0 ≤ ((xa - (xb * α + xc * α ^ 2) / 2) ^ 2 + 3 / 4 * (xb * α - xc * α ^ 2) ^ 2) := by
    positivity
  exact ⟨by linarith, by linarith⟩

theorem cubic3Sigma_le_trPos {β : ℝ} (hβ : β ^ 3 = 3) (x : Cubic3) :
    2 * cubic3Sigma1 β x ^ 2 ≤ 9 * (cubic3TrPos x : ℝ) ∧
    4 * cubic3Sigma2Sq β x ≤ 9 * (cubic3TrPos x : ℝ) := by
  obtain ⟨_, hb2, _, _⟩ := real_cbrt3_bounds hβ
  rcases x with ⟨xa, xb, xc⟩
  dsimp [cubic3Sigma1, cubic3Sigma2Sq, cubic3TrPos]
  push_cast
  have hid : (xa + xb * β + xc * β ^ 2) ^ 2 +
      2 * ((xa - (xb * β + xc * β ^ 2) / 2) ^ 2 + 3 / 4 * (xb * β - xc * β ^ 2) ^ 2) =
      3 * ((xa : ℝ) ^ 2 + β ^ 2 * (xb : ℝ) ^ 2 + β ^ 4 * (xc : ℝ) ^ 2) := by
    ring
  have hb2_lt : β ^ 2 < 9 / 4 := by nlinarith
  have hb4_lt : β ^ 4 < 81 / 16 := by nlinarith
  have hsum : 6 * ((xa : ℝ) ^ 2 + β ^ 2 * (xb : ℝ) ^ 2 + β ^ 4 * (xc : ℝ) ^ 2) ≤
      9 * ((xa : ℝ) ^ 2 + 2 * (xb : ℝ) ^ 2 + 4 * (xc : ℝ) ^ 2) := by
    nlinarith [sq_nonneg (xa : ℝ), sq_nonneg (xb : ℝ), sq_nonneg (xc : ℝ)]
  have hsq1 : 0 ≤ (xa + xb * β + xc * β ^ 2) ^ 2 := by positivity
  have hsq2 : 0 ≤ ((xa - (xb * β + xc * β ^ 2) / 2) ^ 2 + 3 / 4 * (xb * β - xc * β ^ 2) ^ 2) := by
    positivity
  exact ⟨by linarith, by linarith⟩

theorem cubic2EpsInv_height_explosion :
    (∀ n : ℕ, cubic2Norm (cubic2Pow cubic2EpsInv n) = 1) ∧
    (∀ B : ℤ, ∃ n : ℕ, B < cubic2TrPos (cubic2Pow cubic2EpsInv n)) := by
  have hnorm : ∀ n : ℕ, cubic2Norm (cubic2Pow cubic2EpsInv n) = 1 := by
    intro n; induction n with
    | zero => decide
    | succ k ih => rw [cubic2Pow, cubic2Norm_mul, ih]; decide
  refine ⟨hnorm, ?_⟩
  intro B
  obtain ⟨α, _, hα, _, ha1, _, _, _, _, _⟩ := real_cbrt2_and_cbrt3_exist
  have hs2 : 3 < cubic2Sigma2Sq α cubic2EpsInv := by
    dsimp [cubic2Sigma2Sq, cubic2EpsInv]
    push_cast
    have hid : ((-1 : ℝ) - (1 * α + 0 * α ^ 2) / 2) ^ 2 +
        3 / 4 * (1 * α - 0 * α ^ 2) ^ 2 = 1 + α + α ^ 2 := by ring
    nlinarith
  have hexp : ∀ n : ℕ, (n : ℝ) < (3 : ℝ) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ k ih =>
      have hk : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hpow : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by ring
      push_cast; linarith
  refine ⟨2 * Int.natAbs B + 2, ?_⟩
  have hp := (cubic2Sigma_pow hα cubic2EpsInv (2 * Int.natAbs B + 2)).2
  have hpow : (3 : ℝ) ^ (2 * Int.natAbs B + 2) <
      (cubic2Sigma2Sq α cubic2EpsInv) ^ (2 * Int.natAbs B + 2) :=
    pow_lt_pow_left₀ hs2 (by positivity) (by omega)
  rw [← hp] at hpow
  have htr := (cubic2Sigma_le_trPos hα (cubic2Pow cubic2EpsInv (2 * Int.natAbs B + 2))).2
  have hnat : ((2 * Int.natAbs B + 2 : ℕ) : ℝ) < (3 : ℝ) ^ (2 * Int.natAbs B + 2) := hexp _
  have hB : (B : ℝ) < (cubic2TrPos (cubic2Pow cubic2EpsInv (2 * Int.natAbs B + 2)) : ℝ) := by
    have hle : (B : ℝ) ≤ (B.natAbs : ℝ) := by
      rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
    push_cast at hnat
    linarith
  exact_mod_cast hB

theorem cubic3EpsInv_height_explosion :
    (∀ n : ℕ, cubic3Norm (cubic3Pow cubic3EpsInv n) = 1) ∧
    (∀ B : ℤ, ∃ n : ℕ, B < cubic3TrPos (cubic3Pow cubic3EpsInv n)) := by
  have hnorm : ∀ n : ℕ, cubic3Norm (cubic3Pow cubic3EpsInv n) = 1 := by
    intro n; induction n with
    | zero => decide
    | succ k ih => rw [cubic3Pow, cubic3Norm_mul, ih]; decide
  refine ⟨hnorm, ?_⟩
  intro B
  obtain ⟨_, β, _, hβ, _, _, hb1, _, _, _⟩ := real_cbrt2_and_cbrt3_exist
  have hs2 : 10 < cubic3Sigma2Sq β cubic3EpsInv := by
    dsimp [cubic3Sigma2Sq, cubic3EpsInv]
    push_cast
    have hid : ((-2 : ℝ) - (0 * β + 1 * β ^ 2) / 2) ^ 2 +
        3 / 4 * (0 * β - 1 * β ^ 2) ^ 2 = 4 + 2 * β ^ 2 + β ^ 4 := by ring
    nlinarith [sq_nonneg (β ^ 2 - 16 / 9)]
  have hexp : ∀ n : ℕ, (n : ℝ) < (10 : ℝ) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ k ih =>
      have hk : (1 : ℝ) ≤ (10 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hpow : (10 : ℝ) ^ (k + 1) = 10 * (10 : ℝ) ^ k := by ring
      push_cast; linarith
  refine ⟨3 * Int.natAbs B + 3, ?_⟩
  have hp := (cubic3Sigma_pow hβ cubic3EpsInv (3 * Int.natAbs B + 3)).2
  have hpow : (10 : ℝ) ^ (3 * Int.natAbs B + 3) <
      (cubic3Sigma2Sq β cubic3EpsInv) ^ (3 * Int.natAbs B + 3) :=
    pow_lt_pow_left₀ hs2 (by positivity) (by omega)
  rw [← hp] at hpow
  have htr := (cubic3Sigma_le_trPos hβ (cubic3Pow cubic3EpsInv (3 * Int.natAbs B + 3))).2
  have hnat : ((3 * Int.natAbs B + 3 : ℕ) : ℝ) < (10 : ℝ) ^ (3 * Int.natAbs B + 3) := hexp _
  have hB : (B : ℝ) < (cubic3TrPos (cubic3Pow cubic3EpsInv (3 * Int.natAbs B + 3)) : ℝ) := by
    have hle : (B : ℝ) ≤ (B.natAbs : ℝ) := by
      rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
    have hnn : (0 : ℝ) ≤ (B.natAbs : ℝ) := Nat.cast_nonneg _
    push_cast at hnat
    linarith
  exact_mod_cast hB

theorem cubic2_non_galois_over_Z :
    (∀ y : Cubic2, cubic2Pow y 3 = (2, 0, 0) → y = cubic2Cbrt2) ∧
    (∀ α : ℝ, α ^ 3 = 2 → cubic2Sigma2Sq α cubic2Eps < 1 ∧ 1 < cubic2Sigma1 α cubic2Eps) := by
  constructor
  · intro y hy
    obtain ⟨α, _, hα, _, _, _, _, _, _, _⟩ := real_cbrt2_and_cbrt3_exist
    have hp := (cubic2Sigma_pow hα y 3).1
    rw [hy] at hp
    have h2 : cubic2Sigma1 α (2, 0, 0) = α ^ 3 := by
      dsimp [cubic2Sigma1]; norm_num [hα]
    rw [h2] at hp
    have hdiff : cubic2Sigma1 α y = α := by
      have hfac : (cubic2Sigma1 α y - α) *
          ((cubic2Sigma1 α y + α / 2) ^ 2 + 3 / 4 * α ^ 2) = 0 := by
        linear_combination -hp
      have ha_ne : α ≠ 0 := fun hz => by subst hz; norm_num at hα
      have hpos : 0 < (cubic2Sigma1 α y + α / 2) ^ 2 + 3 / 4 * α ^ 2 := by
        positivity
      have hlin : cubic2Sigma1 α y - α = 0 :=
        (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)
      linarith
    have hsub0 : cubic2Sigma1 α (cubic2Sub y cubic2Cbrt2) = 0 := by
      rcases y with ⟨a, b, c⟩
      dsimp [cubic2Sub, cubic2Cbrt2, cubic2Sigma1] at hdiff ⊢
      push_cast; linarith
    have hnorm0 : (cubic2Norm (cubic2Sub y cubic2Cbrt2) : ℝ) = 0 := by
      rw [cubic2Norm_eq_sigma_prod hα, hsub0, zero_mul]
    have hn0 : cubic2Norm (cubic2Sub y cubic2Cbrt2) = 0 := by exact_mod_cast hnorm0
    have hz := (cubic2Norm_eq_zero_iff _).mp hn0
    rcases y with ⟨a, b, c⟩
    change (a - 0, b - 1, c - 0) = (0, 0, 0) at hz
    rcases Prod.mk.inj hz with ⟨h1, hz2⟩
    rcases Prod.mk.inj hz2 with ⟨h2, h3⟩
    dsimp [cubic2Cbrt2]
    simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩
  · intro α hα
    obtain ⟨ha1, _⟩ := real_cbrt2_bounds hα
    have hprod : cubic2Sigma1 α cubic2Eps * cubic2Sigma2Sq α cubic2Eps = 1 := by
      rw [← cubic2Norm_eq_sigma_prod hα cubic2Eps]
      norm_num [cubic2Norm, cubic2Eps]
    have hs1 : 3 < cubic2Sigma1 α cubic2Eps := by
      dsimp [cubic2Sigma1, cubic2Eps]; push_cast; nlinarith
    have hs2_nn : 0 ≤ cubic2Sigma2Sq α cubic2Eps := by
      dsimp [cubic2Sigma2Sq, cubic2Eps]; positivity
    exact ⟨by nlinarith, by linarith⟩

theorem cubic3_non_galois_over_Z :
    (∀ y : Cubic3, cubic3Pow y 3 = (3, 0, 0) → y = cubic3Cbrt3) ∧
    (∀ β : ℝ, β ^ 3 = 3 → cubic3Sigma2Sq β cubic3Eps < 1 ∧ 1 < cubic3Sigma1 β cubic3Eps) := by
  constructor
  · intro y hy
    obtain ⟨_, β, _, hβ, _, _, _, _, _, _⟩ := real_cbrt2_and_cbrt3_exist
    have hp := (cubic3Sigma_pow hβ y 3).1
    rw [hy] at hp
    have h3 : cubic3Sigma1 β (3, 0, 0) = β ^ 3 := by
      dsimp [cubic3Sigma1]; norm_num [hβ]
    rw [h3] at hp
    have hdiff : cubic3Sigma1 β y = β := by
      have hfac : (cubic3Sigma1 β y - β) *
          ((cubic3Sigma1 β y + β / 2) ^ 2 + 3 / 4 * β ^ 2) = 0 := by
        linear_combination -hp
      have hb_ne : β ≠ 0 := fun hz => by subst hz; norm_num at hβ
      have hpos : 0 < (cubic3Sigma1 β y + β / 2) ^ 2 + 3 / 4 * β ^ 2 := by
        positivity
      have hlin : cubic3Sigma1 β y - β = 0 :=
        (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hpos)
      linarith
    have hsub0 : cubic3Sigma1 β (cubic3Sub y cubic3Cbrt3) = 0 := by
      rcases y with ⟨a, b, c⟩
      dsimp [cubic3Sub, cubic3Cbrt3, cubic3Sigma1] at hdiff ⊢
      push_cast; linarith
    have hnorm0 : (cubic3Norm (cubic3Sub y cubic3Cbrt3) : ℝ) = 0 := by
      rw [cubic3Norm_eq_sigma_prod hβ, hsub0, zero_mul]
    have hn0 : cubic3Norm (cubic3Sub y cubic3Cbrt3) = 0 := by exact_mod_cast hnorm0
    have hz := (cubic3Norm_eq_zero_iff _).mp hn0
    rcases y with ⟨a, b, c⟩
    change (a - 0, b - 1, c - 0) = (0, 0, 0) at hz
    rcases Prod.mk.inj hz with ⟨h1, hz2⟩
    rcases Prod.mk.inj hz2 with ⟨h2, h3⟩
    dsimp [cubic3Cbrt3]
    simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩
  · intro β hβ
    obtain ⟨hb1, _, _, _⟩ := real_cbrt3_bounds hβ
    have hprod : cubic3Sigma1 β cubic3Eps * cubic3Sigma2Sq β cubic3Eps = 1 := by
      rw [← cubic3Norm_eq_sigma_prod hβ cubic3Eps]
      norm_num [cubic3Norm, cubic3Eps]
    have hs1 : 10 < cubic3Sigma1 β cubic3Eps := by
      dsimp [cubic3Sigma1, cubic3Eps]; push_cast; nlinarith
    have hs2_nn : 0 ≤ cubic3Sigma2Sq β cubic3Eps := by
      dsimp [cubic3Sigma2Sq, cubic3Eps]; positivity
    exact ⟨by nlinarith, by linarith⟩

end PureCubicRingsAndUnits

-- ============================================================================
-- §2. TOTAL RAMIFICATION VS SPLITTING & CONTRACTIVE-CONJUGATE CRITERION
-- ============================================================================

section RamificationSplittingAndConjugateBounds

theorem cubic2_two_total_ramification :
    cubic2Pow cubic2Cbrt2 3 = (2, 0, 0) ∧
    cubic2Norm cubic2Cbrt2 = 2 ∧
    cubic2Norm (2, 0, 0) = 8 ∧
    (∀ x : Cubic2,
      (2 ∣ cubic2Norm x ↔ cubic2Dvd cubic2Cbrt2 x) ∧
      (cubic2Dvd cubic2Cbrt2 x ↔ x.1 % 2 = 0) ∧
      (cubic2Dvd (2, 0, 0) x ↔ cubic2Dvd (cubic2Pow cubic2Cbrt2 3) x)) ∧
    (∀ α : ℝ, α ^ 3 = 2 →
      1 < cubic2Sigma1 α cubic2Cbrt2 ∧ 1 < cubic2Sigma2Sq α cubic2Cbrt2) := by
  have hpow3 : cubic2Pow cubic2Cbrt2 3 = (2, 0, 0) := by decide
  refine ⟨hpow3, by decide, by decide, ?_, ?_⟩
  · intro ⟨a, b, c⟩
    have hdvd : cubic2Dvd cubic2Cbrt2 (a, b, c) ↔ a % 2 = 0 := by
      constructor
      · rintro ⟨⟨u, v, w⟩, hq⟩
        dsimp [cubic2Mul, cubic2Cbrt2] at hq
        rcases Prod.mk.inj hq with ⟨h1, _⟩
        omega
      · intro ha
        refine ⟨(b, c, a / 2), ?_⟩
        dsimp [cubic2Mul, cubic2Cbrt2]
        exact Prod.ext (by omega) (Prod.ext (by ring) (by ring))
    have hnorm2 : 2 ∣ cubic2Norm (a, b, c) ↔ a % 2 = 0 := by
      dsimp [cubic2Norm]
      constructor
      · rintro ⟨k, hk⟩
        exact even_of_cube_eq_two_mul a (k - b ^ 3 - 2 * c ^ 3 + 3 * a * b * c) (by linarith)
      · intro ha
        obtain ⟨a', ha'⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
        subst ha'
        exact ⟨4 * a' ^ 3 + b ^ 3 + 2 * c ^ 3 - 6 * a' * b * c, by ring⟩
    refine ⟨hnorm2.trans hdvd.symm, hdvd, ?_⟩
    rw [hpow3]
  · intro α hα
    obtain ⟨ha1, _⟩ := real_cbrt2_bounds hα
    dsimp [cubic2Sigma1, cubic2Sigma2Sq, cubic2Cbrt2]
    push_cast
    have hid : ((0 : ℝ) - (1 * α + 0 * α ^ 2) / 2) ^ 2 +
        3 / 4 * (1 * α - 0 * α ^ 2) ^ 2 = α ^ 2 := by ring
    exact ⟨by linarith, by rw [hid]; nlinarith⟩

theorem cubic2_three_total_ramification :
    cubic2Pow cubic2Pi3 3 = cubic2Scale 3 cubic2Eps ∧
    cubic2Mul cubic2EpsInv (cubic2Pow cubic2Pi3 3) = (3, 0, 0) ∧
    cubic2Norm cubic2Pi3 = 3 ∧
    cubic2Norm (3, 0, 0) = 27 ∧
    cubic2Dvd (cubic2Pow cubic2Pi3 3) (3, 0, 0) ∧
    cubic2Dvd (3, 0, 0) (cubic2Pow cubic2Pi3 3) ∧
    (∀ x : Cubic2,
      (3 ∣ cubic2Norm x ↔ cubic2Dvd cubic2Pi3 x) ∧
      (cubic2Dvd cubic2Pi3 x ↔ (x.1 - x.2.1 + x.2.2) % 3 = 0)) ∧
    (∀ α : ℝ, α ^ 3 = 2 →
      1 < cubic2Sigma1 α cubic2Pi3 ∧ 1 < cubic2Sigma2Sq α cubic2Pi3) := by
  have h1 : cubic2Pow cubic2Pi3 3 = cubic2Scale 3 cubic2Eps := by decide
  have h2 : cubic2Mul cubic2EpsInv (cubic2Pow cubic2Pi3 3) = (3, 0, 0) := by decide
  refine ⟨h1, h2, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · exact ⟨cubic2EpsInv, by rw [cubic2Mul_comm, h2]⟩
  · exact ⟨cubic2Eps, by rw [h1]; decide⟩
  · intro ⟨a, b, c⟩
    have hdvd : cubic2Dvd cubic2Pi3 (a, b, c) ↔ (a - b + c) % 3 = 0 := by
      constructor
      · rintro ⟨⟨u, v, w⟩, hq⟩
        dsimp [cubic2Mul, cubic2Pi3] at hq
        rcases Prod.mk.inj hq with ⟨h1, h23⟩
        rcases Prod.mk.inj h23 with ⟨h2, h3⟩
        omega
      · intro hmod
        let p := cubic2Mul (a, b, c) (1, -1, 1)
        have hp1 : p.1 % 3 = 0 := by
          dsimp [p, cubic2Mul]; omega
        have hp2 : p.2.1 % 3 = 0 := by
          dsimp [p, cubic2Mul]; omega
        have hp3 : p.2.2 % 3 = 0 := by
          dsimp [p, cubic2Mul]; omega
        refine ⟨(p.1 / 3, p.2.1 / 3, p.2.2 / 3), ?_⟩
        dsimp [p, cubic2Mul, cubic2Pi3]
        exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    have hnorm3 : 3 ∣ cubic2Norm (a, b, c) ↔ (a - b + c) % 3 = 0 := by
      have hid : cubic2Norm (a, b, c) - (a - b + c) ^ 3 =
          3 * (a ^ 2 * b - a * b ^ 2 - a ^ 2 * c - a * c ^ 2 + b ^ 3 -
            b ^ 2 * c + b * c ^ 2 + c ^ 3) := by
        dsimp [cubic2Norm]; ring
      constructor
      · rintro ⟨k, hk⟩
        exact dvd3_of_cube_eq_three_mul (a - b + c)
          (k - (a ^ 2 * b - a * b ^ 2 - a ^ 2 * c - a * c ^ 2 + b ^ 3 -
            b ^ 2 * c + b * c ^ 2 + c ^ 3)) (by linarith)
      · intro hmod
        obtain ⟨q, hq⟩ : ∃ q, a - b + c = 3 * q := ⟨(a - b + c) / 3, by omega⟩
        have h3 : (a - b + c) ^ 3 = 3 * (9 * q ^ 3) := by rw [hq]; ring
        exact ⟨9 * q ^ 3 + (a ^ 2 * b - a * b ^ 2 - a ^ 2 * c - a * c ^ 2 + b ^ 3 -
          b ^ 2 * c + b * c ^ 2 + c ^ 3), by linarith⟩
    exact ⟨hnorm3.trans hdvd.symm, hdvd⟩
  · intro α hα
    obtain ⟨ha1, _⟩ := real_cbrt2_bounds hα
    dsimp [cubic2Sigma1, cubic2Sigma2Sq, cubic2Pi3]
    push_cast
    have hid : ((1 : ℝ) - (1 * α + 0 * α ^ 2) / 2) ^ 2 +
        3 / 4 * (1 * α - 0 * α ^ 2) ^ 2 = 1 - α + α ^ 2 := by ring
    exact ⟨by linarith, by rw [hid]; nlinarith⟩

theorem cubic3_three_total_ramification :
    cubic3Pow cubic3Cbrt3 3 = (3, 0, 0) ∧
    cubic3Norm cubic3Cbrt3 = 3 ∧
    cubic3Norm (3, 0, 0) = 27 ∧
    (∀ x : Cubic3,
      (3 ∣ cubic3Norm x ↔ cubic3Dvd cubic3Cbrt3 x) ∧
      (cubic3Dvd cubic3Cbrt3 x ↔ x.1 % 3 = 0) ∧
      (cubic3Dvd (3, 0, 0) x ↔ cubic3Dvd (cubic3Pow cubic3Cbrt3 3) x)) ∧
    (∀ β : ℝ, β ^ 3 = 3 →
      1 < cubic3Sigma1 β cubic3Cbrt3 ∧ 1 < cubic3Sigma2Sq β cubic3Cbrt3) := by
  have hpow3 : cubic3Pow cubic3Cbrt3 3 = (3, 0, 0) := by decide
  refine ⟨hpow3, by decide, by decide, ?_, ?_⟩
  · intro ⟨a, b, c⟩
    have hdvd : cubic3Dvd cubic3Cbrt3 (a, b, c) ↔ a % 3 = 0 := by
      constructor
      · rintro ⟨⟨u, v, w⟩, hq⟩
        dsimp [cubic3Mul, cubic3Cbrt3] at hq
        rcases Prod.mk.inj hq with ⟨h1, _⟩
        omega
      · intro ha
        refine ⟨(b, c, a / 3), ?_⟩
        dsimp [cubic3Mul, cubic3Cbrt3]
        exact Prod.ext (by omega) (Prod.ext (by ring) (by ring))
    have hnorm3 : 3 ∣ cubic3Norm (a, b, c) ↔ a % 3 = 0 := by
      dsimp [cubic3Norm]
      constructor
      · rintro ⟨k, hk⟩
        exact dvd3_of_cube_eq_three_mul a (k - b ^ 3 - 3 * c ^ 3 + 3 * a * b * c) (by linarith)
      · intro ha
        obtain ⟨a', ha'⟩ : ∃ a', a = 3 * a' := ⟨a / 3, by omega⟩
        subst ha'
        exact ⟨9 * a' ^ 3 + b ^ 3 + 3 * c ^ 3 - 9 * a' * b * c, by ring⟩
    refine ⟨hnorm3.trans hdvd.symm, hdvd, ?_⟩
    rw [hpow3]
  · intro β hβ
    obtain ⟨hb1, _, _, _⟩ := real_cbrt3_bounds hβ
    dsimp [cubic3Sigma1, cubic3Sigma2Sq, cubic3Cbrt3]
    push_cast
    have hid : ((0 : ℝ) - (1 * β + 0 * β ^ 2) / 2) ^ 2 +
        3 / 4 * (1 * β - 0 * β ^ 2) ^ 2 = β ^ 2 := by ring
    exact ⟨by linarith, by rw [hid]; nlinarith⟩

theorem cubic3_two_split_asymmetric :
    cubic3Mul cubic3Pi2 cubic3Q4 = (2, 0, 0) ∧
    cubic3Norm cubic3Pi2 = 2 ∧
    cubic3Norm cubic3Q4 = 4 ∧
    cubic3Norm (2, 0, 0) = 8 ∧
    ¬cubic3Dvd cubic3Pi2 cubic3Q4 ∧
    ¬cubic3Dvd cubic3Q4 cubic3Pi2 ∧
    (∀ x : Cubic3,
      (2 ∣ cubic3Norm x ↔ cubic3Dvd cubic3Pi2 x ∨ cubic3Dvd cubic3Q4 x) ∧
      (cubic3Dvd cubic3Pi2 x ↔ (x.1 + x.2.1 + x.2.2) % 2 = 0) ∧
      (cubic3Dvd cubic3Q4 x ↔ x.1 % 2 = x.2.1 % 2 ∧ x.2.1 % 2 = x.2.2 % 2) ∧
      (cubic3Dvd (2, 0, 0) x ↔ cubic3Dvd cubic3Pi2 x ∧ cubic3Dvd cubic3Q4 x)) ∧
    (∀ β : ℝ, β ^ 3 = 3 →
      0 < cubic3Sigma1 β cubic3Pi2 ∧ cubic3Sigma1 β cubic3Pi2 < 1 / 2 ∧
      4 < cubic3Sigma2Sq β cubic3Pi2 ∧
      4 < cubic3Sigma1 β cubic3Q4 ∧ cubic3Sigma2Sq β cubic3Q4 < 36 / 37) := by
  have hfac : cubic3Mul cubic3Pi2 cubic3Q4 = (2, 0, 0) := by decide
  have hpi_not_q : ¬cubic3Dvd cubic3Pi2 cubic3Q4 := by
    rintro ⟨⟨u, v, w⟩, hq⟩
    dsimp [cubic3Mul, cubic3Pi2, cubic3Q4] at hq
    rcases Prod.mk.inj hq with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    omega
  have hq_not_pi : ¬cubic3Dvd cubic3Q4 cubic3Pi2 := by
    rintro ⟨⟨u, v, w⟩, hq⟩
    dsimp [cubic3Mul, cubic3Q4, cubic3Pi2] at hq
    rcases Prod.mk.inj hq with ⟨h1, h23⟩
    rcases Prod.mk.inj h23 with ⟨h2, h3⟩
    omega
  refine ⟨hfac, by decide, by decide, by decide, hpi_not_q, hq_not_pi, ?_, ?_⟩
  · intro ⟨a, b, c⟩
    have hpi : cubic3Dvd cubic3Pi2 (a, b, c) ↔ (a + b + c) % 2 = 0 := by
      constructor
      · rintro ⟨⟨u, v, w⟩, hq⟩
        dsimp [cubic3Mul, cubic3Pi2] at hq
        rcases Prod.mk.inj hq with ⟨h1, h23⟩
        rcases Prod.mk.inj h23 with ⟨h2, h3⟩
        omega
      · intro hmod
        let p := cubic3Mul (a, b, c) cubic3Q4
        have hp1 : p.1 % 2 = 0 := by dsimp [p, cubic3Mul, cubic3Q4]; omega
        have hp2 : p.2.1 % 2 = 0 := by dsimp [p, cubic3Mul, cubic3Q4]; omega
        have hp3 : p.2.2 % 2 = 0 := by dsimp [p, cubic3Mul, cubic3Q4]; omega
        refine ⟨(p.1 / 2, p.2.1 / 2, p.2.2 / 2), ?_⟩
        dsimp [p, cubic3Mul, cubic3Pi2, cubic3Q4]
        exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    have hq : cubic3Dvd cubic3Q4 (a, b, c) ↔ a % 2 = b % 2 ∧ b % 2 = c % 2 := by
      constructor
      · rintro ⟨⟨u, v, w⟩, hq⟩
        dsimp [cubic3Mul, cubic3Q4] at hq
        rcases Prod.mk.inj hq with ⟨h1, h23⟩
        rcases Prod.mk.inj h23 with ⟨h2, h3⟩
        omega
      · intro ⟨hab, hbc⟩
        let p := cubic3Mul (a, b, c) cubic3Pi2
        have hp1 : p.1 % 2 = 0 := by dsimp [p, cubic3Mul, cubic3Pi2]; omega
        have hp2 : p.2.1 % 2 = 0 := by dsimp [p, cubic3Mul, cubic3Pi2]; omega
        have hp3 : p.2.2 % 2 = 0 := by dsimp [p, cubic3Mul, cubic3Pi2]; omega
        refine ⟨(p.1 / 2, p.2.1 / 2, p.2.2 / 2), ?_⟩
        dsimp [p, cubic3Mul, cubic3Pi2, cubic3Q4]
        exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    have hnorm2 : 2 ∣ cubic3Norm (a, b, c) ↔
        (a + b + c) % 2 = 0 ∨ (a % 2 = b % 2 ∧ b % 2 = c % 2) := by
      dsimp [cubic3Norm]
      rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
        rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
        rcases Int.emod_two_eq_zero_or_one c with hc | hc
      all_goals
        have hpar : ∃ k : ℤ, a ^ 3 + 3 * b ^ 3 + 9 * c ^ 3 - 9 * a * b * c =
            2 * k + ((a % 2) ^ 3 + 3 * (b % 2) ^ 3 + 9 * (c % 2) ^ 3 -
              9 * (a % 2) * (b % 2) * (c % 2)) := by
          obtain ⟨aq, haq⟩ : ∃ aq, a = 2 * aq + a % 2 := ⟨a / 2, by omega⟩
          obtain ⟨bq, hbq⟩ : ∃ bq, b = 2 * bq + b % 2 := ⟨b / 2, by omega⟩
          obtain ⟨cq, hcq⟩ : ∃ cq, c = 2 * cq + c % 2 := ⟨c / 2, by omega⟩
          refine ⟨4 * aq ^ 3 + 6 * aq ^ 2 * (a % 2) + 3 * aq * (a % 2) ^ 2 +
            3 * (4 * bq ^ 3 + 6 * bq ^ 2 * (b % 2) + 3 * bq * (b % 2) ^ 2) +
            9 * (4 * cq ^ 3 + 6 * cq ^ 2 * (c % 2) + 3 * cq * (c % 2) ^ 2) -
            9 * (4 * aq * bq * cq + 2 * aq * bq * (c % 2) + 2 * aq * (b % 2) * cq +
              aq * (b % 2) * (c % 2) + 2 * (a % 2) * bq * cq +
              (a % 2) * bq * (c % 2) + (a % 2) * (b % 2) * cq), ?_⟩
          conv_lhs => rw [haq, hbq, hcq]
          ring
        rcases hpar with ⟨k, hk⟩
        rw [ha, hb, hc] at hk ⊢
        simp only [Int.reducePow, Int.reduceMul, Int.reduceAdd, Int.reduceSub] at hk
        constructor
        · rintro ⟨m, hm⟩; omega
        · intro hor
          rcases hor with hor | ⟨he1, he2⟩ <;>
            first
            | exact ⟨k, by omega⟩
            | exact ⟨k + 2, by omega⟩
            | exact ⟨k + 5, by omega⟩
            | exact ⟨k + 6, by omega⟩
    have h2 : cubic3Dvd (2, 0, 0) (a, b, c) ↔
        (a + b + c) % 2 = 0 ∧ (a % 2 = b % 2 ∧ b % 2 = c % 2) := by
      constructor
      · rintro ⟨⟨u, v, w⟩, hq2⟩
        dsimp [cubic3Mul] at hq2
        rcases Prod.mk.inj hq2 with ⟨h1, h23⟩
        rcases Prod.mk.inj h23 with ⟨h2, h3⟩
        omega
      · intro ⟨hsum, hab, hbc⟩
        refine ⟨(a / 2, b / 2, c / 2), ?_⟩
        dsimp [cubic3Mul]
        exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
    exact ⟨hnorm2.trans (or_congr hpi.symm hq.symm), hpi, hq, h2.trans (and_congr hpi.symm hq.symm)⟩
  · intro β hβ
    obtain ⟨hb1, _, hb3, hb4⟩ := real_cbrt3_bounds hβ
    dsimp [cubic3Sigma1, cubic3Sigma2Sq, cubic3Pi2, cubic3Q4]
    push_cast
    have hid_pi : ((-1 : ℝ) - (1 * β + 0 * β ^ 2) / 2) ^ 2 +
        3 / 4 * (1 * β - 0 * β ^ 2) ^ 2 = 1 + β + β ^ 2 := by ring
    have hs1_pi : (-1 : ℝ) + 1 * β + 0 * β ^ 2 = β - 1 := by ring
    have hq1_big : 37 / 9 < 1 + 1 * β + 1 * β ^ 2 := by nlinarith
    have hpi_big : 4 < 1 + β + β ^ 2 := by linarith
    have hprod : (1 + 1 * β + 1 * β ^ 2) *
        (((1 : ℝ) - (1 * β + 1 * β ^ 2) / 2) ^ 2 + 3 / 4 * (1 * β - 1 * β ^ 2) ^ 2) = 4 := by
      have hnp : cubic3Sigma1 β cubic3Q4 * cubic3Sigma2Sq β cubic3Q4 = 4 := by
        rw [← cubic3Norm_eq_sigma_prod hβ cubic3Q4]
        norm_num [cubic3Norm, cubic3Q4]
      dsimp [cubic3Sigma1, cubic3Sigma2Sq, cubic3Q4] at hnp
      push_cast at hnp
      exact hnp
    have hq2_nonneg : 0 ≤ ((1 : ℝ) - (1 * β + 1 * β ^ 2) / 2) ^ 2 +
        3 / 4 * (1 * β - 1 * β ^ 2) ^ 2 := by positivity
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
    nlinarith

end RamificationSplittingAndConjugateBounds

-- ============================================================================
-- §3. COMPLETE `mod ∛2`, `mod (1 + ∛2)`, `mod ∛3`, & `mod (∛3 - 1)` COLLATZ
-- ============================================================================

section PureCubicCollatzDynamics

-- ----------------------------------------------------------------------------
-- 3A. `ℤ[∛2] mod ∛2` (`N(∛2) = 2`, all 3 conjugates `> 1`)
-- ----------------------------------------------------------------------------

def cubic2RemPi2 (x : Cubic2) : Cubic2 := (x.1 % 2, 0, 0)
def cubic2DivPi2 (x : Cubic2) : Cubic2 := (x.2.1, x.2.2, x.1 / 2)
def cubic2IsDivPi2 (x : Cubic2) : Bool := decide (x.1 % 2 = 0)

def cubic2ModPi2Step (m x : Cubic2) : Cubic2 :=
  if cubic2IsDivPi2 x then cubic2DivPi2 x
  else
    let mx := cubic2Mul m x
    cubic2DivPi2 (cubic2Sub mx (cubic2RemPi2 mx))

def cubic2Pi2OneAttractors : List Cubic2 :=
  [(-1, -1, -1), (-1, -1, 0), (-1, 0, -1), (-1, 0, 0),
   (0, -1, -1), (0, -1, 0), (0, 0, -1), (0, 0, 0)]

def cubic2Pi2Neg1Attractors : List Cubic2 :=
  [(0, 0, 0), (0, 1, -1), (1, -1, 0), (1, 0, -1)]

theorem cubic2ModPi2_shift {m x q : Cubic2} (hx : cubic2IsDivPi2 x = false) :
    cubic2ModPi2Step m (cubic2Add x (cubic2Mul cubic2Cbrt2 q)) =
      cubic2Add (cubic2ModPi2Step m x) (cubic2Mul m q) := by
  have hx_odd : x.1 % 2 ≠ 0 := by
    dsimp [cubic2IsDivPi2] at hx; exact of_decide_eq_false hx
  have hadd_false : cubic2IsDivPi2 (cubic2Add x (cubic2Mul cubic2Cbrt2 q)) = false := by
    dsimp [cubic2IsDivPi2, cubic2Add, cubic2Mul, cubic2Cbrt2]
    exact decide_eq_false (by omega)
  unfold cubic2ModPi2Step
  simp only [hx, hadd_false, Bool.false_eq_true, ↓reduceIte]
  have hcomm : cubic2Mul m (cubic2Add x (cubic2Mul cubic2Cbrt2 q)) =
      cubic2Add (cubic2Mul m x) (cubic2Mul cubic2Cbrt2 (cubic2Mul m q)) := by
    rw [cubic2Mul_add, ← cubic2Mul_assoc, cubic2Mul_comm m cubic2Cbrt2, cubic2Mul_assoc]
  rw [hcomm]
  rcases cubic2Mul m x with ⟨a, b, c⟩; rcases cubic2Mul m q with ⟨u, v, w⟩
  dsimp [cubic2Add, cubic2Mul, cubic2Cbrt2, cubic2DivPi2, cubic2Sub, cubic2RemPi2]
  simp only [zero_mul, one_mul, add_zero, zero_add, sub_zero]
  have hm2 : (a + 2 * w) % 2 = a % 2 := by omega
  rw [hm2]
  have h3 : (a + 2 * w - a % 2) / 2 = (a - a % 2) / 2 + w := by omega
  exact Prod.ext rfl (Prod.ext rfl h3)

theorem cubic2TrPos_divPi2_le (x : Cubic2) (hx : x.1 % 2 = 0) :
    20 * cubic2TrPos (cubic2DivPi2 x) ≤ 13 * cubic2TrPos x := by
  rcases x with ⟨a, b, c⟩
  obtain ⟨a', ha'⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
  subst ha'
  dsimp [cubic2DivPi2, cubic2TrPos]
  have hdiv : 2 * a' / 2 = a' := by omega
  rw [hdiv]
  nlinarith [sq_nonneg a', sq_nonneg b, sq_nonneg c]

private def checkPi2Range1 : Bool :=
  checkBox3 (-4) 9 (-3) 7 (-2) 5 fun x =>
    if decide (cubic2TrPos x ≤ 90) then
      reachesPred (cubic2ModPi2Step cubic2One) (fun y => decide (y ∈ cubic2Pi2OneAttractors)) x 8
    else true

private def checkPi2RangeNeg1 : Bool :=
  checkBox3 (-4) 9 (-3) 7 (-2) 5 fun x =>
    if decide (cubic2TrPos x ≤ 90) then
      reachesPred (cubic2ModPi2Step (cubic2Neg cubic2One))
        (fun y => decide (y ∈ cubic2Pi2Neg1Attractors)) x 12
    else true

private theorem checkPi2Range1_true : checkPi2Range1 = true := by decide
private theorem checkPi2RangeNeg1_true : checkPi2RangeNeg1 = true := by decide

private theorem cubic2TrPos_sub_remPi2 (z : Cubic2) :
    cubic2TrPos (cubic2Sub z (cubic2RemPi2 z)) ≤ cubic2TrPos z + 10 * (z.1.natAbs : ℤ) + 5 := by
  rcases z with ⟨a, b, c⟩
  dsimp [cubic2Sub, cubic2RemPi2, cubic2TrPos]
  have hr : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have haabs : -(a.natAbs : ℤ) ≤ a ∧ a ≤ (a.natAbs : ℤ) := by omega
  rcases hr with hr0 | hr1
  · rw [hr0]; simp only [sub_zero]; nlinarith [haabs.1, haabs.2]
  · rw [hr1]; nlinarith [haabs.1, haabs.2]

private theorem cubic2_pi2_m_drop (m : Cubic2) (hm : m = cubic2One ∨ m = cubic2Neg cubic2One)
    (x : Cubic2) (hgt : 90 < cubic2TrPos x) :
    cubic2TrPos (cubic2ModPi2Step m x) < cubic2TrPos x := by
  rcases x with ⟨a, b, c⟩
  by_cases hdiv : cubic2IsDivPi2 (a, b, c) = true
  · unfold cubic2ModPi2Step
    simp only [hdiv, ↓reduceIte]
    have ha : a % 2 = 0 := of_decide_eq_true (by simpa [cubic2IsDivPi2] using hdiv)
    have hle := cubic2TrPos_divPi2_le (a, b, c) ha
    omega
  · have hb : cubic2IsDivPi2 (a, b, c) = false := Bool.eq_false_iff.mpr hdiv
    unfold cubic2ModPi2Step
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hsub : (cubic2Sub (cubic2Mul m (a, b, c)) (cubic2RemPi2 (cubic2Mul m (a, b, c)))).1 % 2 = 0 := by
      dsimp [cubic2Sub, cubic2RemPi2]; omega
    have hle := cubic2TrPos_divPi2_le _ hsub
    have hrem := cubic2TrPos_sub_remPi2 (cubic2Mul m (a, b, c))
    have hmx : cubic2TrPos (cubic2Mul m (a, b, c)) = cubic2TrPos (a, b, c) ∧
        (cubic2Mul m (a, b, c)).1.natAbs = a.natAbs := by
      rcases hm with rfl | rfl
      · dsimp [cubic2Mul, cubic2One, cubic2TrPos]
        refine ⟨by ring, ?_⟩
        have h1 : 1 * a + 2 * (0 * c + 0 * b) = a := by ring
        rw [h1]
      · dsimp [cubic2Mul, cubic2Neg, cubic2One, cubic2TrPos]
        refine ⟨by ring, ?_⟩
        have h1 : -1 * a + 2 * (0 * c + 0 * b) = -a := by ring
        rw [h1, Int.natAbs_neg]
    rw [hmx.1, hmx.2] at hrem
    have ha2 : 5 * a ^ 2 ≤ cubic2TrPos (a, b, c) := (cubic2TrPos_coord_bounds (a, b, c) _ le_rfl).1
    have hna : (a.natAbs : ℤ) ^ 2 = a ^ 2 := Int.natAbs_sq a
    dsimp [cubic2TrPos] at hgt hle hrem ha2 ⊢
    nlinarith [sq_nonneg ((a.natAbs : ℤ) - 5)]

private theorem cubic2_unbounded_of_sigma2Sq (m x0 : Cubic2)
    (hm : ∃ α : ℝ, α ^ 3 = 2 ∧ 2 ≤ cubic2Sigma2Sq α m) :
    ∀ B : ℤ, ∃ k : ℕ, B < cubic2TrPos (cubic2Add x0 (cubic2Pow m k)) := by
  obtain ⟨α, hα, hm2⟩ := hm
  have htri : ∀ u v : Cubic2,
      cubic2Sigma2Sq α (cubic2Add u v) ≤ 2 * cubic2Sigma2Sq α u + 2 * cubic2Sigma2Sq α v := by
    intro ⟨u0, u1, u2⟩ ⟨v0, v1, v2⟩
    dsimp [cubic2Add, cubic2Sigma2Sq]; push_cast
    set A1 : ℝ := (u0 : ℝ) - ((u1 : ℝ) * α + (u2 : ℝ) * α ^ 2) / 2
    set B1 : ℝ := (u1 : ℝ) * α - (u2 : ℝ) * α ^ 2
    set A2 : ℝ := (v0 : ℝ) - ((v1 : ℝ) * α + (v2 : ℝ) * α ^ 2) / 2
    set B2 : ℝ := (v1 : ℝ) * α - (v2 : ℝ) * α ^ 2
    have hA : ((u0 : ℝ) + v0 - (((u1 : ℝ) + v1) * α + ((u2 : ℝ) + v2) * α ^ 2) / 2) = A1 + A2 := by
      dsimp [A1, A2]; ring
    have hB : (((u1 : ℝ) + v1) * α - ((u2 : ℝ) + v2) * α ^ 2) = B1 + B2 := by
      dsimp [B1, B2]; ring
    rw [hA, hB]
    nlinarith [sq_nonneg (A1 - A2), sq_nonneg (B1 - B2)]
  have hexp : ∀ k : ℕ, (k : ℝ) < (2 : ℝ) ^ k := by
    intro k; induction k with
    | zero => norm_num
    | succ j ih =>
      have hj : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hp : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by ring
      push_cast; linarith
  intro B
  let C : ℝ := cubic2Sigma2Sq α (cubic2Neg x0)
  have hCnn : 0 ≤ C := by dsimp [C, cubic2Sigma2Sq]; positivity
  obtain ⟨K : ℕ, hK⟩ : ∃ K : ℕ, (B.natAbs : ℝ) + 2 + 2 * C < (K : ℝ) := by
    refine ⟨Int.natAbs B + Int.natAbs ⌈2 * C⌉ + 5, ?_⟩
    have h2 : 2 * C ≤ (⌈2 * C⌉ : ℝ) := Int.le_ceil _
    have h3 : (⌈2 * C⌉ : ℝ) ≤ ((⌈2 * C⌉).natAbs : ℝ) := by
      rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
    push_cast; linarith
  refine ⟨K + 2, ?_⟩
  have hk_add : (cubic2Pow m (K + 2)) =
      cubic2Add (cubic2Add x0 (cubic2Pow m (K + 2))) (cubic2Neg x0) := by
    rcases cubic2Pow m (K + 2) with ⟨p, q, r⟩; rcases x0 with ⟨a, b, c⟩
    dsimp [cubic2Add, cubic2Neg]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have h1 := htri (cubic2Add x0 (cubic2Pow m (K + 2))) (cubic2Neg x0)
  rw [← hk_add] at h1
  have hpow : (2 : ℝ) ^ (K + 2) ≤ (cubic2Sigma2Sq α m) ^ (K + 2) :=
    pow_le_pow_left₀ (by norm_num) hm2 _
  have hsig : cubic2Sigma2Sq α (cubic2Pow m (K + 2)) = (cubic2Sigma2Sq α m) ^ (K + 2) :=
    (cubic2Sigma_pow hα m (K + 2)).2
  rw [← hsig] at hpow
  have htr := (cubic2Sigma_le_trPos hα (cubic2Add x0 (cubic2Pow m (K + 2)))).2
  have h2pow : (2 : ℝ) ^ (K + 2) = 4 * (2 : ℝ) ^ K := by ring
  have hk2 := hexp K
  have hBle : (B : ℝ) ≤ (B.natAbs : ℝ) := by
    rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
  have hBreal : (B : ℝ) < (cubic2TrPos (cubic2Add x0 (cubic2Pow m (K + 2))) : ℝ) := by
    dsimp [C] at h1 hK hCnn; linarith
  exact_mod_cast hBreal

private theorem cubic2_unbounded_of_sigma1 (m x0 : Cubic2)
    (hm : ∃ α : ℝ, α ^ 3 = 2 ∧ 2 ≤ cubic2Sigma1 α m) :
    ∀ B : ℤ, ∃ k : ℕ, B < cubic2TrPos (cubic2Add x0 (cubic2Pow m k)) := by
  obtain ⟨α, hα, hm2⟩ := hm
  have hexp : ∀ k : ℕ, (k : ℝ) < (2 : ℝ) ^ k := by
    intro k; induction k with
    | zero => norm_num
    | succ j ih =>
      have hj : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hp : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by ring
      push_cast; linarith
  intro B
  let C : ℝ := cubic2Sigma1 α x0 ^ 2
  have hCnn : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨K : ℕ, hK⟩ : ∃ K : ℕ, 2 * (B.natAbs : ℝ) + C + 2 < (K : ℝ) := by
    refine ⟨2 * Int.natAbs B + Int.natAbs ⌈C⌉ + 5, ?_⟩
    have h2 : C ≤ (⌈C⌉ : ℝ) := Int.le_ceil _
    have h3 : (⌈C⌉ : ℝ) ≤ ((⌈C⌉).natAbs : ℝ) := by
      rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
    push_cast; linarith
  refine ⟨K + 2, ?_⟩
  have hsum : cubic2Sigma1 α (cubic2Add x0 (cubic2Pow m (K + 2))) =
      cubic2Sigma1 α x0 + cubic2Sigma1 α (cubic2Pow m (K + 2)) := by
    rcases x0 with ⟨a, b, c⟩; rcases cubic2Pow m (K + 2) with ⟨u, v, w⟩
    dsimp [cubic2Add, cubic2Sigma1]; push_cast; ring
  have htri : (cubic2Sigma1 α (cubic2Pow m (K + 2))) ^ 2 ≤
      2 * (cubic2Sigma1 α (cubic2Add x0 (cubic2Pow m (K + 2)))) ^ 2 + 2 * C := by
    rw [hsum]
    dsimp [C]
    nlinarith [sq_nonneg (cubic2Sigma1 α (cubic2Pow m (K + 2)) + 2 * cubic2Sigma1 α x0)]
  have hpow : (2 : ℝ) ^ (K + 2) ≤ cubic2Sigma1 α (cubic2Pow m (K + 2)) := by
    rw [(cubic2Sigma_pow hα m (K + 2)).1]
    exact pow_le_pow_left₀ (by norm_num) hm2 _
  have hpow_sq : ((2 : ℝ) ^ (K + 2)) ^ 2 ≤ (cubic2Sigma1 α (cubic2Pow m (K + 2))) ^ 2 :=
    by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (K + 2)]
  have hge2 : (2 : ℝ) ^ (K + 2) ≤ ((2 : ℝ) ^ (K + 2)) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (K + 2) := one_le_pow₀ (by norm_num)
    nlinarith
  have htr := (cubic2Sigma_le_trPos hα (cubic2Add x0 (cubic2Pow m (K + 2)))).1
  have h2pow : (2 : ℝ) ^ (K + 2) = 4 * (2 : ℝ) ^ K := by ring
  have hk2 := hexp K
  have hBle : (B : ℝ) ≤ (B.natAbs : ℝ) := by
    rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
  have hBreal : (B : ℝ) < (cubic2TrPos (cubic2Add x0 (cubic2Pow m (K + 2))) : ℝ) := by
    dsimp [C] at htri hK hCnn; linarith
  exact_mod_cast hBreal

private theorem cubic3_unbounded_of_sigma2Sq (m x0 : Cubic3)
    (hm : ∃ β : ℝ, β ^ 3 = 3 ∧ 2 ≤ cubic3Sigma2Sq β m) :
    ∀ B : ℤ, ∃ k : ℕ, B < cubic3TrPos (cubic3Add x0 (cubic3Pow m k)) := by
  obtain ⟨β, hβ, hm2⟩ := hm
  have htri : ∀ u v : Cubic3,
      cubic3Sigma2Sq β (cubic3Add u v) ≤ 2 * cubic3Sigma2Sq β u + 2 * cubic3Sigma2Sq β v := by
    intro ⟨u0, u1, u2⟩ ⟨v0, v1, v2⟩
    dsimp [cubic3Add, cubic3Sigma2Sq]; push_cast
    set A1 : ℝ := (u0 : ℝ) - ((u1 : ℝ) * β + (u2 : ℝ) * β ^ 2) / 2
    set B1 : ℝ := (u1 : ℝ) * β - (u2 : ℝ) * β ^ 2
    set A2 : ℝ := (v0 : ℝ) - ((v1 : ℝ) * β + (v2 : ℝ) * β ^ 2) / 2
    set B2 : ℝ := (v1 : ℝ) * β - (v2 : ℝ) * β ^ 2
    have hA : ((u0 : ℝ) + v0 - (((u1 : ℝ) + v1) * β + ((u2 : ℝ) + v2) * β ^ 2) / 2) = A1 + A2 := by
      dsimp [A1, A2]; ring
    have hB : (((u1 : ℝ) + v1) * β - ((u2 : ℝ) + v2) * β ^ 2) = B1 + B2 := by
      dsimp [B1, B2]; ring
    rw [hA, hB]
    nlinarith [sq_nonneg (A1 - A2), sq_nonneg (B1 - B2)]
  have hexp : ∀ k : ℕ, (k : ℝ) < (2 : ℝ) ^ k := by
    intro k; induction k with
    | zero => norm_num
    | succ j ih =>
      have hj : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hp : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by ring
      push_cast; linarith
  intro B
  let C : ℝ := cubic3Sigma2Sq β (cubic3Neg x0)
  have hCnn : 0 ≤ C := by dsimp [C, cubic3Sigma2Sq]; positivity
  obtain ⟨K : ℕ, hK⟩ : ∃ K : ℕ, 2 * (B.natAbs : ℝ) + C + 2 < (K : ℝ) := by
    refine ⟨2 * Int.natAbs B + Int.natAbs ⌈C⌉ + 5, ?_⟩
    have h2 : C ≤ (⌈C⌉ : ℝ) := Int.le_ceil _
    have h3 : (⌈C⌉ : ℝ) ≤ ((⌈C⌉).natAbs : ℝ) := by
      rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
    push_cast; linarith
  refine ⟨K + 2, ?_⟩
  have hk_add : (cubic3Pow m (K + 2)) =
      cubic3Add (cubic3Add x0 (cubic3Pow m (K + 2))) (cubic3Neg x0) := by
    rcases cubic3Pow m (K + 2) with ⟨p, q, r⟩; rcases x0 with ⟨a, b, c⟩
    dsimp [cubic3Add, cubic3Neg]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have h1 := htri (cubic3Add x0 (cubic3Pow m (K + 2))) (cubic3Neg x0)
  rw [← hk_add] at h1
  have hpow : (2 : ℝ) ^ (K + 2) ≤ (cubic3Sigma2Sq β m) ^ (K + 2) :=
    pow_le_pow_left₀ (by norm_num) hm2 _
  have hsig : cubic3Sigma2Sq β (cubic3Pow m (K + 2)) = (cubic3Sigma2Sq β m) ^ (K + 2) :=
    (cubic3Sigma_pow hβ m (K + 2)).2
  rw [← hsig] at hpow
  have htr := (cubic3Sigma_le_trPos hβ (cubic3Add x0 (cubic3Pow m (K + 2)))).2
  have h2pow : (2 : ℝ) ^ (K + 2) = 4 * (2 : ℝ) ^ K := by ring
  have hk2 := hexp K
  have hBle : (B : ℝ) ≤ (B.natAbs : ℝ) := by
    rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
  have hBreal : (B : ℝ) < (cubic3TrPos (cubic3Add x0 (cubic3Pow m (K + 2))) : ℝ) := by
    dsimp [C] at h1 hK hCnn ⊢; linarith
  exact_mod_cast hBreal

private theorem cubic2_telescoping (step : Cubic2 → Cubic2) (x0 m p : Cubic2)
    (hshift : ∀ q : Cubic2, step (cubic2Add x0 (cubic2Mul p q)) = cubic2Add x0 (cubic2Mul m q)) :
    ∀ k : ℕ, (step^[k]) (cubic2Add x0 (cubic2Pow p k)) = cubic2Add x0 (cubic2Pow m k) := by
  suffices h : ∀ j s : ℕ,
      (step^[j]) (cubic2Add x0 (cubic2Mul (cubic2Pow m s) (cubic2Pow p j))) =
        cubic2Add x0 (cubic2Pow m (s + j)) from fun k => by
    simpa [cubic2Pow, cubic2One_mul] using h k 0
  intro j
  induction j with
  | zero => intro s; simp [cubic2Pow, cubic2Mul_one]
  | succ k ih =>
    intro s
    have harg : cubic2Add x0 (cubic2Mul (cubic2Pow m s) (cubic2Pow p (k + 1))) =
        cubic2Add x0 (cubic2Mul p (cubic2Mul (cubic2Pow m s) (cubic2Pow p k))) := by
      congr 1; simp only [cubic2Pow]
      rw [← cubic2Mul_assoc, cubic2Mul_comm (cubic2Pow m s) p, cubic2Mul_assoc]
    rw [Function.iterate_succ_apply, harg, hshift]
    have hrhs : cubic2Mul m (cubic2Mul (cubic2Pow m s) (cubic2Pow p k)) =
        cubic2Mul (cubic2Pow m (s + 1)) (cubic2Pow p k) := by
      rw [← cubic2Mul_assoc, cubic2Mul_comm m (cubic2Pow m s), ← cubic2Pow_succ']
    rw [hrhs, ih (s + 1)]
    congr 2; omega

private theorem cubic3_telescoping (step : Cubic3 → Cubic3) (x0 m p : Cubic3)
    (hshift : ∀ q : Cubic3, step (cubic3Add x0 (cubic3Mul p q)) = cubic3Add x0 (cubic3Mul m q)) :
    ∀ k : ℕ, (step^[k]) (cubic3Add x0 (cubic3Pow p k)) = cubic3Add x0 (cubic3Pow m k) := by
  suffices h : ∀ j s : ℕ,
      (step^[j]) (cubic3Add x0 (cubic3Mul (cubic3Pow m s) (cubic3Pow p j))) =
        cubic3Add x0 (cubic3Pow m (s + j)) from fun k => by
    simpa [cubic3Pow, cubic3One_mul] using h k 0
  intro j
  induction j with
  | zero => intro s; simp [cubic3Pow, cubic3Mul_one]
  | succ k ih =>
    intro s
    have harg : cubic3Add x0 (cubic3Mul (cubic3Pow m s) (cubic3Pow p (k + 1))) =
        cubic3Add x0 (cubic3Mul p (cubic3Mul (cubic3Pow m s) (cubic3Pow p k))) := by
      congr 1; simp only [cubic3Pow]
      rw [← cubic3Mul_assoc, cubic3Mul_comm (cubic3Pow m s) p, cubic3Mul_assoc]
    rw [Function.iterate_succ_apply, harg, hshift]
    have hrhs : cubic3Mul m (cubic3Mul (cubic3Pow m s) (cubic3Pow p k)) =
        cubic3Mul (cubic3Pow m (s + 1)) (cubic3Pow p k) := by
      rw [← cubic3Mul_assoc, cubic3Mul_comm m (cubic3Pow m s), ← cubic3Pow_succ']
    rw [hrhs, ih (s + 1)]
    congr 2; omega

private theorem cubic2_pi2_box_conv (m : Cubic2) (att : List Cubic2) (maxk : ℕ)
    (hbox : checkBox3 (-4) 9 (-3) 7 (-2) 5 (fun x =>
      if decide (cubic2TrPos x ≤ 90) then reachesPred (cubic2ModPi2Step m) (fun y => decide (y ∈ att)) x
        maxk else true) = true)
    (x : Cubic2) (hx : cubic2TrPos x ≤ 90) :
    ∃ k : ℕ, ((cubic2ModPi2Step m)^[k]) x ∈ att := by
  have hb := cubic2TrPos_coord_bounds x 90 hx
  have ha := int_sq_le_interval 5 (by norm_num) 90 (-4) 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x.1 hb.1
  have hbb := int_sq_le_interval 8 (by norm_num) 90 (-3) 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x.2.1 hb.2.1
  have hc := int_sq_le_interval 13 (by norm_num) 90 (-2) 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x.2.2 hb.2.2
  have hs := checkBox3_sound (-4) 9 (-3) 7 (-2) 5 _ hbox x.1 x.2.1 x.2.2 ha.1 ha.2 hbb.1 hbb.2 hc.1 hc.2
  have hdt : decide (cubic2TrPos (x.1, x.2.1, x.2.2) ≤ 90) = true := decide_eq_true hx
  simp only [hdt, ↓reduceIte] at hs
  obtain ⟨k, hk⟩ := reachesPred_sound (cubic2ModPi2Step m) (fun y => decide (y ∈ att)) _
    (x.1, x.2.1, x.2.2) hs
  exact ⟨k, of_decide_eq_true hk⟩

theorem cubic2ModPi2_classification :
    (cubic2Pi2OneAttractors.length = 8 ∧ cubic2Pi2OneAttractors.Nodup ∧
      (∀ u ∈ cubic2Pi2OneAttractors, cubic2ModPi2Step cubic2One u ∈ cubic2Pi2OneAttractors) ∧
      (∀ x : Cubic2, ∃ k : ℕ, ((cubic2ModPi2Step cubic2One)^[k]) x ∈ cubic2Pi2OneAttractors)) ∧
    (cubic2Pi2Neg1Attractors.length = 4 ∧ cubic2Pi2Neg1Attractors.Nodup ∧
      (∀ u ∈ cubic2Pi2Neg1Attractors, cubic2ModPi2Step (cubic2Neg cubic2One) u ∈ cubic2Pi2Neg1Attractors) ∧
      (∀ x : Cubic2, ∃ k : ℕ,
        ((cubic2ModPi2Step (cubic2Neg cubic2One))^[k]) x ∈ cubic2Pi2Neg1Attractors)) ∧
    ((∀ k : ℕ, ((cubic2ModPi2Step cubic2EpsInv)^[k])
        (cubic2Add (cubic2Neg cubic2One) (cubic2Pow cubic2Cbrt2 k)) =
        cubic2Add (cubic2Neg cubic2One) (cubic2Pow cubic2EpsInv k) ∧
        cubic2Norm (cubic2Pow cubic2EpsInv k) = 1) ∧
      (∀ B : ℤ, ∃ k : ℕ, B < cubic2TrPos (((cubic2ModPi2Step cubic2EpsInv)^[k])
        (cubic2Add (cubic2Neg cubic2One) (cubic2Pow cubic2Cbrt2 k))))) ∧
    ((∀ k : ℕ, ((cubic2ModPi2Step cubic2Pi3)^[k])
        (cubic2Add cubic2One (cubic2Pow cubic2Cbrt2 k)) =
        cubic2Add cubic2One (cubic2Pow cubic2Pi3 k) ∧
        cubic2Norm (cubic2Pow cubic2Pi3 k) = 3 ^ k) ∧
      (∀ B : ℤ, ∃ k : ℕ, B < cubic2TrPos (((cubic2ModPi2Step cubic2Pi3)^[k])
        (cubic2Add cubic2One (cubic2Pow cubic2Cbrt2 k))))) ∧
    (∀ k : ℕ, ((cubic2ModPi2Step (3, 0, 0))^[3 * k]) (1 + 2 ^ k, 0, 0) = (1 + 3 ^ k, 0, 0) ∧
      cubic2Norm (1 + 2 ^ k, 0, 0) = (1 + 2 ^ k) ^ 3 ∧
      cubic2Norm (1 + 3 ^ k, 0, 0) = (1 + 3 ^ k) ^ 3) := by
  have h1_conv : ∀ x : Cubic2, ∃ k : ℕ, ((cubic2ModPi2Step cubic2One)^[k]) x ∈ cubic2Pi2OneAttractors :=
    orbit_reaches_of_tr_drop (cubic2ModPi2Step cubic2One) cubic2TrPos
      (fun y => y ∈ cubic2Pi2OneAttractors) 90 cubic2TrPos_nonneg
      (fun x hx => ⟨1, by simpa using cubic2_pi2_m_drop cubic2One (Or.inl rfl) x hx⟩)
      (cubic2_pi2_box_conv cubic2One cubic2Pi2OneAttractors 8 checkPi2Range1_true)
  have hn1_conv : ∀ x : Cubic2,
      ∃ k : ℕ, ((cubic2ModPi2Step (cubic2Neg cubic2One))^[k]) x ∈ cubic2Pi2Neg1Attractors :=
    orbit_reaches_of_tr_drop (cubic2ModPi2Step (cubic2Neg cubic2One)) cubic2TrPos
      (fun y => y ∈ cubic2Pi2Neg1Attractors) 90 cubic2TrPos_nonneg
      (fun x hx => ⟨1, by simpa using cubic2_pi2_m_drop (cubic2Neg cubic2One) (Or.inr rfl) x hx⟩)
      (cubic2_pi2_box_conv (cubic2Neg cubic2One) cubic2Pi2Neg1Attractors 12 checkPi2RangeNeg1_true)
  have heps_inv_orbit : ∀ k : ℕ, ((cubic2ModPi2Step cubic2EpsInv)^[k])
      (cubic2Add (cubic2Neg cubic2One) (cubic2Pow cubic2Cbrt2 k)) =
      cubic2Add (cubic2Neg cubic2One) (cubic2Pow cubic2EpsInv k) := by
    refine cubic2_telescoping (cubic2ModPi2Step cubic2EpsInv) (cubic2Neg cubic2One) cubic2EpsInv cubic2Cbrt2 ?_
    intro q
    rw [cubic2ModPi2_shift (by decide)]
    have h0 : cubic2ModPi2Step cubic2EpsInv (cubic2Neg cubic2One) = cubic2Neg cubic2One := by decide
    rw [h0]
  have hpi3_orbit : ∀ k : ℕ, ((cubic2ModPi2Step cubic2Pi3)^[k])
      (cubic2Add cubic2One (cubic2Pow cubic2Cbrt2 k)) =
      cubic2Add cubic2One (cubic2Pow cubic2Pi3 k) := by
    refine cubic2_telescoping (cubic2ModPi2Step cubic2Pi3) cubic2One cubic2Pi3 cubic2Cbrt2 ?_
    intro q
    rw [cubic2ModPi2_shift (by decide)]
    have h0 : cubic2ModPi2Step cubic2Pi3 cubic2One = cubic2One := by decide
    rw [h0]
  have heps_unb : ∀ B : ℤ, ∃ k : ℕ, B < cubic2TrPos (((cubic2ModPi2Step cubic2EpsInv)^[k])
      (cubic2Add (cubic2Neg cubic2One) (cubic2Pow cubic2Cbrt2 k))) := by
    intro B
    obtain ⟨α, _, hα, _, ha1, _, _, _, _, _⟩ := real_cbrt2_and_cbrt3_exist
    obtain ⟨k, hk⟩ := cubic2_unbounded_of_sigma2Sq cubic2EpsInv (cubic2Neg cubic2One) ⟨α, hα, by
      dsimp [cubic2Sigma2Sq, cubic2EpsInv]; push_cast
      have hid : ((-1 : ℝ) - (1 * α + 0 * α ^ 2) / 2) ^ 2 +
          3 / 4 * (1 * α - 0 * α ^ 2) ^ 2 = 1 + α + α ^ 2 := by ring
      nlinarith⟩ B
    exact ⟨k, by rw [heps_inv_orbit k]; exact hk⟩
  have hpi3_unb : ∀ B : ℤ, ∃ k : ℕ, B < cubic2TrPos (((cubic2ModPi2Step cubic2Pi3)^[k])
      (cubic2Add cubic2One (cubic2Pow cubic2Cbrt2 k))) := by
    intro B
    obtain ⟨α, _, hα, _, ha1, _, _, _, _, _⟩ := real_cbrt2_and_cbrt3_exist
    obtain ⟨k, hk⟩ := cubic2_unbounded_of_sigma1 cubic2Pi3 cubic2One ⟨α, hα, by
      dsimp [cubic2Sigma1, cubic2Pi3]; push_cast; linarith⟩ B
    exact ⟨k, by rw [hpi3_orbit k]; exact hk⟩
  have h3_orbit : ∀ k : ℕ, ((cubic2ModPi2Step (3, 0, 0))^[3 * k]) (1 + 2 ^ k, 0, 0) =
      (1 + 3 ^ k, 0, 0) := by
    suffices h : ∀ j s : ℕ,
        ((cubic2ModPi2Step (3, 0, 0))^[3 * j]) (1 + (3 : ℤ) ^ s * (2 : ℤ) ^ j, 0, 0) =
          (1 + (3 : ℤ) ^ (s + j), 0, 0) from fun k => by
      simpa using h k 0
    intro j
    induction j with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      have h3 : 3 * (k + 1) = 3 * k + 3 := by ring
      rw [h3, Function.iterate_add_apply]
      have hdiv3 : ((cubic2ModPi2Step (3, 0, 0))^[3]) (1 + (3 : ℤ) ^ s * (2 : ℤ) ^ (k + 1), 0, 0) =
          (1 + (3 : ℤ) ^ (s + 1) * (2 : ℤ) ^ k, 0, 0) := by
        set M : ℤ := (3 : ℤ) ^ s * (2 : ℤ) ^ k
        have hM1 : (3 : ℤ) ^ s * (2 : ℤ) ^ (k + 1) = 2 * M := by dsimp [M]; ring
        have hM2 : (3 : ℤ) ^ (s + 1) * (2 : ℤ) ^ k = 3 * M := by dsimp [M]; ring
        rw [hM1, hM2]
        have hodd : cubic2IsDivPi2 (1 + 2 * M, 0, 0) = false := by
          dsimp [cubic2IsDivPi2]; exact decide_eq_false (by omega)
        have hs1 : cubic2ModPi2Step (3, 0, 0) (1 + 2 * M, 0, 0) = (0, 0, 1 + 3 * M) := by
          unfold cubic2ModPi2Step
          simp only [hodd, Bool.false_eq_true, ↓reduceIte]
          dsimp [cubic2Mul, cubic2Sub, cubic2RemPi2, cubic2DivPi2]
          simp only [zero_mul, add_zero]
          have h3 : (3 * (1 + 2 * M) - (3 * (1 + 2 * M)) % 2) / 2 = 1 + 3 * M := by omega
          exact Prod.ext (by ring) (Prod.ext (by ring) h3)
        have hs2 : cubic2ModPi2Step (3, 0, 0) (0, 0, 1 + 3 * M) = (0, 1 + 3 * M, 0) := by
          unfold cubic2ModPi2Step; simp [cubic2IsDivPi2, cubic2DivPi2]
        have hs3 : cubic2ModPi2Step (3, 0, 0) (0, 1 + 3 * M, 0) = (1 + 3 * M, 0, 0) := by
          unfold cubic2ModPi2Step; simp [cubic2IsDivPi2, cubic2DivPi2]
        change cubic2ModPi2Step (3, 0, 0)
            (cubic2ModPi2Step (3, 0, 0) (cubic2ModPi2Step (3, 0, 0) (1 + 2 * M, 0, 0))) = _
        rw [hs1, hs2, hs3]
      rw [hdiv3, ih (s + 1), Nat.add_right_comm, Nat.add_assoc]
  have hpi3_norm : ∀ k : ℕ, cubic2Norm (cubic2Pow cubic2Pi3 k) = 3 ^ k := by
    intro k; induction k with
    | zero => decide
    | succ j ih => rw [cubic2Pow, cubic2Norm_mul, ih, show cubic2Norm cubic2Pi3 = 3 by decide]; ring
  refine ⟨⟨by decide, by decide, by decide, h1_conv⟩,
    ⟨by decide, by decide, by decide, hn1_conv⟩,
    ⟨fun k => ⟨heps_inv_orbit k, cubic2EpsInv_height_explosion.1 k⟩, heps_unb⟩,
    ⟨fun k => ⟨hpi3_orbit k, hpi3_norm k⟩, hpi3_unb⟩,
    fun k => ⟨h3_orbit k, by dsimp [cubic2Norm]; ring, by dsimp [cubic2Norm]; ring⟩⟩

-- ----------------------------------------------------------------------------
-- 3B. `ℤ[∛2] mod (1 + ∛2)` (`N(1 + ∛2) = 3`, all 3 conjugates `> 1`)
-- ----------------------------------------------------------------------------

def cubic2RemPi3 (x : Cubic2) : Cubic2 := ((x.1 - x.2.1 + x.2.2) % 3, 0, 0)

def cubic2DivPi3 (x : Cubic2) : Cubic2 :=
  let p := cubic2Mul x (1, -1, 1)
  (p.1 / 3, p.2.1 / 3, p.2.2 / 3)

def cubic2IsDivPi3 (x : Cubic2) : Bool := decide ((x.1 - x.2.1 + x.2.2) % 3 = 0)

def cubic2ModPi3Step (m x : Cubic2) : Cubic2 :=
  if cubic2IsDivPi3 x then cubic2DivPi3 x
  else
    let mx := cubic2Mul m x
    cubic2DivPi3 (cubic2Sub mx (cubic2RemPi3 mx))

def cubic2Pi3OneAttractors : List Cubic2 :=
  [(0, 0, 0), (0, 0, -1), (-1, 0, 0), (-1, 1, -1), (1, -1, 0), (1, 0, -1)]

def cubic2Pi3Neg1Attractors : List Cubic2 :=
  [(0, 0, 0), (-2, 1, 0), (0, 1, -1)]

theorem cubic2ModPi3_shift {m x q : Cubic2} (hx : cubic2IsDivPi3 x = false) :
    cubic2ModPi3Step m (cubic2Add x (cubic2Mul cubic2Pi3 q)) =
      cubic2Add (cubic2ModPi3Step m x) (cubic2Mul m q) := by
  have hx_nd : (x.1 - x.2.1 + x.2.2) % 3 ≠ 0 := by
    dsimp [cubic2IsDivPi3] at hx; exact of_decide_eq_false hx
  have hadd_false : cubic2IsDivPi3 (cubic2Add x (cubic2Mul cubic2Pi3 q)) = false := by
    dsimp [cubic2IsDivPi3, cubic2Add, cubic2Mul, cubic2Pi3]
    exact decide_eq_false (by omega)
  unfold cubic2ModPi3Step
  simp only [hx, hadd_false, Bool.false_eq_true, ↓reduceIte]
  have hcomm : cubic2Mul m (cubic2Add x (cubic2Mul cubic2Pi3 q)) =
      cubic2Add (cubic2Mul m x) (cubic2Mul cubic2Pi3 (cubic2Mul m q)) := by
    rw [cubic2Mul_add, ← cubic2Mul_assoc, cubic2Mul_comm m cubic2Pi3, cubic2Mul_assoc]
  rw [hcomm]
  have hrem : cubic2RemPi3 (cubic2Add (cubic2Mul m x) (cubic2Mul cubic2Pi3 (cubic2Mul m q))) =
      cubic2RemPi3 (cubic2Mul m x) := by
    rcases cubic2Mul m x with ⟨a, b, c⟩; rcases cubic2Mul m q with ⟨u, v, w⟩
    dsimp [cubic2RemPi3, cubic2Add, cubic2Mul, cubic2Pi3]
    exact Prod.ext (by omega) rfl
  have hsub : cubic2Sub (cubic2Add (cubic2Mul m x) (cubic2Mul cubic2Pi3 (cubic2Mul m q)))
      (cubic2RemPi3 (cubic2Mul m x)) =
      cubic2Add (cubic2Sub (cubic2Mul m x) (cubic2RemPi3 (cubic2Mul m x)))
        (cubic2Mul cubic2Pi3 (cubic2Mul m q)) := by
    rcases cubic2Mul m x with ⟨a, b, c⟩; rcases cubic2Mul m q with ⟨u, v, w⟩
    rcases cubic2RemPi3 (a, b, c) with ⟨r, s, t⟩
    dsimp [cubic2Sub, cubic2Add]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have hdiv : ∀ p r : Cubic2,
      cubic2DivPi3 (cubic2Add p (cubic2Mul cubic2Pi3 r)) =
        cubic2Add (cubic2DivPi3 p) r := by
    rintro ⟨p1, p2, p3⟩ ⟨r1, r2, r3⟩
    dsimp [cubic2DivPi3, cubic2Add, cubic2Mul, cubic2Pi3]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [show (p1 * 1 + 2 * (p2 * 1 + p3 * -1)) / 3 + r1 =
          (p1 * 1 + 2 * (p2 * 1 + p3 * -1) + 3 * r1) / 3 from by omega]
      congr 1; ring
    · rw [show (p1 * -1 + p2 * 1 + 2 * p3 * 1) / 3 + r2 =
          (p1 * -1 + p2 * 1 + 2 * p3 * 1 + 3 * r2) / 3 from by omega]
      congr 1; ring
    · rw [show (p1 * 1 + p2 * -1 + p3 * 1) / 3 + r3 =
          (p1 * 1 + p2 * -1 + p3 * 1 + 3 * r3) / 3 from by omega]
      congr 1; ring
  rw [hrem, hsub, hdiv]

theorem cubic2TrPos_divPi3_le (x : Cubic2) (hx : (x.1 - x.2.1 + x.2.2) % 3 = 0) :
    9 * cubic2TrPos (cubic2DivPi3 x) ≤ 7 * cubic2TrPos x := by
  rcases x with ⟨a, b, c⟩
  dsimp only at hx
  dsimp [cubic2DivPi3, cubic2Mul]
  set p1 := a * 1 + 2 * (b * 1 + c * (-1))
  set p2 := a * (-1) + b * 1 + 2 * c * 1
  set p3 := a * 1 + b * (-1) + c * 1
  have hp1 : 3 * (p1 / 3) = p1 := by
    dsimp [p1]
    rw [show a * 1 + 2 * (b * 1 + c * (-1)) = (a - b + c) + 3 * (b - c) by ring]
    omega
  have hp2 : 3 * (p2 / 3) = p2 := by
    dsimp [p2]
    rw [show a * (-1) + b * 1 + 2 * c * 1 = -(a - b + c) + 3 * c by ring]
    omega
  have hp3 : 3 * (p3 / 3) = p3 := by
    dsimp [p3]
    rw [show a * 1 + b * (-1) + c * 1 = a - b + c by ring]
    omega
  change 9 * cubic2TrPos (p1 / 3, p2 / 3, p3 / 3) ≤ 7 * cubic2TrPos (a, b, c)
  have h1 : 9 * (p1 / 3) ^ 2 = p1 ^ 2 := by (conv_rhs => rw [← hp1]); ring
  have h2 : 9 * (p2 / 3) ^ 2 = p2 ^ 2 := by (conv_rhs => rw [← hp2]); ring
  have h3 : 9 * (p3 / 3) ^ 2 = p3 ^ 2 := by (conv_rhs => rw [← hp3]); ring
  have h9 : 9 * cubic2TrPos (p1 / 3, p2 / 3, p3 / 3) =
      5 * p1 ^ 2 + 8 * p2 ^ 2 + 13 * p3 ^ 2 := by
    dsimp [cubic2TrPos]; linarith
  rw [h9]
  dsimp [cubic2TrPos, p1, p2, p3]
  have hsos : 9 * (7 * (5 * a ^ 2 + 8 * b ^ 2 + 13 * c ^ 2) -
      (5 * (a * 1 + 2 * (b * 1 + c * (-1))) ^ 2 +
        8 * (a * (-1) + b * 1 + 2 * c * 1) ^ 2 +
        13 * (a * 1 + b * (-1) + c * 1) ^ 2)) =
      (9 * a + 11 * b + 13 * c) ^ 2 + 10 * (b + c) ^ 2 + 4 * b ^ 2 + 55 * c ^ 2 := by ring
  have hnn : 0 ≤ 9 * (7 * (5 * a ^ 2 + 8 * b ^ 2 + 13 * c ^ 2) -
      (5 * (a * 1 + 2 * (b * 1 + c * (-1))) ^ 2 +
        8 * (a * (-1) + b * 1 + 2 * c * 1) ^ 2 +
        13 * (a * 1 + b * (-1) + c * 1) ^ 2)) := by
    rw [hsos]; positivity
  linarith

private def pi3BoxFn (m : Cubic2) (att : List Cubic2) (maxk : ℕ) (x : Cubic2) : Bool :=
  if decide (cubic2TrPos x ≤ 100) then
    reachesPred (cubic2ModPi3Step m) (fun y => decide (y ∈ att)) x maxk
  else if decide (5 * x.1 ^ 2 - 70 * (x.1.natAbs : ℤ) + 8 * x.2.1 ^ 2 + 13 * x.2.2 ^ 2 ≤ 70) then
    dropIn3 (cubic2ModPi3Step m) cubic2TrPos x
  else true

private theorem checkPi3_1_a :
    checkBox3 (-14) 10 (-6) 13 (-4) 9 (pi3BoxFn cubic2One cubic2Pi3OneAttractors 14) = true := by
  decide
private theorem checkPi3_1_b :
    checkBox3 (-4) 10 (-6) 13 (-4) 9 (pi3BoxFn cubic2One cubic2Pi3OneAttractors 14) = true := by
  decide
private theorem checkPi3_1_c :
    checkBox3 6 9 (-6) 13 (-4) 9 (pi3BoxFn cubic2One cubic2Pi3OneAttractors 14) = true := by
  decide

private theorem checkPi3_n1_a :
    checkBox3 (-14) 10 (-6) 13 (-4) 9
      (pi3BoxFn (cubic2Neg cubic2One) cubic2Pi3Neg1Attractors 14) = true := by
  decide
private theorem checkPi3_n1_b :
    checkBox3 (-4) 10 (-6) 13 (-4) 9
      (pi3BoxFn (cubic2Neg cubic2One) cubic2Pi3Neg1Attractors 14) = true := by
  decide
private theorem checkPi3_n1_c :
    checkBox3 6 9 (-6) 13 (-4) 9
      (pi3BoxFn (cubic2Neg cubic2One) cubic2Pi3Neg1Attractors 14) = true := by
  decide

private theorem cubic2_pi3_m_conv (m : Cubic2) (hm : m = cubic2One ∨ m = cubic2Neg cubic2One)
    (att : List Cubic2)
    (h1 : checkBox3 (-14) 10 (-6) 13 (-4) 9 (pi3BoxFn m att 14) = true)
    (h2 : checkBox3 (-4) 10 (-6) 13 (-4) 9 (pi3BoxFn m att 14) = true)
    (h3 : checkBox3 6 9 (-6) 13 (-4) 9 (pi3BoxFn m att 14) = true) :
    ∀ x : Cubic2, ∃ k : ℕ, ((cubic2ModPi3Step m)^[k]) x ∈ att := by
  refine orbit_reaches_of_tr_drop (cubic2ModPi3Step m) cubic2TrPos (fun y => y ∈ att) 100
    cubic2TrPos_nonneg ?_ ?_
  · intro ⟨a, b, c⟩ hgt
    by_cases hres : 5 * a ^ 2 - 70 * (a.natAbs : ℤ) + 8 * b ^ 2 + 13 * c ^ 2 ≤ 70
    · have haabs : -(a.natAbs : ℤ) ≤ a ∧ a ≤ (a.natAbs : ℤ) := by omega
      have ha_sq : (a.natAbs : ℤ) ^ 2 = a ^ 2 := Int.natAbs_sq a
      have hcomp : 5 * ((a.natAbs : ℤ) - 7) ^ 2 + 8 * b ^ 2 + 13 * c ^ 2 ≤ 315 := by linarith
      have ha_bd : -14 ≤ a ∧ a < 15 := by
        have hnat : (a.natAbs : ℤ) ≤ 14 := by
          by_contra hge
          have h15 : 15 ≤ (a.natAbs : ℤ) := by omega
          have hsq : 64 ≤ ((a.natAbs : ℤ) - 7) ^ 2 := by nlinarith
          nlinarith [sq_nonneg b, sq_nonneg c]
        omega
      have hb_bd : -6 ≤ b ∧ b < 7 := by
        have hsq : 8 * b ^ 2 ≤ 315 := by nlinarith [sq_nonneg ((a.natAbs : ℤ) - 7), sq_nonneg c]
        constructor
        · by_contra hlt
          have h7 : b ≤ -7 := by omega
          nlinarith
        · by_contra hge
          have h7 : 7 ≤ b := by omega
          nlinarith
      have hc_bd : -4 ≤ c ∧ c < 5 := by
        have hsq : 13 * c ^ 2 ≤ 315 := by nlinarith [sq_nonneg ((a.natAbs : ℤ) - 7), sq_nonneg b]
        constructor
        · by_contra hlt
          have h5 : c ≤ -5 := by omega
          nlinarith
        · by_contra hge
          have h5 : 5 ≤ c := by omega
          nlinarith
      have hbox : pi3BoxFn m att 14 (a, b, c) = true := by
        by_cases ha1 : a < -4
        · exact checkBox3_sound (-14) 10 (-6) 13 (-4) 9 _ h1 a b c ha_bd.1 (by omega)
            hb_bd.1 hb_bd.2 hc_bd.1 hc_bd.2
        · by_cases ha2 : a < 6
          · exact checkBox3_sound (-4) 10 (-6) 13 (-4) 9 _ h2 a b c (by omega) (by omega)
              hb_bd.1 hb_bd.2 hc_bd.1 hc_bd.2
          · exact checkBox3_sound 6 9 (-6) 13 (-4) 9 _ h3 a b c (by omega) ha_bd.2
              hb_bd.1 hb_bd.2 hc_bd.1 hc_bd.2
      dsimp [pi3BoxFn] at hbox
      have hdt2 : decide (cubic2TrPos (a, b, c) ≤ 100) = false := decide_eq_false (by omega)
      have hdt1 : decide (5 * a ^ 2 - 70 * (a.natAbs : ℤ) + 8 * b ^ 2 + 13 * c ^ 2 ≤ 70) = true :=
        decide_eq_true hres
      simp only [hdt2, hdt1, Bool.false_eq_true, ↓reduceIte] at hbox
      exact dropIn3_sound (cubic2ModPi3Step m) cubic2TrPos (a, b, c) hbox
    · refine ⟨1, ?_⟩
      simp only [Function.iterate_one]
      by_cases hdiv : cubic2IsDivPi3 (a, b, c) = true
      · unfold cubic2ModPi3Step
        simp only [hdiv, ↓reduceIte]
        have hmod : (a - b + c) % 3 = 0 := of_decide_eq_true (by simpa [cubic2IsDivPi3] using hdiv)
        have hle := cubic2TrPos_divPi3_le (a, b, c) hmod
        have hpos : 0 < cubic2TrPos (a, b, c) := by omega
        omega
      · have hbf : cubic2IsDivPi3 (a, b, c) = false := Bool.eq_false_iff.mpr hdiv
        unfold cubic2ModPi3Step
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hsub : ((cubic2Sub (cubic2Mul m (a, b, c))
            (cubic2RemPi3 (cubic2Mul m (a, b, c)))).1 -
            (cubic2Sub (cubic2Mul m (a, b, c)) (cubic2RemPi3 (cubic2Mul m (a, b, c)))).2.1 +
            (cubic2Sub (cubic2Mul m (a, b, c))
              (cubic2RemPi3 (cubic2Mul m (a, b, c)))).2.2) % 3 = 0 := by
          dsimp [cubic2Sub, cubic2RemPi3]; omega
        have hle := cubic2TrPos_divPi3_le _ hsub
        have hstep : cubic2TrPos (cubic2Sub (cubic2Mul m (a, b, c))
            (cubic2RemPi3 (cubic2Mul m (a, b, c)))) ≤
            cubic2TrPos (a, b, c) + 20 * (a.natAbs : ℤ) + 20 := by
          have hsub_rem : ∀ z : Cubic2,
              cubic2TrPos (cubic2Sub z (cubic2RemPi3 z)) ≤
                cubic2TrPos z + 20 * (z.1.natAbs : ℤ) + 20 := by
            rintro ⟨u, v, w⟩
            dsimp [cubic2Sub, cubic2RemPi3, cubic2TrPos]
            have hr : (u - v + w) % 3 = 0 ∨ (u - v + w) % 3 = 1 ∨ (u - v + w) % 3 = 2 := by omega
            have huabs : -(u.natAbs : ℤ) ≤ u ∧ u ≤ (u.natAbs : ℤ) := by omega
            rcases hr with hr0 | hr1 | hr2
            · rw [hr0]; simp only [sub_zero]; nlinarith [huabs.1, huabs.2]
            · rw [hr1]; nlinarith [huabs.1, huabs.2]
            · rw [hr2]; nlinarith [huabs.1, huabs.2]
          have hrem := hsub_rem (cubic2Mul m (a, b, c))
          have hmx : cubic2TrPos (cubic2Mul m (a, b, c)) = cubic2TrPos (a, b, c) ∧
              (cubic2Mul m (a, b, c)).1.natAbs = a.natAbs := by
            rcases hm with rfl | rfl
            · dsimp [cubic2Mul, cubic2One, cubic2TrPos]
              refine ⟨by ring, ?_⟩
              have h1 : 1 * a + 2 * (0 * c + 0 * b) = a := by ring
              rw [h1]
            · dsimp [cubic2Mul, cubic2Neg, cubic2One, cubic2TrPos]
              refine ⟨by ring, ?_⟩
              have h1 : -1 * a + 2 * (0 * c + 0 * b) = -a := by ring
              rw [h1, Int.natAbs_neg]
          rw [hmx.1, hmx.2] at hrem
          exact hrem
        have ha_sq : (a.natAbs : ℤ) ^ 2 = a ^ 2 := Int.natAbs_sq a
        dsimp [cubic2TrPos] at hres hle hstep hgt ⊢
        linarith
  · intro ⟨a, b, c⟩ hle
    have hb := cubic2TrPos_coord_bounds (a, b, c) 100 hle
    have ha_bd := int_sq_le_interval 5 (by norm_num) 100 (-4) 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) a hb.1
    have hb_bd := int_sq_le_interval 8 (by norm_num) 100 (-3) 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b hb.2.1
    have hc_bd := int_sq_le_interval 13 (by norm_num) 100 (-2) 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) c hb.2.2
    have hbox := checkBox3_sound (-4) 10 (-6) 13 (-4) 9 _ h2 a b c
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp [pi3BoxFn] at hbox
    have hdt : decide (cubic2TrPos (a, b, c) ≤ 100) = true := decide_eq_true hle
    simp only [hdt, ↓reduceIte] at hbox
    obtain ⟨k, hk⟩ := reachesPred_sound (cubic2ModPi3Step m) (fun y => decide (y ∈ att)) _
      (a, b, c) hbox
    exact ⟨k, of_decide_eq_true hk⟩

theorem cubic2ModPi3_classification :
    (cubic2Pi3OneAttractors.length = 6 ∧ cubic2Pi3OneAttractors.Nodup ∧
      (∀ u ∈ cubic2Pi3OneAttractors, cubic2ModPi3Step cubic2One u ∈ cubic2Pi3OneAttractors) ∧
      (∀ x : Cubic2, ∃ k : ℕ, ((cubic2ModPi3Step cubic2One)^[k]) x ∈ cubic2Pi3OneAttractors)) ∧
    (cubic2Pi3Neg1Attractors.length = 3 ∧ cubic2Pi3Neg1Attractors.Nodup ∧
      (∀ u ∈ cubic2Pi3Neg1Attractors, cubic2ModPi3Step (cubic2Neg cubic2One) u ∈ cubic2Pi3Neg1Attractors) ∧
      (∀ x : Cubic2, ∃ k : ℕ,
        ((cubic2ModPi3Step (cubic2Neg cubic2One))^[k]) x ∈ cubic2Pi3Neg1Attractors)) ∧
    ((∀ k : ℕ, ((cubic2ModPi3Step cubic2EpsInv)^[k])
        (cubic2Add (cubic2Neg cubic2One) (cubic2Pow cubic2Pi3 k)) =
        cubic2Add (cubic2Neg cubic2One) (cubic2Pow cubic2EpsInv k)) ∧
      (∀ B : ℤ, ∃ k : ℕ, B < cubic2TrPos (((cubic2ModPi3Step cubic2EpsInv)^[k])
        (cubic2Add (cubic2Neg cubic2One) (cubic2Pow cubic2Pi3 k))))) ∧
    ((∀ k : ℕ, ((cubic2ModPi3Step cubic2Eps)^[k])
        (cubic2Add cubic2Cbrt2 (cubic2Pow cubic2Pi3 k)) =
        cubic2Add cubic2Cbrt2 (cubic2Pow cubic2Eps k)) ∧
      (∀ B : ℤ, ∃ k : ℕ, B < cubic2TrPos (((cubic2ModPi3Step cubic2Eps)^[k])
        (cubic2Add cubic2Cbrt2 (cubic2Pow cubic2Pi3 k))))) ∧
    (∀ k : ℕ, ((cubic2ModPi3Step (2, 0, 0))^[k])
        (cubic2Add (cubic2Neg cubic2Eps) (cubic2Pow cubic2Pi3 k)) =
        cubic2Add (cubic2Neg cubic2Eps) (cubic2Pow (2, 0, 0) k) ∧
      cubic2Norm (cubic2Pow cubic2Pi3 k) = 3 ^ k ∧
      cubic2Norm (cubic2Pow (2, 0, 0) k) = 8 ^ k) := by
  have heps_inv_orbit : ∀ k : ℕ, ((cubic2ModPi3Step cubic2EpsInv)^[k])
      (cubic2Add (cubic2Neg cubic2One) (cubic2Pow cubic2Pi3 k)) =
      cubic2Add (cubic2Neg cubic2One) (cubic2Pow cubic2EpsInv k) := by
    refine cubic2_telescoping (cubic2ModPi3Step cubic2EpsInv) (cubic2Neg cubic2One) cubic2EpsInv cubic2Pi3 ?_
    intro q
    rw [cubic2ModPi3_shift (by decide)]
    have h0 : cubic2ModPi3Step cubic2EpsInv (cubic2Neg cubic2One) = cubic2Neg cubic2One := by decide
    rw [h0]
  have heps_orbit : ∀ k : ℕ, ((cubic2ModPi3Step cubic2Eps)^[k])
      (cubic2Add cubic2Cbrt2 (cubic2Pow cubic2Pi3 k)) =
      cubic2Add cubic2Cbrt2 (cubic2Pow cubic2Eps k) := by
    refine cubic2_telescoping (cubic2ModPi3Step cubic2Eps) cubic2Cbrt2 cubic2Eps cubic2Pi3 ?_
    intro q
    rw [cubic2ModPi3_shift (by decide)]
    have h0 : cubic2ModPi3Step cubic2Eps cubic2Cbrt2 = cubic2Cbrt2 := by decide
    rw [h0]
  have h2_orbit : ∀ k : ℕ, ((cubic2ModPi3Step (2, 0, 0))^[k])
      (cubic2Add (cubic2Neg cubic2Eps) (cubic2Pow cubic2Pi3 k)) =
      cubic2Add (cubic2Neg cubic2Eps) (cubic2Pow (2, 0, 0) k) := by
    refine cubic2_telescoping (cubic2ModPi3Step (2, 0, 0)) (cubic2Neg cubic2Eps) (2, 0, 0) cubic2Pi3 ?_
    intro q
    rw [cubic2ModPi3_shift (by decide)]
    have h0 : cubic2ModPi3Step (2, 0, 0) (cubic2Neg cubic2Eps) = cubic2Neg cubic2Eps := by decide
    rw [h0]
  have heps_inv_unb : ∀ B : ℤ, ∃ k : ℕ, B < cubic2TrPos (((cubic2ModPi3Step cubic2EpsInv)^[k])
      (cubic2Add (cubic2Neg cubic2One) (cubic2Pow cubic2Pi3 k))) := by
    intro B
    obtain ⟨α, _, hα, _, ha1, _, _, _, _, _⟩ := real_cbrt2_and_cbrt3_exist
    obtain ⟨k, hk⟩ := cubic2_unbounded_of_sigma2Sq cubic2EpsInv (cubic2Neg cubic2One) ⟨α, hα, by
      dsimp [cubic2Sigma2Sq, cubic2EpsInv]; push_cast
      have hid : ((-1 : ℝ) - (1 * α + 0 * α ^ 2) / 2) ^ 2 +
          3 / 4 * (1 * α - 0 * α ^ 2) ^ 2 = 1 + α + α ^ 2 := by ring
      nlinarith⟩ B
    exact ⟨k, by rw [heps_inv_orbit k]; exact hk⟩
  have heps_unb : ∀ B : ℤ, ∃ k : ℕ, B < cubic2TrPos (((cubic2ModPi3Step cubic2Eps)^[k])
      (cubic2Add cubic2Cbrt2 (cubic2Pow cubic2Pi3 k))) := by
    intro B
    obtain ⟨α, _, hα, _, ha1, _, _, _, _, _⟩ := real_cbrt2_and_cbrt3_exist
    obtain ⟨k, hk⟩ := cubic2_unbounded_of_sigma1 cubic2Eps cubic2Cbrt2 ⟨α, hα, by
      dsimp [cubic2Sigma1, cubic2Eps]; push_cast; nlinarith⟩ B
    exact ⟨k, by rw [heps_orbit k]; exact hk⟩
  have hpi3_norm : ∀ k : ℕ, cubic2Norm (cubic2Pow cubic2Pi3 k) = 3 ^ k := by
    intro k; induction k with
    | zero => decide
    | succ j ih => rw [cubic2Pow, cubic2Norm_mul, ih, show cubic2Norm cubic2Pi3 = 3 by decide]; ring
  have h2_norm : ∀ k : ℕ, cubic2Norm (cubic2Pow (2, 0, 0) k) = 8 ^ k := by
    intro k; induction k with
    | zero => decide
    | succ j ih => rw [cubic2Pow, cubic2Norm_mul, ih, show cubic2Norm (2, 0, 0) = 8 by decide]; ring
  refine ⟨⟨by decide, by decide, by decide,
      cubic2_pi3_m_conv cubic2One (Or.inl rfl) cubic2Pi3OneAttractors
        checkPi3_1_a checkPi3_1_b checkPi3_1_c⟩,
    ⟨by decide, by decide, by decide,
      cubic2_pi3_m_conv (cubic2Neg cubic2One) (Or.inr rfl) cubic2Pi3Neg1Attractors
        checkPi3_n1_a checkPi3_n1_b checkPi3_n1_c⟩,
    ⟨heps_inv_orbit, heps_inv_unb⟩,
    ⟨heps_orbit, heps_unb⟩,
    fun k => ⟨h2_orbit k, hpi3_norm k, h2_norm k⟩⟩

-- ----------------------------------------------------------------------------
-- 3C. `ℤ[∛3] mod ∛3` (`N(∛3) = 3`, all 3 conjugates `> 1`; `m = ∛3 - 1` `N = 2` escapes)
-- ----------------------------------------------------------------------------

def cubic3RemPi3 (x : Cubic3) : Cubic3 := (x.1 % 3, 0, 0)
def cubic3DivPi3 (x : Cubic3) : Cubic3 := (x.2.1, x.2.2, x.1 / 3)
def cubic3IsDivPi3 (x : Cubic3) : Bool := decide (x.1 % 3 = 0)

def cubic3ModPi3Step (m x : Cubic3) : Cubic3 :=
  if cubic3IsDivPi3 x then cubic3DivPi3 x
  else
    let mx := cubic3Mul m x
    cubic3DivPi3 (cubic3Sub mx (cubic3RemPi3 mx))

def cubic3Pi3OneAttractors : List Cubic3 :=
  [(-1, -1, -1), (-1, -1, 0), (-1, 0, -1), (-1, 0, 0),
   (0, -1, -1), (0, -1, 0), (0, 0, -1), (0, 0, 0)]

def cubic3Pi3Neg1Attractors : List Cubic3 :=
  [(0, 0, 0), (0, 1, -1), (1, -1, 0), (1, 0, -1)]

theorem cubic3ModPi3_shift {m x q : Cubic3} (hx : cubic3IsDivPi3 x = false) :
    cubic3ModPi3Step m (cubic3Add x (cubic3Mul cubic3Cbrt3 q)) =
      cubic3Add (cubic3ModPi3Step m x) (cubic3Mul m q) := by
  have hx_nd : x.1 % 3 ≠ 0 := by
    dsimp [cubic3IsDivPi3] at hx; exact of_decide_eq_false hx
  have hadd_false : cubic3IsDivPi3 (cubic3Add x (cubic3Mul cubic3Cbrt3 q)) = false := by
    dsimp [cubic3IsDivPi3, cubic3Add, cubic3Mul, cubic3Cbrt3]
    exact decide_eq_false (by omega)
  unfold cubic3ModPi3Step
  simp only [hx, hadd_false, Bool.false_eq_true, ↓reduceIte]
  have hcomm : cubic3Mul m (cubic3Add x (cubic3Mul cubic3Cbrt3 q)) =
      cubic3Add (cubic3Mul m x) (cubic3Mul cubic3Cbrt3 (cubic3Mul m q)) := by
    rw [cubic3Mul_add, ← cubic3Mul_assoc, cubic3Mul_comm m cubic3Cbrt3, cubic3Mul_assoc]
  rw [hcomm]
  rcases cubic3Mul m x with ⟨a, b, c⟩; rcases cubic3Mul m q with ⟨u, v, w⟩
  dsimp [cubic3Add, cubic3Mul, cubic3Cbrt3, cubic3DivPi3, cubic3Sub, cubic3RemPi3]
  simp only [one_mul, zero_mul, add_zero, zero_add]
  rw [show (a + 3 * w) % 3 = a % 3 from by omega]
  have h3 : (a + 3 * w - a % 3) / 3 = (a - a % 3) / 3 + w := by omega
  exact Prod.ext (by ring) (Prod.ext (by ring) h3)

theorem cubic3TrPos_divPi3_le (x : Cubic3) (hx : x.1 % 3 = 0) :
    2 * cubic3TrPos (cubic3DivPi3 x) ≤ cubic3TrPos x := by
  rcases x with ⟨a, b, c⟩
  obtain ⟨a', ha'⟩ : ∃ a', a = 3 * a' := ⟨a / 3, by omega⟩
  subst ha'
  dsimp [cubic3DivPi3, cubic3TrPos]
  have hdiv : 3 * a' / 3 = a' := by omega
  rw [hdiv]
  nlinarith [sq_nonneg a', sq_nonneg b, sq_nonneg c]

private def checkC3Pi3Range1 : Bool :=
  checkBox3 (-6) 13 (-4) 9 (-3) 7 fun x =>
    if decide (cubic3TrPos x ≤ 36) then
      reachesPred (cubic3ModPi3Step cubic3One) (fun y => decide (y ∈ cubic3Pi3OneAttractors)) x 6
    else true

private def checkC3Pi3RangeNeg1 : Bool :=
  checkBox3 (-6) 13 (-4) 9 (-3) 7 fun x =>
    if decide (cubic3TrPos x ≤ 36) then
      reachesPred (cubic3ModPi3Step (cubic3Neg cubic3One))
        (fun y => decide (y ∈ cubic3Pi3Neg1Attractors)) x 11
    else true

private theorem checkC3Pi3Range1_true : checkC3Pi3Range1 = true := by decide
private theorem checkC3Pi3RangeNeg1_true : checkC3Pi3RangeNeg1 = true := by decide

private theorem cubic3_pi3_m_drop (m : Cubic3) (hm : m = cubic3One ∨ m = cubic3Neg cubic3One)
    (x : Cubic3) (hgt : 36 < cubic3TrPos x) :
    cubic3TrPos (cubic3ModPi3Step m x) < cubic3TrPos x := by
  rcases x with ⟨a, b, c⟩
  by_cases hdiv : cubic3IsDivPi3 (a, b, c) = true
  · unfold cubic3ModPi3Step
    simp only [hdiv, ↓reduceIte]
    have ha : a % 3 = 0 := of_decide_eq_true (by simpa [cubic3IsDivPi3] using hdiv)
    have hle := cubic3TrPos_divPi3_le (a, b, c) ha
    omega
  · have hb : cubic3IsDivPi3 (a, b, c) = false := Bool.eq_false_iff.mpr hdiv
    unfold cubic3ModPi3Step
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hsub : (cubic3Sub (cubic3Mul m (a, b, c)) (cubic3RemPi3 (cubic3Mul m (a, b, c)))).1 % 3 = 0 := by
      dsimp [cubic3Sub, cubic3RemPi3]; omega
    have hle := cubic3TrPos_divPi3_le _ hsub
    have hrem := (by
      have hsub_rem : ∀ z : Cubic3,
          cubic3TrPos (cubic3Sub z (cubic3RemPi3 z)) ≤
            cubic3TrPos z + 4 * (z.1.natAbs : ℤ) + 4 := by
        rintro ⟨u, v, w⟩
        dsimp [cubic3Sub, cubic3RemPi3, cubic3TrPos]
        have hr : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2 := by omega
        have huabs : -(u.natAbs : ℤ) ≤ u ∧ u ≤ (u.natAbs : ℤ) := by omega
        rcases hr with hr0 | hr1 | hr2
        · rw [hr0]; simp only [sub_zero]; nlinarith [huabs.1, huabs.2]
        · rw [hr1]; nlinarith [huabs.1, huabs.2]
        · rw [hr2]; nlinarith [huabs.1, huabs.2]
      exact hsub_rem (cubic3Mul m (a, b, c)))
    have hmx : cubic3TrPos (cubic3Mul m (a, b, c)) = cubic3TrPos (a, b, c) ∧
        (cubic3Mul m (a, b, c)).1.natAbs = a.natAbs := by
      rcases hm with rfl | rfl
      · dsimp [cubic3Mul, cubic3One, cubic3TrPos]
        refine ⟨by ring, ?_⟩
        have h1 : 1 * a + 3 * (0 * c + 0 * b) = a := by ring
        rw [h1]
      · dsimp [cubic3Mul, cubic3Neg, cubic3One, cubic3TrPos]
        refine ⟨by ring, ?_⟩
        have h1 : -1 * a + 3 * (0 * c + 0 * b) = -a := by ring
        rw [h1, Int.natAbs_neg]
    rw [hmx.1, hmx.2] at hrem
    have hna : (a.natAbs : ℤ) ^ 2 = a ^ 2 := Int.natAbs_sq a
    dsimp [cubic3TrPos] at hgt hle hrem ⊢
    nlinarith [sq_nonneg ((a.natAbs : ℤ) - 2), sq_nonneg b, sq_nonneg c]

private theorem cubic3_pi3_box_conv (m : Cubic3) (att : List Cubic3) (maxk : ℕ)
    (hbox : checkBox3 (-6) 13 (-4) 9 (-3) 7 (fun x =>
      if decide (cubic3TrPos x ≤ 36) then reachesPred (cubic3ModPi3Step m) (fun y => decide (y ∈ att)) x
        maxk else true) = true)
    (x : Cubic3) (hx : cubic3TrPos x ≤ 36) :
    ∃ k : ℕ, ((cubic3ModPi3Step m)^[k]) x ∈ att := by
  have hb := cubic3TrPos_coord_bounds x 36 hx
  have ha := int_sq_le_interval 1 (by norm_num) 36 (-6) 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x.1 (by linarith [hb.1])
  have hbb := int_sq_le_interval 2 (by norm_num) 36 (-4) 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x.2.1 hb.2.1
  have hc := int_sq_le_interval 4 (by norm_num) 36 (-3) 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) x.2.2 hb.2.2
  have hs := checkBox3_sound (-6) 13 (-4) 9 (-3) 7 _ hbox x.1 x.2.1 x.2.2 ha.1 ha.2 hbb.1 hbb.2 hc.1 hc.2
  have hdt : decide (cubic3TrPos (x.1, x.2.1, x.2.2) ≤ 36) = true := decide_eq_true hx
  simp only [hdt, ↓reduceIte] at hs
  obtain ⟨k, hk⟩ := reachesPred_sound (cubic3ModPi3Step m) (fun y => decide (y ∈ att)) _
    (x.1, x.2.1, x.2.2) hs
  exact ⟨k, of_decide_eq_true hk⟩

theorem cubic3ModPi3_classification :
    (cubic3Pi3OneAttractors.length = 8 ∧ cubic3Pi3OneAttractors.Nodup ∧
      (∀ u ∈ cubic3Pi3OneAttractors, cubic3ModPi3Step cubic3One u ∈ cubic3Pi3OneAttractors) ∧
      (∀ x : Cubic3, ∃ k : ℕ, ((cubic3ModPi3Step cubic3One)^[k]) x ∈ cubic3Pi3OneAttractors)) ∧
    (cubic3Pi3Neg1Attractors.length = 4 ∧ cubic3Pi3Neg1Attractors.Nodup ∧
      (∀ u ∈ cubic3Pi3Neg1Attractors, cubic3ModPi3Step (cubic3Neg cubic3One) u ∈ cubic3Pi3Neg1Attractors) ∧
      (∀ x : Cubic3, ∃ k : ℕ,
        ((cubic3ModPi3Step (cubic3Neg cubic3One))^[k]) x ∈ cubic3Pi3Neg1Attractors)) ∧
    ((∀ k : ℕ, ((cubic3ModPi3Step cubic3EpsInv)^[2 * k])
        (cubic3Add (cubic3Neg cubic3One) (cubic3Pow cubic3Cbrt3 (2 * k))) =
        cubic3Add (cubic3Neg cubic3One) (cubic3Pow cubic3EpsInv k) ∧
        cubic3Norm (cubic3Pow cubic3EpsInv k) = 1) ∧
      (∀ B : ℤ, ∃ k : ℕ, B < cubic3TrPos (((cubic3ModPi3Step cubic3EpsInv)^[2 * k])
        (cubic3Add (cubic3Neg cubic3One) (cubic3Pow cubic3Cbrt3 (2 * k)))))) ∧
    ((∀ k : ℕ, ((cubic3ModPi3Step cubic3Pi2)^[k])
        (cubic3Add (cubic3Neg cubic3One) (cubic3Pow cubic3Cbrt3 k)) =
        cubic3Add (cubic3Neg cubic3One) (cubic3Pow cubic3Pi2 k) ∧
        cubic3Norm cubic3Pi2 = 2) ∧
      (∀ B : ℤ, ∃ k : ℕ, B < cubic3TrPos (((cubic3ModPi3Step cubic3Pi2)^[k])
        (cubic3Add (cubic3Neg cubic3One) (cubic3Pow cubic3Cbrt3 k))))) ∧
    (∀ k : ℕ, ((cubic3ModPi3Step (2, 0, 0))^[3 * k]) (-1 + 3 ^ k, 0, 0) =
        (-1 + 2 ^ k, 0, 0) ∧
      cubic3Norm (-1 + 3 ^ k, 0, 0) = (-1 + 3 ^ k) ^ 3 ∧
      cubic3Norm (-1 + 2 ^ k, 0, 0) = (-1 + 2 ^ k) ^ 3) := by
  have h1_conv : ∀ x : Cubic3, ∃ k : ℕ, ((cubic3ModPi3Step cubic3One)^[k]) x ∈ cubic3Pi3OneAttractors :=
    orbit_reaches_of_tr_drop (cubic3ModPi3Step cubic3One) cubic3TrPos
      (fun y => y ∈ cubic3Pi3OneAttractors) 36 cubic3TrPos_nonneg
      (fun x hx => ⟨1, by simpa using cubic3_pi3_m_drop cubic3One (Or.inl rfl) x hx⟩)
      (cubic3_pi3_box_conv cubic3One cubic3Pi3OneAttractors 6 checkC3Pi3Range1_true)
  have hn1_conv : ∀ x : Cubic3,
      ∃ k : ℕ, ((cubic3ModPi3Step (cubic3Neg cubic3One))^[k]) x ∈ cubic3Pi3Neg1Attractors :=
    orbit_reaches_of_tr_drop (cubic3ModPi3Step (cubic3Neg cubic3One)) cubic3TrPos
      (fun y => y ∈ cubic3Pi3Neg1Attractors) 36 cubic3TrPos_nonneg
      (fun x hx => ⟨1, by simpa using cubic3_pi3_m_drop (cubic3Neg cubic3One) (Or.inr rfl) x hx⟩)
      (cubic3_pi3_box_conv (cubic3Neg cubic3One) cubic3Pi3Neg1Attractors 11 checkC3Pi3RangeNeg1_true)
  have heps_orbit : ∀ k : ℕ, ((cubic3ModPi3Step cubic3EpsInv)^[2 * k])
      (cubic3Add (cubic3Neg cubic3One) (cubic3Pow cubic3Cbrt3 (2 * k))) =
      cubic3Add (cubic3Neg cubic3One) (cubic3Pow cubic3EpsInv k) := by
    have hpow2 : ∀ n : ℕ, cubic3Pow cubic3Cbrt3 (2 * n) = cubic3Pow cubic3Cbrt9 n := by
      intro n; induction n with
      | zero => rfl
      | succ j ih =>
        have h2 : 2 * (j + 1) = 2 * j + 2 := by ring
        rw [h2, Nat.add_comm, cubic3Pow_add, ih]
        change cubic3Mul (cubic3Pow cubic3Cbrt3 2) (cubic3Pow cubic3Cbrt9 j) =
          cubic3Pow cubic3Cbrt9 (j + 1)
        rfl
    have hiter2 : ∀ k z,
        ((fun y => (cubic3ModPi3Step cubic3EpsInv)^[2] y)^[k]) z =
          ((cubic3ModPi3Step cubic3EpsInv)^[2 * k]) z := by
      intro k; induction k with
      | zero => intro z; simp
      | succ j ih =>
        intro z
        have h2 : 2 * (j + 1) = 2 * j + 2 := by ring
        rw [Function.iterate_succ_apply, ih, h2, Function.iterate_add_apply]
    have htel := cubic3_telescoping (fun y => (cubic3ModPi3Step cubic3EpsInv)^[2] y)
      (cubic3Neg cubic3One) cubic3EpsInv cubic3Cbrt9 (by
        intro q
        rw [Function.iterate_succ_apply, Function.iterate_one]
        have hmul_c9 : cubic3Mul cubic3Cbrt9 q = cubic3Mul cubic3Cbrt3 (cubic3Mul cubic3Cbrt3 q) := by
          rw [← cubic3Mul_assoc]; rfl
        rw [hmul_c9, cubic3ModPi3_shift (by decide)]
        have hstep0 : cubic3ModPi3Step cubic3EpsInv (cubic3Neg cubic3One) = (0, -1, 0) := by decide
        rw [hstep0]
        have hdiv2 : cubic3IsDivPi3 (cubic3Add (0, -1, 0)
            (cubic3Mul cubic3EpsInv (cubic3Mul cubic3Cbrt3 q))) = true := by
          rcases q with ⟨u, v, w⟩
          dsimp [cubic3IsDivPi3, cubic3Add, cubic3Mul, cubic3EpsInv, cubic3Cbrt3]
          exact decide_eq_true (by omega)
        unfold cubic3ModPi3Step
        simp only [hdiv2, ↓reduceIte]
        rcases q with ⟨u, v, w⟩
        dsimp [cubic3DivPi3, cubic3Add, cubic3Mul, cubic3EpsInv, cubic3Cbrt3, cubic3Neg, cubic3One]
        refine Prod.ext (by ring) (Prod.ext (by ring) ?_)
        ring_nf
        omega)
    intro k
    rw [hpow2, ← hiter2]
    exact htel k
  have hpi2_orbit : ∀ k : ℕ, ((cubic3ModPi3Step cubic3Pi2)^[k])
      (cubic3Add (cubic3Neg cubic3One) (cubic3Pow cubic3Cbrt3 k)) =
      cubic3Add (cubic3Neg cubic3One) (cubic3Pow cubic3Pi2 k) := by
    refine cubic3_telescoping (cubic3ModPi3Step cubic3Pi2) (cubic3Neg cubic3One) cubic3Pi2 cubic3Cbrt3 ?_
    intro q
    rw [cubic3ModPi3_shift (by decide)]
    have h0 : cubic3ModPi3Step cubic3Pi2 (cubic3Neg cubic3One) = cubic3Neg cubic3One := by decide
    rw [h0]
  have heps_unb : ∀ B : ℤ, ∃ k : ℕ, B < cubic3TrPos (((cubic3ModPi3Step cubic3EpsInv)^[2 * k])
      (cubic3Add (cubic3Neg cubic3One) (cubic3Pow cubic3Cbrt3 (2 * k)))) := by
    intro B
    obtain ⟨_, β, _, hβ, _, _, hb1, _, _, _⟩ := real_cbrt2_and_cbrt3_exist
    obtain ⟨k, hk⟩ := cubic3_unbounded_of_sigma2Sq cubic3EpsInv (cubic3Neg cubic3One) ⟨β, hβ, by
      dsimp [cubic3Sigma2Sq, cubic3EpsInv]; push_cast
      have hid : ((-2 : ℝ) - (0 * β + 1 * β ^ 2) / 2) ^ 2 +
          3 / 4 * (0 * β - 1 * β ^ 2) ^ 2 = 4 + 2 * β ^ 2 + β ^ 4 := by ring
      nlinarith [sq_nonneg (β ^ 2 - 16 / 9)]⟩ B
    exact ⟨k, by rw [heps_orbit k]; exact hk⟩
  have hpi2_unb : ∀ B : ℤ, ∃ k : ℕ, B < cubic3TrPos (((cubic3ModPi3Step cubic3Pi2)^[k])
      (cubic3Add (cubic3Neg cubic3One) (cubic3Pow cubic3Cbrt3 k))) := by
    intro B
    obtain ⟨_, β, _, hβ, _, _, hb1, _, _, _⟩ := real_cbrt2_and_cbrt3_exist
    obtain ⟨k, hk⟩ := cubic3_unbounded_of_sigma2Sq cubic3Pi2 (cubic3Neg cubic3One) ⟨β, hβ, by
      dsimp [cubic3Sigma2Sq, cubic3Pi2]; push_cast
      have hid : ((-1 : ℝ) - (1 * β + 0 * β ^ 2) / 2) ^ 2 +
          3 / 4 * (1 * β - 0 * β ^ 2) ^ 2 = 1 + β + β ^ 2 := by ring
      nlinarith⟩ B
    exact ⟨k, by rw [hpi2_orbit k]; exact hk⟩
  have h2_orbit : ∀ k : ℕ, ((cubic3ModPi3Step (2, 0, 0))^[3 * k]) (-1 + 3 ^ k, 0, 0) =
      (-1 + 2 ^ k, 0, 0) := by
    suffices h : ∀ j s : ℕ,
        ((cubic3ModPi3Step (2, 0, 0))^[3 * j]) (-1 + (2 : ℤ) ^ s * (3 : ℤ) ^ j, 0, 0) =
          (-1 + (2 : ℤ) ^ (s + j), 0, 0) from fun k => by
      simpa using h k 0
    intro j
    induction j with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      have h3 : 3 * (k + 1) = 3 * k + 3 := by ring
      rw [h3, Function.iterate_add_apply]
      have hdiv3 : ((cubic3ModPi3Step (2, 0, 0))^[3])
          (-1 + (2 : ℤ) ^ s * (3 : ℤ) ^ (k + 1), 0, 0) =
          (-1 + (2 : ℤ) ^ (s + 1) * (3 : ℤ) ^ k, 0, 0) := by
        set M : ℤ := (2 : ℤ) ^ s * (3 : ℤ) ^ k
        have hM1 : (2 : ℤ) ^ s * (3 : ℤ) ^ (k + 1) = 3 * M := by dsimp [M]; ring
        have hM2 : (2 : ℤ) ^ (s + 1) * (3 : ℤ) ^ k = 2 * M := by dsimp [M]; ring
        rw [hM1, hM2]
        have hodd : cubic3IsDivPi3 (-1 + 3 * M, 0, 0) = false := by
          dsimp [cubic3IsDivPi3]; exact decide_eq_false (by omega)
        have hs1 : cubic3ModPi3Step (2, 0, 0) (-1 + 3 * M, 0, 0) = (0, 0, -1 + 2 * M) := by
          unfold cubic3ModPi3Step
          simp only [hodd, Bool.false_eq_true, ↓reduceIte]
          dsimp [cubic3Mul, cubic3Sub, cubic3RemPi3, cubic3DivPi3]
          refine Prod.ext (by ring) (Prod.ext (by ring) ?_)
          ring_nf
          omega
        have hs2 : cubic3ModPi3Step (2, 0, 0) (0, 0, -1 + 2 * M) = (0, -1 + 2 * M, 0) := by
          unfold cubic3ModPi3Step; simp [cubic3IsDivPi3, cubic3DivPi3]
        have hs3 : cubic3ModPi3Step (2, 0, 0) (0, -1 + 2 * M, 0) = (-1 + 2 * M, 0, 0) := by
          unfold cubic3ModPi3Step; simp [cubic3IsDivPi3, cubic3DivPi3]
        change cubic3ModPi3Step (2, 0, 0)
            (cubic3ModPi3Step (2, 0, 0) (cubic3ModPi3Step (2, 0, 0) (-1 + 3 * M, 0, 0))) = _
        rw [hs1, hs2, hs3]
      rw [hdiv3, ih (s + 1), Nat.add_right_comm, Nat.add_assoc]
  refine ⟨⟨by decide, by decide, by decide, h1_conv⟩,
    ⟨by decide, by decide, by decide, hn1_conv⟩,
    ⟨fun k => ⟨heps_orbit k, cubic3EpsInv_height_explosion.1 k⟩, heps_unb⟩,
    ⟨fun k => ⟨hpi2_orbit k, by decide⟩, hpi2_unb⟩,
    fun k => ⟨h2_orbit k, by dsimp [cubic3Norm]; ring, by dsimp [cubic3Norm]; ring⟩⟩

-- ----------------------------------------------------------------------------
-- 3D. `ℤ[∛3] mod (∛3 - 1)` (`N(∛3 - 1) = 2`, real conjugate `0 < ∛3 - 1 < 1/2`)
-- ----------------------------------------------------------------------------

def cubic3RemPi2 (x : Cubic3) : Cubic3 := ((x.1 + x.2.1 + x.2.2) % 2, 0, 0)

def cubic3DivPi2 (x : Cubic3) : Cubic3 :=
  let p := cubic3Mul x cubic3Q4
  (p.1 / 2, p.2.1 / 2, p.2.2 / 2)

def cubic3IsDivPi2 (x : Cubic3) : Bool := decide ((x.1 + x.2.1 + x.2.2) % 2 = 0)

def cubic3ModPi2Step (m x : Cubic3) : Cubic3 :=
  if cubic3IsDivPi2 x then cubic3DivPi2 x
  else
    let mx := cubic3Mul m x
    cubic3DivPi2 (cubic3Sub mx (cubic3RemPi2 mx))

private theorem cubic3DivPi2_sigma1 {β : ℝ} (hβ : β ^ 3 = 3) (y : Cubic3)
    (hy : (y.1 + y.2.1 + y.2.2) % 2 = 0) :
    2 * cubic3Sigma1 β (cubic3DivPi2 y) = cubic3Sigma1 β y * cubic3Sigma1 β cubic3Q4 := by
  have hp : cubic3Scale 2 (cubic3DivPi2 y) = cubic3Mul y cubic3Q4 := by
    rcases y with ⟨a, b, c⟩
    dsimp only at hy
    dsimp [cubic3Scale, cubic3DivPi2, cubic3Mul, cubic3Q4]
    simp only [mul_one, Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩
  have hs1 : cubic3Sigma1 β (cubic3Scale 2 (cubic3DivPi2 y)) =
      2 * cubic3Sigma1 β (cubic3DivPi2 y) := by
    rcases cubic3DivPi2 y with ⟨u, v, w⟩
    dsimp [cubic3Scale, cubic3Sigma1]; push_cast; ring
  rw [← hs1, hp]
  exact (cubic3Sigma_mul hβ y cubic3Q4).1

theorem cubic3ModPi2_contractive_step {β : ℝ} (hβ : β ^ 3 = 3) (m : Cubic3)
    (hm : 1 ≤ |cubic3Sigma1 β m|) (x : Cubic3) :
    2 * (|cubic3Sigma1 β x| - 1) ≤ |cubic3Sigma1 β (cubic3ModPi2Step m x)| := by
  have hq4 : 4 < cubic3Sigma1 β cubic3Q4 :=
    (cubic3_two_split_asymmetric.2.2.2.2.2.2.2 β hβ).2.2.2.1
  have hdiv_bound : ∀ y : Cubic3, (y.1 + y.2.1 + y.2.2) % 2 = 0 →
      2 * |cubic3Sigma1 β y| ≤ |cubic3Sigma1 β (cubic3DivPi2 y)| := by
    intro y hy
    have hs := cubic3DivPi2_sigma1 hβ y hy
    have habs : 2 * |cubic3Sigma1 β (cubic3DivPi2 y)| =
        |cubic3Sigma1 β y| * |cubic3Sigma1 β cubic3Q4| := by
      have h2 : |(2 : ℝ)| = 2 := by norm_num
      calc
        2 * |cubic3Sigma1 β (cubic3DivPi2 y)| = |2 * cubic3Sigma1 β (cubic3DivPi2 y)| := by
          rw [abs_mul, h2]
        _ = |cubic3Sigma1 β y * cubic3Sigma1 β cubic3Q4| := by rw [hs]
        _ = |cubic3Sigma1 β y| * |cubic3Sigma1 β cubic3Q4| := abs_mul _ _
    have hq4_abs : 4 < |cubic3Sigma1 β cubic3Q4| := by
      rw [abs_of_pos (by linarith)]; exact hq4
    have hnonneg : 0 ≤ |cubic3Sigma1 β y| := abs_nonneg _
    nlinarith
  by_cases hdiv : cubic3IsDivPi2 x = true
  · unfold cubic3ModPi2Step
    simp only [hdiv, ↓reduceIte]
    have hmod : (x.1 + x.2.1 + x.2.2) % 2 = 0 :=
      of_decide_eq_true (by simpa [cubic3IsDivPi2] using hdiv)
    have hb := hdiv_bound x hmod
    linarith
  · have hbf : cubic3IsDivPi2 x = false := Bool.eq_false_iff.mpr hdiv
    unfold cubic3ModPi2Step
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    set mx := cubic3Mul m x
    let y := cubic3Sub mx (cubic3RemPi2 mx)
    have hy_mod : (y.1 + y.2.1 + y.2.2) % 2 = 0 := by
      dsimp [y, cubic3Sub, cubic3RemPi2]; omega
    have hstep := hdiv_bound y hy_mod
    have hys : cubic3Sigma1 β y = cubic3Sigma1 β mx - ((mx.1 + mx.2.1 + mx.2.2) % 2 : ℤ) := by
      dsimp [y, cubic3Sub, cubic3RemPi2, cubic3Sigma1]; push_cast; ring
    have hr_bd : |(((mx.1 + mx.2.1 + mx.2.2) % 2 : ℤ) : ℝ)| ≤ 1 := by
      have hm2 : (mx.1 + mx.2.1 + mx.2.2) % 2 = 0 ∨ (mx.1 + mx.2.1 + mx.2.2) % 2 = 1 := by omega
      rcases hm2 with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    have htri : |cubic3Sigma1 β mx| - |(((mx.1 + mx.2.1 + mx.2.2) % 2 : ℤ) : ℝ)| ≤
        |cubic3Sigma1 β y| := by
      rw [hys]
      exact abs_sub_abs_le_abs_sub _ _
    have hmx_abs : |cubic3Sigma1 β x| ≤ |cubic3Sigma1 β mx| := by
      dsimp [mx]
      rw [(cubic3Sigma_mul hβ m x).1, abs_mul]
      have h0 : 0 ≤ |cubic3Sigma1 β x| := abs_nonneg _
      nlinarith
    linarith

theorem cubic3ModPi2_classification :
    cubic3ModPi2Step cubic3One cubic3Zero = cubic3Zero ∧
    (∀ m : Cubic3, ∀ x : Cubic3, cubic3Dvd cubic3Pi2 x → cubic3ModPi2Step m x = cubic3DivPi2 x) ∧
    (∀ m : Cubic3, m = cubic3One ∨ m = cubic3Neg cubic3One ∨ m = (2, 0, 0) →
      (∀ β : ℝ, β ^ 3 = 3 → ∀ k : ℕ,
        (2 : ℝ) ^ k + 2 ≤ |cubic3Sigma1 β (((cubic3ModPi2Step m)^[k]) (3, 0, 0))|) ∧
      (∀ B : ℤ, ∃ k : ℕ, B < cubic3TrPos (((cubic3ModPi2Step m)^[k]) (3, 0, 0)))) := by
  have hzero : cubic3ModPi2Step cubic3One cubic3Zero = cubic3Zero := by decide
  have hdvd_eq : ∀ m x : Cubic3, cubic3Dvd cubic3Pi2 x → cubic3ModPi2Step m x = cubic3DivPi2 x := by
    intro m x hx
    have hmod : (x.1 + x.2.1 + x.2.2) % 2 = 0 :=
      (cubic3_two_split_asymmetric.2.2.2.2.2.2.1 x).2.1.mp hx
    have ht : cubic3IsDivPi2 x = true := decide_eq_true hmod
    unfold cubic3ModPi2Step
    simp only [ht, ↓reduceIte]
  refine ⟨hzero, hdvd_eq, ?_⟩
  intro m hm
  have hs1_exp : ∀ β : ℝ, β ^ 3 = 3 → ∀ k : ℕ,
      (2 : ℝ) ^ k + 2 ≤ |cubic3Sigma1 β (((cubic3ModPi2Step m)^[k]) (3, 0, 0))| := by
    intro β hβ k
    have hm1 : 1 ≤ |cubic3Sigma1 β m| := by
      rcases hm with rfl | rfl | rfl <;> dsimp [cubic3Sigma1, cubic3One, cubic3Neg] <;> norm_num
    induction k with
    | zero =>
      dsimp [cubic3Sigma1]
      norm_num
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have hst := cubic3ModPi2_contractive_step hβ m hm1 (((cubic3ModPi2Step m)^[j]) (3, 0, 0))
      have hp : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by ring
      linarith
  refine ⟨hs1_exp, ?_⟩
  intro B
  obtain ⟨_, β, _, hβ, _, _, _, _, _, _⟩ := real_cbrt2_and_cbrt3_exist
  have hexp : ∀ n : ℕ, (n : ℝ) < (2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ j ih =>
      have hj : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hp : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by ring
      push_cast; linarith
  let K : ℕ := 5 * Int.natAbs B + 10
  refine ⟨K, ?_⟩
  have h1 := hs1_exp β hβ K
  have h2 : (K : ℝ) < (2 : ℝ) ^ K := hexp K
  have hsq : ((2 : ℝ) ^ K + 2) ^ 2 ≤
      |cubic3Sigma1 β (((cubic3ModPi2Step m)^[K]) (3, 0, 0))| ^ 2 := by
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) K]
  have habs : |cubic3Sigma1 β (((cubic3ModPi2Step m)^[K]) (3, 0, 0))| ^ 2 =
      cubic3Sigma1 β (((cubic3ModPi2Step m)^[K]) (3, 0, 0)) ^ 2 := sq_abs _
  have htr := (cubic3Sigma_le_trPos hβ (((cubic3ModPi2Step m)^[K]) (3, 0, 0))).1
  have hge : (2 : ℝ) ^ K ≤ ((2 : ℝ) ^ K + 2) ^ 2 := by
    have hp0 : 0 ≤ (2 : ℝ) ^ K := pow_nonneg (by norm_num) K
    nlinarith
  have hB : (B : ℝ) ≤ (B.natAbs : ℝ) := by
    rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
  have hK_real : 9 * (B : ℝ) < 2 * (K : ℝ) := by
    dsimp [K]; push_cast; linarith
  have hfin : (B : ℝ) < (cubic3TrPos (((cubic3ModPi2Step m)^[K]) (3, 0, 0)) : ℝ) := by linarith
  exact_mod_cast hfin

end PureCubicCollatzDynamics

-- ============================================================================
-- §4. MASTER PURE CUBIC NON-ABELIAN CAPSTONE
-- ============================================================================

section PureCubicMaster

/-- **Master Pure Cubic Non-Abelian `S_3` Collatz Capstone (`ℤ[∛2]` & `ℤ[∛3]`)**:
Unifies non-Galois pure cubic rings `Cubic2 = ℤ[∛2]` and `Cubic3 = ℤ[∛3]` (`S_3` splitting
field, signature `(r_1, r_2) = (1, 1)`, multiplicative norms, unique real roots, fundamental units
`ε_2 = 1 + ∛2 + ∛4` and `ε_3 = 4 + 3 ∛3 + 2 ∛9`), total ramification `(2) = (∛2)^3`,
`(3) ≈ (1 + ∛2)^3`, `(3) = (∛3)^3` (all `3` conjugates `> 1`) vs asymmetric splitting
`(2) = (∛3 - 1)(1 + ∛3 + ∛9)` (`0 < ∛3 - 1 < 1/2 < 1`), global bounded convergence vs
unit/supercritical escape in `mod ∛2`, `mod (1 + ∛2)`, and `mod ∛3` (`N = 2 < 3` escape for
`m = ∛3 - 1`), and Archimedean blowup for `m = 1, -1, 2` in `ℤ[∛3] mod (∛3 - 1)`. -/
theorem pure_cubic_non_abelian_galois_ramification_master :
    -- (1) Non-Galois pure cubic rings, multiplicative norms, & fundamental units
    ((∀ x y : Cubic2, cubic2Norm (cubic2Mul x y) = cubic2Norm x * cubic2Norm y) ∧
      (∀ x y : Cubic3, cubic3Norm (cubic3Mul x y) = cubic3Norm x * cubic3Norm y) ∧
      (∀ y : Cubic2, cubic2Pow y 3 = (2, 0, 0) → y = cubic2Cbrt2) ∧
      (∀ y : Cubic3, cubic3Pow y 3 = (3, 0, 0) → y = cubic3Cbrt3) ∧
      cubic2Mul cubic2EpsInv cubic2Eps = cubic2One ∧
      cubic3Mul cubic3EpsInv cubic3Eps = cubic3One ∧
      (∀ B : ℤ, ∃ n : ℕ, B < cubic2TrPos (cubic2Pow cubic2Eps n)) ∧
      (∀ B : ℤ, ∃ n : ℕ, B < cubic3TrPos (cubic3Pow cubic3Eps n))) ∧
    -- (2) Total ramification vs asymmetric splitting & contractive-conjugate criterion
    ((cubic2Pow cubic2Cbrt2 3 = (2, 0, 0) ∧ cubic2Norm cubic2Cbrt2 = 2) ∧
      (cubic2Dvd (cubic2Pow cubic2Pi3 3) (3, 0, 0) ∧
        cubic2Dvd (3, 0, 0) (cubic2Pow cubic2Pi3 3) ∧ cubic2Norm cubic2Pi3 = 3) ∧
      (cubic3Pow cubic3Cbrt3 3 = (3, 0, 0) ∧ cubic3Norm cubic3Cbrt3 = 3) ∧
      (cubic3Mul cubic3Pi2 cubic3Q4 = (2, 0, 0) ∧
        cubic3Norm cubic3Pi2 = 2 ∧ cubic3Norm cubic3Q4 = 4 ∧
        ¬cubic3Dvd cubic3Pi2 cubic3Q4 ∧
        (∀ x : Cubic3, 2 ∣ cubic3Norm x ↔ cubic3Dvd cubic3Pi2 x ∨ cubic3Dvd cubic3Q4 x) ∧
        (∀ β : ℝ, β ^ 3 = 3 → 0 < cubic3Sigma1 β cubic3Pi2 ∧
          cubic3Sigma1 β cubic3Pi2 < 1 / 2 ∧ 4 < cubic3Sigma2Sq β cubic3Pi2))) ∧
    -- (3) Complete modular Collatz: convergence in ramified (∛2, 1+∛2, ∛3) vs blowup in split (∛3 - 1)
    ((∀ x : Cubic2, ∃ k : ℕ, ((cubic2ModPi2Step cubic2One)^[k]) x ∈ cubic2Pi2OneAttractors) ∧
      (∀ x : Cubic2, ∃ k : ℕ,
        ((cubic2ModPi2Step (cubic2Neg cubic2One))^[k]) x ∈ cubic2Pi2Neg1Attractors) ∧
      (∀ B : ℤ, ∃ k : ℕ, B < cubic2TrPos (((cubic2ModPi2Step cubic2Pi3)^[k])
        (cubic2Add cubic2One (cubic2Pow cubic2Cbrt2 k)))) ∧
      (∀ x : Cubic2, ∃ k : ℕ, ((cubic2ModPi3Step cubic2One)^[k]) x ∈ cubic2Pi3OneAttractors) ∧
      (∀ B : ℤ, ∃ k : ℕ, B < cubic2TrPos (((cubic2ModPi3Step cubic2EpsInv)^[k])
        (cubic2Add (cubic2Neg cubic2One) (cubic2Pow cubic2Pi3 k)))) ∧
      (∀ x : Cubic3, ∃ k : ℕ, ((cubic3ModPi3Step cubic3One)^[k]) x ∈ cubic3Pi3OneAttractors) ∧
      (∀ B : ℤ, ∃ k : ℕ, B < cubic3TrPos (((cubic3ModPi3Step cubic3Pi2)^[k])
        (cubic3Add (cubic3Neg cubic3One) (cubic3Pow cubic3Cbrt3 k)))) ∧
      (∀ m : Cubic3, m = cubic3One ∨ m = cubic3Neg cubic3One ∨ m = (2, 0, 0) →
        ∀ B : ℤ, ∃ k : ℕ, B < cubic3TrPos (((cubic3ModPi2Step m)^[k]) (3, 0, 0)))) := by
  have hfu2 := cubic2_fundamental_unit
  have hfu3 := cubic3_fundamental_unit
  have hram22 := cubic2_two_total_ramification
  have hram23 := cubic2_three_total_ramification
  have hram33 := cubic3_three_total_ramification
  have hspl := cubic3_two_split_asymmetric
  have hcp2 := cubic2ModPi2_classification
  have hcp3 := cubic2ModPi3_classification
  have hc3p3 := cubic3ModPi3_classification
  have hc3p2 := cubic3ModPi2_classification
  refine ⟨⟨cubic2Norm_mul, cubic3Norm_mul, cubic2_non_galois_over_Z.1, cubic3_non_galois_over_Z.1,
      hfu2.1, hfu3.1, cubic2Eps_height_explosion.2, cubic3Eps_height_explosion.2⟩,
    ⟨⟨hram22.1, hram22.2.1⟩, ⟨hram23.2.2.2.2.1, hram23.2.2.2.2.2.1, hram23.2.2.1⟩,
      ⟨hram33.1, hram33.2.1⟩,
      ⟨hspl.1, hspl.2.1, hspl.2.2.1, hspl.2.2.2.2.1, fun x => (hspl.2.2.2.2.2.2.1 x).1,
        fun β hβ => ⟨(hspl.2.2.2.2.2.2.2 β hβ).1, (hspl.2.2.2.2.2.2.2 β hβ).2.1,
          (hspl.2.2.2.2.2.2.2 β hβ).2.2.1⟩⟩⟩,
    ⟨hcp2.1.2.2.2, hcp2.2.1.2.2.2, hcp2.2.2.2.1.2, hcp3.1.2.2.2, hcp3.2.2.1.2,
      hc3p3.1.2.2.2, hc3p3.2.2.2.1.2, fun m hm => (hc3p2.2.2 m hm).2⟩⟩

end PureCubicMaster

end Collatz.PureCubicNonAbelianGaloisRamificationAndUnitCollatz
end
