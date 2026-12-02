module

public import Mathlib.Logic.Function.Iterate

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-UFD & Higher Class-Number (`h = 3`, `h = 4`) Ideal-Principalization Collatz Dynamics

This isolated module formalizes exact arithmetic obstructions, irreducible non-UFD / non-HFD
factorizations, ideal-principalization Collatz steps, global finite-attractor classifications, and
Hensel exponential blowups across two classic non-principal imaginary quadratic orders:

1. **§1. Class-Number `h = 3` Maximal Order `O_{-23} = ℤ[(1 + √(-23))/2]` (`ω^2 - ω + 6 = 0`)**:
   - Exact ring `O23 := ℤ × ℤ` (`a + b ω`), conjugation `σ(a + b ω) = (a + b) - b ω`, norm
     `N(a + b ω) = a^2 + ab + 6b^2 ≥ 0`, multiplicative integral domain, and integer Cauchy-Schwarz
     bilinear norm-drop bound (`4 N(x) N(y) - B(x,y)^2 = 23 (a_x b_y - b_x a_y)^2`).
   - Exact `h = 3` obstructions: `O_{-23}^× = {±1}`, non-existence of elements of norm `{2, 3, 5, 7}`,
     rational uniqueness of norms `4` (`±2`) and `9` (`±3`), cubed-ideal principalizations
     `𝔭_2^3 = (ω - 2)` (`N = 8`) & `𝔭_3^3 = (1 + 2ω)` (`N = 27`), opposite-class cancellation
     `𝔭_2 𝔭_3 = (ω)` (`N = 6`), and explicit irreducible non-UFD / non-HFD witnesses
     `2 · 3 = ω · ω̄`, `2^3 = (ω - 2)(ω̄ - 2)`, `3^3 = (1 + 2ω)(3 - 2ω)`.
   - Full dynamical classification across three quotient regimes:
     - **Rational `mod 2`** (`N = 4`, split `𝔽_2 × 𝔽_2`): `m = 1` settles onto the `4` fixed points
       `{(0,0), (1,0), (0,1), (1,1)}`; `m = -1` collapses globally to `(0, 0)`; `m = 3` embeds the
       standard `ℤ`-subring `3x + 1` dynamics (`(1,0) ↔ (2,0)`, `-1 + 2^k → -1 + 3^k`).
     - **Principalized `mod (ω - 2)`** (`N = 8 = 2^3`, `𝔭_2^3`-Collatz via `O_{-23}/(ω-2) ≅ ℤ/8ℤ`):
       `m = ±1` drop everywhere to `(0, 0)`; `m = 2` contracts globally to `(0, 0)` + `3`-cycle
       `(-2, 0) → (1, 1) → (1, -1)`; `m = ω` (`N = 6`) contracts globally to `4` fixed points
       `{-1, 0, 1, 2}`; `m = ω - 1` (`N = 6`) contracts globally to `8` fixed points `{-3..4}`;
       `m = ω + 2` (`N = 12`) & `m = ω - 4` (`N = 18`) exhibit exponential Hensel escape
       `T^k(1 + (ω-2)^k) = 1 + m^k`; `m = 3` (`N = 9`) exhibits a `3`-cycle and multi-step escape.
     - **Cross-class `mod ω`** (`N = 6 = 2·3`, `𝔭_2 𝔭_3`-Collatz via `O_{-23}/(ω) ≅ ℤ/6ℤ`):
       `m = ±1` drop everywhere to `(0, 0)`; `m = ±2` contract globally to `(0, 0)` + the `4`-cycle
       `±2 ↔ ∓1 ± ω`; `m = 1 + ω` (`N = 8`) exhibits `T^k(1 + ω^k) = 1 + (1 + ω)^k` escape.

2. **§2. Class-Number `h = 4` Cyclic Ring `ℤ[√(-14)]` (`Δ = -56`, `Cl ≅ ℤ/4ℤ`)**:
   - Exact `Cl ≅ ℤ/4ℤ` obstructions: `N(z) ∈ {2, 3, 6, 27}` impossible, `N(z) ∈ {4, 9}` only `±2, ±3`,
     order-`4` principalization `N(5 + 2√(-14)) = 81 = 3^4`, order-`2` collision
     `N(2 + √(-14)) = 18 = 2 · 3^2`, and irreducible non-UFD/non-HFD witnesses.
   - Full dynamical classification across ramified `mod 2` (`𝔽_2[ε]/(ε^2)`), split `mod 3` (`𝔽_3 × 𝔽_3`),
     and cross-order principalized `mod (2 + √(-14))` (`N = 18`), plus invariant `ℤ`-subring vs
     subring-escaping dynamics.

3. **§3. Master Theorem**: `non_principal_class_number_three_and_four_collatz_master`.
-/

@[expose] public section

namespace Collatz.NonPrincipalClassNumberThreeAndFourCollatz

/-!
===============================================================================
§0. FINITE-BOX EXHAUSTION & PURE-ℤ BOUND HELPERS
===============================================================================
-/

section Helpers

/-- Pure `ℕ` bounded verifier over `0 .. n - 1`. -/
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

/-- Pure `ℕ` box checker on `[-boundA..boundA] × [-boundB..boundB]`. -/
def checkBox2D (boundA boundB : ℕ) (pred : ℤ × ℤ → Bool) : Bool :=
  checkNatLt (2 * boundA + 1) fun ia =>
    let a : ℤ := (ia : ℤ) - (boundA : ℤ)
    checkNatLt (2 * boundB + 1) fun ib =>
      let b : ℤ := (ib : ℤ) - (boundB : ℤ)
      pred (a, b)

private theorem checkBox2D_sound {boundA boundB : ℕ} {pred : ℤ × ℤ → Bool}
    (h : checkBox2D boundA boundB pred = true) (x : ℤ × ℤ)
    (ha : -(boundA : ℤ) ≤ x.1 ∧ x.1 ≤ (boundA : ℤ))
    (hb : -(boundB : ℤ) ≤ x.2 ∧ x.2 ≤ (boundB : ℤ)) :
    pred x = true := by
  have hia := checkNatLt_sound h (x.1 + (boundA : ℤ)).natAbs (by omega)
  have hib := checkNatLt_sound hia (x.2 + (boundB : ℤ)).natAbs (by omega)
  have hxa : ((((x.1 + (boundA : ℤ)).natAbs : ℕ) : ℤ) - (boundA : ℤ)) = x.1 := by omega
  have hxb : ((((x.2 + (boundB : ℤ)).natAbs : ℕ) : ℤ) - (boundB : ℤ)) = x.2 := by omega
  rcases x with ⟨a, b⟩
  dsimp only at hxa hxb hib
  rw [hxa, hxb] at hib
  exact hib

private theorem int_sq_le_bound (t B : ℤ) (hB : 0 ≤ B) (h : t * t ≤ B * B) :
    -B ≤ t ∧ t ≤ B := by
  constructor <;> by_contra hn
  · have ht : t ≤ -B - 1 := by omega
    nlinarith only [ht, hB, h]
  · have ht : B + 1 ≤ t := by omega
    nlinarith only [ht, hB, h]

private theorem bool_ite_true {P : Prop} [Decidable P] {b : Bool} (hP : P)
    (h : (if P then b else true) = true) : b = true := by
  rw [ite_eq_left_iff.mpr (fun hnp => absurd hP hnp)] at h
  exact h

private theorem int_sq_not_two (k : ℤ) : k * k ≠ 2 := by
  intro hk
  by_cases hsm : -2 ≤ k ∧ k ≤ 2
  · have hcases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> omega
  · have hbg : k ≤ -3 ∨ 3 ≤ k := by omega
    rcases hbg with hl | hg
    · nlinarith only [hl, hk]
    · nlinarith only [hg, hk]

private theorem int_sq_not_three (k : ℤ) : k * k ≠ 3 := by
  intro hk
  by_cases hsm : -2 ≤ k ∧ k ≤ 2
  · have hcases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> omega
  · have hbg : k ≤ -3 ∨ 3 ≤ k := by omega
    rcases hbg with hl | hg
    · nlinarith only [hl, hk]
    · nlinarith only [hg, hk]

private theorem int_sq_eq_four_iff (k : ℤ) : k * k = 4 ↔ k = 2 ∨ k = -2 := by
  constructor
  · intro hk
    have hb := int_sq_le_bound k 2 (by decide) (by linarith only [hk])
    have hc : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · right; rfl
    · simp at hk
    · simp at hk
    · simp at hk
    · left; rfl
  · rintro (rfl | rfl) <;> rfl

private theorem int_sq_eq_nine_iff (k : ℤ) : k * k = 9 ↔ k = 3 ∨ k = -3 := by
  constructor
  · intro hk
    have hb := int_sq_le_bound k 3 (by decide) (by linarith only [hk])
    have hc : k = -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · right; rfl
    · simp at hk
    · simp at hk
    · simp at hk
    · simp at hk
    · simp at hk
    · left; rfl
  · rintro (rfl | rfl) <;> rfl

private theorem int_sq_eq_one_iff (k : ℤ) : k * k = 1 ↔ k = 1 ∨ k = -1 := by
  constructor
  · intro hk
    have hb := int_sq_le_bound k 1 (by decide) (by linarith only [hk])
    have hc : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hc with rfl | rfl | rfl <;> simp_all
  · rintro (rfl | rfl) <;> rfl

end Helpers

/-!
===============================================================================
§1. CLASS-NUMBER `h = 3` RING `O_{-23} = ℤ[(1+√(-23))/2]` (`ω^2 - ω + 6 = 0`)
===============================================================================
-/

section O23Algebra

/-- Elements `a + b ω` of `O_{-23} = ℤ[(1 + √(-23))/2]`. -/
abbrev O23 := ℤ × ℤ

def o23Zero : O23 := (0, 0)
def o23One : O23 := (1, 0)
def o23Omega : O23 := (0, 1)
def o23Pi2_3 : O23 := (-2, 1)
def o23Pi3_3 : O23 := (1, 2)

def o23Add (x y : O23) : O23 := (x.1 + y.1, x.2 + y.2)
def o23Neg (x : O23) : O23 := (-x.1, -x.2)
def o23Sub (x y : O23) : O23 := o23Add x (o23Neg y)
def o23Scale (k : ℤ) (x : O23) : O23 := (k * x.1, k * x.2)
def o23Conj (x : O23) : O23 := (x.1 + x.2, -x.2)

/-- Ring multiplication under `ω^2 = ω - 6`. -/
def o23Mul (x y : O23) : O23 :=
  (x.1 * y.1 - 6 * x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

def o23Pow (x : O23) : ℕ → O23
  | 0 => o23One
  | k + 1 => o23Mul (o23Pow x k) x

/-- Field norm `N(a + b ω) = a^2 + a b + 6 b^2`. -/
def o23Norm (x : O23) : ℤ := x.1 * x.1 + x.1 * x.2 + 6 * x.2 * x.2

/-- Associated symmetric bilinear form `N(x + y) - N(x) - N(y)`. -/
def o23Bilin2 (x y : O23) : ℤ :=
  2 * x.1 * y.1 + x.1 * y.2 + x.2 * y.1 + 12 * x.2 * y.2

theorem o23Add_comm (x y : O23) : o23Add x y = o23Add y x := by
  dsimp [o23Add]; ext <;> ring

theorem o23Add_assoc (x y z : O23) : o23Add (o23Add x y) z = o23Add x (o23Add y z) := by
  dsimp [o23Add]; ext <;> ring

theorem o23Mul_comm (x y : O23) : o23Mul x y = o23Mul y x := by
  dsimp [o23Mul]; ext <;> ring

theorem o23Mul_assoc (x y z : O23) : o23Mul (o23Mul x y) z = o23Mul x (o23Mul y z) := by
  dsimp [o23Mul]; ext <;> ring

theorem o23Mul_one_left (x : O23) : o23Mul o23One x = x := by
  rcases x with ⟨a, b⟩; dsimp [o23Mul, o23One]; ext <;> ring

theorem o23Mul_one_right (x : O23) : o23Mul x o23One = x := by
  rw [o23Mul_comm, o23Mul_one_left]

theorem o23Mul_add (x y z : O23) : o23Mul x (o23Add y z) = o23Add (o23Mul x y) (o23Mul x z) := by
  dsimp [o23Mul, o23Add]; ext <;> ring

theorem o23Add_mul (x y z : O23) : o23Mul (o23Add x y) z = o23Add (o23Mul x z) (o23Mul y z) := by
  dsimp [o23Mul, o23Add]; ext <;> ring

theorem o23Mul_scale_left (k : ℤ) (x y : O23) :
    o23Mul (o23Scale k x) y = o23Scale k (o23Mul x y) := by
  dsimp [o23Mul, o23Scale]; ext <;> ring

theorem o23Pow_add (x : O23) (m n : ℕ) :
    o23Pow x (m + n) = o23Mul (o23Pow x m) (o23Pow x n) := by
  induction n with
  | zero => rw [Nat.add_zero, o23Pow, o23Mul_one_right]
  | succ n ih => rw [← Nat.add_assoc, o23Pow, o23Pow, ih, o23Mul_assoc]

theorem o23_minimal_polynomial :
    o23Add (o23Sub (o23Mul o23Omega o23Omega) o23Omega) (6, 0) = o23Zero := by
  decide

theorem o23Mul_conj (x : O23) : o23Mul x (o23Conj x) = (o23Norm x, 0) := by
  rcases x with ⟨a, b⟩; dsimp [o23Mul, o23Conj, o23Norm]; ext <;> ring

theorem o23Norm_four_mul (x : O23) :
    4 * o23Norm x = (2 * x.1 + x.2) ^ 2 + 23 * x.2 ^ 2 := by
  rcases x with ⟨a, b⟩; dsimp [o23Norm]; ring

theorem o23Norm_nonneg (x : O23) : 0 ≤ o23Norm x := by
  have h4 := o23Norm_four_mul x
  have hsq : 0 ≤ (2 * x.1 + x.2) ^ 2 + 23 * x.2 ^ 2 := by
    nlinarith [sq_nonneg (2 * x.1 + x.2), sq_nonneg x.2]
  linarith only [h4, hsq]

theorem o23Norm_mul (x y : O23) : o23Norm (o23Mul x y) = o23Norm x * o23Norm y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; dsimp [o23Norm, o23Mul]; ring

theorem o23Norm_pow (x : O23) (k : ℕ) : o23Norm (o23Pow x k) = (o23Norm x) ^ k := by
  induction k with
  | zero => simp [o23Pow, o23Norm, o23One]
  | succ k ih => rw [o23Pow, o23Norm_mul, ih, pow_succ]

theorem o23Norm_conj (x : O23) : o23Norm (o23Conj x) = o23Norm x := by
  rcases x with ⟨a, b⟩; dsimp [o23Norm, o23Conj]; ring

theorem o23Norm_scale (k : ℤ) (x : O23) : o23Norm (o23Scale k x) = k * k * o23Norm x := by
  rcases x with ⟨a, b⟩; dsimp [o23Norm, o23Scale]; ring

theorem o23Norm_eq_zero_iff (x : O23) : o23Norm x = 0 ↔ x = o23Zero := by
  constructor
  · intro hn
    have h4 := o23Norm_four_mul x
    have hb : x.2 = 0 := by nlinarith only [h4, hn, sq_nonneg (2 * x.1 + x.2)]
    have ha : x.1 = 0 := by nlinarith only [h4, hn, hb]
    rcases x with ⟨a, b⟩
    exact Prod.ext ha hb
  · intro hx; rw [hx]; rfl

theorem o23Mul_cancel_left {c a b : O23} (hc : c ≠ o23Zero) (h : o23Mul c a = o23Mul c b) :
    a = b := by
  have hsub : o23Mul c (o23Sub a b) = o23Zero := by
    have h0 := congrArg Prod.fst h
    have h1 := congrArg Prod.snd h
    rcases c with ⟨c0, c1⟩; rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
    dsimp [o23Mul] at h0 h1
    dsimp [o23Mul, o23Sub, o23Add, o23Neg, o23Zero]
    exact Prod.ext (by linarith) (by linarith)
  have hnm : o23Norm c * o23Norm (o23Sub a b) = 0 := by
    rw [← o23Norm_mul, hsub]; rfl
  have hc_pos : 0 < o23Norm c := by
    have hn := o23Norm_nonneg c
    have hne : o23Norm c ≠ 0 := fun hz => hc ((o23Norm_eq_zero_iff c).mp hz)
    omega
  have hab_norm : o23Norm (o23Sub a b) = 0 := by
    nlinarith only [hc_pos, hnm, o23Norm_nonneg (o23Sub a b)]
  have hab0 := (o23Norm_eq_zero_iff (o23Sub a b)).mp hab_norm
  have hf := congrArg Prod.fst hab0
  have hs := congrArg Prod.snd hab0
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  dsimp [o23Sub, o23Add, o23Neg, o23Zero] at hf hs
  exact Prod.ext (by omega) (by omega)

theorem o23Norm_add (x y : O23) :
    o23Norm (o23Add x y) = o23Norm x + o23Bilin2 x y + o23Norm y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; dsimp [o23Norm, o23Add, o23Bilin2]; ring

theorem o23Bilin2_sq_le (x y : O23) :
    o23Bilin2 x y * o23Bilin2 x y ≤ 4 * o23Norm x * o23Norm y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; dsimp [o23Bilin2, o23Norm]
  have hid : 4 * (a * a + a * b + 6 * b * b) * (c * c + c * d + 6 * d * d) -
      (2 * a * c + a * d + b * c + 12 * b * d) * (2 * a * c + a * d + b * c + 12 * b * d) =
      23 * (a * d - b * c) ^ 2 := by ring
  nlinarith only [hid, sq_nonneg (a * d - b * c)]

theorem o23Norm_drop_of_bounds {w y s x : O23} {d m S : ℤ}
    (hd : 0 < d) (_hm : 0 ≤ m) (_hS : 0 ≤ S)
    (hdiv : d * o23Norm w = o23Norm (o23Add y s))
    (hy : o23Norm y ≤ m * o23Norm x)
    (hs : o23Norm s ≤ S)
    (hpos : 0 < (d - m) * o23Norm x - S)
    (hquad : 4 * m * S * o23Norm x < ((d - m) * o23Norm x - S) ^ 2) :
    o23Norm w < o23Norm x := by
  have hnx := o23Norm_nonneg x
  have hny := o23Norm_nonneg y
  have hns := o23Norm_nonneg s
  have hcs := o23Bilin2_sq_le y s
  have h4 : o23Bilin2 y s * o23Bilin2 y s ≤ 4 * m * S * o23Norm x := by
    have h1 : 4 * o23Norm y * o23Norm s ≤ 4 * (m * o23Norm x) * S := by
      nlinarith only [hy, hs, hny, hns, hnx]
    linarith only [hcs, h1]
  have hlt_sq : o23Bilin2 y s * o23Bilin2 y s < ((d - m) * o23Norm x - S) ^ 2 := by
    linarith only [h4, hquad]
  have hbil : o23Bilin2 y s < (d - m) * o23Norm x - S := by
    by_contra hn
    have hge : (d - m) * o23Norm x - S ≤ o23Bilin2 y s := by omega
    nlinarith only [hge, hpos, hlt_sq]
  have hadd := o23Norm_add y s
  have hd_lt : d * o23Norm w < d * o23Norm x := by
    nlinarith only [hdiv, hadd, hy, hs, hbil]
  nlinarith only [hd, hd_lt]

private theorem o23_box_bounds {x : O23} {Nmax B2ab Bb Ba : ℤ}
    (hN : o23Norm x ≤ Nmax) (hBb : 0 ≤ Bb) (hB2ab : 0 ≤ B2ab)
    (hb_sq : 4 * Nmax < 23 * (Bb + 1) * (Bb + 1))
    (ha_sq : 4 * Nmax ≤ B2ab * B2ab)
    (hBa : B2ab + Bb ≤ 2 * Ba + 1) :
    (-Ba ≤ x.1 ∧ x.1 ≤ Ba) ∧ (-Bb ≤ x.2 ∧ x.2 ≤ Bb) := by
  have h4 := o23Norm_four_mul x
  have hb : -Bb ≤ x.2 ∧ x.2 ≤ Bb := by
    constructor <;> by_contra hn
    · have hle : x.2 ≤ -(Bb + 1) := by omega
      have hsq : (Bb + 1) * (Bb + 1) ≤ x.2 * x.2 := by nlinarith only [hle, hBb]
      nlinarith only [h4, hN, hb_sq, hsq, sq_nonneg (2 * x.1 + x.2)]
    · have hge : Bb + 1 ≤ x.2 := by omega
      have hsq : (Bb + 1) * (Bb + 1) ≤ x.2 * x.2 := by nlinarith only [hge, hBb]
      nlinarith only [h4, hN, hb_sq, hsq, sq_nonneg (2 * x.1 + x.2)]
  have h2ab_sq : (2 * x.1 + x.2) * (2 * x.1 + x.2) ≤ B2ab * B2ab := by
    nlinarith only [h4, hN, ha_sq, sq_nonneg x.2]
  have h2ab := int_sq_le_bound (2 * x.1 + x.2) B2ab hB2ab h2ab_sq
  exact ⟨⟨by omega, by omega⟩, hb⟩

/-- Exact division by `π_{2,3} = ω - 2`: `z * (-1 - ω) / 8` on the ideal `(ω - 2)`. -/
def o23DivPi2_3 (z : O23) : O23 :=
  ((6 * z.2 - z.1) / 8, -(z.1 + 2 * z.2) / 8)

/-- Exact division by `ω`: `z * (1 - ω) / 6` on the ideal `(ω)`. -/
def o23DivOmega (z : O23) : O23 :=
  ((z.1 + 6 * z.2) / 6, -z.1 / 6)

theorem o23Pi2_3_mul_div {z : O23} (hz : (z.1 + 2 * z.2) % 8 = 0) :
    o23Mul o23Pi2_3 (o23DivPi2_3 z) = z := by
  rcases z with ⟨a, b⟩; dsimp only at hz
  have h6 : (6 * b - a) % 8 = 0 := by omega
  dsimp [o23Mul, o23Pi2_3, o23DivPi2_3]
  ext <;> dsimp only <;> omega

theorem o23Pi2_3_dvd_iff (z : O23) :
    (z.1 + 2 * z.2) % 8 = 0 ↔ ∃ q : O23, o23Mul o23Pi2_3 q = z := by
  constructor
  · intro hz; exact ⟨o23DivPi2_3 z, o23Pi2_3_mul_div hz⟩
  · rintro ⟨⟨q0, q1⟩, rfl⟩; dsimp [o23Mul, o23Pi2_3]; omega

theorem o23Omega_mul_div {z : O23} (hz : z.1 % 6 = 0) :
    o23Mul o23Omega (o23DivOmega z) = z := by
  rcases z with ⟨a, b⟩; dsimp only at hz
  have h6 : (a + 6 * b) % 6 = 0 := by omega
  dsimp [o23Mul, o23Omega, o23DivOmega]
  ext <;> dsimp only <;> omega

theorem o23Omega_dvd_iff (z : O23) :
    z.1 % 6 = 0 ↔ ∃ q : O23, o23Mul o23Omega q = z := by
  constructor
  · intro hz; exact ⟨o23DivOmega z, o23Omega_mul_div hz⟩
  · rintro ⟨⟨q0, q1⟩, rfl⟩; dsimp [o23Mul, o23Omega]; omega

/-- Irreducibility in `O_{-23}`. -/
def IsO23Irred (x : O23) : Prop :=
  1 < o23Norm x ∧ ∀ a b : O23, o23Mul a b = x → o23Norm a = 1 ∨ o23Norm b = 1

private theorem o23_norm_le5_b_zero (x : O23) (h : o23Norm x ≤ 5) : x.2 = 0 := by
  have h4 := o23Norm_four_mul x
  by_contra hb
  have hb1 : 1 ≤ x.2 * x.2 := mul_self_pos.mpr hb
  nlinarith only [h4, h, hb1, sq_nonneg (2 * x.1 + x.2)]

private theorem o23_norm_eq_six_cases {x : O23} (h : o23Norm x = 6) :
    x = o23Omega ∨ x = o23Neg o23Omega ∨ x = o23Conj o23Omega ∨ x = o23Neg (o23Conj o23Omega) := by
  have hbnd := o23_box_bounds (x := x) (Nmax := 6) (B2ab := 5) (Bb := 1) (Ba := 3)
    (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases x with ⟨a, b⟩; dsimp only at hbnd
  have hbc : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases hbc with rfl | rfl | rfl
  · have hac : a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases hac with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [o23Norm] at h
    · simp [o23Norm] at h
    · simp [o23Norm] at h
    · right; left; rfl
    · right; right; left; rfl
    · simp [o23Norm] at h
    · simp [o23Norm] at h
  · have hac : a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases hac with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [o23Norm] at h
  · have hac : a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases hac with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [o23Norm] at h
    · simp [o23Norm] at h
    · right; right; right; rfl
    · left; rfl
    · simp [o23Norm] at h
    · simp [o23Norm] at h
    · simp [o23Norm] at h

/-- Complete class-number `h = 3` arithmetic obstructions and non-UFD/non-HFD witnesses in `O_{-23}`. -/
theorem o23_class_number3_arithmetic :
    (∀ x : O23, o23Norm x = 1 ↔ x = o23One ∨ x = o23Neg o23One) ∧
    (∀ x : O23, o23Norm x ≠ 2 ∧ o23Norm x ≠ 3 ∧ o23Norm x ≠ 5 ∧ o23Norm x ≠ 7) ∧
    (∀ x : O23, o23Norm x = 4 ↔ x = (2, 0) ∨ x = (-2, 0)) ∧
    (∀ x : O23, o23Norm x = 9 ↔ x = (3, 0) ∨ x = (-3, 0)) ∧
    (∀ x : O23, o23Norm x = 6 ↔
      x = o23Omega ∨ x = o23Neg o23Omega ∨ x = o23Conj o23Omega ∨ x = o23Neg (o23Conj o23Omega)) ∧
    (o23Norm o23Pi2_3 = 8 ∧ o23Mul o23Pi2_3 (o23Conj o23Pi2_3) = (8, 0) ∧
     o23Norm o23Pi3_3 = 27 ∧ o23Mul o23Pi3_3 (o23Conj o23Pi3_3) = (27, 0) ∧
     o23Norm o23Omega = 6 ∧ o23Mul o23Omega (o23Conj o23Omega) = (6, 0)) ∧
    (IsO23Irred (2, 0) ∧ IsO23Irred (3, 0) ∧ IsO23Irred o23Omega ∧ IsO23Irred (o23Conj o23Omega) ∧
     IsO23Irred o23Pi2_3 ∧ IsO23Irred (o23Conj o23Pi2_3) ∧
     IsO23Irred o23Pi3_3 ∧ IsO23Irred (o23Conj o23Pi3_3)) ∧
    (o23Mul (2, 0) (3, 0) = o23Mul o23Omega (o23Conj o23Omega) ∧
     o23Pow (2, 0) 3 = o23Mul o23Pi2_3 (o23Conj o23Pi2_3) ∧
     o23Pow (3, 0) 3 = o23Mul o23Pi3_3 (o23Conj o23Pi3_3)) := by
  have hunits : ∀ x : O23, o23Norm x = 1 ↔ x = o23One ∨ x = o23Neg o23One := by
    intro x; constructor
    · intro hx
      have hb := o23_norm_le5_b_zero x (by omega)
      rcases x with ⟨a, b⟩; dsimp only at hb; subst hb
      have ha : a * a = 1 := by dsimp [o23Norm] at hx; linarith
      rcases (int_sq_eq_one_iff a).mp ha with rfl | rfl
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl) <;> rfl
  have hob : ∀ x : O23, o23Norm x ≠ 2 ∧ o23Norm x ≠ 3 ∧ o23Norm x ≠ 5 ∧ o23Norm x ≠ 7 := by
    intro x
    have hb_imp : ∀ n : ℤ, n ≤ 5 → o23Norm x = n → x.1 * x.1 = n := by
      intro n hn hx
      have hb := o23_norm_le5_b_zero x (by omega)
      rcases x with ⟨a, b⟩; dsimp only at hb; dsimp [o23Norm] at hx; rw [hb] at hx
      linarith
    refine ⟨fun h => int_sq_not_two x.1 (hb_imp 2 (by decide) h),
      fun h => int_sq_not_three x.1 (hb_imp 3 (by decide) h), ?_, ?_⟩
    · intro h
      have hsq := hb_imp 5 (by decide) h
      have hb := int_sq_le_bound x.1 3 (by decide) (by omega)
      have hc : x.1 = -3 ∨ x.1 = -2 ∨ x.1 = -1 ∨ x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 := by omega
      rcases hc with h' | h' | h' | h' | h' | h' | h' <;> (rw [h'] at hsq; norm_num at hsq)
    · intro h
      have hbnd := o23_box_bounds (x := x) (Nmax := 7) (B2ab := 6) (Bb := 1) (Ba := 3)
        (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      rcases x with ⟨a, b⟩; dsimp only at hbnd
      have hbc : b = -1 ∨ b = 0 ∨ b = 1 := by omega
      have hac : a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases hbc with rfl | rfl | rfl <;>
        rcases hac with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [o23Norm] at h
  have hn4 : ∀ x : O23, o23Norm x = 4 ↔ x = (2, 0) ∨ x = (-2, 0) := by
    intro x; constructor
    · intro h
      have hb := o23_norm_le5_b_zero x (by omega)
      rcases x with ⟨a, b⟩; dsimp only at hb; subst hb
      have ha : a * a = 4 := by dsimp [o23Norm] at h; linarith
      rcases (int_sq_eq_four_iff a).mp ha with rfl | rfl <;> [left; right] <;> rfl
    · rintro (rfl | rfl) <;> rfl
  have hn9 : ∀ x : O23, o23Norm x = 9 ↔ x = (3, 0) ∨ x = (-3, 0) := by
    intro x; constructor
    · intro h
      have hbnd := o23_box_bounds (x := x) (Nmax := 9) (B2ab := 6) (Bb := 1) (Ba := 3)
        (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
      rcases x with ⟨a, b⟩; dsimp only at hbnd
      have hbc : b = -1 ∨ b = 0 ∨ b = 1 := by omega
      have hac : a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
      rcases hbc with rfl | rfl | rfl
      · rcases hac with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [o23Norm] at h
      · have ha : a * a = 9 := by dsimp [o23Norm] at h; linarith
        rcases (int_sq_eq_nine_iff a).mp ha with rfl | rfl <;> [left; right] <;> rfl
      · rcases hac with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [o23Norm] at h
    · rintro (rfl | rfl) <;> rfl
  have hn6 : ∀ x : O23, o23Norm x = 6 ↔
      x = o23Omega ∨ x = o23Neg o23Omega ∨ x = o23Conj o23Omega ∨ x = o23Neg (o23Conj o23Omega) := by
    intro x; constructor
    · exact o23_norm_eq_six_cases
    · rintro (rfl | rfl | rfl | rfl) <;> decide
  have hirred_236 : ∀ z : O23, (o23Norm z = 4 ∨ o23Norm z = 6 ∨ o23Norm z = 8 ∨ o23Norm z = 9) →
      IsO23Irred z := by
    intro z hz
    have hgt1 : 1 < o23Norm z := by rcases hz with h | h | h | h <;> omega
    refine ⟨hgt1, fun a b hab => ?_⟩
    have hmul : o23Norm a * o23Norm b = o23Norm z := by rw [← o23Norm_mul, hab]
    have hna := o23Norm_nonneg a; have hnb := o23Norm_nonneg b
    by_contra hboth
    have hna0 : o23Norm a ≠ 0 := fun h => by rw [h, zero_mul] at hmul; rcases hz with hz | hz | hz | hz <;> omega
    have hnb0 : o23Norm b ≠ 0 := fun h => by rw [h, mul_zero] at hmul; rcases hz with hz | hz | hz | hz <;> omega
    have ha2 : 2 ≤ o23Norm a := by omega
    have hb2 : 2 ≤ o23Norm b := by omega
    have ha_le : o23Norm a ≤ 4 := by
      rcases hz with hz | hz | hz | hz <;> nlinarith only [hz, hmul, ha2, hb2]
    have hac : o23Norm a = 2 ∨ o23Norm a = 3 ∨ o23Norm a = 4 := by omega
    rcases hac with ha2' | ha3' | ha4'
    · exact (hob a).1 ha2'
    · exact (hob a).2.1 ha3'
    · have hb_le : o23Norm b ≤ 2 := by
        rcases hz with hz | hz | hz | hz <;> nlinarith only [hz, hmul, ha4', hb2]
      exact (hob b).1 (by omega)
  have hirred_27 : ∀ z : O23, o23Norm z = 27 → ¬ (z.1 % 3 = 0 ∧ z.2 % 3 = 0) → IsO23Irred z := by
    intro z hz _hndiv
    refine ⟨by omega, fun a b hab => ?_⟩
    have hmul : o23Norm a * o23Norm b = 27 := by rw [← o23Norm_mul, hab, hz]
    have hna := o23Norm_nonneg a; have hnb := o23Norm_nonneg b
    by_contra hboth
    have hna0 : o23Norm a ≠ 0 := fun h => by rw [h, zero_mul] at hmul; omega
    have hnb0 : o23Norm b ≠ 0 := fun h => by rw [h, mul_zero] at hmul; omega
    have ha2 : 2 ≤ o23Norm a := by omega
    have hb2 : 2 ≤ o23Norm b := by omega
    have ha_le : o23Norm a ≤ 13 := by nlinarith only [hmul, hb2]
    have hac : o23Norm a = 2 ∨ o23Norm a = 3 ∨ o23Norm a = 4 ∨ o23Norm a = 5 ∨ o23Norm a = 6 ∨
        o23Norm a = 7 ∨ o23Norm a = 8 ∨ o23Norm a = 9 ∨ o23Norm a = 10 ∨ o23Norm a = 11 ∨
        o23Norm a = 12 ∨ o23Norm a = 13 := by omega
    have hcase : o23Norm a = 3 ∨ o23Norm a = 9 := by
      rcases hac with h | h | h | h | h | h | h | h | h | h | h | h <;>
        first | exact Or.inl h | exact Or.inr h | (rw [h] at hmul; omega)
    rcases hcase with ha3 | ha9
    · exact (hob a).2.1 ha3
    · have hb3 : o23Norm b = 3 := by nlinarith only [hmul, ha9]
      exact (hob b).2.1 hb3
  refine ⟨hunits, hob, hn4, hn9, hn6, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨hirred_236 _ (Or.inl rfl), hirred_236 _ (Or.inr (Or.inr (Or.inr rfl))),
      hirred_236 _ (Or.inr (Or.inl rfl)), hirred_236 _ (Or.inr (Or.inl (by decide))),
      hirred_236 _ (Or.inr (Or.inr (Or.inl (by decide)))),
      hirred_236 _ (Or.inr (Or.inr (Or.inl (by decide)))),
      hirred_27 o23Pi3_3 (by decide) (by decide),
      hirred_27 (o23Conj o23Pi3_3) (by decide) (by decide)⟩
  · exact ⟨by decide, by decide, by decide⟩

/-! ### Collatz Map #1 in `O_{-23}`: Rational `mod 2` (`O_{-23}/(2) ≅ 𝔽_2 × 𝔽_2`, `N = 4`) -/

def o23Div2 (z : O23) : O23 := (z.1 / 2, z.2 / 2)
def o23Rem2 (y : O23) : O23 := (y.1 % 2, y.2 % 2)

/-- Rational `mod 2` Collatz step in `O_{-23}`. -/
def o23Mod2Step (m x : O23) : O23 :=
  if x.1 % 2 = 0 ∧ x.2 % 2 = 0 then o23Div2 x
  else
    let y := o23Mul m x
    o23Div2 (o23Add y (o23Rem2 y))

theorem o23Mod2_split_idempotents :
    let e1 : O23 := (0, 1)
    let e2 : O23 := (1, 1)
    (o23Sub (o23Mul e1 e1) e1).1 % 2 = 0 ∧ (o23Sub (o23Mul e1 e1) e1).2 % 2 = 0 ∧
    (o23Sub (o23Mul e2 e2) e2).1 % 2 = 0 ∧ (o23Sub (o23Mul e2 e2) e2).2 % 2 = 0 ∧
    (o23Mul e1 e2).1 % 2 = 0 ∧ (o23Mul e1 e2).2 % 2 = 0 := by
  decide

private theorem o23_four_mul_div2 {z : O23} (hz0 : z.1 % 2 = 0) (hz1 : z.2 % 2 = 0) :
    4 * o23Norm (o23Div2 z) = o23Norm z := by
  rcases z with ⟨a, b⟩; dsimp only at hz0 hz1
  dsimp [o23Norm, o23Div2]
  have ha : a = 2 * (a / 2) := by omega
  have hb : b = 2 * (b / 2) := by omega
  conv_rhs => rw [ha, hb]
  ring

theorem o23Mod2_drop_thresholds {m x : O23} (hm : m = o23One ∨ m = o23Neg o23One)
    (hx : 9 ≤ o23Norm x) :
    o23Norm (o23Mod2Step m x) < o23Norm x := by
  unfold o23Mod2Step
  split_ifs with hev
  · have h4 := o23_four_mul_div2 hev.1 hev.2
    linarith only [h4, hx]
  · set y := o23Mul m x
    have hy : o23Norm y = o23Norm x := by
      rw [o23Norm_mul]
      rcases hm with rfl | rfl
      · rw [show o23Norm o23One = 1 by rfl, one_mul]
      · rw [show o23Norm (o23Neg o23One) = 1 by rfl, one_mul]
    have hpar : (o23Add y (o23Rem2 y)).1 % 2 = 0 ∧ (o23Add y (o23Rem2 y)).2 % 2 = 0 := by
      dsimp [o23Add, o23Rem2]; omega
    have h4 := o23_four_mul_div2 hpar.1 hpar.2
    have hrem : o23Norm (o23Rem2 y) ≤ 8 := by
      dsimp [o23Rem2, o23Norm]
      have r0 : 0 ≤ y.1 % 2 ∧ y.1 % 2 ≤ 1 := by omega
      have r1 : 0 ≤ y.2 % 2 ∧ y.2 % 2 ≤ 1 := by omega
      nlinarith only [r0.1, r0.2, r1.1, r1.2]
    exact o23Norm_drop_of_bounds (d := 4) (m := 1) (S := 8) (by decide) (by decide) (by decide)
      h4 (by linarith only [hy]) hrem (by omega) (by nlinarith only [hx])

private theorem o23Mod2_box8_bool :
    checkBox2D 3 1 (fun x =>
      if o23Norm x ≤ 8 then
        let q4 := (o23Mod2Step o23One)^[4] x
        let n5 := (o23Mod2Step (o23Neg o23One))^[5] x
        decide (q4 = (0, 0) ∨ q4 = (1, 0) ∨ q4 = (0, 1) ∨ q4 = (1, 1)) &&
        decide (n5 = (0, 0))
      else true) = true := by
  decide

private theorem o23Mod2_box8 {x : O23} (hx : o23Norm x ≤ 8) :
    (let q4 := (o23Mod2Step o23One)^[4] x
     q4 = (0, 0) ∨ q4 = (1, 0) ∨ q4 = (0, 1) ∨ q4 = (1, 1)) ∧
    (o23Mod2Step (o23Neg o23One))^[5] x = (0, 0) := by
  have hbnd := o23_box_bounds (x := x) (Nmax := 8) (B2ab := 6) (Bb := 1) (Ba := 3)
    hx (by decide) (by decide) (by decide) (by decide) (by decide)
  have hchk := checkBox2D_sound o23Mod2_box8_bool x hbnd.1 hbnd.2
  have hbt := bool_ite_true hx hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbt
  exact hbt

/-- Global classification for `O_{-23} mod 2` (`m = 1, -1, 3`). -/
theorem o23Mod2_classification :
    (∀ x : O23, x = (0, 0) ∨ x = (1, 0) ∨ x = (0, 1) ∨ x = (1, 1) →
      o23Mod2Step o23One x = x) ∧
    (∀ x : O23, ∃ k,
      let y := (o23Mod2Step o23One)^[k] x
      y = (0, 0) ∨ y = (1, 0) ∨ y = (0, 1) ∨ y = (1, 1)) ∧
    (∀ x : O23, ∃ k, (o23Mod2Step (o23Neg o23One))^[k] x = o23Zero) ∧
    (∀ a : ℤ, (o23Mod2Step (3, 0) (a, 0)).2 = 0) ∧
    (o23Mod2Step (3, 0) (1, 0) = (2, 0) ∧ o23Mod2Step (3, 0) (2, 0) = (1, 0)) ∧
    (∀ k : ℕ, (o23Mod2Step (3, 0))^[k] (-1 + (2 : ℤ) ^ k, 0) = (-1 + (3 : ℤ) ^ k, 0)) := by
  have hdesc8 : ∀ m : O23, (∀ y : O23, 9 ≤ o23Norm y → o23Norm (o23Mod2Step m y) < o23Norm y) →
      ∀ (n : ℕ) (x : O23), (o23Norm x).natAbs = n → ∃ k, o23Norm ((o23Mod2Step m)^[k] x) ≤ 8 := by
    intro m hdrop n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hle : o23Norm x ≤ 8
      · exact ⟨0, by simpa using hle⟩
      · have hlt := hdrop x (by omega)
        have hnn := o23Norm_nonneg (o23Mod2Step m x)
        have hnat : (o23Norm (o23Mod2Step m x)).natAbs < n := by omega
        rcases ih _ hnat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hshift2 : ∀ x q : O23, (x.1 % 2 = 1 ∨ x.2 % 2 = 1) →
      o23Mod2Step (3, 0) (o23Add x (o23Scale 2 q)) =
      o23Add (o23Mod2Step (3, 0) x) (o23Mul (3, 0) q) := by
    intro x q hx
    have hnd1 : ¬ (x.1 % 2 = 0 ∧ x.2 % 2 = 0) := by omega
    have hnd2 : ¬ ((o23Add x (o23Scale 2 q)).1 % 2 = 0 ∧ (o23Add x (o23Scale 2 q)).2 % 2 = 0) := by
      dsimp [o23Add, o23Scale]; omega
    have hite2 : o23Mod2Step (3, 0) (o23Add x (o23Scale 2 q)) =
        o23Div2 (o23Add (o23Mul (3, 0) (o23Add x (o23Scale 2 q)))
          (o23Rem2 (o23Mul (3, 0) (o23Add x (o23Scale 2 q))))) := by
      unfold o23Mod2Step; exact ite_eq_right_iff.mpr (fun ha => absurd ha hnd2)
    have hite1 : o23Mod2Step (3, 0) x =
        o23Div2 (o23Add (o23Mul (3, 0) x) (o23Rem2 (o23Mul (3, 0) x))) := by
      unfold o23Mod2Step; exact ite_eq_right_iff.mpr (fun ha => absurd ha hnd1)
    rw [hite2, hite1]
    rcases x with ⟨a, b⟩; rcases q with ⟨q0, q1⟩
    have hmadd : o23Mul (3, 0) (o23Add (a, b) (o23Scale 2 (q0, q1))) =
        o23Add (o23Mul (3, 0) (a, b)) (o23Scale 2 (o23Mul (3, 0) (q0, q1))) := by
      dsimp [o23Mul, o23Add, o23Scale]; ext <;> ring
    have hrem : o23Rem2 (o23Add (o23Mul (3, 0) (a, b)) (o23Scale 2 (o23Mul (3, 0) (q0, q1)))) =
        o23Rem2 (o23Mul (3, 0) (a, b)) := by
      dsimp [o23Rem2, o23Add, o23Scale, o23Mul]; ext <;> omega
    rw [hmadd, hrem]
    dsimp [o23Div2, o23Add, o23Scale, o23Mul, o23Rem2]
    ext <;> dsimp only <;> omega
  have hhen : ∀ k (q : O23),
      (o23Mod2Step (3, 0))^[k] (o23Add (-1, 0) (o23Scale ((2 : ℤ) ^ k) q)) =
      o23Add (-1, 0) (o23Scale ((3 : ℤ) ^ k) q) := by
    intro k; induction k with
    | zero => intro q; simp [o23Scale, o23Add]
    | succ k ih =>
      intro q
      have h2s : o23Scale ((2 : ℤ) ^ (k + 1)) q = o23Scale 2 (o23Scale ((2 : ℤ) ^ k) q) := by
        dsimp [o23Scale]; rw [pow_succ]; ext <;> ring
      rw [Function.iterate_succ_apply, h2s, hshift2 (-1, 0) _ (by decide)]
      rw [show o23Mod2Step (3, 0) (-1, 0) = (-1, 0) by decide]
      have hs3 : o23Mul (3, 0) (o23Scale ((2 : ℤ) ^ k) q) =
          o23Scale ((2 : ℤ) ^ k) (o23Mul (3, 0) q) := by
        dsimp [o23Mul, o23Scale]; ext <;> ring
      rw [hs3, ih (o23Mul (3, 0) q)]
      congr 1
      dsimp [o23Scale, o23Mul]; rw [pow_succ]; ext <;> ring
  refine ⟨?_, ?_, ?_, ?_, ⟨by decide, by decide⟩, ?_⟩
  · rintro x (rfl | rfl | rfl | rfl) <;> decide
  · intro x
    rcases hdesc8 o23One (fun y hy => o23Mod2_drop_thresholds (Or.inl rfl) hy)
      (o23Norm x).natAbs x rfl with ⟨k, hk⟩
    exact ⟨4 + k, by rw [Function.iterate_add_apply]; exact (o23Mod2_box8 hk).1⟩
  · intro x
    rcases hdesc8 (o23Neg o23One) (fun y hy => o23Mod2_drop_thresholds (Or.inr rfl) hy)
      (o23Norm x).natAbs x rfl with ⟨k, hk⟩
    exact ⟨5 + k, by rw [Function.iterate_add_apply]; exact (o23Mod2_box8 hk).2⟩
  · intro a
    unfold o23Mod2Step
    split_ifs <;> simp [o23Div2, o23Mul, o23Add, o23Rem2]
  · intro k
    have h1 := hhen k o23One
    simpa [o23Scale, o23Add, o23One] using h1

/-! ### Collatz Map #2 in `O_{-23}`: Principalized `mod (ω - 2)` (`𝔭_2^3`-Collatz, `N = 8`) -/

def o23Mod8S (t : ℤ) : ℤ :=
  let r := t % 8
  if r ≤ 4 then r else r - 8

/-- `𝔭_2^3`-Collatz map modulo `π_{2,3} = ω - 2` using `O_{-23}/(ω - 2) ≅ ℤ/8ℤ` balanced shifts `{-3..4}`. -/
def o23ModPi2_3Step (m x : O23) : O23 :=
  if (x.1 + 2 * x.2) % 8 = 0 then o23DivPi2_3 x
  else
    let y := o23Mul m x
    let r := o23Mod8S (y.1 + 2 * y.2)
    o23DivPi2_3 (y.1 - r, y.2)

private theorem o23Mod8S_spec (t : ℤ) :
    (t - o23Mod8S t) % 8 = 0 ∧ -3 ≤ o23Mod8S t ∧ o23Mod8S t ≤ 4 := by
  dsimp [o23Mod8S]
  split_ifs <;> omega

private theorem o23_eight_mul_divPi2_3 {z : O23} (hz : (z.1 + 2 * z.2) % 8 = 0) :
    8 * o23Norm (o23DivPi2_3 z) = o23Norm z := by
  have hmul := congrArg o23Norm (o23Pi2_3_mul_div hz)
  rw [o23Norm_mul, show o23Norm o23Pi2_3 = 8 by decide] at hmul
  exact hmul

private theorem o23ModPi2_3_le4_box_bool :
    checkBox2D 2 0 (fun x =>
      if 1 ≤ o23Norm x ∧ o23Norm x ≤ 4 then
        decide (o23Norm (o23ModPi2_3Step o23One x) < o23Norm x) &&
        decide (o23Norm (o23ModPi2_3Step (o23Neg o23One) x) < o23Norm x)
      else true) = true := by
  decide

theorem o23ModPi2_3_drop_thresholds {m x : O23} :
    ((m = o23One ∨ m = o23Neg o23One) → x ≠ o23Zero → o23Norm (o23ModPi2_3Step m x) < o23Norm x) ∧
    (m = (2, 0) → 24 ≤ o23Norm x → o23Norm (o23ModPi2_3Step m x) < o23Norm x) ∧
    ((m = o23Omega ∨ m = (-1, 1)) → 112 ≤ o23Norm x → o23Norm (o23ModPi2_3Step m x) < o23Norm x) := by
  have hdrop_gen : ∀ (nm : ℤ), 0 ≤ nm → o23Norm m = nm →
      ∀ (thresh : ℤ), 1 ≤ thresh → 0 < (8 - nm) * thresh - 16 →
      4 * nm * 16 * thresh < ((8 - nm) * thresh - 16) ^ 2 →
      nm < 8 →
      ∀ x : O23, thresh ≤ o23Norm x → o23Norm (o23ModPi2_3Step m x) < o23Norm x := by
    intro nm hnm hm thresh hth1 hth_pos hth_q hlt8 x hx
    unfold o23ModPi2_3Step
    split_ifs with hdiv
    · have h8 := o23_eight_mul_divPi2_3 hdiv
      linarith only [h8, hx, hth1]
    · set y := o23Mul m x
      set r := o23Mod8S (y.1 + 2 * y.2)
      have hr := o23Mod8S_spec (y.1 + 2 * y.2)
      have hdiv_yr : ((y.1 - r, y.2).1 + 2 * (y.1 - r, y.2).2) % 8 = 0 := by
        dsimp only; omega
      have h8 := o23_eight_mul_divPi2_3 hdiv_yr
      have hsub_eq : (y.1 - r, y.2) = o23Add y (-r, 0) := by
        rcases y with ⟨y0, y1⟩; dsimp [o23Add]; ext <;> ring
      rw [hsub_eq] at h8
      have hy : o23Norm y ≤ nm * o23Norm x := by rw [o23Norm_mul, hm]
      have hs : o23Norm (-r, 0) ≤ 16 := by
        dsimp [o23Norm]
        have hr_b : -4 ≤ -r ∧ -r ≤ 3 := by omega
        nlinarith only [hr_b.1, hr_b.2]
      have hdiff_nx : 0 ≤ o23Norm x - thresh := by omega
      have hx_pos : 0 < (8 - nm) * o23Norm x - 16 := by nlinarith only [hth_pos, hx, hlt8]
      have hx_quad : 4 * nm * 16 * o23Norm x < ((8 - nm) * o23Norm x - 16) ^ 2 := by
        set δ := o23Norm x - thresh
        have hnx_eq : o23Norm x = thresh + δ := by omega
        rw [hnx_eq]
        have hA : 0 ≤ (8 - nm) ^ 2 * δ * δ := by nlinarith only [hdiff_nx, sq_nonneg ((8 - nm) * δ)]
        have hB : 0 ≤ (2 * (8 - nm) * ((8 - nm) * thresh - 16) - 4 * nm * 16) * δ := by
          have hc : 0 < 2 * (8 - nm) * ((8 - nm) * thresh - 16) - 4 * nm * 16 := by
            nlinarith only [hth_q, hth_pos, hth1, hnm, hlt8]
          nlinarith only [hc, hdiff_nx]
        nlinarith only [hth_q, hA, hB]
      dsimp only
      rw [hsub_eq]
      exact o23Norm_drop_of_bounds (d := 8) (m := nm) (S := 16) (by decide) hnm (by decide)
        h8 hy hs hx_pos hx_quad
  refine ⟨?_, ?_, ?_⟩
  · intro hm hx0
    by_cases hx5 : 5 ≤ o23Norm x
    · have hnm : o23Norm m = 1 := by rcases hm with rfl | rfl <;> decide
      exact hdrop_gen 1 (by decide) hnm 5 (by decide) (by decide) (by decide) (by decide) x hx5
    · have hnn := o23Norm_nonneg x
      have hne0 : o23Norm x ≠ 0 := fun hz => hx0 ((o23Norm_eq_zero_iff x).mp hz)
      have hle4 : 1 ≤ o23Norm x ∧ o23Norm x ≤ 4 := by omega
      have hbnd := o23_box_bounds (x := x) (Nmax := 4) (B2ab := 4) (Bb := 0) (Ba := 2)
        hle4.2 (by decide) (by decide) (by decide) (by decide) (by decide)
      have hchk := checkBox2D_sound o23ModPi2_3_le4_box_bool x hbnd.1 hbnd.2
      have hbt := bool_ite_true hle4 hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbt
      rcases hm with rfl | rfl <;> [exact hbt.1; exact hbt.2]
  · intro hm hx24
    subst hm
    exact hdrop_gen 4 (by decide) (by decide) 24 (by decide) (by decide) (by decide) (by decide) x hx24
  · intro hm hx112
    have hnm : o23Norm m = 6 := by rcases hm with rfl | rfl <;> decide
    exact hdrop_gen 6 (by decide) hnm 112 (by decide) (by decide) (by decide) (by decide) x hx112

private theorem o23ModPi2_3_box23_bool :
    checkBox2D 6 2 (fun x =>
      if o23Norm x ≤ 23 then
        let c6 := (o23ModPi2_3Step (2, 0))^[6] x
        decide (c6 = (0, 0) ∨ c6 = (-2, 0) ∨ c6 = (1, 1) ∨ c6 = (1, -1))
      else true) = true := by
  decide

private def o23DropOrHit5 (m : O23) (isAttr : O23 → Bool) (x : O23) : Bool :=
  let nx := o23Norm x
  let x1 := o23ModPi2_3Step m x
  let x2 := o23ModPi2_3Step m x1
  let x3 := o23ModPi2_3Step m x2
  let x4 := o23ModPi2_3Step m x3
  let x5 := o23ModPi2_3Step m x4
  isAttr x ||
  isAttr x1 || decide (o23Norm x1 < nx) ||
  isAttr x2 || decide (o23Norm x2 < nx) ||
  isAttr x3 || decide (o23Norm x3 < nx) ||
  isAttr x4 || decide (o23Norm x4 < nx) ||
  isAttr x5 || decide (o23Norm x5 < nx)

private theorem o23ModPi2_3_box111_drop5_bool :
    checkBox2D 13 4 (fun x =>
      if o23Norm x ≤ 111 then
        o23DropOrHit5 o23Omega (fun z => decide (z.2 = 0 ∧ -1 ≤ z.1 ∧ z.1 ≤ 2)) x &&
        o23DropOrHit5 (-1, 1) (fun z => decide (z.2 = 0 ∧ -3 ≤ z.1 ∧ z.1 ≤ 4)) x
      else true) = true := by
  decide

private theorem o23ModPi2_3_box23 {x : O23} (hx : o23Norm x ≤ 23) :
    let c6 := (o23ModPi2_3Step (2, 0))^[6] x
    c6 = (0, 0) ∨ c6 = (-2, 0) ∨ c6 = (1, 1) ∨ c6 = (1, -1) := by
  have hbnd := o23_box_bounds (x := x) (Nmax := 23) (B2ab := 10) (Bb := 2) (Ba := 6)
    hx (by decide) (by decide) (by decide) (by decide) (by decide)
  have hchk := checkBox2D_sound o23ModPi2_3_box23_bool x hbnd.1 hbnd.2
  have hbt := bool_ite_true hx hchk
  simpa [decide_eq_true_eq] using hbt

private theorem o23DropOrHit5_elim {m : O23} {isAttr : O23 → Bool} {P : O23 → Prop}
    (hP : ∀ z, isAttr z = true → P z)
    (hdrop : ∀ y : O23, 112 ≤ o23Norm y → o23Norm (o23ModPi2_3Step m y) < o23Norm y)
    (hbox : ∀ x : O23, o23Norm x ≤ 111 → o23DropOrHit5 m isAttr x = true) :
    ∀ (n : ℕ) (x : O23), (o23Norm x).natAbs = n → ∃ k, P ((o23ModPi2_3Step m)^[k] x) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hn
    by_cases hx : o23Norm x ≤ 111
    · have hb := hbox x hx
      dsimp [o23DropOrHit5] at hb
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
      have hx1 : o23ModPi2_3Step m x = (o23ModPi2_3Step m)^[1] x := by rfl
      have hx2 : o23ModPi2_3Step m (o23ModPi2_3Step m x) = (o23ModPi2_3Step m)^[2] x := by rfl
      have hx3 : o23ModPi2_3Step m (o23ModPi2_3Step m (o23ModPi2_3Step m x)) = (o23ModPi2_3Step m)^[3] x := by rfl
      have hx4 : o23ModPi2_3Step m (o23ModPi2_3Step m (o23ModPi2_3Step m (o23ModPi2_3Step m x))) =
          (o23ModPi2_3Step m)^[4] x := by rfl
      have hx5 : o23ModPi2_3Step m (o23ModPi2_3Step m (o23ModPi2_3Step m (o23ModPi2_3Step m
          (o23ModPi2_3Step m x)))) = (o23ModPi2_3Step m)^[5] x := by rfl
      have step_lt : ∀ j : ℕ, o23Norm ((o23ModPi2_3Step m)^[j] x) < o23Norm x →
          ∃ k, P ((o23ModPi2_3Step m)^[k] x) := by
        intro j hj
        have hnn := o23Norm_nonneg ((o23ModPi2_3Step m)^[j] x)
        have hnat : (o23Norm ((o23ModPi2_3Step m)^[j] x)).natAbs < n := by omega
        rcases ih _ hnat _ rfl with ⟨k, hk⟩
        exact ⟨k + j, by rw [Function.iterate_add_apply]; exact hk⟩
      rcases hb with (((((((((ha0 | ha1) | hd1) | ha2) | hd2) | ha3) | hd3) | ha4) | hd4) | ha5) | hd5
      · exact ⟨0, hP _ ha0⟩
      · exact ⟨1, hP _ ha1⟩
      · exact step_lt 1 (by rw [← hx1]; exact hd1)
      · exact ⟨2, hP _ ha2⟩
      · exact step_lt 2 (by rw [← hx2]; exact hd2)
      · exact ⟨3, hP _ ha3⟩
      · exact step_lt 3 (by rw [← hx3]; exact hd3)
      · exact ⟨4, hP _ ha4⟩
      · exact step_lt 4 (by rw [← hx4]; exact hd4)
      · exact ⟨5, hP _ ha5⟩
      · exact step_lt 5 (by rw [← hx5]; exact hd5)
    · have hlt := hdrop x (by omega)
      have hnn := o23Norm_nonneg (o23ModPi2_3Step m x)
      have hnat : (o23Norm (o23ModPi2_3Step m x)).natAbs < n := by omega
      rcases ih _ hnat _ rfl with ⟨k, hk⟩
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

/-- Global classification of `O_{-23} mod (ω - 2)` (`𝔭_2^3`-Collatz) across `m = ±1, 2, ω, ω-1, ω+2, ω-4, 3`. -/
theorem o23ModPi2_3_classification :
    (∀ m : O23, (m = o23One ∨ m = o23Neg o23One) →
      ∀ x : O23, ∃ k, (o23ModPi2_3Step m)^[k] x = o23Zero) ∧
    (o23ModPi2_3Step (2, 0) (-2, 0) = (1, 1) ∧
     o23ModPi2_3Step (2, 0) (1, 1) = (1, -1) ∧
     o23ModPi2_3Step (2, 0) (1, -1) = (-2, 0)) ∧
    (∀ x : O23, ∃ k,
      let y := (o23ModPi2_3Step (2, 0))^[k] x
      y = (0, 0) ∨ y = (-2, 0) ∨ y = (1, 1) ∨ y = (1, -1)) ∧
    (∀ a : ℤ, -1 ≤ a ∧ a ≤ 2 → o23ModPi2_3Step o23Omega (a, 0) = (a, 0)) ∧
    (∀ x : O23, ∃ k,
      let y := (o23ModPi2_3Step o23Omega)^[k] x
      y.2 = 0 ∧ -1 ≤ y.1 ∧ y.1 ≤ 2) ∧
    (∀ a : ℤ, -3 ≤ a ∧ a ≤ 4 → o23ModPi2_3Step (-1, 1) (a, 0) = (a, 0)) ∧
    (∀ x : O23, ∃ k,
      let y := (o23ModPi2_3Step (-1, 1))^[k] x
      y.2 = 0 ∧ -3 ≤ y.1 ∧ y.1 ≤ 4) ∧
    (∀ m : O23, (m = (2, 1) ∨ m = (-4, 1)) →
      ∀ k : ℕ, (o23ModPi2_3Step m)^[k] (o23Add o23One (o23Pow o23Pi2_3 k)) =
        o23Add o23One (o23Pow m k)) ∧
    (o23ModPi2_3Step (3, 0) (-1, 2) = (5, -1) ∧
     o23ModPi2_3Step (3, 0) (5, -1) = (-4, -1) ∧
     o23ModPi2_3Step (3, 0) (-4, -1) = (-1, 2) ∧
     o23Norm ((o23ModPi2_3Step (3, 0))^[5] (13331, 0)) = 320241896) := by
  have hzero : ∀ m : O23, (∀ y : O23, y ≠ o23Zero → o23Norm (o23ModPi2_3Step m y) < o23Norm y) →
      ∀ (n : ℕ) (x : O23), (o23Norm x).natAbs = n → ∃ k, (o23ModPi2_3Step m)^[k] x = o23Zero := by
    intro m hdrop n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hx0 : x = o23Zero
      · exact ⟨0, by simpa using hx0⟩
      · have hlt := hdrop x hx0
        have hnn := o23Norm_nonneg (o23ModPi2_3Step m x)
        have hnat : (o23Norm (o23ModPi2_3Step m x)).natAbs < n := by omega
        rcases ih _ hnat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdesc23 : ∀ (n : ℕ) (x : O23), (o23Norm x).natAbs = n →
      ∃ k, o23Norm ((o23ModPi2_3Step (2, 0))^[k] x) ≤ 23 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hle : o23Norm x ≤ 23
      · exact ⟨0, by simpa using hle⟩
      · have hlt := (o23ModPi2_3_drop_thresholds (m := (2, 0)) (x := x)).2.1 rfl (by omega)
        have hnn := o23Norm_nonneg (o23ModPi2_3Step (2, 0) x)
        have hnat : (o23Norm (o23ModPi2_3Step (2, 0) x)).natAbs < n := by omega
        rcases ih _ hnat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hbox111 : ∀ x : O23, o23Norm x ≤ 111 →
      o23DropOrHit5 o23Omega (fun z => decide (z.2 = 0 ∧ -1 ≤ z.1 ∧ z.1 ≤ 2)) x = true ∧
      o23DropOrHit5 (-1, 1) (fun z => decide (z.2 = 0 ∧ -3 ≤ z.1 ∧ z.1 ≤ 4)) x = true := by
    intro x hx
    have hbnd := o23_box_bounds (x := x) (Nmax := 111) (B2ab := 22) (Bb := 4) (Ba := 13)
      hx (by decide) (by decide) (by decide) (by decide) (by decide)
    have hchk := checkBox2D_sound o23ModPi2_3_box111_drop5_bool x hbnd.1 hbnd.2
    have hbt := bool_ite_true hx hchk
    rwa [Bool.and_eq_true] at hbt
  have hshift_p : ∀ m x q : O23, (x.1 + 2 * x.2) % 8 ≠ 0 →
      o23ModPi2_3Step m (o23Add x (o23Mul o23Pi2_3 q)) =
      o23Add (o23ModPi2_3Step m x) (o23Mul m q) := by
    intro m x q hx
    have hx' : ((o23Add x (o23Mul o23Pi2_3 q)).1 + 2 * (o23Add x (o23Mul o23Pi2_3 q)).2) % 8 ≠ 0 := by
      rcases x with ⟨x0, x1⟩; rcases q with ⟨q0, q1⟩
      dsimp [o23Add, o23Mul, o23Pi2_3] at hx ⊢; omega
    have hite2 : o23ModPi2_3Step m (o23Add x (o23Mul o23Pi2_3 q)) =
        o23DivPi2_3 ((o23Mul m (o23Add x (o23Mul o23Pi2_3 q))).1 -
          o23Mod8S ((o23Mul m (o23Add x (o23Mul o23Pi2_3 q))).1 +
            2 * (o23Mul m (o23Add x (o23Mul o23Pi2_3 q))).2),
          (o23Mul m (o23Add x (o23Mul o23Pi2_3 q))).2) := by
      unfold o23ModPi2_3Step
      exact ite_eq_right_iff.mpr (fun h => absurd h hx')
    have hite1 : o23ModPi2_3Step m x =
        o23DivPi2_3 ((o23Mul m x).1 - o23Mod8S ((o23Mul m x).1 + 2 * (o23Mul m x).2),
          (o23Mul m x).2) := by
      unfold o23ModPi2_3Step
      exact ite_eq_right_iff.mpr (fun h => absurd h hx)
    rw [hite2, hite1]
    set z := o23Mul m q
    have hlin_sum : o23Mul m (o23Add x (o23Mul o23Pi2_3 q)) =
        o23Add (o23Mul m x) (o23Mul o23Pi2_3 z) := by
      rw [o23Mul_add, ← o23Mul_assoc, o23Mul_comm m o23Pi2_3, o23Mul_assoc]
    rw [hlin_sum]
    have hsum8 : ((o23Add (o23Mul m x) (o23Mul o23Pi2_3 z)).1 +
        2 * (o23Add (o23Mul m x) (o23Mul o23Pi2_3 z)).2) % 8 =
        ((o23Mul m x).1 + 2 * (o23Mul m x).2) % 8 := by
      rcases o23Mul m x with ⟨y0, y1⟩; rcases z with ⟨z0, z1⟩
      dsimp [o23Add, o23Mul, o23Pi2_3]; omega
    have hr_eq : o23Mod8S ((o23Add (o23Mul m x) (o23Mul o23Pi2_3 z)).1 +
        2 * (o23Add (o23Mul m x) (o23Mul o23Pi2_3 z)).2) =
        o23Mod8S ((o23Mul m x).1 + 2 * (o23Mul m x).2) := by
      unfold o23Mod8S; rw [hsum8]
    rw [hr_eq]
    rcases o23Mul m x with ⟨y0, y1⟩; rcases z with ⟨z0, z1⟩
    dsimp [o23DivPi2_3, o23Add, o23Mul, o23Pi2_3]
    ext <;> dsimp only <;> omega
  have htor_p : ∀ m : O23, o23ModPi2_3Step m o23One = o23One →
      ∀ k : ℕ, (o23ModPi2_3Step m)^[k] (o23Add o23One (o23Pow o23Pi2_3 k)) =
        o23Add o23One (o23Pow m k) := by
    intro m hfix k
    have hgen : ∀ q : O23,
        (o23ModPi2_3Step m)^[k] (o23Add o23One (o23Mul (o23Pow o23Pi2_3 k) q)) =
        o23Add o23One (o23Mul (o23Pow m k) q) := by
      induction k with
      | zero => intro q; simp [o23Pow, o23Mul_one_left]
      | succ k ih =>
        intro q
        have hp : o23Mul (o23Pow o23Pi2_3 (k + 1)) q =
            o23Mul o23Pi2_3 (o23Mul (o23Pow o23Pi2_3 k) q) := by
          rw [o23Pow, o23Mul_comm (o23Pow o23Pi2_3 k) o23Pi2_3, o23Mul_assoc]
        rw [Function.iterate_succ_apply, hp, hshift_p m o23One _ (by decide), hfix]
        have hc : o23Mul m (o23Mul (o23Pow o23Pi2_3 k) q) =
            o23Mul (o23Pow o23Pi2_3 k) (o23Mul m q) := by
          rw [← o23Mul_assoc, o23Mul_comm m, o23Mul_assoc]
        rw [hc, ih (o23Mul m q)]
        congr 1; rw [← o23Mul_assoc]; rfl
    simpa [o23Mul_one_right] using hgen o23One
  refine ⟨?_, ⟨by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨by decide, by decide, by decide, by decide⟩⟩
  · intro m hm x
    exact hzero m (fun y hy => o23ModPi2_3_drop_thresholds.1 hm hy) (o23Norm x).natAbs x rfl
  · intro x
    rcases hdesc23 (o23Norm x).natAbs x rfl with ⟨k, hk⟩
    exact ⟨6 + k, by rw [Function.iterate_add_apply]; exact o23ModPi2_3_box23 hk⟩
  · intro a ha
    have hc : a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> decide
  · intro x
    exact o23DropOrHit5_elim (fun z hz => by simpa [decide_eq_true_eq] using hz)
      (fun y hy => o23ModPi2_3_drop_thresholds.2.2 (Or.inl rfl) hy)
      (fun z hz => (hbox111 z hz).1)
      (o23Norm x).natAbs x rfl
  · intro a ha
    have hc : a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro x
    exact o23DropOrHit5_elim (fun z hz => by simpa [decide_eq_true_eq] using hz)
      (fun y hy => o23ModPi2_3_drop_thresholds.2.2 (Or.inr rfl) hy)
      (fun z hz => (hbox111 z hz).2)
      (o23Norm x).natAbs x rfl
  · rintro m (rfl | rfl) k
    · exact htor_p (2, 1) (by decide) k
    · exact htor_p (-4, 1) (by decide) k

/-! ### Collatz Map #3 in `O_{-23}`: Cross-Class Principalized `mod ω` (`𝔭_2 𝔭_3`-Collatz, `N = 6`) -/

def o23Mod6S (t : ℤ) : ℤ :=
  let r := t % 6
  if r ≤ 3 then r else r - 6

/-- `𝔭_2 𝔭_3`-Collatz map modulo `ω` using `O_{-23}/(ω) ≅ ℤ/6ℤ` balanced shifts `{-2..3}`. -/
def o23ModOmegaStep (m x : O23) : O23 :=
  if x.1 % 6 = 0 then o23DivOmega x
  else
    let y := o23Mul m x
    let r := o23Mod6S y.1
    o23DivOmega (y.1 - r, y.2)

private theorem o23Mod6S_spec (t : ℤ) :
    (t - o23Mod6S t) % 6 = 0 ∧ -2 ≤ o23Mod6S t ∧ o23Mod6S t ≤ 3 := by
  dsimp [o23Mod6S]; split_ifs <;> omega

private theorem o23_six_mul_divOmega {z : O23} (hz : z.1 % 6 = 0) :
    6 * o23Norm (o23DivOmega z) = o23Norm z := by
  have hmul := congrArg o23Norm (o23Omega_mul_div hz)
  rw [o23Norm_mul, show o23Norm o23Omega = 6 by decide] at hmul
  exact hmul

private theorem o23ModOmega_le4_box_bool :
    checkBox2D 2 0 (fun x =>
      if 1 ≤ o23Norm x ∧ o23Norm x ≤ 4 then
        decide (o23Norm (o23ModOmegaStep o23One x) < o23Norm x) &&
        decide (o23Norm (o23ModOmegaStep (o23Neg o23One) x) < o23Norm x)
      else true) = true := by
  decide

theorem o23ModOmega_drop_thresholds {m x : O23} :
    ((m = o23One ∨ m = o23Neg o23One) → x ≠ o23Zero → o23Norm (o23ModOmegaStep m x) < o23Norm x) ∧
    ((m = (2, 0) ∨ m = (-2, 0)) → 45 ≤ o23Norm x → o23Norm (o23ModOmegaStep m x) < o23Norm x) := by
  have hdrop_gen : ∀ (nm : ℤ), 0 ≤ nm → o23Norm m = nm →
      ∀ (thresh : ℤ), 1 ≤ thresh → 0 < (6 - nm) * thresh - 9 →
      4 * nm * 9 * thresh < ((6 - nm) * thresh - 9) ^ 2 →
      nm < 6 →
      ∀ x : O23, thresh ≤ o23Norm x → o23Norm (o23ModOmegaStep m x) < o23Norm x := by
    intro nm hnm hm thresh hth1 hth_pos hth_q hlt6 x hx
    unfold o23ModOmegaStep
    split_ifs with hdiv
    · have h6 := o23_six_mul_divOmega hdiv
      linarith only [h6, hx, hth1]
    · set y := o23Mul m x
      set r := o23Mod6S y.1
      have hr := o23Mod6S_spec y.1
      have hdiv_yr : (y.1 - r, y.2).1 % 6 = 0 := by dsimp only; omega
      have h6 := o23_six_mul_divOmega hdiv_yr
      have hsub_eq : (y.1 - r, y.2) = o23Add y (-r, 0) := by
        rcases y with ⟨y0, y1⟩; dsimp [o23Add]; ext <;> ring
      rw [hsub_eq] at h6
      have hy : o23Norm y ≤ nm * o23Norm x := by rw [o23Norm_mul, hm]
      have hs : o23Norm (-r, 0) ≤ 9 := by
        dsimp [o23Norm]
        have hr_b : -3 ≤ -r ∧ -r ≤ 2 := by omega
        nlinarith only [hr_b.1, hr_b.2]
      have hdiff_nx : 0 ≤ o23Norm x - thresh := by omega
      have hx_pos : 0 < (6 - nm) * o23Norm x - 9 := by nlinarith only [hth_pos, hx, hlt6]
      have hx_quad : 4 * nm * 9 * o23Norm x < ((6 - nm) * o23Norm x - 9) ^ 2 := by
        set δ := o23Norm x - thresh
        have hnx_eq : o23Norm x = thresh + δ := by omega
        rw [hnx_eq]
        have hA : 0 ≤ (6 - nm) ^ 2 * δ * δ := by nlinarith only [hdiff_nx, sq_nonneg ((6 - nm) * δ)]
        have hB : 0 ≤ (2 * (6 - nm) * ((6 - nm) * thresh - 9) - 4 * nm * 9) * δ := by
          have hc : 0 < 2 * (6 - nm) * ((6 - nm) * thresh - 9) - 4 * nm * 9 := by
            nlinarith only [hth_q, hth_pos, hth1, hnm, hlt6]
          nlinarith only [hc, hdiff_nx]
        nlinarith only [hth_q, hA, hB]
      dsimp only
      rw [hsub_eq]
      exact o23Norm_drop_of_bounds (d := 6) (m := nm) (S := 9) (by decide) hnm (by decide)
        h6 hy hs hx_pos hx_quad
  refine ⟨?_, ?_⟩
  · intro hm hx0
    by_cases hx5 : 5 ≤ o23Norm x
    · have hnm : o23Norm m = 1 := by rcases hm with rfl | rfl <;> decide
      exact hdrop_gen 1 (by decide) hnm 5 (by decide) (by decide) (by decide) (by decide) x hx5
    · have hnn := o23Norm_nonneg x
      have hne0 : o23Norm x ≠ 0 := fun hz => hx0 ((o23Norm_eq_zero_iff x).mp hz)
      have hle4 : 1 ≤ o23Norm x ∧ o23Norm x ≤ 4 := by omega
      have hbnd := o23_box_bounds (x := x) (Nmax := 4) (B2ab := 4) (Bb := 0) (Ba := 2)
        hle4.2 (by decide) (by decide) (by decide) (by decide) (by decide)
      have hchk := checkBox2D_sound o23ModOmega_le4_box_bool x hbnd.1 hbnd.2
      have hbt := bool_ite_true hle4 hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbt
      rcases hm with rfl | rfl <;> [exact hbt.1; exact hbt.2]
  · intro hm hx45
    have hnm : o23Norm m = 4 := by rcases hm with rfl | rfl <;> decide
    exact hdrop_gen 4 (by decide) hnm 45 (by decide) (by decide) (by decide) (by decide) x hx45

private theorem o23ModOmega_box44_bool :
    checkBox2D 8 2 (fun x =>
      if o23Norm x ≤ 44 then
        let p12 := (o23ModOmegaStep (2, 0))^[12] x
        let n12 := (o23ModOmegaStep (-2, 0))^[12] x
        decide (p12 = (0, 0) ∨ p12 = (-2, 0) ∨ p12 = (-1, 1) ∨ p12 = (2, 0) ∨ p12 = (1, -1)) &&
        decide (n12 = (0, 0) ∨ n12 = (-2, 0) ∨ n12 = (1, -1) ∨ n12 = (2, 0) ∨ n12 = (-1, 1))
      else true) = true := by
  decide

private theorem o23ModOmega_box44 {x : O23} (hx : o23Norm x ≤ 44) :
    (let p12 := (o23ModOmegaStep (2, 0))^[12] x
     p12 = (0, 0) ∨ p12 = (-2, 0) ∨ p12 = (-1, 1) ∨ p12 = (2, 0) ∨ p12 = (1, -1)) ∧
    (let n12 := (o23ModOmegaStep (-2, 0))^[12] x
     n12 = (0, 0) ∨ n12 = (-2, 0) ∨ n12 = (1, -1) ∨ n12 = (2, 0) ∨ n12 = (-1, 1)) := by
  have hbnd := o23_box_bounds (x := x) (Nmax := 44) (B2ab := 14) (Bb := 2) (Ba := 8)
    hx (by decide) (by decide) (by decide) (by decide) (by decide)
  have hchk := checkBox2D_sound o23ModOmega_box44_bool x hbnd.1 hbnd.2
  have hbt := bool_ite_true hx hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbt
  exact hbt

/-- Global classification of `O_{-23} mod ω` (`𝔭_2 𝔭_3`-Collatz) across `m = ±1, ±2, 1 + ω, 3`. -/
theorem o23ModOmega_classification :
    (∀ m : O23, (m = o23One ∨ m = o23Neg o23One) →
      ∀ x : O23, ∃ k, (o23ModOmegaStep m)^[k] x = o23Zero) ∧
    (o23ModOmegaStep (2, 0) (-2, 0) = (-1, 1) ∧
     o23ModOmegaStep (2, 0) (-1, 1) = (2, 0) ∧
     o23ModOmegaStep (2, 0) (2, 0) = (1, -1) ∧
     o23ModOmegaStep (2, 0) (1, -1) = (-2, 0)) ∧
    (o23ModOmegaStep (-2, 0) (-2, 0) = (1, -1) ∧
     o23ModOmegaStep (-2, 0) (1, -1) = (2, 0) ∧
     o23ModOmegaStep (-2, 0) (2, 0) = (-1, 1) ∧
     o23ModOmegaStep (-2, 0) (-1, 1) = (-2, 0)) ∧
    (∀ m : O23, (m = (2, 0) ∨ m = (-2, 0)) →
      ∀ x : O23, ∃ k,
        let y := (o23ModOmegaStep m)^[k] x
        y = (0, 0) ∨ y = (-2, 0) ∨ y = (-1, 1) ∨ y = (2, 0) ∨ y = (1, -1)) ∧
    (∀ k : ℕ, (o23ModOmegaStep (1, 1))^[k] (o23Add o23One (o23Pow o23Omega k)) =
      o23Add o23One (o23Pow (1, 1) k)) ∧
    (o23Norm ((o23ModOmegaStep (3, 0))^[8] (-5, -2)) = 2088) := by
  have hzero : ∀ m : O23, (∀ y : O23, y ≠ o23Zero → o23Norm (o23ModOmegaStep m y) < o23Norm y) →
      ∀ (n : ℕ) (x : O23), (o23Norm x).natAbs = n → ∃ k, (o23ModOmegaStep m)^[k] x = o23Zero := by
    intro m hdrop n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hx0 : x = o23Zero
      · exact ⟨0, by simpa using hx0⟩
      · have hlt := hdrop x hx0
        have hnn := o23Norm_nonneg (o23ModOmegaStep m x)
        have hnat : (o23Norm (o23ModOmegaStep m x)).natAbs < n := by omega
        rcases ih _ hnat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdesc44 : ∀ m : O23, (∀ y : O23, 45 ≤ o23Norm y → o23Norm (o23ModOmegaStep m y) < o23Norm y) →
      ∀ (n : ℕ) (x : O23), (o23Norm x).natAbs = n → ∃ k, o23Norm ((o23ModOmegaStep m)^[k] x) ≤ 44 := by
    intro m hdrop n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hle : o23Norm x ≤ 44
      · exact ⟨0, by simpa using hle⟩
      · have hlt := hdrop x (by omega)
        have hnn := o23Norm_nonneg (o23ModOmegaStep m x)
        have hnat : (o23Norm (o23ModOmegaStep m x)).natAbs < n := by omega
        rcases ih _ hnat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hshift_o : ∀ m x q : O23, x.1 % 6 ≠ 0 →
      o23ModOmegaStep m (o23Add x (o23Mul o23Omega q)) =
      o23Add (o23ModOmegaStep m x) (o23Mul m q) := by
    intro m x q hx
    have hnd2 : (o23Add x (o23Mul o23Omega q)).1 % 6 ≠ 0 := by
      rcases x with ⟨x0, x1⟩; rcases q with ⟨q0, q1⟩
      dsimp [o23Add, o23Mul, o23Omega] at hx ⊢; omega
    have hite2 : o23ModOmegaStep m (o23Add x (o23Mul o23Omega q)) =
        o23DivOmega ((o23Mul m (o23Add x (o23Mul o23Omega q))).1 -
          o23Mod6S ((o23Mul m (o23Add x (o23Mul o23Omega q))).1),
          (o23Mul m (o23Add x (o23Mul o23Omega q))).2) := by
      unfold o23ModOmegaStep
      exact ite_eq_right_iff.mpr (fun h => absurd h hnd2)
    have hite1 : o23ModOmegaStep m x =
        o23DivOmega ((o23Mul m x).1 - o23Mod6S (o23Mul m x).1, (o23Mul m x).2) := by
      unfold o23ModOmegaStep
      exact ite_eq_right_iff.mpr (fun h => absurd h hx)
    rw [hite2, hite1]
    set z := o23Mul m q
    have hlin_sum : o23Mul m (o23Add x (o23Mul o23Omega q)) =
        o23Add (o23Mul m x) (o23Mul o23Omega z) := by
      rw [o23Mul_add, ← o23Mul_assoc, o23Mul_comm m o23Omega, o23Mul_assoc]
    rw [hlin_sum]
    have hmod6 : (o23Add (o23Mul m x) (o23Mul o23Omega z)).1 % 6 = (o23Mul m x).1 % 6 := by
      rcases o23Mul m x with ⟨y0, y1⟩; rcases z with ⟨z0, z1⟩
      dsimp [o23Add, o23Mul, o23Omega]; omega
    have hr_eq : o23Mod6S (o23Add (o23Mul m x) (o23Mul o23Omega z)).1 = o23Mod6S (o23Mul m x).1 := by
      unfold o23Mod6S; rw [hmod6]
    rw [hr_eq]
    rcases o23Mul m x with ⟨y0, y1⟩; rcases z with ⟨z0, z1⟩
    dsimp [o23DivOmega, o23Add, o23Mul, o23Omega]
    ext <;> dsimp only <;> omega
  have hhen_o : ∀ k : ℕ, (o23ModOmegaStep (1, 1))^[k] (o23Add o23One (o23Pow o23Omega k)) =
      o23Add o23One (o23Pow (1, 1) k) := by
    intro k
    have hgen : ∀ q : O23,
        (o23ModOmegaStep (1, 1))^[k] (o23Add o23One (o23Mul (o23Pow o23Omega k) q)) =
        o23Add o23One (o23Mul (o23Pow (1, 1) k) q) := by
      induction k with
      | zero => intro q; simp [o23Pow, o23Mul_one_left]
      | succ k ih =>
        intro q
        have hp : o23Mul (o23Pow o23Omega (k + 1)) q =
            o23Mul o23Omega (o23Mul (o23Pow o23Omega k) q) := by
          rw [o23Pow, o23Mul_comm (o23Pow o23Omega k) o23Omega, o23Mul_assoc]
        rw [Function.iterate_succ_apply, hp, hshift_o (1, 1) o23One _ (by decide),
          show o23ModOmegaStep (1, 1) o23One = o23One by decide]
        have hc : o23Mul (1, 1) (o23Mul (o23Pow o23Omega k) q) =
            o23Mul (o23Pow o23Omega k) (o23Mul (1, 1) q) := by
          rw [← o23Mul_assoc, o23Mul_comm (1, 1), o23Mul_assoc]
        rw [hc, ih (o23Mul (1, 1) q)]
        congr 1; rw [← o23Mul_assoc]; rfl
    simpa [o23Mul_one_right] using hgen o23One
  refine ⟨?_, ⟨by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide⟩, ?_, hhen_o, by decide⟩
  · intro m hm x
    exact hzero m (fun y hy => o23ModOmega_drop_thresholds.1 hm hy) (o23Norm x).natAbs x rfl
  · rintro m (rfl | rfl) x
    · rcases hdesc44 (2, 0) (fun y hy => o23ModOmega_drop_thresholds.2 (Or.inl rfl) hy)
        (o23Norm x).natAbs x rfl with ⟨k, hk⟩
      exact ⟨12 + k, by rw [Function.iterate_add_apply]; exact (o23ModOmega_box44 hk).1⟩
    · rcases hdesc44 (-2, 0) (fun y hy => o23ModOmega_drop_thresholds.2 (Or.inr rfl) hy)
        (o23Norm x).natAbs x rfl with ⟨k, hk⟩
      exact ⟨12 + k, by
        rw [Function.iterate_add_apply]
        rcases (o23ModOmega_box44 hk).2 with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl h))⟩

/-- Comparison contrasting the three `O_{-23}` ideal families (`mod 2`, `mod (ω-2)`, `mod ω`). -/
theorem o23_ideal_families_comparison :
    (∀ x : O23, ∃ k,
      let y := (o23Mod2Step o23One)^[k] x
      y = (0, 0) ∨ y = (1, 0) ∨ y = (0, 1) ∨ y = (1, 1)) ∧
    (∀ x : O23, ∃ k, (o23ModPi2_3Step o23One)^[k] x = o23Zero) ∧
    (∀ x : O23, ∃ k, (o23ModOmegaStep o23One)^[k] x = o23Zero) ∧
    (∀ x : O23, ∃ k,
      let y := (o23ModPi2_3Step (2, 0))^[k] x
      y = (0, 0) ∨ y = (-2, 0) ∨ y = (1, 1) ∨ y = (1, -1)) ∧
    (∀ x : O23, ∃ k,
      let y := (o23ModOmegaStep (2, 0))^[k] x
      y = (0, 0) ∨ y = (-2, 0) ∨ y = (-1, 1) ∨ y = (2, 0) ∨ y = (1, -1)) :=
  ⟨o23Mod2_classification.2.1,
   o23ModPi2_3_classification.1 o23One (Or.inl rfl),
   o23ModOmega_classification.1 o23One (Or.inl rfl),
   o23ModPi2_3_classification.2.2.1,
   o23ModOmega_classification.2.2.2.1 (2, 0) (Or.inl rfl)⟩

end O23Algebra

/-!
===============================================================================
§2. CLASS-NUMBER `h = 4` CYCLIC RING `ℤ[√(-14)]` (`Δ = -56`, `Cl ≅ ℤ/4ℤ`)
===============================================================================
-/

section Z14Algebra

/-- Elements `a + b √(-14)` of `ℤ[√(-14)]`. -/
abbrev Z14 := ℤ × ℤ

def z14Zero : Z14 := (0, 0)
def z14One : Z14 := (1, 0)
def z14SqrtN14 : Z14 := (0, 1)
def z14Pi18 : Z14 := (2, 1)
def z14Pi81 : Z14 := (5, 2)

def z14Add (x y : Z14) : Z14 := (x.1 + y.1, x.2 + y.2)
def z14Neg (x : Z14) : Z14 := (-x.1, -x.2)
def z14Sub (x y : Z14) : Z14 := z14Add x (z14Neg y)
def z14Scale (k : ℤ) (x : Z14) : Z14 := (k * x.1, k * x.2)
def z14Conj (x : Z14) : Z14 := (x.1, -x.2)

/-- Ring multiplication in `ℤ[√(-14)]` (`(√(-14))^2 = -14`). -/
def z14Mul (x y : Z14) : Z14 := (x.1 * y.1 - 14 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def z14Pow (x : Z14) : ℕ → Z14
  | 0 => z14One
  | k + 1 => z14Mul (z14Pow x k) x

/-- Field norm `N(a + b √(-14)) = a^2 + 14 b^2`. -/
def z14Norm (x : Z14) : ℤ := x.1 * x.1 + 14 * x.2 * x.2

/-- Associated symmetric bilinear form `N(x + y) - N(x) - N(y)`. -/
def z14Bilin2 (x y : Z14) : ℤ := 2 * x.1 * y.1 + 28 * x.2 * y.2

theorem z14Add_comm (x y : Z14) : z14Add x y = z14Add y x := by
  dsimp [z14Add]; ext <;> ring

theorem z14Add_assoc (x y z : Z14) : z14Add (z14Add x y) z = z14Add x (z14Add y z) := by
  dsimp [z14Add]; ext <;> ring

theorem z14Mul_comm (x y : Z14) : z14Mul x y = z14Mul y x := by
  dsimp [z14Mul]; ext <;> ring

theorem z14Mul_assoc (x y z : Z14) : z14Mul (z14Mul x y) z = z14Mul x (z14Mul y z) := by
  dsimp [z14Mul]; ext <;> ring

theorem z14Mul_one_left (x : Z14) : z14Mul z14One x = x := by
  rcases x with ⟨a, b⟩; dsimp [z14Mul, z14One]; ext <;> ring

theorem z14Mul_one_right (x : Z14) : z14Mul x z14One = x := by
  rw [z14Mul_comm, z14Mul_one_left]

theorem z14Mul_add (x y z : Z14) : z14Mul x (z14Add y z) = z14Add (z14Mul x y) (z14Mul x z) := by
  dsimp [z14Mul, z14Add]; ext <;> ring

theorem z14Mul_scale_left (k : ℤ) (x y : Z14) :
    z14Mul (z14Scale k x) y = z14Scale k (z14Mul x y) := by
  dsimp [z14Mul, z14Scale]; ext <;> ring

theorem z14Pow_add (x : Z14) (m n : ℕ) :
    z14Pow x (m + n) = z14Mul (z14Pow x m) (z14Pow x n) := by
  induction n with
  | zero => rw [Nat.add_zero, z14Pow, z14Mul_one_right]
  | succ n ih => rw [← Nat.add_assoc, z14Pow, z14Pow, ih, z14Mul_assoc]

theorem z14_minimal_polynomial : z14Mul z14SqrtN14 z14SqrtN14 = (-14, 0) := by
  decide

theorem z14Mul_conj (x : Z14) : z14Mul x (z14Conj x) = (z14Norm x, 0) := by
  rcases x with ⟨a, b⟩; dsimp [z14Mul, z14Conj, z14Norm]; ext <;> ring

theorem z14Norm_nonneg (x : Z14) : 0 ≤ z14Norm x := by
  dsimp [z14Norm]; nlinarith [sq_nonneg x.1, sq_nonneg x.2]

theorem z14Norm_mul (x y : Z14) : z14Norm (z14Mul x y) = z14Norm x * z14Norm y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; dsimp [z14Norm, z14Mul]; ring

theorem z14Norm_pow (x : Z14) (k : ℕ) : z14Norm (z14Pow x k) = (z14Norm x) ^ k := by
  induction k with
  | zero => simp [z14Pow, z14Norm, z14One]
  | succ k ih => rw [z14Pow, z14Norm_mul, ih, pow_succ]

theorem z14Norm_eq_zero_iff (x : Z14) : z14Norm x = 0 ↔ x = z14Zero := by
  constructor
  · intro hn
    dsimp [z14Norm] at hn
    have hb : x.2 = 0 := by nlinarith only [hn, sq_nonneg x.1, sq_nonneg x.2]
    have ha : x.1 = 0 := by nlinarith only [hn, hb, sq_nonneg x.1]
    rcases x with ⟨a, b⟩; exact Prod.ext ha hb
  · intro hx; rw [hx]; rfl

theorem z14Mul_cancel_left {c a b : Z14} (hc : c ≠ z14Zero) (h : z14Mul c a = z14Mul c b) :
    a = b := by
  have hsub : z14Mul c (z14Sub a b) = z14Zero := by
    have h0 := congrArg Prod.fst h
    have h1 := congrArg Prod.snd h
    rcases c with ⟨c0, c1⟩; rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
    dsimp [z14Mul] at h0 h1
    dsimp [z14Mul, z14Sub, z14Add, z14Neg, z14Zero]
    exact Prod.ext (by linarith) (by linarith)
  have hnm : z14Norm c * z14Norm (z14Sub a b) = 0 := by rw [← z14Norm_mul, hsub]; rfl
  have hc_pos : 0 < z14Norm c := by
    have hn := z14Norm_nonneg c
    have hne : z14Norm c ≠ 0 := fun hz => hc ((z14Norm_eq_zero_iff c).mp hz)
    omega
  have hab_norm : z14Norm (z14Sub a b) = 0 := by
    nlinarith only [hc_pos, hnm, z14Norm_nonneg (z14Sub a b)]
  have hab0 := (z14Norm_eq_zero_iff (z14Sub a b)).mp hab_norm
  have hf := congrArg Prod.fst hab0
  have hs := congrArg Prod.snd hab0
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  dsimp [z14Sub, z14Add, z14Neg, z14Zero] at hf hs
  exact Prod.ext (by omega) (by omega)

theorem z14Norm_add (x y : Z14) :
    z14Norm (z14Add x y) = z14Norm x + z14Bilin2 x y + z14Norm y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; dsimp [z14Norm, z14Add, z14Bilin2]; ring

theorem z14Bilin2_sq_le (x y : Z14) :
    z14Bilin2 x y * z14Bilin2 x y ≤ 4 * z14Norm x * z14Norm y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; dsimp [z14Bilin2, z14Norm]
  have hid : 4 * (a * a + 14 * b * b) * (c * c + 14 * d * d) -
      (2 * a * c + 28 * b * d) * (2 * a * c + 28 * b * d) = 56 * (a * d - b * c) ^ 2 := by ring
  nlinarith only [hid, sq_nonneg (a * d - b * c)]

theorem z14Norm_drop_of_bounds {w y s x : Z14} {d m S : ℤ}
    (hd : 0 < d) (_hm : 0 ≤ m) (_hS : 0 ≤ S)
    (hdiv : d * z14Norm w = z14Norm (z14Add y s))
    (hy : z14Norm y ≤ m * z14Norm x)
    (hs : z14Norm s ≤ S)
    (hpos : 0 < (d - m) * z14Norm x - S)
    (hquad : 4 * m * S * z14Norm x < ((d - m) * z14Norm x - S) ^ 2) :
    z14Norm w < z14Norm x := by
  have hnx := z14Norm_nonneg x
  have hny := z14Norm_nonneg y
  have hns := z14Norm_nonneg s
  have hcs := z14Bilin2_sq_le y s
  have h4 : z14Bilin2 y s * z14Bilin2 y s ≤ 4 * m * S * z14Norm x := by
    have h1 : 4 * z14Norm y * z14Norm s ≤ 4 * (m * z14Norm x) * S := by
      nlinarith only [hy, hs, hny, hns, hnx]
    linarith only [hcs, h1]
  have hlt_sq : z14Bilin2 y s * z14Bilin2 y s < ((d - m) * z14Norm x - S) ^ 2 := by
    linarith only [h4, hquad]
  have hbil : z14Bilin2 y s < (d - m) * z14Norm x - S := by
    by_contra hn
    have hge : (d - m) * z14Norm x - S ≤ z14Bilin2 y s := by omega
    nlinarith only [hge, hpos, hlt_sq]
  have hadd := z14Norm_add y s
  have hd_lt : d * z14Norm w < d * z14Norm x := by
    nlinarith only [hdiv, hadd, hy, hs, hbil]
  nlinarith only [hd, hd_lt]

private theorem z14_box_bounds {x : Z14} {Nmax Ba Bb : ℤ}
    (hN : z14Norm x ≤ Nmax) (hBa : 0 ≤ Ba) (hBb : 0 ≤ Bb)
    (ha_sq : Nmax ≤ Ba * Ba)
    (hb_sq : Nmax < 14 * (Bb + 1) * (Bb + 1)) :
    (-Ba ≤ x.1 ∧ x.1 ≤ Ba) ∧ (-Bb ≤ x.2 ∧ x.2 ≤ Bb) := by
  dsimp [z14Norm] at hN
  have ha := int_sq_le_bound x.1 Ba hBa (by nlinarith only [hN, ha_sq, sq_nonneg x.2])
  have hb : -Bb ≤ x.2 ∧ x.2 ≤ Bb := by
    constructor <;> by_contra hn
    · have hle : x.2 ≤ -(Bb + 1) := by omega
      have hsq : (Bb + 1) * (Bb + 1) ≤ x.2 * x.2 := by nlinarith only [hle, hBb]
      nlinarith only [hN, hb_sq, hsq, sq_nonneg x.1]
    · have hge : Bb + 1 ≤ x.2 := by omega
      have hsq : (Bb + 1) * (Bb + 1) ≤ x.2 * x.2 := by nlinarith only [hge, hBb]
      nlinarith only [hN, hb_sq, hsq, sq_nonneg x.1]
  exact ⟨ha, hb⟩

/-- Exact division by `π_{18} = 2 + √(-14)`: `z * (2 - √(-14)) / 18`. -/
def z14DivPi18 (z : Z14) : Z14 :=
  ((2 * z.1 + 14 * z.2) / 18, (2 * z.2 - z.1) / 18)

theorem z14Pi18_mul_div {z : Z14} (hz : (z.1 - 2 * z.2) % 18 = 0) :
    z14Mul z14Pi18 (z14DivPi18 z) = z := by
  rcases z with ⟨a, b⟩; dsimp only at hz
  have h1 : (2 * a + 14 * b) % 18 = 0 := by omega
  have h2 : (2 * b - a) % 18 = 0 := by omega
  dsimp [z14Mul, z14Pi18, z14DivPi18]
  ext <;> dsimp only <;> omega

theorem z14Pi18_dvd_iff (z : Z14) :
    (z.1 - 2 * z.2) % 18 = 0 ↔ ∃ q : Z14, z14Mul z14Pi18 q = z := by
  constructor
  · intro hz; exact ⟨z14DivPi18 z, z14Pi18_mul_div hz⟩
  · rintro ⟨⟨q0, q1⟩, rfl⟩; dsimp [z14Mul, z14Pi18]; omega

/-- Irreducibility in `ℤ[√(-14)]`. -/
def IsZ14Irred (x : Z14) : Prop :=
  1 < z14Norm x ∧ ∀ a b : Z14, z14Mul a b = x → z14Norm a = 1 ∨ z14Norm b = 1

private theorem z14_norm_le13_b_zero (x : Z14) (h : z14Norm x ≤ 13) : x.2 = 0 := by
  dsimp [z14Norm] at h
  by_contra hb
  have hb1 : 1 ≤ x.2 * x.2 := mul_self_pos.mpr hb
  nlinarith only [h, hb1, sq_nonneg x.1]

/-- Complete `Cl ≅ ℤ/4ℤ` arithmetic obstructions, order-4 principalization, and non-UFD witnesses. -/
theorem z14_class_number4_arithmetic :
    (∀ x : Z14, z14Norm x = 1 ↔ x = z14One ∨ x = z14Neg z14One) ∧
    (∀ x : Z14, z14Norm x ≠ 2 ∧ z14Norm x ≠ 3 ∧ z14Norm x ≠ 6 ∧ z14Norm x ≠ 27) ∧
    (∀ x : Z14, z14Norm x = 4 ↔ x = (2, 0) ∨ x = (-2, 0)) ∧
    (∀ x : Z14, z14Norm x = 9 ↔ x = (3, 0) ∨ x = (-3, 0)) ∧
    (z14Norm z14Pi81 = 81 ∧ z14Mul z14Pi81 (z14Conj z14Pi81) = (81, 0) ∧
     z14Norm z14Pi18 = 18 ∧ z14Mul z14Pi18 (z14Conj z14Pi18) = (18, 0)) ∧
    (IsZ14Irred (2, 0) ∧ IsZ14Irred (3, 0) ∧
     IsZ14Irred z14Pi18 ∧ IsZ14Irred (z14Conj z14Pi18) ∧
     IsZ14Irred z14Pi81 ∧ IsZ14Irred (z14Conj z14Pi81)) ∧
    (z14Mul (2, 0) (z14Pow (3, 0) 2) = z14Mul z14Pi18 (z14Conj z14Pi18) ∧
     z14Pow (3, 0) 4 = z14Mul z14Pi81 (z14Conj z14Pi81)) := by
  have hunits : ∀ x : Z14, z14Norm x = 1 ↔ x = z14One ∨ x = z14Neg z14One := by
    intro x; constructor
    · intro hx
      have hb := z14_norm_le13_b_zero x (by omega)
      rcases x with ⟨a, b⟩; dsimp only at hb; subst hb
      have ha : a * a = 1 := by dsimp [z14Norm] at hx; linarith
      rcases (int_sq_eq_one_iff a).mp ha with rfl | rfl <;> [left; right] <;> rfl
    · rintro (rfl | rfl) <;> rfl
  have hob : ∀ x : Z14, z14Norm x ≠ 2 ∧ z14Norm x ≠ 3 ∧ z14Norm x ≠ 6 ∧ z14Norm x ≠ 27 := by
    intro x
    have hb_imp : ∀ n : ℤ, n ≤ 13 → z14Norm x = n → x.1 * x.1 = n := by
      intro n hn hx
      have hb := z14_norm_le13_b_zero x (by omega)
      dsimp [z14Norm] at hx; rw [hb] at hx; linarith
    refine ⟨fun h => int_sq_not_two x.1 (hb_imp 2 (by decide) h),
      fun h => int_sq_not_three x.1 (hb_imp 3 (by decide) h), ?_, ?_⟩
    · intro h
      have hsq := hb_imp 6 (by decide) h
      have hb := int_sq_le_bound x.1 3 (by decide) (by omega)
      have hc : x.1 = -3 ∨ x.1 = -2 ∨ x.1 = -1 ∨ x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 := by omega
      rcases hc with h' | h' | h' | h' | h' | h' | h' <;> (rw [h'] at hsq; norm_num at hsq)
    · intro h
      have hbnd := z14_box_bounds (x := x) (Nmax := 27) (Ba := 6) (Bb := 1)
        (by omega) (by decide) (by decide) (by decide) (by decide)
      rcases x with ⟨a, b⟩; dsimp only at hbnd
      have hbc : b = -1 ∨ b = 0 ∨ b = 1 := by omega
      have hac : a = -6 ∨ a = -5 ∨ a = -4 ∨ a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨
          a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
      rcases hbc with rfl | rfl | rfl <;>
        rcases hac with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [z14Norm] at h
  have hn4 : ∀ x : Z14, z14Norm x = 4 ↔ x = (2, 0) ∨ x = (-2, 0) := by
    intro x; constructor
    · intro h
      have hb := z14_norm_le13_b_zero x (by omega)
      rcases x with ⟨a, b⟩; dsimp only at hb; subst hb
      have ha : a * a = 4 := by dsimp [z14Norm] at h; linarith
      rcases (int_sq_eq_four_iff a).mp ha with rfl | rfl <;> [left; right] <;> rfl
    · rintro (rfl | rfl) <;> rfl
  have hn9 : ∀ x : Z14, z14Norm x = 9 ↔ x = (3, 0) ∨ x = (-3, 0) := by
    intro x; constructor
    · intro h
      have hb := z14_norm_le13_b_zero x (by omega)
      rcases x with ⟨a, b⟩; dsimp only at hb; subst hb
      have ha : a * a = 9 := by dsimp [z14Norm] at h; linarith
      rcases (int_sq_eq_nine_iff a).mp ha with rfl | rfl <;> [left; right] <;> rfl
    · rintro (rfl | rfl) <;> rfl
  have hirred_49 : ∀ z : Z14, (z14Norm z = 4 ∨ z14Norm z = 9) → IsZ14Irred z := by
    intro z hz
    have hgt1 : 1 < z14Norm z := by rcases hz with h | h <;> omega
    refine ⟨hgt1, fun a b hab => ?_⟩
    have hmul : z14Norm a * z14Norm b = z14Norm z := by rw [← z14Norm_mul, hab]
    have hna := z14Norm_nonneg a; have hnb := z14Norm_nonneg b
    by_contra hboth
    have hna0 : z14Norm a ≠ 0 := fun h => by rw [h, zero_mul] at hmul; rcases hz with hz | hz <;> omega
    have hnb0 : z14Norm b ≠ 0 := fun h => by rw [h, mul_zero] at hmul; rcases hz with hz | hz <;> omega
    have ha2 : 2 ≤ z14Norm a := by omega
    have hb2 : 2 ≤ z14Norm b := by omega
    have ha_le : z14Norm a ≤ 4 := by rcases hz with hz | hz <;> nlinarith only [hz, hmul, ha2, hb2]
    have hac : z14Norm a = 2 ∨ z14Norm a = 3 ∨ z14Norm a = 4 := by omega
    rcases hac with ha2' | ha3' | ha4'
    · exact (hob a).1 ha2'
    · exact (hob a).2.1 ha3'
    · rcases hz with hz | hz
      · have : z14Norm b = 1 := by nlinarith only [hz, hmul, ha4']
        exact hboth (Or.inr this)
      · rw [ha4', hz] at hmul; omega
  have hirred_18 : ∀ z : Z14, z14Norm z = 18 → IsZ14Irred z := by
    intro z hz
    refine ⟨by omega, fun a b hab => ?_⟩
    have hmul : z14Norm a * z14Norm b = 18 := by rw [← z14Norm_mul, hab, hz]
    have hna := z14Norm_nonneg a; have hnb := z14Norm_nonneg b
    by_contra hboth
    have hna0 : z14Norm a ≠ 0 := fun h => by rw [h, zero_mul] at hmul; omega
    have hnb0 : z14Norm b ≠ 0 := fun h => by rw [h, mul_zero] at hmul; omega
    have ha2 : 2 ≤ z14Norm a := by omega
    have hb2 : 2 ≤ z14Norm b := by omega
    have ha_le : z14Norm a ≤ 9 := by nlinarith only [hmul, hb2]
    have hac : z14Norm a = 2 ∨ z14Norm a = 3 ∨ z14Norm a = 4 ∨ z14Norm a = 5 ∨
        z14Norm a = 6 ∨ z14Norm a = 7 ∨ z14Norm a = 8 ∨ z14Norm a = 9 := by omega
    rcases hac with ha2' | ha3' | ha4' | ha5' | ha6' | ha7' | ha8' | ha9'
    · exact (hob a).1 ha2'
    · exact (hob a).2.1 ha3'
    · rw [ha4'] at hmul; omega
    · rw [ha5'] at hmul; omega
    · exact (hob a).2.2.1 ha6'
    · rw [ha7'] at hmul; omega
    · rw [ha8'] at hmul; omega
    · have hb2' : z14Norm b = 2 := by nlinarith only [hmul, ha9']
      exact (hob b).1 hb2'
  have hirred_81 : ∀ z : Z14, z14Norm z = 81 → z.1 % 3 ≠ 0 → IsZ14Irred z := by
    intro z hz hnd3
    refine ⟨by omega, fun a b hab => ?_⟩
    have hmul : z14Norm a * z14Norm b = 81 := by rw [← z14Norm_mul, hab, hz]
    have hna := z14Norm_nonneg a; have hnb := z14Norm_nonneg b
    by_contra hboth
    have hna0 : z14Norm a ≠ 0 := fun h => by rw [h, zero_mul] at hmul; omega
    have hnb0 : z14Norm b ≠ 0 := fun h => by rw [h, mul_zero] at hmul; omega
    have ha2 : 2 ≤ z14Norm a := by omega
    have hb2 : 2 ≤ z14Norm b := by omega
    have ha_le : z14Norm a ≤ 40 := by nlinarith only [hmul, hb2]
    have hdiv81_chk : checkNatLt 41 (fun t =>
        if 2 ≤ t ∧ t ≤ 40 then decide (81 % t ≠ 0 ∨ t = 3 ∨ t = 9 ∨ t = 27) else true) = true := by
      decide
    have hnat_mul : (z14Norm a).natAbs * (z14Norm b).natAbs = 81 := by
      have ha_eq : ((z14Norm a).natAbs : ℤ) = z14Norm a := by omega
      have hb_eq : ((z14Norm b).natAbs : ℤ) = z14Norm b := by omega
      have h1 : Int.ofNat ((z14Norm a).natAbs * (z14Norm b).natAbs) = Int.ofNat 81 := by
        change (((z14Norm a).natAbs * (z14Norm b).natAbs : ℕ) : ℤ) = (81 : ℤ)
        rw [Nat.cast_mul, ha_eq, hb_eq, hmul]
      exact Int.ofNat.inj h1
    have hmod0 : 81 % (z14Norm a).natAbs = 0 := by
      have : (z14Norm a).natAbs ∣ 81 := ⟨(z14Norm b).natAbs, hnat_mul.symm⟩
      exact Nat.mod_eq_zero_of_dvd this
    have hchk := checkNatLt_sound hdiv81_chk (z14Norm a).natAbs (by omega)
    have hbt := bool_ite_true (show 2 ≤ (z14Norm a).natAbs ∧ (z14Norm a).natAbs ≤ 40 by omega) hchk
    rw [decide_eq_true_eq] at hbt
    have ha9 : z14Norm a = 9 := by
      rcases hbt with hne | h3 | h9 | h27
      · exact False.elim (hne hmod0)
      · exact False.elim ((hob a).2.1 (by omega))
      · omega
      · exact False.elim ((hob a).2.2.2 (by omega))
    have ha_rat := (hn9 a).mp ha9
    have ha3_div : z.1 % 3 = 0 := by
      rw [← hab]
      rcases ha_rat with rfl | rfl <;> (dsimp [z14Mul]; omega)
    exact hnd3 ha3_div
  refine ⟨hunits, hob, hn4, hn9, ⟨by decide, by decide, by decide, by decide⟩, ?_, ⟨by decide, by decide⟩⟩
  exact ⟨hirred_49 _ (Or.inl rfl), hirred_49 _ (Or.inr rfl),
    hirred_18 _ (by decide), hirred_18 _ (by decide),
    hirred_81 _ (by decide) (by decide), hirred_81 _ (by decide) (by decide)⟩

/-! ### Collatz Map #1 in `ℤ[√(-14)]`: Ramified Dual-Number `mod 2` (`𝔽_2[ε]/(ε^2)`, `N = 4`) -/

def z14Div2 (z : Z14) : Z14 := (z.1 / 2, z.2 / 2)
def z14Rem2 (y : Z14) : Z14 := (y.1 % 2, y.2 % 2)

/-- Ramified `mod 2` Collatz step in `ℤ[√(-14)]`. -/
def z14Mod2Step (m x : Z14) : Z14 :=
  if x.1 % 2 = 0 ∧ x.2 % 2 = 0 then z14Div2 x
  else
    let y := z14Mul m x
    z14Div2 (z14Add y (z14Rem2 y))

theorem z14Mod2_dual_quotient :
    (z14Mul z14SqrtN14 z14SqrtN14).1 % 2 = 0 ∧
    (z14Mul z14SqrtN14 z14SqrtN14).2 % 2 = 0 ∧
    (z14Sub (z14Mul (1, 1) (1, 1)) (1, 0)).1 % 2 = 0 ∧
    (z14Sub (z14Mul (1, 1) (1, 1)) (1, 0)).2 % 2 = 0 := by
  decide

private theorem z14_four_mul_div2 {z : Z14} (hz0 : z.1 % 2 = 0) (hz1 : z.2 % 2 = 0) :
    4 * z14Norm (z14Div2 z) = z14Norm z := by
  rcases z with ⟨a, b⟩; dsimp only at hz0 hz1
  dsimp [z14Norm, z14Div2]
  have ha : a = 2 * (a / 2) := by omega
  have hb : b = 2 * (b / 2) := by omega
  conv_rhs => rw [ha, hb]
  ring

theorem z14Mod2_drop_thresholds {m x : Z14} (hm : m = z14One ∨ m = z14Neg z14One)
    (hx : 16 ≤ z14Norm x) :
    z14Norm (z14Mod2Step m x) < z14Norm x := by
  unfold z14Mod2Step
  split_ifs with hev
  · have h4 := z14_four_mul_div2 hev.1 hev.2
    linarith only [h4, hx]
  · set y := z14Mul m x
    have hy : z14Norm y = z14Norm x := by
      rw [z14Norm_mul]
      rcases hm with rfl | rfl
      · rw [show z14Norm z14One = 1 by rfl, one_mul]
      · rw [show z14Norm (z14Neg z14One) = 1 by rfl, one_mul]
    have hpar : (z14Add y (z14Rem2 y)).1 % 2 = 0 ∧ (z14Add y (z14Rem2 y)).2 % 2 = 0 := by
      dsimp [z14Add, z14Rem2]; omega
    have h4 := z14_four_mul_div2 hpar.1 hpar.2
    have hrem : z14Norm (z14Rem2 y) ≤ 15 := by
      dsimp [z14Rem2, z14Norm]
      have r0 : 0 ≤ y.1 % 2 ∧ y.1 % 2 ≤ 1 := by omega
      have r1 : 0 ≤ y.2 % 2 ∧ y.2 % 2 ≤ 1 := by omega
      nlinarith only [r0.1, r0.2, r1.1, r1.2]
    exact z14Norm_drop_of_bounds (d := 4) (m := 1) (S := 15) (by decide) (by decide) (by decide)
      h4 (by linarith only [hy]) hrem (by omega) (by nlinarith only [hx])

private theorem z14Mod2_box15_bool :
    checkBox2D 4 1 (fun x =>
      if z14Norm x ≤ 15 then
        let q4 := (z14Mod2Step z14One)^[4] x
        let n4 := (z14Mod2Step (z14Neg z14One))^[4] x
        decide (q4 = (0, 0) ∨ q4 = (1, 0) ∨ q4 = (0, 1) ∨ q4 = (1, 1)) &&
        decide (n4 = (0, 0))
      else true) = true := by
  decide

private theorem z14Mod2_box15 {x : Z14} (hx : z14Norm x ≤ 15) :
    (let q4 := (z14Mod2Step z14One)^[4] x
     q4 = (0, 0) ∨ q4 = (1, 0) ∨ q4 = (0, 1) ∨ q4 = (1, 1)) ∧
    (z14Mod2Step (z14Neg z14One))^[4] x = (0, 0) := by
  have hbnd := z14_box_bounds (x := x) (Nmax := 15) (Ba := 4) (Bb := 1)
    hx (by decide) (by decide) (by decide) (by decide)
  have hchk := checkBox2D_sound z14Mod2_box15_bool x hbnd.1 hbnd.2
  have hbt := bool_ite_true hx hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbt
  exact hbt

/-- Global classification for `ℤ[√(-14)]` ramified `mod 2` (`m = 1, -1, 3`). -/
theorem z14Mod2_classification :
    (∀ x : Z14, x = (0, 0) ∨ x = (1, 0) ∨ x = (0, 1) ∨ x = (1, 1) →
      z14Mod2Step z14One x = x) ∧
    (∀ x : Z14, ∃ k,
      let y := (z14Mod2Step z14One)^[k] x
      y = (0, 0) ∨ y = (1, 0) ∨ y = (0, 1) ∨ y = (1, 1)) ∧
    (∀ x : Z14, ∃ k, (z14Mod2Step (z14Neg z14One))^[k] x = z14Zero) ∧
    (∀ a : ℤ, (z14Mod2Step (3, 0) (a, 0)).2 = 0) ∧
    (z14Mod2Step (3, 0) (1, 0) = (2, 0) ∧ z14Mod2Step (3, 0) (2, 0) = (1, 0)) ∧
    (∀ k : ℕ, (z14Mod2Step (3, 0))^[k] (-1 + (2 : ℤ) ^ k, 0) = (-1 + (3 : ℤ) ^ k, 0)) := by
  have hdesc15 : ∀ m : Z14, (∀ y : Z14, 16 ≤ z14Norm y → z14Norm (z14Mod2Step m y) < z14Norm y) →
      ∀ (n : ℕ) (x : Z14), (z14Norm x).natAbs = n → ∃ k, z14Norm ((z14Mod2Step m)^[k] x) ≤ 15 := by
    intro m hdrop n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hle : z14Norm x ≤ 15
      · exact ⟨0, by simpa using hle⟩
      · have hlt := hdrop x (by omega)
        have hnn := z14Norm_nonneg (z14Mod2Step m x)
        have hnat : (z14Norm (z14Mod2Step m x)).natAbs < n := by omega
        rcases ih _ hnat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hshift2 : ∀ x q : Z14, (x.1 % 2 = 1 ∨ x.2 % 2 = 1) →
      z14Mod2Step (3, 0) (z14Add x (z14Scale 2 q)) =
      z14Add (z14Mod2Step (3, 0) x) (z14Mul (3, 0) q) := by
    intro x q hx
    have hnd1 : ¬ (x.1 % 2 = 0 ∧ x.2 % 2 = 0) := by omega
    have hnd2 : ¬ ((z14Add x (z14Scale 2 q)).1 % 2 = 0 ∧ (z14Add x (z14Scale 2 q)).2 % 2 = 0) := by
      dsimp [z14Add, z14Scale]; omega
    have hite2 : z14Mod2Step (3, 0) (z14Add x (z14Scale 2 q)) =
        z14Div2 (z14Add (z14Mul (3, 0) (z14Add x (z14Scale 2 q)))
          (z14Rem2 (z14Mul (3, 0) (z14Add x (z14Scale 2 q))))) := by
      unfold z14Mod2Step; exact ite_eq_right_iff.mpr (fun ha => absurd ha hnd2)
    have hite1 : z14Mod2Step (3, 0) x =
        z14Div2 (z14Add (z14Mul (3, 0) x) (z14Rem2 (z14Mul (3, 0) x))) := by
      unfold z14Mod2Step; exact ite_eq_right_iff.mpr (fun ha => absurd ha hnd1)
    rw [hite2, hite1]
    rcases x with ⟨a, b⟩; rcases q with ⟨q0, q1⟩
    have hmadd : z14Mul (3, 0) (z14Add (a, b) (z14Scale 2 (q0, q1))) =
        z14Add (z14Mul (3, 0) (a, b)) (z14Scale 2 (z14Mul (3, 0) (q0, q1))) := by
      dsimp [z14Mul, z14Add, z14Scale]; ext <;> ring
    have hrem : z14Rem2 (z14Add (z14Mul (3, 0) (a, b)) (z14Scale 2 (z14Mul (3, 0) (q0, q1)))) =
        z14Rem2 (z14Mul (3, 0) (a, b)) := by
      dsimp [z14Rem2, z14Add, z14Scale, z14Mul]; ext <;> omega
    rw [hmadd, hrem]
    dsimp [z14Div2, z14Add, z14Scale, z14Mul, z14Rem2]
    ext <;> dsimp only <;> omega
  have hhen : ∀ k (q : Z14),
      (z14Mod2Step (3, 0))^[k] (z14Add (-1, 0) (z14Scale ((2 : ℤ) ^ k) q)) =
      z14Add (-1, 0) (z14Scale ((3 : ℤ) ^ k) q) := by
    intro k; induction k with
    | zero => intro q; simp [z14Scale, z14Add]
    | succ k ih =>
      intro q
      have h2s : z14Scale ((2 : ℤ) ^ (k + 1)) q = z14Scale 2 (z14Scale ((2 : ℤ) ^ k) q) := by
        dsimp [z14Scale]; rw [pow_succ]; ext <;> ring
      rw [Function.iterate_succ_apply, h2s, hshift2 (-1, 0) _ (by decide)]
      rw [show z14Mod2Step (3, 0) (-1, 0) = (-1, 0) by decide]
      have hs3 : z14Mul (3, 0) (z14Scale ((2 : ℤ) ^ k) q) =
          z14Scale ((2 : ℤ) ^ k) (z14Mul (3, 0) q) := by
        dsimp [z14Mul, z14Scale]; ext <;> ring
      rw [hs3, ih (z14Mul (3, 0) q)]
      congr 1
      dsimp [z14Scale, z14Mul]; rw [pow_succ]; ext <;> ring
  refine ⟨?_, ?_, ?_, ?_, ⟨by decide, by decide⟩, ?_⟩
  · rintro x (rfl | rfl | rfl | rfl) <;> decide
  · intro x
    rcases hdesc15 z14One (fun y hy => z14Mod2_drop_thresholds (Or.inl rfl) hy)
      (z14Norm x).natAbs x rfl with ⟨k, hk⟩
    exact ⟨4 + k, by rw [Function.iterate_add_apply]; exact (z14Mod2_box15 hk).1⟩
  · intro x
    rcases hdesc15 (z14Neg z14One) (fun y hy => z14Mod2_drop_thresholds (Or.inr rfl) hy)
      (z14Norm x).natAbs x rfl with ⟨k, hk⟩
    exact ⟨4 + k, by rw [Function.iterate_add_apply]; exact (z14Mod2_box15 hk).2⟩
  · intro a
    unfold z14Mod2Step
    split_ifs <;> simp [z14Div2, z14Mul, z14Add, z14Rem2]
  · intro k
    have h1 := hhen k z14One
    simpa [z14Scale, z14Add, z14One] using h1

/-! ### Collatz Map #2 in `ℤ[√(-14)]`: Split `mod 3` (`𝔽_3 × 𝔽_3`, `N = 9`) -/

def z14Mod3S (t : ℤ) : ℤ :=
  if t % 3 = 1 then 1 else if t % 3 = 2 then -1 else 0

def z14Div3 (z : Z14) : Z14 := (z.1 / 3, z.2 / 3)
def z14Rem3 (y : Z14) : Z14 := (z14Mod3S y.1, z14Mod3S y.2)

/-- Split `mod 3` Collatz step in `ℤ[√(-14)]`. -/
def z14Mod3Step (m x : Z14) : Z14 :=
  if x.1 % 3 = 0 ∧ x.2 % 3 = 0 then z14Div3 x
  else
    let y := z14Mul m x
    z14Div3 (z14Sub y (z14Rem3 y))

theorem z14Mod3_split_ring :
    (z14Sub (z14Mul z14SqrtN14 z14SqrtN14) z14One).1 % 3 = 0 ∧
    (z14Sub (z14Mul z14SqrtN14 z14SqrtN14) z14One).2 % 3 = 0 := by
  decide

private theorem z14Mod3S_spec (t : ℤ) :
    (t - z14Mod3S t) % 3 = 0 ∧ -1 ≤ z14Mod3S t ∧ z14Mod3S t ≤ 1 := by
  unfold z14Mod3S; split_ifs <;> omega

private theorem z14_nine_mul_div3 {z : Z14} (hz0 : z.1 % 3 = 0) (hz1 : z.2 % 3 = 0) :
    9 * z14Norm (z14Div3 z) = z14Norm z := by
  rcases z with ⟨a, b⟩; dsimp only at hz0 hz1
  dsimp [z14Norm, z14Div3]
  have ha : a = 3 * (a / 3) := by omega
  have hb : b = 3 * (b / 3) := by omega
  conv_rhs => rw [ha, hb]
  ring

private theorem z14Mod3_le3_box_bool :
    checkBox2D 2 0 (fun x =>
      if 1 ≤ z14Norm x ∧ z14Norm x ≤ 3 then
        decide (z14Norm (z14Mod3Step z14One x) < z14Norm x) &&
        decide (z14Norm (z14Mod3Step (z14Neg z14One) x) < z14Norm x)
      else true) = true := by
  decide

theorem z14Mod3_drop_thresholds {m x : Z14} :
    ((m = z14One ∨ m = z14Neg z14One) → x ≠ z14Zero → z14Norm (z14Mod3Step m x) < z14Norm x) ∧
    ((m = (2, 0) ∨ m = (-2, 0)) → 16 ≤ z14Norm x → z14Norm (z14Mod3Step m x) < z14Norm x) := by
  have hdrop_gen : ∀ (nm : ℤ), 0 ≤ nm → z14Norm m = nm →
      ∀ (thresh : ℤ), 1 ≤ thresh → 0 < (9 - nm) * thresh - 15 →
      4 * nm * 15 * thresh < ((9 - nm) * thresh - 15) ^ 2 →
      nm < 9 →
      ∀ x : Z14, thresh ≤ z14Norm x → z14Norm (z14Mod3Step m x) < z14Norm x := by
    intro nm hnm hm thresh hth1 hth_pos hth_q hlt9 x hx
    unfold z14Mod3Step
    split_ifs with hdiv
    · have h9 := z14_nine_mul_div3 hdiv.1 hdiv.2
      linarith only [h9, hx, hth1]
    · set y := z14Mul m x
      have h0 := z14Mod3S_spec y.1
      have h1 := z14Mod3S_spec y.2
      have hdiv_yr : (z14Sub y (z14Rem3 y)).1 % 3 = 0 ∧ (z14Sub y (z14Rem3 y)).2 % 3 = 0 := by
        dsimp [z14Sub, z14Add, z14Neg, z14Rem3]; omega
      have h9 := z14_nine_mul_div3 hdiv_yr.1 hdiv_yr.2
      have hsub_eq : z14Sub y (z14Rem3 y) = z14Add y (z14Neg (z14Rem3 y)) := rfl
      rw [hsub_eq] at h9
      have hy : z14Norm y ≤ nm * z14Norm x := by rw [z14Norm_mul, hm]
      have hs : z14Norm (z14Neg (z14Rem3 y)) ≤ 15 := by
        dsimp [z14Neg, z14Rem3, z14Norm]
        nlinarith only [h0.2.1, h0.2.2, h1.2.1, h1.2.2]
      have hdiff_nx : 0 ≤ z14Norm x - thresh := by omega
      have hx_pos : 0 < (9 - nm) * z14Norm x - 15 := by nlinarith only [hth_pos, hx, hlt9]
      have hx_quad : 4 * nm * 15 * z14Norm x < ((9 - nm) * z14Norm x - 15) ^ 2 := by
        set δ := z14Norm x - thresh
        have hnx_eq : z14Norm x = thresh + δ := by omega
        rw [hnx_eq]
        have hA : 0 ≤ (9 - nm) ^ 2 * δ * δ := by nlinarith only [hdiff_nx, sq_nonneg ((9 - nm) * δ)]
        have hB : 0 ≤ (2 * (9 - nm) * ((9 - nm) * thresh - 15) - 4 * nm * 15) * δ := by
          have hc : 0 < 2 * (9 - nm) * ((9 - nm) * thresh - 15) - 4 * nm * 15 := by
            nlinarith only [hth_q, hth_pos, hth1, hnm, hlt9]
          nlinarith only [hc, hdiff_nx]
        nlinarith only [hth_q, hA, hB]
      dsimp only
      exact z14Norm_drop_of_bounds (d := 9) (m := nm) (S := 15) (by decide) hnm (by decide)
        h9 hy hs hx_pos hx_quad
  refine ⟨?_, ?_⟩
  · intro hm hx0
    by_cases hx4 : 4 ≤ z14Norm x
    · have hnm : z14Norm m = 1 := by rcases hm with rfl | rfl <;> decide
      exact hdrop_gen 1 (by decide) hnm 4 (by decide) (by decide) (by decide) (by decide) x hx4
    · have hnn := z14Norm_nonneg x
      have hne0 : z14Norm x ≠ 0 := fun hz => hx0 ((z14Norm_eq_zero_iff x).mp hz)
      have hle3 : 1 ≤ z14Norm x ∧ z14Norm x ≤ 3 := by omega
      have hbnd := z14_box_bounds (x := x) (Nmax := 3) (Ba := 2) (Bb := 0)
        hle3.2 (by decide) (by decide) (by decide) (by decide)
      have hchk := checkBox2D_sound z14Mod3_le3_box_bool x hbnd.1 hbnd.2
      have hbt := bool_ite_true hle3 hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbt
      rcases hm with rfl | rfl <;> [exact hbt.1; exact hbt.2]
  · intro hm hx16
    have hnm : z14Norm m = 4 := by rcases hm with rfl | rfl <;> decide
    exact hdrop_gen 4 (by decide) hnm 16 (by decide) (by decide) (by decide) (by decide) x hx16

private theorem z14Mod3_box15_bool :
    checkBox2D 4 1 (fun x =>
      if z14Norm x ≤ 15 then
        let p4 := (z14Mod3Step (2, 0))^[4] x
        let n4 := (z14Mod3Step (-2, 0))^[4] x
        decide (-1 ≤ p4.1 ∧ p4.1 ≤ 1 ∧ -1 ≤ p4.2 ∧ p4.2 ≤ 1) &&
        decide (-1 ≤ n4.1 ∧ n4.1 ≤ 1 ∧ -1 ≤ n4.2 ∧ n4.2 ≤ 1)
      else true) = true := by
  decide

private theorem z14Mod3_box15 {x : Z14} (hx : z14Norm x ≤ 15) :
    (let p4 := (z14Mod3Step (2, 0))^[4] x; -1 ≤ p4.1 ∧ p4.1 ≤ 1 ∧ -1 ≤ p4.2 ∧ p4.2 ≤ 1) ∧
    (let n4 := (z14Mod3Step (-2, 0))^[4] x; -1 ≤ n4.1 ∧ n4.1 ≤ 1 ∧ -1 ≤ n4.2 ∧ n4.2 ≤ 1) := by
  have hbnd := z14_box_bounds (x := x) (Nmax := 15) (Ba := 4) (Bb := 1)
    hx (by decide) (by decide) (by decide) (by decide)
  have hchk := checkBox2D_sound z14Mod3_box15_bool x hbnd.1 hbnd.2
  have hbt := bool_ite_true hx hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbt
  exact hbt

/-- Global classification of `ℤ[√(-14)]` split `mod 3` across `m = ±1, ±2, 4` (including 2D escape). -/
theorem z14Mod3_classification :
    (∀ m : Z14, (m = z14One ∨ m = z14Neg z14One) →
      ∀ x : Z14, ∃ k, (z14Mod3Step m)^[k] x = z14Zero) ∧
    (∀ a b : ℤ, -1 ≤ a ∧ a ≤ 1 → -1 ≤ b ∧ b ≤ 1 →
      z14Mod3Step (2, 0) (a, b) = (a, b) ∧
      z14Mod3Step (-2, 0) (a, b) = (-a, -b)) ∧
    (∀ m : Z14, (m = (2, 0) ∨ m = (-2, 0)) →
      ∀ x : Z14, ∃ k,
        let y := (z14Mod3Step m)^[k] x;
        -1 ≤ y.1 ∧ y.1 ≤ 1 ∧ -1 ≤ y.2 ∧ y.2 ≤ 1) ∧
    (∀ a : ℤ, (z14Mod3Step (4, 0) (a, 0)).2 = 0) ∧
    (∀ (k : ℕ) (q : Z14),
      (z14Mod3Step (4, 0))^[k] (z14Add z14One (z14Scale ((3 : ℤ) ^ k) q)) =
      z14Add z14One (z14Scale ((4 : ℤ) ^ k) q)) := by
  have hzero : ∀ m : Z14, (∀ y : Z14, y ≠ z14Zero → z14Norm (z14Mod3Step m y) < z14Norm y) →
      ∀ (n : ℕ) (x : Z14), (z14Norm x).natAbs = n → ∃ k, (z14Mod3Step m)^[k] x = z14Zero := by
    intro m hdrop n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hx0 : x = z14Zero
      · exact ⟨0, by simpa using hx0⟩
      · have hlt := hdrop x hx0
        have hnn := z14Norm_nonneg (z14Mod3Step m x)
        have hnat : (z14Norm (z14Mod3Step m x)).natAbs < n := by omega
        rcases ih _ hnat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdesc15 : ∀ m : Z14, (∀ y : Z14, 16 ≤ z14Norm y → z14Norm (z14Mod3Step m y) < z14Norm y) →
      ∀ (n : ℕ) (x : Z14), (z14Norm x).natAbs = n → ∃ k, z14Norm ((z14Mod3Step m)^[k] x) ≤ 15 := by
    intro m hdrop n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hle : z14Norm x ≤ 15
      · exact ⟨0, by simpa using hle⟩
      · have hlt := hdrop x (by omega)
        have hnn := z14Norm_nonneg (z14Mod3Step m x)
        have hnat : (z14Norm (z14Mod3Step m x)).natAbs < n := by omega
        rcases ih _ hnat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hshift3 : ∀ x q : Z14, (x.1 % 3 ≠ 0 ∨ x.2 % 3 ≠ 0) →
      z14Mod3Step (4, 0) (z14Add x (z14Scale 3 q)) =
      z14Add (z14Mod3Step (4, 0) x) (z14Mul (4, 0) q) := by
    intro x q hx
    have hnd1 : ¬ (x.1 % 3 = 0 ∧ x.2 % 3 = 0) := by omega
    have hnd2 : ¬ ((z14Add x (z14Scale 3 q)).1 % 3 = 0 ∧ (z14Add x (z14Scale 3 q)).2 % 3 = 0) := by
      dsimp [z14Add, z14Scale]; omega
    have hite2 : z14Mod3Step (4, 0) (z14Add x (z14Scale 3 q)) =
        z14Div3 (z14Sub (z14Mul (4, 0) (z14Add x (z14Scale 3 q)))
          (z14Rem3 (z14Mul (4, 0) (z14Add x (z14Scale 3 q))))) := by
      unfold z14Mod3Step; exact ite_eq_right_iff.mpr (fun ha => absurd ha hnd2)
    have hite1 : z14Mod3Step (4, 0) x =
        z14Div3 (z14Sub (z14Mul (4, 0) x) (z14Rem3 (z14Mul (4, 0) x))) := by
      unfold z14Mod3Step; exact ite_eq_right_iff.mpr (fun ha => absurd ha hnd1)
    rw [hite2, hite1]
    rcases x with ⟨a, b⟩; rcases q with ⟨q0, q1⟩
    have hmadd : z14Mul (4, 0) (z14Add (a, b) (z14Scale 3 (q0, q1))) =
        z14Add (z14Mul (4, 0) (a, b)) (z14Scale 3 (z14Mul (4, 0) (q0, q1))) := by
      dsimp [z14Mul, z14Add, z14Scale]; ext <;> ring
    have hrem : z14Rem3 (z14Add (z14Mul (4, 0) (a, b)) (z14Scale 3 (z14Mul (4, 0) (q0, q1)))) =
        z14Rem3 (z14Mul (4, 0) (a, b)) := by
      dsimp [z14Rem3, z14Add, z14Scale, z14Mul, z14Mod3S]
      have ha3 : (4 * a - 0 * b + 3 * (4 * q0 - 0 * q1)) % 3 = (4 * a - 0 * b) % 3 := by omega
      have hb3 : (4 * b + 0 * a + 3 * (4 * q1 + 0 * q0)) % 3 = (4 * b + 0 * a) % 3 := by omega
      rw [ha3, hb3]
    rw [hmadd, hrem]
    dsimp [z14Div3, z14Sub, z14Add, z14Neg, z14Scale, z14Mul, z14Rem3]
    ext <;> dsimp only <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m hm x
    exact hzero m (fun y hy => z14Mod3_drop_thresholds.1 hm hy) (z14Norm x).natAbs x rfl
  · intro a b ha hb
    have hca : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    have hcb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    rcases hca with rfl | rfl | rfl <;> rcases hcb with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  · rintro m (rfl | rfl) x
    · rcases hdesc15 (2, 0) (fun y hy => z14Mod3_drop_thresholds.2 (Or.inl rfl) hy)
        (z14Norm x).natAbs x rfl with ⟨k, hk⟩
      exact ⟨4 + k, by rw [Function.iterate_add_apply]; exact (z14Mod3_box15 hk).1⟩
    · rcases hdesc15 (-2, 0) (fun y hy => z14Mod3_drop_thresholds.2 (Or.inr rfl) hy)
        (z14Norm x).natAbs x rfl with ⟨k, hk⟩
      exact ⟨4 + k, by rw [Function.iterate_add_apply]; exact (z14Mod3_box15 hk).2⟩
  · intro a
    unfold z14Mod3Step
    split_ifs <;> simp [z14Div3, z14Sub, z14Add, z14Neg, z14Mul, z14Rem3, z14Mod3S]
  · intro k
    induction k with
    | zero => intro q; simp [z14Scale, z14Add]
    | succ k ih =>
      intro q
      have h3s : z14Scale ((3 : ℤ) ^ (k + 1)) q = z14Scale 3 (z14Scale ((3 : ℤ) ^ k) q) := by
        dsimp [z14Scale]; rw [pow_succ]; ext <;> ring
      rw [Function.iterate_succ_apply, h3s, hshift3 z14One _ (by decide)]
      rw [show z14Mod3Step (4, 0) z14One = z14One by decide]
      have hs4 : z14Mul (4, 0) (z14Scale ((3 : ℤ) ^ k) q) =
          z14Scale ((3 : ℤ) ^ k) (z14Mul (4, 0) q) := by
        dsimp [z14Mul, z14Scale]; ext <;> ring
      rw [hs4, ih (z14Mul (4, 0) q)]
      congr 1
      dsimp [z14Scale, z14Mul]; rw [pow_succ]; ext <;> ring

/-! ### Collatz Map #3 in `ℤ[√(-14)]`: Cross-Order `mod (2 + √(-14))` (`𝔭_2 𝔭_3^2`-Collatz, `N = 18`) -/

def z14Mod18S (t : ℤ) : ℤ :=
  let r := t % 18
  if r ≤ 9 then r else r - 18

/-- Cross-order `𝔭_2 𝔭_3^2`-Collatz map modulo `π_{18} = 2 + √(-14)` using `ℤ[√(-14)]/(π_{18}) ≅ ℤ/18ℤ`. -/
def z14ModPi18Step (m x : Z14) : Z14 :=
  if (x.1 - 2 * x.2) % 18 = 0 then z14DivPi18 x
  else
    let y := z14Mul m x
    let r := z14Mod18S (y.1 - 2 * y.2)
    z14DivPi18 (y.1 - r, y.2)

private theorem z14Mod18S_spec (t : ℤ) :
    (t - z14Mod18S t) % 18 = 0 ∧ -8 ≤ z14Mod18S t ∧ z14Mod18S t ≤ 9 := by
  dsimp [z14Mod18S]; split_ifs <;> omega

private theorem z14_18_mul_divPi18 {z : Z14} (hz : (z.1 - 2 * z.2) % 18 = 0) :
    18 * z14Norm (z14DivPi18 z) = z14Norm z := by
  have hmul := congrArg z14Norm (z14Pi18_mul_div hz)
  rw [z14Norm_mul, show z14Norm z14Pi18 = 18 by decide] at hmul
  exact hmul

private theorem z14ModPi18_le7_box_bool :
    checkBox2D 3 0 (fun x =>
      if 1 ≤ z14Norm x ∧ z14Norm x ≤ 7 then
        decide (z14Norm (z14ModPi18Step z14One x) < z14Norm x) &&
        decide (z14Norm (z14ModPi18Step (z14Neg z14One) x) < z14Norm x)
      else true) = true := by
  decide

theorem z14ModPi18_drop_thresholds {m x : Z14} :
    ((m = z14One ∨ m = z14Neg z14One) → x ≠ z14Zero → z14Norm (z14ModPi18Step m x) < z14Norm x) ∧
    (m = (2, 0) → 17 ≤ z14Norm x → z14Norm (z14ModPi18Step m x) < z14Norm x) ∧
    ((m = (3, 0) ∨ m = (-3, 0)) → 53 ≤ z14Norm x → z14Norm (z14ModPi18Step m x) < z14Norm x) := by
  have hdrop_gen : ∀ (nm : ℤ), 0 ≤ nm → z14Norm m = nm →
      ∀ (thresh : ℤ), 1 ≤ thresh → 0 < (18 - nm) * thresh - 81 →
      4 * nm * 81 * thresh < ((18 - nm) * thresh - 81) ^ 2 →
      nm < 18 →
      ∀ x : Z14, thresh ≤ z14Norm x → z14Norm (z14ModPi18Step m x) < z14Norm x := by
    intro nm hnm hm thresh hth1 hth_pos hth_q hlt18 x hx
    unfold z14ModPi18Step
    split_ifs with hdiv
    · have h18 := z14_18_mul_divPi18 hdiv
      linarith only [h18, hx, hth1]
    · set y := z14Mul m x
      set r := z14Mod18S (y.1 - 2 * y.2)
      have hr := z14Mod18S_spec (y.1 - 2 * y.2)
      have hdiv_yr : ((y.1 - r, y.2).1 - 2 * (y.1 - r, y.2).2) % 18 = 0 := by
        dsimp only; omega
      have h18 := z14_18_mul_divPi18 hdiv_yr
      have hsub_eq : (y.1 - r, y.2) = z14Add y (-r, 0) := by
        rcases y with ⟨y0, y1⟩; dsimp [z14Add]; ext <;> ring
      rw [hsub_eq] at h18
      have hy : z14Norm y ≤ nm * z14Norm x := by rw [z14Norm_mul, hm]
      have hs : z14Norm (-r, 0) ≤ 81 := by
        dsimp [z14Norm]
        have hr_b : -9 ≤ -r ∧ -r ≤ 8 := by omega
        nlinarith only [hr_b.1, hr_b.2]
      have hdiff_nx : 0 ≤ z14Norm x - thresh := by omega
      have hx_pos : 0 < (18 - nm) * z14Norm x - 81 := by nlinarith only [hth_pos, hx, hlt18]
      have hx_quad : 4 * nm * 81 * z14Norm x < ((18 - nm) * z14Norm x - 81) ^ 2 := by
        set δ := z14Norm x - thresh
        have hnx_eq : z14Norm x = thresh + δ := by omega
        rw [hnx_eq]
        have hA : 0 ≤ (18 - nm) ^ 2 * δ * δ := by nlinarith only [hdiff_nx, sq_nonneg ((18 - nm) * δ)]
        have hB : 0 ≤ (2 * (18 - nm) * ((18 - nm) * thresh - 81) - 4 * nm * 81) * δ := by
          have hc : 0 < 2 * (18 - nm) * ((18 - nm) * thresh - 81) - 4 * nm * 81 := by
            nlinarith only [hth_q, hth_pos, hth1, hnm, hlt18]
          nlinarith only [hc, hdiff_nx]
        nlinarith only [hth_q, hA, hB]
      dsimp only
      rw [hsub_eq]
      exact z14Norm_drop_of_bounds (d := 18) (m := nm) (S := 81) (by decide) hnm (by decide)
        h18 hy hs hx_pos hx_quad
  refine ⟨?_, ?_, ?_⟩
  · intro hm hx0
    by_cases hx8 : 8 ≤ z14Norm x
    · have hnm : z14Norm m = 1 := by rcases hm with rfl | rfl <;> decide
      exact hdrop_gen 1 (by decide) hnm 8 (by decide) (by decide) (by decide) (by decide) x hx8
    · have hnn := z14Norm_nonneg x
      have hne0 : z14Norm x ≠ 0 := fun hz => hx0 ((z14Norm_eq_zero_iff x).mp hz)
      have hle7 : 1 ≤ z14Norm x ∧ z14Norm x ≤ 7 := by omega
      have hbnd := z14_box_bounds (x := x) (Nmax := 7) (Ba := 3) (Bb := 0)
        hle7.2 (by decide) (by decide) (by decide) (by decide)
      have hchk := checkBox2D_sound z14ModPi18_le7_box_bool x hbnd.1 hbnd.2
      have hbt := bool_ite_true hle7 hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbt
      rcases hm with rfl | rfl <;> [exact hbt.1; exact hbt.2]
  · intro hm hx17
    subst hm
    exact hdrop_gen 4 (by decide) (by decide) 17 (by decide) (by decide) (by decide) (by decide) x hx17
  · intro hm hx53
    have hnm : z14Norm m = 9 := by rcases hm with rfl | rfl <;> decide
    exact hdrop_gen 9 (by decide) hnm 53 (by decide) (by decide) (by decide) (by decide) x hx53

private theorem z14ModPi18_box16_bool :
    checkBox2D 4 1 (fun x =>
      if z14Norm x ≤ 16 then
        decide ((z14ModPi18Step (2, 0))^[4] x = (0, 0))
      else true) = true := by
  decide

private theorem z14ModPi18_box52_bool :
    checkBox2D 8 1 (fun x =>
      if z14Norm x ≤ 52 then
        let p8 := (z14ModPi18Step (3, 0))^[8] x
        let n8 := (z14ModPi18Step (-3, 0))^[8] x
        decide (p8 = (0, 0)) &&
        decide (n8 = (0, 0) ∨ n8 = (-2, 1) ∨ n8 = (-1, -1) ∨ n8 = (3, 0))
      else true) = true := by
  decide

private theorem z14ModPi18_box16 {x : Z14} (hx : z14Norm x ≤ 16) :
    (z14ModPi18Step (2, 0))^[4] x = (0, 0) := by
  have hbnd := z14_box_bounds (x := x) (Nmax := 16) (Ba := 4) (Bb := 1)
    hx (by decide) (by decide) (by decide) (by decide)
  have hchk := checkBox2D_sound z14ModPi18_box16_bool x hbnd.1 hbnd.2
  have hbt := bool_ite_true hx hchk
  simpa [decide_eq_true_eq] using hbt

private theorem z14ModPi18_box52 {x : Z14} (hx : z14Norm x ≤ 52) :
    (z14ModPi18Step (3, 0))^[8] x = (0, 0) ∧
    (let n8 := (z14ModPi18Step (-3, 0))^[8] x
     n8 = (0, 0) ∨ n8 = (-2, 1) ∨ n8 = (-1, -1) ∨ n8 = (3, 0)) := by
  have hbnd := z14_box_bounds (x := x) (Nmax := 52) (Ba := 8) (Bb := 1)
    hx (by decide) (by decide) (by decide) (by decide)
  have hchk := checkBox2D_sound z14ModPi18_box52_bool x hbnd.1 hbnd.2
  have hbt := bool_ite_true hx hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbt
  exact hbt

/-- Global classification of `ℤ[√(-14)]` `mod (2 + √(-14))` (`𝔭_2 𝔭_3^2`-Collatz) across `m = ±1, 2, ±3, 3 + √(-14)`. -/
theorem z14ModPi18_classification :
    (∀ m : Z14, (m = z14One ∨ m = z14Neg z14One ∨ m = (2, 0) ∨ m = (3, 0)) →
      ∀ x : Z14, ∃ k, (z14ModPi18Step m)^[k] x = z14Zero) ∧
    (z14ModPi18Step (-3, 0) (-2, 1) = (-1, -1) ∧
     z14ModPi18Step (-3, 0) (-1, -1) = (3, 0) ∧
     z14ModPi18Step (-3, 0) (3, 0) = (-2, 1)) ∧
    (∀ x : Z14, ∃ k,
      let y := (z14ModPi18Step (-3, 0))^[k] x
      y = (0, 0) ∨ y = (-2, 1) ∨ y = (-1, -1) ∨ y = (3, 0)) ∧
    (∀ k : ℕ, (z14ModPi18Step (3, 1))^[k] (z14Add z14One (z14Pow z14Pi18 k)) =
      z14Add z14One (z14Pow (3, 1) k)) := by
  have hzero : ∀ m : Z14, (∀ y : Z14, y ≠ z14Zero → z14Norm (z14ModPi18Step m y) < z14Norm y) →
      ∀ (n : ℕ) (x : Z14), (z14Norm x).natAbs = n → ∃ k, (z14ModPi18Step m)^[k] x = z14Zero := by
    intro m hdrop n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hx0 : x = z14Zero
      · exact ⟨0, by simpa using hx0⟩
      · have hlt := hdrop x hx0
        have hnn := z14Norm_nonneg (z14ModPi18Step m x)
        have hnat : (z14Norm (z14ModPi18Step m x)).natAbs < n := by omega
        rcases ih _ hnat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdesc16 : ∀ (n : ℕ) (x : Z14), (z14Norm x).natAbs = n →
      ∃ k, z14Norm ((z14ModPi18Step (2, 0))^[k] x) ≤ 16 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hle : z14Norm x ≤ 16
      · exact ⟨0, by simpa using hle⟩
      · have hlt := (z14ModPi18_drop_thresholds (m := (2, 0)) (x := x)).2.1 rfl (by omega)
        have hnn := z14Norm_nonneg (z14ModPi18Step (2, 0) x)
        have hnat : (z14Norm (z14ModPi18Step (2, 0) x)).natAbs < n := by omega
        rcases ih _ hnat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hdesc52 : ∀ m : Z14, (m = (3, 0) ∨ m = (-3, 0)) →
      ∀ (n : ℕ) (x : Z14), (z14Norm x).natAbs = n →
      ∃ k, z14Norm ((z14ModPi18Step m)^[k] x) ≤ 52 := by
    intro m hm n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn
      by_cases hle : z14Norm x ≤ 52
      · exact ⟨0, by simpa using hle⟩
      · have hlt := (z14ModPi18_drop_thresholds (m := m) (x := x)).2.2 hm (by omega)
        have hnn := z14Norm_nonneg (z14ModPi18Step m x)
        have hnat : (z14Norm (z14ModPi18Step m x)).natAbs < n := by omega
        rcases ih _ hnat _ rfl with ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  have hshift18 : ∀ m x q : Z14, (x.1 - 2 * x.2) % 18 ≠ 0 →
      z14ModPi18Step m (z14Add x (z14Mul z14Pi18 q)) =
      z14Add (z14ModPi18Step m x) (z14Mul m q) := by
    intro m x q hx
    have hx' : ((z14Add x (z14Mul z14Pi18 q)).1 - 2 * (z14Add x (z14Mul z14Pi18 q)).2) % 18 ≠ 0 := by
      rcases x with ⟨x0, x1⟩; rcases q with ⟨q0, q1⟩
      dsimp [z14Add, z14Mul, z14Pi18] at hx ⊢; omega
    have hite2 : z14ModPi18Step m (z14Add x (z14Mul z14Pi18 q)) =
        z14DivPi18 ((z14Mul m (z14Add x (z14Mul z14Pi18 q))).1 -
          z14Mod18S ((z14Mul m (z14Add x (z14Mul z14Pi18 q))).1 -
            2 * (z14Mul m (z14Add x (z14Mul z14Pi18 q))).2),
          (z14Mul m (z14Add x (z14Mul z14Pi18 q))).2) := by
      unfold z14ModPi18Step; exact ite_eq_right_iff.mpr (fun h => absurd h hx')
    have hite1 : z14ModPi18Step m x =
        z14DivPi18 ((z14Mul m x).1 - z14Mod18S ((z14Mul m x).1 - 2 * (z14Mul m x).2),
          (z14Mul m x).2) := by
      unfold z14ModPi18Step; exact ite_eq_right_iff.mpr (fun h => absurd h hx)
    rw [hite2, hite1]
    set z := z14Mul m q
    have hlin_sum : z14Mul m (z14Add x (z14Mul z14Pi18 q)) =
        z14Add (z14Mul m x) (z14Mul z14Pi18 z) := by
      rw [z14Mul_add, ← z14Mul_assoc, z14Mul_comm m z14Pi18, z14Mul_assoc]
    rw [hlin_sum]
    have hsum18 : ((z14Add (z14Mul m x) (z14Mul z14Pi18 z)).1 -
        2 * (z14Add (z14Mul m x) (z14Mul z14Pi18 z)).2) % 18 =
        ((z14Mul m x).1 - 2 * (z14Mul m x).2) % 18 := by
      rcases z14Mul m x with ⟨y0, y1⟩; rcases z with ⟨z0, z1⟩
      dsimp [z14Add, z14Mul, z14Pi18]; omega
    have hr_eq : z14Mod18S ((z14Add (z14Mul m x) (z14Mul z14Pi18 z)).1 -
        2 * (z14Add (z14Mul m x) (z14Mul z14Pi18 z)).2) =
        z14Mod18S ((z14Mul m x).1 - 2 * (z14Mul m x).2) := by
      unfold z14Mod18S; rw [hsum18]
    rw [hr_eq]
    rcases z14Mul m x with ⟨y0, y1⟩; rcases z with ⟨z0, z1⟩
    dsimp [z14DivPi18, z14Add, z14Mul, z14Pi18]
    ext <;> dsimp only <;> omega
  have hhen18 : ∀ k : ℕ, (z14ModPi18Step (3, 1))^[k] (z14Add z14One (z14Pow z14Pi18 k)) =
      z14Add z14One (z14Pow (3, 1) k) := by
    intro k
    have hgen : ∀ q : Z14,
        (z14ModPi18Step (3, 1))^[k] (z14Add z14One (z14Mul (z14Pow z14Pi18 k) q)) =
        z14Add z14One (z14Mul (z14Pow (3, 1) k) q) := by
      induction k with
      | zero => intro q; simp [z14Pow, z14Mul_one_left]
      | succ k ih =>
        intro q
        have hp : z14Mul (z14Pow z14Pi18 (k + 1)) q =
            z14Mul z14Pi18 (z14Mul (z14Pow z14Pi18 k) q) := by
          rw [z14Pow, z14Mul_comm (z14Pow z14Pi18 k) z14Pi18, z14Mul_assoc]
        rw [Function.iterate_succ_apply, hp, hshift18 (3, 1) z14One _ (by decide),
          show z14ModPi18Step (3, 1) z14One = z14One by decide]
        have hc : z14Mul (3, 1) (z14Mul (z14Pow z14Pi18 k) q) =
            z14Mul (z14Pow z14Pi18 k) (z14Mul (3, 1) q) := by
          rw [← z14Mul_assoc, z14Mul_comm (3, 1), z14Mul_assoc]
        rw [hc, ih (z14Mul (3, 1) q)]
        congr 1; rw [← z14Mul_assoc]; rfl
    simpa [z14Mul_one_right] using hgen z14One
  refine ⟨?_, ⟨by decide, by decide, by decide⟩, ?_, hhen18⟩
  · rintro m (rfl | rfl | rfl | rfl) x
    · exact hzero z14One (fun y hy => z14ModPi18_drop_thresholds.1 (Or.inl rfl) hy)
        (z14Norm x).natAbs x rfl
    · exact hzero (z14Neg z14One) (fun y hy => z14ModPi18_drop_thresholds.1 (Or.inr rfl) hy)
        (z14Norm x).natAbs x rfl
    · rcases hdesc16 (z14Norm x).natAbs x rfl with ⟨k, hk⟩
      exact ⟨4 + k, by rw [Function.iterate_add_apply]; exact z14ModPi18_box16 hk⟩
    · rcases hdesc52 (3, 0) (Or.inl rfl) (z14Norm x).natAbs x rfl with ⟨k, hk⟩
      exact ⟨8 + k, by rw [Function.iterate_add_apply]; exact (z14ModPi18_box52 hk).1⟩
  · intro x
    rcases hdesc52 (-3, 0) (Or.inr rfl) (z14Norm x).natAbs x rfl with ⟨k, hk⟩
    exact ⟨8 + k, by rw [Function.iterate_add_apply]; exact (z14ModPi18_box52 hk).2⟩

/-- Invariant `ℤ`-subring under `mod 2` and `mod 3`, contrasted with cross-order `mod (2 + √(-14))`. -/
theorem z14_invariant_rational_subring :
    (∀ (m a : ℤ) (k : ℕ), ((z14Mod2Step (m, 0))^[k] (a, 0)).2 = 0) ∧
    (∀ (m a : ℤ) (k : ℕ), ((z14Mod3Step (m, 0))^[k] (a, 0)).2 = 0) ∧
    (∀ (m a : ℤ),
      (z14Mod2Step (m, 0) (a, 0)).1 = if a % 2 = 0 then a / 2 else (m * a + (m * a) % 2) / 2) ∧
    (∀ (m a : ℤ),
      (z14Mod3Step (m, 0) (a, 0)).1 =
        if a % 3 = 0 then a / 3 else (m * a - z14Mod3S (m * a)) / 3) ∧
    z14ModPi18Step (1, 0) (18, 0) = (2, -1) := by
  have hinv2 : ∀ (m a : ℤ) (k : ℕ), ((z14Mod2Step (m, 0))^[k] (a, 0)).2 = 0 := by
    intro m a k; induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      have h1 : (z14Mod2Step (m, 0) (a, 0)).2 = 0 := by
        unfold z14Mod2Step
        split_ifs <;> simp [z14Div2, z14Mul, z14Add, z14Rem2]
      have heq : z14Mod2Step (m, 0) (a, 0) = ((z14Mod2Step (m, 0) (a, 0)).1, 0) :=
        Prod.ext rfl h1
      rw [heq]; exact ih _
  have hinv3 : ∀ (m a : ℤ) (k : ℕ), ((z14Mod3Step (m, 0))^[k] (a, 0)).2 = 0 := by
    intro m a k; induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      have h1 : (z14Mod3Step (m, 0) (a, 0)).2 = 0 := by
        unfold z14Mod3Step
        split_ifs <;> simp [z14Div3, z14Sub, z14Add, z14Neg, z14Mul, z14Rem3, z14Mod3S]
      have heq : z14Mod3Step (m, 0) (a, 0) = ((z14Mod3Step (m, 0) (a, 0)).1, 0) :=
        Prod.ext rfl h1
      rw [heq]; exact ih _
  refine ⟨hinv2, hinv3, ?_, ?_, by decide⟩
  · intro m a
    by_cases ha : a % 2 = 0
    · unfold z14Mod2Step
      have hcond : (a, 0).1 % 2 = 0 ∧ (a, 0).2 % 2 = 0 := ⟨ha, rfl⟩
      simp [hcond, z14Div2]
    · unfold z14Mod2Step
      simp [ha, z14Div2, z14Add, z14Rem2, z14Mul]
  · intro m a
    by_cases ha : a % 3 = 0
    · unfold z14Mod3Step
      have hcond : (a, 0).1 % 3 = 0 ∧ (a, 0).2 % 3 = 0 := ⟨ha, rfl⟩
      simp [hcond, z14Div3]
    · unfold z14Mod3Step
      simp [ha, z14Div3, z14Sub, z14Add, z14Neg, z14Rem3, z14Mul, z14Mod3S, sub_eq_add_neg]

end Z14Algebra

/-!
===============================================================================
§3. MASTER CAPSTONE THEOREM
===============================================================================
-/

/-- Master capstone unifying `O_{-23}` (`h = 3`) and `ℤ[√(-14)]` (`h = 4`, `Cl ≅ ℤ/4ℤ`)
non-principality obstructions, irreducible non-UFD factorizations, ideal-principalization
Collatz classifications, invariant `ℤ`-subring embeddings, and Hensel exponential escapes. -/
theorem non_principal_class_number_three_and_four_collatz_master :
    (∀ x : O23, o23Norm x ≠ 2 ∧ o23Norm x ≠ 3 ∧ o23Norm x ≠ 5 ∧ o23Norm x ≠ 7) ∧
    (IsO23Irred (2, 0) ∧ IsO23Irred (3, 0) ∧ IsO23Irred o23Omega ∧
     IsO23Irred o23Pi2_3 ∧ IsO23Irred o23Pi3_3 ∧
     o23Mul (2, 0) (3, 0) = o23Mul o23Omega (o23Conj o23Omega) ∧
     o23Pow (2, 0) 3 = o23Mul o23Pi2_3 (o23Conj o23Pi2_3) ∧
     o23Pow (3, 0) 3 = o23Mul o23Pi3_3 (o23Conj o23Pi3_3)) ∧
    (∀ x : O23, ∃ k,
      let y := (o23Mod2Step o23One)^[k] x
      y = (0, 0) ∨ y = (1, 0) ∨ y = (0, 1) ∨ y = (1, 1)) ∧
    (∀ x : O23, ∃ k, (o23ModPi2_3Step o23One)^[k] x = o23Zero) ∧
    (∀ x : O23, ∃ k,
      let y := (o23ModPi2_3Step (2, 0))^[k] x
      y = (0, 0) ∨ y = (-2, 0) ∨ y = (1, 1) ∨ y = (1, -1)) ∧
    (∀ x : O23, ∃ k,
      let y := (o23ModPi2_3Step o23Omega)^[k] x
      y.2 = 0 ∧ -1 ≤ y.1 ∧ y.1 ≤ 2) ∧
    (∀ k : ℕ, (o23ModPi2_3Step (2, 1))^[k] (o23Add o23One (o23Pow o23Pi2_3 k)) =
      o23Add o23One (o23Pow (2, 1) k)) ∧
    (∀ x : O23, ∃ k, (o23ModOmegaStep o23One)^[k] x = o23Zero) ∧
    (∀ x : O23, ∃ k,
      let y := (o23ModOmegaStep (2, 0))^[k] x
      y = (0, 0) ∨ y = (-2, 0) ∨ y = (-1, 1) ∨ y = (2, 0) ∨ y = (1, -1)) ∧
    (∀ k : ℕ, (o23ModOmegaStep (1, 1))^[k] (o23Add o23One (o23Pow o23Omega k)) =
      o23Add o23One (o23Pow (1, 1) k)) ∧
    (∀ x : Z14, z14Norm x ≠ 2 ∧ z14Norm x ≠ 3 ∧ z14Norm x ≠ 6 ∧ z14Norm x ≠ 27) ∧
    (IsZ14Irred (2, 0) ∧ IsZ14Irred (3, 0) ∧ IsZ14Irred z14Pi18 ∧ IsZ14Irred z14Pi81 ∧
     z14Mul (2, 0) (z14Pow (3, 0) 2) = z14Mul z14Pi18 (z14Conj z14Pi18) ∧
     z14Pow (3, 0) 4 = z14Mul z14Pi81 (z14Conj z14Pi81)) ∧
    (∀ x : Z14, ∃ k, (z14Mod2Step (z14Neg z14One))^[k] x = z14Zero) ∧
    (∀ x : Z14, ∃ k,
      let y := (z14Mod3Step (2, 0))^[k] x;
      -1 ≤ y.1 ∧ y.1 ≤ 1 ∧ -1 ≤ y.2 ∧ y.2 ≤ 1) ∧
    (∀ x : Z14, ∃ k, (z14ModPi18Step (3, 0))^[k] x = z14Zero) ∧
    (∀ x : Z14, ∃ k,
      let y := (z14ModPi18Step (-3, 0))^[k] x
      y = (0, 0) ∨ y = (-2, 1) ∨ y = (-1, -1) ∨ y = (3, 0)) ∧
    (∀ k : ℕ, (z14ModPi18Step (3, 1))^[k] (z14Add z14One (z14Pow z14Pi18 k)) =
      z14Add z14One (z14Pow (3, 1) k)) ∧
    (∀ (m a : ℤ) (k : ℕ), ((z14Mod2Step (m, 0))^[k] (a, 0)).2 = 0 ∧
      ((z14Mod3Step (m, 0))^[k] (a, 0)).2 = 0) :=
  ⟨o23_class_number3_arithmetic.2.1,
   ⟨o23_class_number3_arithmetic.2.2.2.2.2.2.1.1,
    o23_class_number3_arithmetic.2.2.2.2.2.2.1.2.1,
    o23_class_number3_arithmetic.2.2.2.2.2.2.1.2.2.1,
    o23_class_number3_arithmetic.2.2.2.2.2.2.1.2.2.2.2.1,
    o23_class_number3_arithmetic.2.2.2.2.2.2.1.2.2.2.2.2.2.1,
    o23_class_number3_arithmetic.2.2.2.2.2.2.2.1,
    o23_class_number3_arithmetic.2.2.2.2.2.2.2.2.1,
    o23_class_number3_arithmetic.2.2.2.2.2.2.2.2.2⟩,
   o23Mod2_classification.2.1,
   o23ModPi2_3_classification.1 o23One (Or.inl rfl),
   o23ModPi2_3_classification.2.2.1,
   o23ModPi2_3_classification.2.2.2.2.1,
   o23ModPi2_3_classification.2.2.2.2.2.2.2.1 (2, 1) (Or.inl rfl),
   o23ModOmega_classification.1 o23One (Or.inl rfl),
   o23ModOmega_classification.2.2.2.1 (2, 0) (Or.inl rfl),
   o23ModOmega_classification.2.2.2.2.1,
   z14_class_number4_arithmetic.2.1,
   ⟨z14_class_number4_arithmetic.2.2.2.2.2.1.1,
    z14_class_number4_arithmetic.2.2.2.2.2.1.2.1,
    z14_class_number4_arithmetic.2.2.2.2.2.1.2.2.1,
    z14_class_number4_arithmetic.2.2.2.2.2.1.2.2.2.2.1,
    z14_class_number4_arithmetic.2.2.2.2.2.2.1,
    z14_class_number4_arithmetic.2.2.2.2.2.2.2⟩,
   z14Mod2_classification.2.2.1,
   z14Mod3_classification.2.2.1 (2, 0) (Or.inl rfl),
   z14ModPi18_classification.1 (3, 0) (Or.inr (Or.inr (Or.inr rfl))),
   z14ModPi18_classification.2.2.1,
   z14ModPi18_classification.2.2.2,
   fun m a k => ⟨z14_invariant_rational_subring.1 m a k, z14_invariant_rational_subring.2.1 m a k⟩⟩

end Collatz.NonPrincipalClassNumberThreeAndFourCollatz

end
