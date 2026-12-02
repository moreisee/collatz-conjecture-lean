module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Logic.Function.Iterate

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Degree-8 (Octic) Cyclotomic Collatz Duality (`Gal ≅ ℤ/4ℤ × ℤ/2ℤ`): Prime-Power `ℤ[ζ_{16}]` vs Composite `ℤ[ζ_{15}]`

This standalone module establishes exact tower ring arithmetic, `ℤ/4ℤ × ℤ/2ℤ` Galois theory,
ideal factorization, unit-lattice dichotomy (`N_8(1 - ζ_{16}) = 2` prime vs `N_8(1 - ζ_{15}) = 1`
unit), subring principalization, and Collatz dynamical classifications across the two degree-`8`
cyclotomic orders with isomorphic Galois group `ℤ/4ℤ × ℤ/2ℤ`:

1. **§1. Prime-Power Octic `ℤ[ζ_{16}]` (`Φ_{16}(X) = X^8 + 1`, tower `ℤ[i] ⊂ ℤ[ζ_8] ⊂ ℤ[ζ_{16}]`)**:
   - Exact tower multiplication & relative norm `N_8(u + v ζ_{16}) = N_4(u^2 - ζ_8 v^2) ≥ 0`,
     infinite `2`-descent integral domain cancellation, orthonormal positive trace form
     `cyc16A x = ∑_{k=0}^7 c_k^2`, Galois group `⟨σ_3⟩ × ⟨σ_{15}⟩ ≅ ℤ/4ℤ × ℤ/2ℤ`, and fixed
     subrings `ℤ[ζ_8]`, `ℤ[i]`, `ℤ[√2]`, `ℤ[√(-2)]`, and totally real quartic `ℤ[ζ_{16} + ζ_{16}^{-1}]`.
   - Total `2`-ramification `(2) = (π_{16})^8` with `π_{16} = 1 - ζ_{16}` (`N_8(π_{16}) = 2`,
     explicit unit cofactor `u_ram = 2 / π_{16}^8`), `16` torsion roots `±ζ_{16}^k`, and infinite units
     `1 + √2` and `u_cyc = (1 + ζ_{16}) / (1 - ζ_{16})`.
   - Complex contractive escape `|1 - e^{iπ/8}|^2 < 1/4` under `mod π_{16}` (`N = 2`) for ALL `16`
     torsion units and `1 + √2`, contrasted with `mod 2` (`N = 256`) global contraction for `m = ±1, ζ_{16}`
     vs unit-Hensel blowup `T^k(-1 - √2 + 2^k q) = -1 - √2 + (1 + √2)^k q` and `ℤ`-subring `3x + 1`.

2. **§2. Composite-Conductor Octic `ℤ[ζ_{15}]` (`Φ_{15}`, tower `ℤ[ζ_5] ⊂ ℤ[ζ_{15}] = ℤ[ζ_5][ω]`)**:
   - Relative norm `N_8(u + v ω) = N_4(u^2 - u v + v^2) ≥ 0`, `(1 - ω)`-descent domain cancellation,
     Galois group `⟨σ_2⟩ × ⟨σ_{11}⟩ ≅ ℤ/4ℤ × ℤ/2ℤ`, unramified `(2)` splitting into `𝔽_{16} × 𝔽_{16}`
     with explicit idempotents `e_1 = φ - ω`, `e_2 = 1 + φ + ω`, ramified `(3) = -(1 - ω)^2 ω`, and
     exact principalization of non-principal `O_{-15}` ideal `(2, α)` as `(φ - ω)` (`N_8 = 16`).
   - Prime-power vs composite unit dichotomy: `N_8(1 - ζ_{15}) = 1` (`(1 - ζ_{15})(ζ_{15}+ζ_{15}^2+ζ_{15}^4+ζ_{15}^7) = 1`)
     vs `N_8(1 - ζ_{16}) = 2`.
   - `mod 2` (`N = 256`) & `mod (1 - ω)` (`N = 81`) Collatz classifications, invariant `ℤ[ζ_5]`/`ℤ[ω]`/`ℤ`
     subrings, torsion drop thresholds, golden unit `φ` Hensel escape, and `151`-cofactor Hensel escape
     for `(1 - ζ_{15})^{-1}` with `|ι_1((1 - ζ_{15})^{-1})| > 2`.

3. **§3. Master Capstone**: `cyclotomic_fifteenth_and_sixteenth_octic_collatz_master`.
-/

@[expose] public section

namespace Collatz.CyclotomicFifteenthAndSixteenthOcticCollatz

/-!
===============================================================================
§0. FINITE CHECKERS & COMPLEX `(ℝ × ℝ)` EMBEDDING HELPERS
===============================================================================
-/

section Helpers

/-- Pure `ℕ` bounded checker over `0 .. n - 1`. -/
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

private theorem bool_ite_true {P : Prop} [Decidable P] {b : Bool} (hP : P)
    (h : (if P then b else true) = true) : b = true := by
  rw [ite_eq_left_iff.mpr (fun hnp => absurd hP hnp)] at h
  exact h

/-- Complex arithmetic encoded as `ℝ × ℝ` for fast compilation. -/
noncomputable def cpZero : ℝ × ℝ := (0, 0)
noncomputable def cpOne : ℝ × ℝ := (1, 0)
noncomputable def cpAdd (x y : ℝ × ℝ) : ℝ × ℝ := (x.1 + y.1, x.2 + y.2)
noncomputable def cpSub (x y : ℝ × ℝ) : ℝ × ℝ := (x.1 - y.1, x.2 - y.2)
noncomputable def cpNeg (x : ℝ × ℝ) : ℝ × ℝ := (-x.1, -x.2)
noncomputable def cpScale (r : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (r * x.1, r * x.2)
noncomputable def cpMul (x y : ℝ × ℝ) : ℝ × ℝ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

noncomputable def cpPow (x : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | k + 1 => cpMul (cpPow x k) x

noncomputable def cpNormSq (x : ℝ × ℝ) : ℝ := x.1 * x.1 + x.2 * x.2

theorem cpNormSq_nonneg (x : ℝ × ℝ) : 0 ≤ cpNormSq x := by
  dsimp [cpNormSq]; nlinarith [sq_nonneg x.1, sq_nonneg x.2]

theorem cpNormSq_mul (x y : ℝ × ℝ) : cpNormSq (cpMul x y) = cpNormSq x * cpNormSq y := by
  dsimp [cpNormSq, cpMul]; ring

theorem cpNormSq_pow (x : ℝ × ℝ) (k : ℕ) : cpNormSq (cpPow x k) = (cpNormSq x) ^ k := by
  induction k with
  | zero => simp [cpPow, cpNormSq]
  | succ k ih => rw [cpPow, cpNormSq_mul, ih, pow_succ]

theorem cpPow_cos_sin (θ : ℝ) (k : ℕ) :
    cpPow (Real.cos θ, Real.sin θ) k = (Real.cos (k * θ), Real.sin (k * θ)) := by
  induction k with
  | zero => simp [cpPow]
  | succ k ih =>
    rw [cpPow, ih]
    dsimp [cpMul]
    have ha : ((k + 1 : ℕ) : ℝ) * θ = (k : ℝ) * θ + θ := by push_cast; ring
    rw [ha, Real.cos_add, Real.sin_add]
    ext <;> ring

private theorem cos_pi8_gt : (7 : ℝ) / 8 < Real.cos (Real.pi / 8) := by
  have hc4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hc2 : Real.cos (Real.pi / 4) = 2 * Real.cos (Real.pi / 8) ^ 2 - 1 := by
    simpa [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] using Real.cos_two_mul (Real.pi / 8)
  have hsq2 : (17 : ℝ) / 32 < Real.sqrt 2 / 2 := by
    have h1 : ((17 : ℝ) / 16) ^ 2 < 2 := by norm_num
    have h2 : (17 : ℝ) / 16 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr h1
    linarith
  have hcsq : (49 : ℝ) / 64 < Real.cos (Real.pi / 8) ^ 2 := by linarith
  have hpos : 0 ≤ Real.cos (Real.pi / 8) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  nlinarith

private theorem cos_2pi15_gt : (7 : ℝ) / 8 < Real.cos (2 * Real.pi / 15) := by
  have heq : Real.pi / 3 - Real.pi / 5 = 2 * Real.pi / 15 := by ring
  rw [← heq, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi_div_five]
  have hs5 : (223 : ℝ) / 100 < Real.sqrt 5 ∧ Real.sqrt 5 < (224 : ℝ) / 100 := by
    constructor
    · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs3 : (173 : ℝ) / 100 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsin5_sq : Real.sin (Real.pi / 5) ^ 2 = 1 - ((1 + Real.sqrt 5) / 4) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (Real.pi / 5)
    rw [Real.cos_pi_div_five] at this
    linarith
  have hsin5_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsin5_gt : (58 : ℝ) / 100 < Real.sin (Real.pi / 5) := by
    have hlo : ((58 : ℝ) / 100) ^ 2 < Real.sin (Real.pi / 5) ^ 2 := by
      nlinarith [hsin5_sq, hs5.2]
    nlinarith
  nlinarith [hs5.1, hs3, hsin5_gt]

private theorem cp_growth_step_of_quarter {p q m y : ℝ × ℝ}
    (hp_pos : 0 < cpNormSq p) (hp_lt : cpNormSq p < 1 / 4)
    (hm : 1 ≤ cpNormSq m) (hy : 9 ≤ cpNormSq y)
    (hdiv : cpMul p q = cpAdd (cpMul m y) (1, 0)) :
    (16 / 9 : ℝ) * cpNormSq y < cpNormSq q := by
  have hny := cpNormSq_nonneg y
  have hnq := cpNormSq_nonneg q
  have hmy : 9 ≤ cpNormSq (cpMul m y) := by
    rw [cpNormSq_mul]; nlinarith only [hm, hy, hny]
  set B := cpNormSq (cpMul m y)
  have hquad_pos : 0 ≤ (1 : ℝ) / 81 * (25 * B - 9) * (B - 9) := by
    have h1 : 0 ≤ 25 * B - 9 := by linarith
    have h2 : 0 ≤ B - 9 := by linarith
    nlinarith
  have hquad_exp : 4 * B ≤ (5 / 9 * B + 1) ^ 2 := by
    have hid : (5 / 9 * B + 1) ^ 2 - 4 * B = (1 / 81) * (25 * B - 9) * (B - 9) := by ring
    linarith
  have hre_sq : (2 * (cpMul m y).1) ^ 2 ≤ 4 * B := by
    dsimp [B, cpNormSq]; nlinarith [sq_nonneg (cpMul m y).2]
  have h2re_ge : -(5 / 9 * B + 1) ≤ 2 * (cpMul m y).1 := by
    by_contra hn
    have hneg : 5 / 9 * B + 1 < -(2 * (cpMul m y).1) := by linarith
    have hbp : 0 < 5 / 9 * B + 1 := by linarith
    nlinarith [hquad_exp, hre_sq, hneg, hbp]
  have hnorm_sum : 4 / 9 * B ≤ cpNormSq (cpAdd (cpMul m y) (1, 0)) := by
    have hexp : cpNormSq (cpAdd (cpMul m y) (1, 0)) = B + 2 * (cpMul m y).1 + 1 := by
      dsimp [cpNormSq, cpAdd, B]; ring
    linarith
  have hmul_norm : cpNormSq p * cpNormSq q = cpNormSq (cpAdd (cpMul m y) (1, 0)) := by
    rw [← cpNormSq_mul, hdiv]
  have hlow : (4 / 9 : ℝ) * cpNormSq y ≤ cpNormSq p * cpNormSq q := by
    have hB : cpNormSq y ≤ B := by rw [show B = cpNormSq (cpMul m y) by rfl, cpNormSq_mul]; nlinarith only [hm, hy]
    linarith
  have hq_pos : 0 < cpNormSq q := by nlinarith only [hlow, hp_pos, hy, hnq]
  nlinarith only [hlow, hp_lt, hq_pos, hy]

private theorem cp_div_growth_of_quarter {p q y : ℝ × ℝ}
    (hp_pos : 0 < cpNormSq p) (hp_lt : cpNormSq p < 1 / 4)
    (hy : 9 ≤ cpNormSq y) (hdiv : cpMul p q = y) :
    (4 : ℝ) * cpNormSq y < cpNormSq q := by
  have hnq := cpNormSq_nonneg q
  have hmul : cpNormSq p * cpNormSq q = cpNormSq y := by rw [← cpNormSq_mul, hdiv]
  have hq_pos : 0 < cpNormSq q := by nlinarith only [hmul, hp_pos, hy, hnq]
  nlinarith only [hmul, hp_lt, hq_pos, hy]

end Helpers

/-!
===============================================================================
§1. PRIME-POWER OCTIC `ℤ[ζ_{16}]` (`Φ_{16}(X) = X^8 + 1`, `Gal ≅ ℤ/4ℤ × ℤ/2ℤ`)
===============================================================================
-/

section Cyc16Algebra

/-- Level-1 Gaussian integers `ℤ[i]`. -/
abbrev GaussInt := ℤ × ℤ

def gZero : GaussInt := (0, 0)
def gOne : GaussInt := (1, 0)
def gI : GaussInt := (0, 1)
def gAdd (x y : GaussInt) : GaussInt := (x.1 + y.1, x.2 + y.2)
def gNeg (x : GaussInt) : GaussInt := (-x.1, -x.2)
def gSub (x y : GaussInt) : GaussInt := gAdd x (gNeg y)
def gScale (k : ℤ) (x : GaussInt) : GaussInt := (k * x.1, k * x.2)
def gMul (x y : GaussInt) : GaussInt := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def gNorm (x : GaussInt) : ℤ := x.1 * x.1 + x.2 * x.2

theorem gAdd_comm (x y : GaussInt) : gAdd x y = gAdd y x := by dsimp [gAdd]; ext <;> ring
theorem gAdd_assoc (x y z : GaussInt) : gAdd (gAdd x y) z = gAdd x (gAdd y z) := by dsimp [gAdd]; ext <;> ring
theorem gMul_comm (x y : GaussInt) : gMul x y = gMul y x := by dsimp [gMul]; ext <;> ring
theorem gMul_assoc (x y z : GaussInt) : gMul (gMul x y) z = gMul x (gMul y z) := by dsimp [gMul]; ext <;> ring
theorem gMul_one_left (x : GaussInt) : gMul gOne x = x := by rcases x with ⟨a, b⟩; dsimp [gMul, gOne]; ext <;> ring
theorem gMul_add (x y z : GaussInt) : gMul x (gAdd y z) = gAdd (gMul x y) (gMul x z) := by dsimp [gMul, gAdd]; ext <;> ring
theorem gAdd_mul (x y z : GaussInt) : gMul (gAdd x y) z = gAdd (gMul x z) (gMul y z) := by dsimp [gMul, gAdd]; ext <;> ring
theorem gNorm_nonneg (x : GaussInt) : 0 ≤ gNorm x := by dsimp [gNorm]; nlinarith [sq_nonneg x.1, sq_nonneg x.2]
theorem gNorm_mul (x y : GaussInt) : gNorm (gMul x y) = gNorm x * gNorm y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; dsimp [gNorm, gMul]; ring

/-- Level-2 `8`-th cyclotomic integers `ℤ[ζ_8] = ℤ[i] ⊕ ℤ[i]·ζ_8` with `ζ_8^2 = i`. -/
abbrev Cyc8 := GaussInt × GaussInt

def cyc8Zero : Cyc8 := (gZero, gZero)
def cyc8One : Cyc8 := (gOne, gZero)
def cyc8Zeta : Cyc8 := (gZero, gOne)
def cyc8Add (x y : Cyc8) : Cyc8 := (gAdd x.1 y.1, gAdd x.2 y.2)
def cyc8Neg (x : Cyc8) : Cyc8 := (gNeg x.1, gNeg x.2)
def cyc8Sub (x y : Cyc8) : Cyc8 := (gSub x.1 y.1, gSub x.2 y.2)
def cyc8Scale (k : ℤ) (x : Cyc8) : Cyc8 := (gScale k x.1, gScale k x.2)

/-- Multiplication in `ℤ[ζ_8]` under `ζ_8^2 = i`. -/
def cyc8Mul (x y : Cyc8) : Cyc8 :=
  (gAdd (gMul x.1 y.1) (gMul gI (gMul x.2 y.2)), gAdd (gMul x.1 y.2) (gMul x.2 y.1))

/-- Relative norm `ℤ[ζ_8] → ℤ[i]`: `(p + q ζ_8)(p - q ζ_8) = p^2 - i q^2`. -/
def cyc8Rel (x : Cyc8) : GaussInt :=
  gSub (gMul x.1 x.1) (gMul gI (gMul x.2 x.2))

def cyc8Norm (x : Cyc8) : ℤ := gNorm (cyc8Rel x)

def cyc8Sum (x : Cyc8) : ℤ := x.1.1 + x.1.2 + x.2.1 + x.2.2

theorem cyc8Add_comm (x y : Cyc8) : cyc8Add x y = cyc8Add y x := by
  dsimp [cyc8Add]; ext <;> simp [gAdd_comm]

theorem cyc8Add_assoc (x y z : Cyc8) : cyc8Add (cyc8Add x y) z = cyc8Add x (cyc8Add y z) := by
  dsimp [cyc8Add]; ext <;> simp [gAdd_assoc]

private theorem cyc8Add_left_comm (x y z : Cyc8) : cyc8Add x (cyc8Add y z) = cyc8Add y (cyc8Add x z) := by
  rw [← cyc8Add_assoc, cyc8Add_comm x y, cyc8Add_assoc]

private theorem cyc8Add_zero_right (x : Cyc8) : cyc8Add x cyc8Zero = x := by
  rcases x with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩; dsimp [cyc8Add, cyc8Zero, gZero, gAdd]; ext <;> dsimp only <;> ring

private theorem cyc8Mul_zero_left (x : Cyc8) : cyc8Mul cyc8Zero x = cyc8Zero := by
  rcases x with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩; dsimp [cyc8Mul, cyc8Zero, gZero, gMul, gAdd, gI]; ext <;> dsimp only <;> ring

theorem cyc8Mul_comm (x y : Cyc8) : cyc8Mul x y = cyc8Mul y x := by
  rcases x with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩; rcases y with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  dsimp [cyc8Mul, gMul, gAdd, gI]; ext <;> dsimp only <;> ring

theorem cyc8Mul_assoc (x y z : Cyc8) : cyc8Mul (cyc8Mul x y) z = cyc8Mul x (cyc8Mul y z) := by
  rcases x with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases y with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  rcases z with ⟨⟨c0, c1⟩, ⟨c2, c3⟩⟩
  dsimp [cyc8Mul, gMul, gAdd, gI]; ext <;> dsimp only <;> ring

private theorem cyc8Mul_left_comm (x y z : Cyc8) : cyc8Mul x (cyc8Mul y z) = cyc8Mul y (cyc8Mul x z) := by
  rw [← cyc8Mul_assoc, cyc8Mul_comm x y, cyc8Mul_assoc]

private theorem cyc8Mul_zero_right (x : Cyc8) : cyc8Mul x cyc8Zero = cyc8Zero := by
  rw [cyc8Mul_comm, cyc8Mul_zero_left]

theorem cyc8Mul_one_left (x : Cyc8) : cyc8Mul cyc8One x = x := by
  rcases x with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩; dsimp [cyc8Mul, cyc8One, gOne, gZero, gMul, gAdd, gI]
  ext <;> dsimp only <;> ring

theorem cyc8Mul_add (x y z : Cyc8) : cyc8Mul x (cyc8Add y z) = cyc8Add (cyc8Mul x y) (cyc8Mul x z) := by
  rcases x with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases y with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  rcases z with ⟨⟨c0, c1⟩, ⟨c2, c3⟩⟩
  dsimp [cyc8Mul, cyc8Add, gMul, gAdd, gI]; ext <;> dsimp only <;> ring

theorem cyc8Add_mul (x y z : Cyc8) : cyc8Mul (cyc8Add x y) z = cyc8Add (cyc8Mul x z) (cyc8Mul y z) := by
  rw [cyc8Mul_comm, cyc8Mul_add, cyc8Mul_comm z x, cyc8Mul_comm z y]

theorem cyc8Rel_mul (x y : Cyc8) : cyc8Rel (cyc8Mul x y) = gMul (cyc8Rel x) (cyc8Rel y) := by
  rcases x with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩; rcases y with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  dsimp [cyc8Rel, cyc8Mul, gSub, gNeg, gAdd, gMul, gI]; ext <;> dsimp only <;> ring

theorem cyc8Norm_nonneg (x : Cyc8) : 0 ≤ cyc8Norm x := gNorm_nonneg (cyc8Rel x)

theorem cyc8Norm_mul (x y : Cyc8) : cyc8Norm (cyc8Mul x y) = cyc8Norm x * cyc8Norm y := by
  dsimp [cyc8Norm]; rw [cyc8Rel_mul, gNorm_mul]

/-- Level-3 octic cyclotomic ring `ℤ[ζ_{16}] = ℤ[ζ_8] ⊕ ℤ[ζ_8]·ζ_{16}` with `ζ_{16}^2 = ζ_8`. -/
abbrev Cyc16 := Cyc8 × Cyc8

def cyc16Of8 (c0 c1 c2 c3 c4 c5 c6 c7 : ℤ) : Cyc16 :=
  (((c0, c4), (c2, c6)), ((c1, c5), (c3, c7)))

def cyc16Coord (x : Cyc16) : Fin 8 → ℤ
  | 0 => x.1.1.1
  | 1 => x.2.1.1
  | 2 => x.1.2.1
  | 3 => x.2.2.1
  | 4 => x.1.1.2
  | 5 => x.2.1.2
  | 6 => x.1.2.2
  | 7 => x.2.2.2

def cyc16Zero : Cyc16 := (cyc8Zero, cyc8Zero)
def cyc16One : Cyc16 := (cyc8One, cyc8Zero)
def cyc16Zeta : Cyc16 := (cyc8Zero, cyc8One)
def cyc16Zeta8 : Cyc16 := (cyc8Zeta, cyc8Zero)
def cyc16I : Cyc16 := ((gI, gZero), cyc8Zero)
def cyc16Sqrt2 : Cyc16 := cyc16Of8 0 0 1 0 0 0 (-1) 0
def cyc16SqrtNeg2 : Cyc16 := cyc16Of8 0 0 1 0 0 0 1 0
def cyc16Eta : Cyc16 := cyc16Of8 0 1 0 0 0 0 0 (-1)
def cyc16Pi : Cyc16 := cyc16Of8 1 (-1) 0 0 0 0 0 0
def cyc16U2 : Cyc16 := cyc16Of8 1 0 1 0 0 0 (-1) 0
def cyc16UCyc : Cyc16 := cyc16Of8 0 1 1 1 1 1 1 1
def cyc16URam : Cyc16 := cyc16Of8 0 (-356) (-658) (-860) (-931) (-860) (-658) (-356)
def cyc16PiCof : Cyc16 := cyc16Of8 1 1 1 1 1 1 1 1

def cyc16Add (x y : Cyc16) : Cyc16 := (cyc8Add x.1 y.1, cyc8Add x.2 y.2)
def cyc16Neg (x : Cyc16) : Cyc16 := (cyc8Neg x.1, cyc8Neg x.2)
def cyc16Sub (x y : Cyc16) : Cyc16 := (cyc8Sub x.1 y.1, cyc8Sub x.2 y.2)
def cyc16Scale (k : ℤ) (x : Cyc16) : Cyc16 := (cyc8Scale k x.1, cyc8Scale k x.2)

/-- Multiplication in `ℤ[ζ_{16}]` via the tower `ℤ[ζ_8] ⊕ ℤ[ζ_8]·ζ_{16}` (`ζ_{16}^2 = ζ_8`). -/
def cyc16Mul (x y : Cyc16) : Cyc16 :=
  (cyc8Add (cyc8Mul x.1 y.1) (cyc8Mul cyc8Zeta (cyc8Mul x.2 y.2)),
   cyc8Add (cyc8Mul x.1 y.2) (cyc8Mul x.2 y.1))

def cyc16Pow (x : Cyc16) : ℕ → Cyc16
  | 0 => cyc16One
  | k + 1 => cyc16Mul (cyc16Pow x k) x

/-- Relative norm `ℤ[ζ_{16}] → ℤ[ζ_8]`: `(u + v ζ_{16})(u - v ζ_{16}) = u^2 - ζ_8 v^2`. -/
def cyc16Rel (x : Cyc16) : Cyc8 :=
  cyc8Sub (cyc8Mul x.1 x.1) (cyc8Mul cyc8Zeta (cyc8Mul x.2 x.2))

/-- Exact octic field norm `N_8(u + v ζ_{16}) = N_4(u^2 - ζ_8 v^2) ≥ 0`. -/
def cyc16Norm (x : Cyc16) : ℤ := cyc8Norm (cyc16Rel x)

/-- Orthonormal positive-definite trace quadratic form `cyc16A x = ∑_{k=0}^7 (coord_k x)^2`. -/
def cyc16A (x : Cyc16) : ℤ :=
  (cyc16Coord x 0) ^ 2 + (cyc16Coord x 1) ^ 2 + (cyc16Coord x 2) ^ 2 + (cyc16Coord x 3) ^ 2 +
  (cyc16Coord x 4) ^ 2 + (cyc16Coord x 5) ^ 2 + (cyc16Coord x 6) ^ 2 + (cyc16Coord x 7) ^ 2

def cyc16CoordSum (x : Cyc16) : ℤ :=
  x.1.1.1 + x.1.1.2 + x.1.2.1 + x.1.2.2 + x.2.1.1 + x.2.1.2 + x.2.2.1 + x.2.2.2

theorem cyc16Add_comm (x y : Cyc16) : cyc16Add x y = cyc16Add y x := by
  dsimp [cyc16Add]; ext1 <;> apply cyc8Add_comm

theorem cyc16Add_assoc (x y z : Cyc16) : cyc16Add (cyc16Add x y) z = cyc16Add x (cyc16Add y z) := by
  dsimp [cyc16Add]; ext1 <;> apply cyc8Add_assoc

theorem cyc16Mul_comm (x y : Cyc16) : cyc16Mul x y = cyc16Mul y x := by
  rcases x with ⟨u1, v1⟩; rcases y with ⟨u2, v2⟩
  dsimp [cyc16Mul]; rw [Prod.mk.injEq]
  exact ⟨by rw [cyc8Mul_comm u1 u2, cyc8Mul_comm v1 v2],
    by rw [cyc8Add_comm, cyc8Mul_comm u1 v2, cyc8Mul_comm v1 u2]⟩

theorem cyc16Mul_assoc (x y z : Cyc16) : cyc16Mul (cyc16Mul x y) z = cyc16Mul x (cyc16Mul y z) := by
  rcases x with ⟨u1, v1⟩; rcases y with ⟨u2, v2⟩; rcases z with ⟨u3, v3⟩
  dsimp [cyc16Mul]
  ext1
  · simp only [cyc8Add_mul, cyc8Mul_add, cyc8Mul_assoc]
    rw [cyc8Mul_left_comm u1 cyc8Zeta, cyc8Add_assoc, cyc8Add_assoc]
    congr 1
    rw [cyc8Add_left_comm (cyc8Mul cyc8Zeta (cyc8Mul v1 (cyc8Mul v2 u3)))]
    congr 1
    rw [cyc8Add_comm]
  · simp only [cyc8Add_mul, cyc8Mul_add, cyc8Mul_assoc]
    rw [cyc8Mul_left_comm v1 cyc8Zeta, cyc8Add_assoc, cyc8Add_assoc]
    congr 1
    rw [cyc8Add_left_comm (cyc8Mul cyc8Zeta (cyc8Mul v1 (cyc8Mul v2 v3)))]
    congr 1
    rw [cyc8Add_comm]

theorem cyc16Mul_one_left (x : Cyc16) : cyc16Mul cyc16One x = x := by
  rcases x with ⟨u, v⟩
  dsimp [cyc16Mul, cyc16One]
  simp only [cyc8Mul_one_left, cyc8Mul_zero_left, cyc8Mul_zero_right, cyc8Add_zero_right]

theorem cyc16Mul_one_right (x : Cyc16) : cyc16Mul x cyc16One = x := by
  rw [cyc16Mul_comm, cyc16Mul_one_left]

theorem cyc16Mul_add (x y z : Cyc16) :
    cyc16Mul x (cyc16Add y z) = cyc16Add (cyc16Mul x y) (cyc16Mul x z) := by
  rcases x with ⟨u1, v1⟩; rcases y with ⟨u2, v2⟩; rcases z with ⟨u3, v3⟩
  dsimp [cyc16Mul, cyc16Add]
  ext1
  · simp only [cyc8Mul_add]
    rw [cyc8Add_assoc, cyc8Add_assoc]
    congr 1
    rw [← cyc8Add_assoc, cyc8Add_comm (cyc8Mul u1 u3), cyc8Add_assoc]
  · simp only [cyc8Mul_add]
    rw [cyc8Add_assoc, cyc8Add_assoc]
    congr 1
    rw [← cyc8Add_assoc, cyc8Add_comm (cyc8Mul u1 v3), cyc8Add_assoc]

theorem cyc16Add_mul (x y z : Cyc16) :
    cyc16Mul (cyc16Add x y) z = cyc16Add (cyc16Mul x z) (cyc16Mul y z) := by
  rw [cyc16Mul_comm, cyc16Mul_add, cyc16Mul_comm z x, cyc16Mul_comm z y]

theorem cyc16Mul_scale_left (k : ℤ) (x y : Cyc16) :
    cyc16Mul (cyc16Scale k x) y = cyc16Scale k (cyc16Mul x y) := by
  rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
  rcases y with ⟨⟨⟨b0, b4⟩, ⟨b2, b6⟩⟩, ⟨⟨b1, b5⟩, ⟨b3, b7⟩⟩⟩
  dsimp [cyc16Mul, cyc16Scale, cyc8Mul, cyc8Scale, cyc8Zeta, cyc8Add, gMul, gScale, gAdd, gI, gZero]
  ext <;> dsimp only <;> ring

theorem cyc16Pow_add (x : Cyc16) (m n : ℕ) :
    cyc16Pow x (m + n) = cyc16Mul (cyc16Pow x m) (cyc16Pow x n) := by
  induction n with
  | zero => rw [Nat.add_zero, cyc16Pow, cyc16Mul_one_right]
  | succ n ih => rw [← Nat.add_assoc, cyc16Pow, cyc16Pow, ih, cyc16Mul_assoc]

theorem cyc16Rel_mul (x y : Cyc16) :
    cyc16Rel (cyc16Mul x y) = cyc8Mul (cyc16Rel x) (cyc16Rel y) := by
  rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
  rcases y with ⟨⟨⟨b0, b4⟩, ⟨b2, b6⟩⟩, ⟨⟨b1, b5⟩, ⟨b3, b7⟩⟩⟩
  dsimp [cyc16Rel, cyc16Mul, cyc8Sub, cyc8Neg, cyc8Add, cyc8Mul, cyc8Zeta, gSub, gNeg, gAdd, gMul, gI, gZero]
  ext <;> dsimp only <;> ring

theorem cyc16Norm_nonneg (x : Cyc16) : 0 ≤ cyc16Norm x := cyc8Norm_nonneg (cyc16Rel x)

theorem cyc16Norm_mul (x y : Cyc16) :
    cyc16Norm (cyc16Mul x y) = cyc16Norm x * cyc16Norm y := by
  dsimp [cyc16Norm]; rw [cyc16Rel_mul, cyc8Norm_mul]

theorem cyc16Norm_pow (x : Cyc16) (k : ℕ) : cyc16Norm (cyc16Pow x k) = (cyc16Norm x) ^ k := by
  induction k with
  | zero => simp [cyc16Pow]; decide
  | succ k ih => rw [cyc16Pow, cyc16Norm_mul, ih, pow_succ]

theorem cyc16_minimal_polynomial_and_subrings :
    cyc16Add (cyc16Pow cyc16Zeta 8) cyc16One = cyc16Zero ∧
    cyc16Mul cyc16I cyc16I = cyc16Neg cyc16One ∧
    cyc16Mul cyc16Sqrt2 cyc16Sqrt2 = cyc16Scale 2 cyc16One ∧
    cyc16Mul cyc16SqrtNeg2 cyc16SqrtNeg2 = cyc16Scale (-2) cyc16One ∧
    cyc16Add (cyc16Sub (cyc16Pow cyc16Eta 4) (cyc16Scale 4 (cyc16Pow cyc16Eta 2)))
      (cyc16Scale 2 cyc16One) = cyc16Zero := by
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Explicit Galois action `σ_k : ζ_{16} ↦ ζ_{16}^k` on `ℤ[ζ_{16}]`. -/
def cyc16Sigma (k : ℕ) (x : Cyc16) : Cyc16 :=
  cyc16Add (cyc16Scale (cyc16Coord x 0) (cyc16Pow cyc16Zeta (0 * k)))
    (cyc16Add (cyc16Scale (cyc16Coord x 1) (cyc16Pow cyc16Zeta (1 * k)))
      (cyc16Add (cyc16Scale (cyc16Coord x 2) (cyc16Pow cyc16Zeta (2 * k)))
        (cyc16Add (cyc16Scale (cyc16Coord x 3) (cyc16Pow cyc16Zeta (3 * k)))
          (cyc16Add (cyc16Scale (cyc16Coord x 4) (cyc16Pow cyc16Zeta (4 * k)))
            (cyc16Add (cyc16Scale (cyc16Coord x 5) (cyc16Pow cyc16Zeta (5 * k)))
              (cyc16Add (cyc16Scale (cyc16Coord x 6) (cyc16Pow cyc16Zeta (6 * k)))
                (cyc16Scale (cyc16Coord x 7) (cyc16Pow cyc16Zeta (7 * k)))))))))

private theorem cyc16Sigma_3_eq (x : Cyc16) :
    cyc16Sigma 3 x = cyc16Of8 x.1.1.1 (-x.2.2.1) x.1.2.2 x.2.1.1
      (-x.1.1.2) x.2.2.2 x.1.2.1 (-x.2.1.2) := by
  rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
  dsimp [cyc16Sigma, cyc16Coord, cyc16Of8, cyc16Add, cyc16Scale, cyc16Pow, cyc16Mul,
    cyc16Zeta, cyc16One, cyc8Mul, cyc8Add, cyc8Scale, cyc8Zeta, cyc8One, cyc8Zero,
    gMul, gAdd, gScale, gI, gOne, gZero]
  ext <;> dsimp only <;> ring

private theorem cyc16Sigma_15_eq (x : Cyc16) :
    cyc16Sigma 15 x = cyc16Of8 x.1.1.1 (-x.2.2.2) (-x.1.2.2) (-x.2.1.2)
      (-x.1.1.2) (-x.2.2.1) (-x.1.2.1) (-x.2.1.1) := by
  rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
  dsimp [cyc16Sigma, cyc16Coord, cyc16Of8, cyc16Add, cyc16Scale, cyc16Pow, cyc16Mul,
    cyc16Zeta, cyc16One, cyc8Mul, cyc8Add, cyc8Scale, cyc8Zeta, cyc8One, cyc8Zero,
    gMul, gAdd, gScale, gI, gOne, gZero]
  ext <;> dsimp only <;> ring

theorem cyc16Sigma_mul_odd (k : ℕ) (hk : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 15) (x y : Cyc16) :
    cyc16Sigma k (cyc16Mul x y) = cyc16Mul (cyc16Sigma k x) (cyc16Sigma k y) := by
  rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
  rcases y with ⟨⟨⟨b0, b4⟩, ⟨b2, b6⟩⟩, ⟨⟨b1, b5⟩, ⟨b3, b7⟩⟩⟩
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    (dsimp [cyc16Sigma, cyc16Coord, cyc16Mul, cyc16Add, cyc16Scale, cyc16Pow, cyc16Zeta, cyc16One,
      cyc8Mul, cyc8Add, cyc8Scale, cyc8Zeta, cyc8One, cyc8Zero, gMul, gAdd, gScale, gI, gOne, gZero]
     ext <;> dsimp only <;> ring)

theorem cyc16_galois_klein_tower_structure :
    (∀ x : Cyc16, (cyc16Sigma 3)^[4] x = x) ∧
    (∀ x : Cyc16, (cyc16Sigma 15)^[2] x = x) ∧
    (∀ x : Cyc16, cyc16Sigma 3 (cyc16Sigma 15 x) = cyc16Sigma 15 (cyc16Sigma 3 x)) ∧
    cyc16Sigma 3 cyc16SqrtNeg2 = cyc16SqrtNeg2 ∧
    cyc16Sigma 5 cyc16I = cyc16I ∧
    cyc16Sigma 7 cyc16Sqrt2 = cyc16Sqrt2 ∧
    cyc16Sigma 9 cyc16Zeta8 = cyc16Zeta8 ∧
    cyc16Sigma 15 cyc16Eta = cyc16Eta := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide, by decide, ?_⟩
  · intro x
    simp only [Nat.iterate, cyc16Sigma_3_eq]
    rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
    dsimp [cyc16Of8]; ext <;> dsimp only <;> ring
  · intro x
    simp only [Nat.iterate, cyc16Sigma_15_eq]
    rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
    dsimp [cyc16Of8]; ext <;> dsimp only <;> ring
  · intro x
    rw [cyc16Sigma_15_eq, cyc16Sigma_3_eq, cyc16Sigma_3_eq, cyc16Sigma_15_eq]
    rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
    dsimp [cyc16Of8]
  · rw [cyc16Sigma_3_eq]; decide
  · rw [cyc16Sigma_15_eq]; decide

theorem cyc16A_nonneg (x : Cyc16) : 0 ≤ cyc16A x := by
  dsimp [cyc16A]
  nlinarith [sq_nonneg (cyc16Coord x 0), sq_nonneg (cyc16Coord x 1),
    sq_nonneg (cyc16Coord x 2), sq_nonneg (cyc16Coord x 3),
    sq_nonneg (cyc16Coord x 4), sq_nonneg (cyc16Coord x 5),
    sq_nonneg (cyc16Coord x 6), sq_nonneg (cyc16Coord x 7)]

theorem cyc16A_eq_zero_iff (x : Cyc16) : cyc16A x = 0 ↔ x = cyc16Zero := by
  constructor
  · intro h
    dsimp [cyc16A] at h
    have h0 : cyc16Coord x 0 = 0 := by
      nlinarith [sq_nonneg (cyc16Coord x 1), sq_nonneg (cyc16Coord x 2), sq_nonneg (cyc16Coord x 3),
        sq_nonneg (cyc16Coord x 4), sq_nonneg (cyc16Coord x 5), sq_nonneg (cyc16Coord x 6), sq_nonneg (cyc16Coord x 7)]
    have h1 : cyc16Coord x 1 = 0 := by
      nlinarith [sq_nonneg (cyc16Coord x 0), sq_nonneg (cyc16Coord x 2), sq_nonneg (cyc16Coord x 3),
        sq_nonneg (cyc16Coord x 4), sq_nonneg (cyc16Coord x 5), sq_nonneg (cyc16Coord x 6), sq_nonneg (cyc16Coord x 7)]
    have h2 : cyc16Coord x 2 = 0 := by
      nlinarith [sq_nonneg (cyc16Coord x 0), sq_nonneg (cyc16Coord x 1), sq_nonneg (cyc16Coord x 3),
        sq_nonneg (cyc16Coord x 4), sq_nonneg (cyc16Coord x 5), sq_nonneg (cyc16Coord x 6), sq_nonneg (cyc16Coord x 7)]
    have h3 : cyc16Coord x 3 = 0 := by
      nlinarith [sq_nonneg (cyc16Coord x 0), sq_nonneg (cyc16Coord x 1), sq_nonneg (cyc16Coord x 2),
        sq_nonneg (cyc16Coord x 4), sq_nonneg (cyc16Coord x 5), sq_nonneg (cyc16Coord x 6), sq_nonneg (cyc16Coord x 7)]
    have h4 : cyc16Coord x 4 = 0 := by
      nlinarith [sq_nonneg (cyc16Coord x 0), sq_nonneg (cyc16Coord x 1), sq_nonneg (cyc16Coord x 2),
        sq_nonneg (cyc16Coord x 3), sq_nonneg (cyc16Coord x 5), sq_nonneg (cyc16Coord x 6), sq_nonneg (cyc16Coord x 7)]
    have h5 : cyc16Coord x 5 = 0 := by
      nlinarith [sq_nonneg (cyc16Coord x 0), sq_nonneg (cyc16Coord x 1), sq_nonneg (cyc16Coord x 2),
        sq_nonneg (cyc16Coord x 3), sq_nonneg (cyc16Coord x 4), sq_nonneg (cyc16Coord x 6), sq_nonneg (cyc16Coord x 7)]
    have h6 : cyc16Coord x 6 = 0 := by
      nlinarith [sq_nonneg (cyc16Coord x 0), sq_nonneg (cyc16Coord x 1), sq_nonneg (cyc16Coord x 2),
        sq_nonneg (cyc16Coord x 3), sq_nonneg (cyc16Coord x 4), sq_nonneg (cyc16Coord x 5), sq_nonneg (cyc16Coord x 7)]
    have h7 : cyc16Coord x 7 = 0 := by
      nlinarith [sq_nonneg (cyc16Coord x 0), sq_nonneg (cyc16Coord x 1), sq_nonneg (cyc16Coord x 2),
        sq_nonneg (cyc16Coord x 3), sq_nonneg (cyc16Coord x 4), sq_nonneg (cyc16Coord x 5), sq_nonneg (cyc16Coord x 6)]
    rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
    dsimp [cyc16Coord] at h0 h1 h2 h3 h4 h5 h6 h7
    subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; rfl
  · rintro rfl; rfl

theorem cyc16A_zeta_isometry (x : Cyc16) : cyc16A (cyc16Mul cyc16Zeta x) = cyc16A x := by
  rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
  dsimp [cyc16A, cyc16Coord, cyc16Mul, cyc16Zeta, cyc8Mul, cyc8Add, cyc8Zeta, cyc8One, cyc8Zero,
    gMul, gAdd, gI, gOne, gZero]
  ring

theorem cyc16A_neg (x : Cyc16) : cyc16A (cyc16Neg x) = cyc16A x := by
  rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
  dsimp [cyc16A, cyc16Coord, cyc16Neg, cyc8Neg, gNeg]
  ring

theorem cyc16A_scale (k : ℤ) (x : Cyc16) : cyc16A (cyc16Scale k x) = k * k * cyc16A x := by
  rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
  dsimp [cyc16A, cyc16Coord, cyc16Scale, cyc8Scale, gScale]
  ring

/-- Division by `π_{16} = 1 - ζ_{16}`: `(x * (1 + ζ + ... + ζ^7)) / 2`. -/
def cyc16DivPi (x : Cyc16) : Cyc16 :=
  let p := cyc16Mul x cyc16PiCof
  (((p.1.1.1 / 2, p.1.1.2 / 2), (p.1.2.1 / 2, p.1.2.2 / 2)),
   ((p.2.1.1 / 2, p.2.1.2 / 2), (p.2.2.1 / 2, p.2.2.2 / 2)))

def cyc16Div2 (x : Cyc16) : Cyc16 :=
  (((x.1.1.1 / 2, x.1.1.2 / 2), (x.1.2.1 / 2, x.1.2.2 / 2)),
   ((x.2.1.1 / 2, x.2.1.2 / 2), (x.2.2.1 / 2, x.2.2.2 / 2)))

theorem cyc16Pi_mul_divPi {x : Cyc16} (hx : cyc16CoordSum x % 2 = 0) :
    cyc16Mul cyc16Pi (cyc16DivPi x) = x := by
  rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
  dsimp [cyc16CoordSum, cyc16Coord] at hx
  dsimp [cyc16DivPi, cyc16Pi, cyc16Of8, cyc16PiCof, cyc16Mul, cyc8Mul, cyc8Add, cyc8Zeta,
    gMul, gAdd, gI, gOne, gZero]
  ext <;> dsimp only <;> omega

theorem cyc16Pi_dvd_iff (x : Cyc16) :
    cyc16CoordSum x % 2 = 0 ↔ ∃ q : Cyc16, cyc16Mul cyc16Pi q = x := by
  constructor
  · intro hx; exact ⟨cyc16DivPi x, cyc16Pi_mul_divPi hx⟩
  · rintro ⟨⟨⟨⟨q0, q4⟩, ⟨q2, q6⟩⟩, ⟨⟨q1, q5⟩, ⟨q3, q7⟩⟩⟩, rfl⟩
    dsimp [cyc16CoordSum, cyc16Coord, cyc16Mul, cyc16Pi, cyc16Of8, cyc8Mul, cyc8Add, cyc8Zeta,
      gMul, gAdd, gI, gOne, gZero]
    omega

private theorem cyc8Sum_mul_mod2 (w z : Cyc8) :
    cyc8Sum (cyc8Mul w z) % 2 = (cyc8Sum w * cyc8Sum z) % 2 := by
  rcases w with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩; rcases z with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  have hid : cyc8Sum (cyc8Mul ((a0, a1), (a2, a3)) ((b0, b1), (b2, b3))) -
      cyc8Sum ((a0, a1), (a2, a3)) * cyc8Sum ((b0, b1), (b2, b3)) =
      2 * (-(a1 * b1 + a1 * b3 + a3 * b1 + a2 * b3 + a3 * b2 + a3 * b3)) := by
    dsimp [cyc8Sum, cyc8Mul, gMul, gAdd, gI]; ring
  omega

private theorem cyc16Norm_mod2_eq_sum (x : Cyc16) :
    cyc16Norm x % 2 = cyc16CoordSum x % 2 := by
  rcases x with ⟨u, v⟩
  have hsq_mod : ∀ t : ℤ, (t * t) % 2 = t % 2 := by
    intro t
    have hm : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases hm with h0 | h1
    · obtain ⟨q, rfl⟩ : ∃ q, t = 2 * q := ⟨t / 2, by omega⟩
      rw [show (2 * q) * (2 * q) = 2 * (2 * q * q) by ring]; omega
    · obtain ⟨q, rfl⟩ : ∃ q, t = 2 * q + 1 := ⟨t / 2, by omega⟩
      rw [show (2 * q + 1) * (2 * q + 1) = 2 * (2 * q * q + 2 * q) + 1 by ring]; omega
  have hg : ∀ p : GaussInt, gNorm p % 2 = (p.1 + p.2) % 2 := by
    rintro ⟨a, b⟩; dsimp [gNorm]
    have ha := hsq_mod a; have hv := hsq_mod b; omega
  have hc8 : ∀ w : Cyc8, cyc8Norm w % 2 = cyc8Sum w % 2 := by
    rintro ⟨⟨p0, p1⟩, ⟨q0, q1⟩⟩
    dsimp [cyc8Norm]; rw [hg]
    dsimp [cyc8Rel, cyc8Sum, gSub, gNeg, gAdd, gMul, gI]
    have hm : ((p0 * p0 - p1 * p1 + (q0 * q1 + q1 * q0)) +
        (p0 * p1 + p1 * p0 - (q0 * q0 - q1 * q1))) - (p0 * p0 + p1 * p1 + q0 * q0 + q1 * q1) =
        2 * (p0 * p1 + q0 * q1 - p1 * p1 - q0 * q0) := by ring
    have h0 := hsq_mod p0; have h1 := hsq_mod p1; have h2 := hsq_mod q0; have h3 := hsq_mod q1
    omega
  dsimp [cyc16Norm]; rw [hc8]
  dsimp [cyc16Rel]
  have hsub : ∀ a b : Cyc8, cyc8Sum (cyc8Sub a b) = cyc8Sum a - cyc8Sum b := by
    rintro ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩ ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩; dsimp [cyc8Sum, cyc8Sub, gSub, gAdd, gNeg]; ring
  rw [hsub]
  have hmod_sub : (cyc8Sum (cyc8Mul u u) - cyc8Sum (cyc8Mul cyc8Zeta (cyc8Mul v v))) % 2 =
      ((cyc8Sum (cyc8Mul u u) % 2) - (cyc8Sum (cyc8Mul cyc8Zeta (cyc8Mul v v)) % 2)) % 2 := by
    omega
  rw [hmod_sub, cyc8Sum_mul_mod2 u u, cyc8Sum_mul_mod2 cyc8Zeta (cyc8Mul v v),
    show cyc8Sum cyc8Zeta = 1 by decide, one_mul]
  rw [cyc8Sum_mul_mod2 v v]
  have hu2 := hsq_mod (cyc8Sum u); have hv2 := hsq_mod (cyc8Sum v)
  have hcs : cyc16CoordSum (u, v) = cyc8Sum u + cyc8Sum v := by
    rcases u with ⟨⟨u0, u4⟩, ⟨u2, u6⟩⟩; rcases v with ⟨⟨v1, v5⟩, ⟨v3, v7⟩⟩
    dsimp [cyc16CoordSum, cyc8Sum]; ring
  rw [hcs]; omega

theorem cyc16Norm_eq_zero_iff (x : Cyc16) : cyc16Norm x = 0 ↔ x = cyc16Zero := by
  constructor
  · have hdesc : ∀ (n : ℕ) (z : Cyc16), (cyc16A z).natAbs = n → cyc16Norm z = 0 → z = cyc16Zero := by
      intro n; induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro z hn hnorm
        by_cases hz0 : z = cyc16Zero
        · exact hz0
        · have hstep : ∀ w : Cyc16, cyc16Norm w = 0 →
              ∃ w' : Cyc16, w = cyc16Mul cyc16Pi w' ∧ cyc16Norm w' = 0 := by
            intro w hw
            have hsum : cyc16CoordSum w % 2 = 0 := by rw [← cyc16Norm_mod2_eq_sum, hw]; rfl
            refine ⟨cyc16DivPi w, (cyc16Pi_mul_divPi hsum).symm, ?_⟩
            have hmul := congrArg cyc16Norm (cyc16Pi_mul_divPi hsum)
            rw [cyc16Norm_mul, show cyc16Norm cyc16Pi = 2 by decide, hw] at hmul
            nlinarith
          rcases hstep z hnorm with ⟨z1, rfl, h1⟩
          rcases hstep z1 h1 with ⟨z2, rfl, h2⟩
          rcases hstep z2 h2 with ⟨z3, rfl, h3⟩
          rcases hstep z3 h3 with ⟨z4, rfl, h4⟩
          rcases hstep z4 h4 with ⟨z5, rfl, h5⟩
          rcases hstep z5 h5 with ⟨z6, rfl, h6⟩
          rcases hstep z6 h6 with ⟨z7, rfl, h7⟩
          rcases hstep z7 h7 with ⟨z8, rfl, _⟩
          set w := cyc16Mul cyc16Pi (cyc16Mul cyc16Pi (cyc16Mul cyc16Pi (cyc16Mul cyc16Pi
            (cyc16Mul cyc16Pi (cyc16Mul cyc16Pi (cyc16Mul cyc16Pi (cyc16Mul cyc16Pi z8)))))))
          have heven : ∀ i : Fin 8, cyc16Coord w i % 2 = 0 := by
            have hw_eq : w = cyc16Mul (cyc16Pow cyc16Pi 8) z8 := by
              dsimp [w, cyc16Pow]; simp only [cyc16Mul_assoc]; rw [cyc16Mul_one_left]
            rw [hw_eq]
            have hpi8 : cyc16Pow cyc16Pi 8 = cyc16Of8 0 (-8) 28 (-56) 70 (-56) 28 (-8) := by decide
            rw [hpi8]
            rcases z8 with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
            intro i; fin_cases i <;>
              (dsimp [cyc16Coord, cyc16Mul, cyc16Of8, cyc8Mul, cyc8Add, cyc8Zeta,
                gMul, gAdd, gI, gOne, gZero]; omega)
          have hdiv2 : w = cyc16Scale 2 (cyc16Div2 w) := by
            have h0 := heven 0; have h1 := heven 1; have h2 := heven 2; have h3 := heven 3
            have h4 := heven 4; have h5 := heven 5; have h6 := heven 6; have h7 := heven 7
            rcases w with ⟨⟨⟨b0, b4⟩, ⟨b2, b6⟩⟩, ⟨⟨b1, b5⟩, ⟨b3, b7⟩⟩⟩
            dsimp [cyc16Coord] at h0 h1 h2 h3 h4 h5 h6 h7
            dsimp [cyc16Scale, cyc16Div2, cyc8Scale, gScale]
            ext <;> dsimp only <;> omega
          have hnorm_d2 : cyc16Norm (cyc16Div2 w) = 0 := by
            have h2m : cyc16Scale 2 (cyc16Div2 w) = cyc16Mul (cyc16Scale 2 cyc16One) (cyc16Div2 w) := by
              rw [cyc16Mul_scale_left, cyc16Mul_one_left]
            have hmul := congrArg cyc16Norm hdiv2
            rw [hnorm, h2m, cyc16Norm_mul, show cyc16Norm (cyc16Scale 2 cyc16One) = 256 by decide] at hmul
            nlinarith
          have hA_d2 : 4 * cyc16A (cyc16Div2 w) = cyc16A w := by
            have hs := cyc16A_scale 2 (cyc16Div2 w)
            rw [← hdiv2] at hs; linarith
          have hA_pos : 0 < cyc16A w := by
            have hann := cyc16A_nonneg w
            have hw_nz : w ≠ cyc16Zero := hz0
            have hne : cyc16A w ≠ 0 := fun hz => hw_nz ((cyc16A_eq_zero_iff w).mp hz)
            omega
          change (cyc16A w).natAbs = n at hn
          have hnat : (cyc16A (cyc16Div2 w)).natAbs < n := by omega
          have hdz := ih _ hnat _ rfl hnorm_d2
          rw [hdiv2, hdz]; decide
    intro hx; exact hdesc (cyc16A x).natAbs x rfl hx
  · rintro rfl; decide

theorem cyc16Mul_cancel_left {c a b : Cyc16} (hc : c ≠ cyc16Zero) (h : cyc16Mul c a = cyc16Mul c b) :
    a = b := by
  have hmul_sub : ∀ x y z : Cyc16, cyc16Mul x (cyc16Sub y z) = cyc16Sub (cyc16Mul x y) (cyc16Mul x z) := by
    rintro ⟨⟨⟨c0, c4⟩, ⟨c2, c6⟩⟩, ⟨⟨c1, c5⟩, ⟨c3, c7⟩⟩⟩
    rintro ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
    rintro ⟨⟨⟨b0, b4⟩, ⟨b2, b6⟩⟩, ⟨⟨b1, b5⟩, ⟨b3, b7⟩⟩⟩
    dsimp [cyc16Mul, cyc16Sub, cyc8Mul, cyc8Sub, cyc8Add, cyc8Neg, cyc8Zeta,
      gMul, gSub, gAdd, gNeg, gI, gZero]
    ext <;> dsimp only <;> ring
  have hsub_self : ∀ z : Cyc16, cyc16Sub z z = cyc16Zero := by
    rintro ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
    dsimp [cyc16Sub, cyc8Sub, cyc8Add, cyc8Neg, gSub, gAdd, gNeg, cyc16Zero, cyc8Zero, gZero]
    ext <;> dsimp only <;> ring
  have hsub : cyc16Mul c (cyc16Sub a b) = cyc16Zero := by
    rw [hmul_sub, h, hsub_self]
  have hnm : cyc16Norm c * cyc16Norm (cyc16Sub a b) = 0 := by rw [← cyc16Norm_mul, hsub]; rfl
  have hc_pos : 0 < cyc16Norm c := by
    have hn := cyc16Norm_nonneg c
    have hne : cyc16Norm c ≠ 0 := fun hz => hc ((cyc16Norm_eq_zero_iff c).mp hz)
    omega
  have hab_norm : cyc16Norm (cyc16Sub a b) = 0 := by
    nlinarith only [hc_pos, hnm, cyc16Norm_nonneg (cyc16Sub a b)]
  have hab0 := (cyc16Norm_eq_zero_iff (cyc16Sub a b)).mp hab_norm
  have hadd_sub : a = cyc16Add (cyc16Sub a b) b := by
    rcases a with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
    rcases b with ⟨⟨⟨b0, b4⟩, ⟨b2, b6⟩⟩, ⟨⟨b1, b5⟩, ⟨b3, b7⟩⟩⟩
    dsimp [cyc16Add, cyc16Sub, cyc8Add, cyc8Sub, cyc8Neg, gAdd, gSub, gNeg]
    ext <;> dsimp only <;> ring
  have hzero_add : cyc16Add cyc16Zero b = b := by
    rcases b with ⟨⟨⟨b0, b4⟩, ⟨b2, b6⟩⟩, ⟨⟨b1, b5⟩, ⟨b3, b7⟩⟩⟩
    dsimp [cyc16Add, cyc8Add, gAdd, cyc16Zero, cyc8Zero, gZero]
    ext <;> dsimp only <;> ring
  rw [hadd_sub, hab0, hzero_add]

theorem cyc16_ramification_and_units :
    cyc16Norm cyc16Pi = 2 ∧
    cyc16Norm cyc16URam = 1 ∧
    cyc16Mul cyc16URam (cyc16Pow cyc16Pi 8) = cyc16Scale 2 cyc16One ∧
    cyc16Norm cyc16U2 = 1 ∧
    cyc16Norm cyc16UCyc = 1 ∧
    cyc16Mul cyc16Pi cyc16UCyc = cyc16Add cyc16One cyc16Zeta ∧
    (∀ k : ℕ, k < 16 → cyc16Norm (cyc16Pow cyc16Zeta k) = 1 ∧
      cyc16A (cyc16Pow cyc16Zeta k) = 1 ∧
      cyc16Pow (cyc16Pow cyc16Zeta k) 16 = cyc16One) ∧
    (∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, (B : ℤ) < cyc16A (cyc16Pow cyc16U2 n)) := by
  have hu2_form : ∀ n : ℕ, ∃ a b : ℤ,
      cyc16Pow cyc16U2 n = cyc16Add (cyc16Scale a cyc16One) (cyc16Scale b cyc16Sqrt2) ∧
      (n : ℤ) ≤ b ∧ 1 ≤ a := by
    intro n; induction n with
    | zero => exact ⟨1, 0, by decide, by decide, by decide⟩
    | succ n ih =>
      rcases ih with ⟨a, b, heq, hb, ha⟩
      refine ⟨a + 2 * b, a + b, ?_, by omega, by omega⟩
      rw [cyc16Pow, heq, cyc16Add_mul, cyc16Mul_scale_left, cyc16Mul_scale_left]
      have h1 : cyc16Mul cyc16One cyc16U2 = cyc16Add cyc16One cyc16Sqrt2 := by decide
      have h2 : cyc16Mul cyc16Sqrt2 cyc16U2 = cyc16Add (cyc16Scale 2 cyc16One) cyc16Sqrt2 := by decide
      rw [h1, h2]
      dsimp [cyc16Add, cyc16Scale, cyc8Add, cyc8Scale, gAdd, gScale, cyc16One, cyc16Sqrt2,
        cyc16Of8, cyc8One, gOne, gZero]
      ext <;> dsimp only <;> ring
  have hpow_mul : ∀ (x : Cyc16) (a b : ℕ), cyc16Pow (cyc16Pow x a) b = cyc16Pow x (a * b) := by
    intro x a b; induction b with
    | zero => simp [cyc16Pow]
    | succ b ih => rw [cyc16Pow, ih, ← cyc16Pow_add, Nat.mul_succ]
  have hz16 : cyc16Pow cyc16Zeta 16 = cyc16One := by decide
  have hone_pow : ∀ n : ℕ, cyc16Pow cyc16One n = cyc16One := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [cyc16Pow, ih, cyc16Mul_one_left]
  have hall16_A : ∀ k : Fin 16, cyc16A (cyc16Pow cyc16Zeta k.1) = 1 := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro k hk
    refine ⟨?_, hall16_A ⟨k, hk⟩, ?_⟩
    · rw [cyc16Norm_pow, show cyc16Norm cyc16Zeta = 1 by decide, one_pow]
    · rw [hpow_mul, Nat.mul_comm, ← hpow_mul, hz16, hone_pow]
  · intro B
    refine ⟨B + 1, fun n hn => ?_⟩
    rcases hu2_form n with ⟨a, b, heq, hb, _⟩
    have hA : cyc16A (cyc16Pow cyc16U2 n) = a * a + 2 * b * b := by
      rw [heq]
      dsimp [cyc16A, cyc16Coord, cyc16Add, cyc16Scale, cyc8Add, cyc8Scale, gAdd, gScale,
        cyc16One, cyc16Sqrt2, cyc16Of8, cyc8One, cyc8Zero, gOne, gZero]
      ring
    rw [hA]
    have hbn : (B : ℤ) + 1 ≤ b := by omega
    have hb2 : b ≤ b * b := by nlinarith
    nlinarith only [hbn, hb2, sq_nonneg a]

/-- Tower complex embedding `ℤ[i] → ℂ`. -/
noncomputable def cpEmbG (x : GaussInt) : ℝ × ℝ := ((x.1 : ℝ), (x.2 : ℝ))

/-- Tower complex embedding `ℤ[ζ_8] → ℂ` via `ζ_8 ↦ e^{iπ/4}`. -/
noncomputable def cpEmb8 (x : Cyc8) : ℝ × ℝ :=
  cpAdd (cpEmbG x.1) (cpMul (Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)) (cpEmbG x.2))

/-- Tower complex embedding `ℤ[ζ_{16}] → ℂ` via `ζ_{16} ↦ e^{iπ/8}`. -/
noncomputable def cpEmb16 (x : Cyc16) : ℝ × ℝ :=
  cpAdd (cpEmb8 x.1) (cpMul (Real.cos (Real.pi / 8), Real.sin (Real.pi / 8)) (cpEmb8 x.2))

theorem cpEmb16_add (x y : Cyc16) :
    cpEmb16 (cyc16Add x y) = cpAdd (cpEmb16 x) (cpEmb16 y) := by
  rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
  rcases y with ⟨⟨⟨b0, b4⟩, ⟨b2, b6⟩⟩, ⟨⟨b1, b5⟩, ⟨b3, b7⟩⟩⟩
  dsimp [cpEmb16, cpEmb8, cpEmbG, cyc16Add, cyc8Add, gAdd, cpAdd, cpMul]
  push_cast
  ext <;> dsimp only <;> ring

theorem cpEmb16_mul (x y : Cyc16) :
    cpEmb16 (cyc16Mul x y) = cpMul (cpEmb16 x) (cpEmb16 y) := by
  have hz4 : cpMul (Real.cos (Real.pi / 4), Real.sin (Real.pi / 4))
      (Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)) = (0, 1) := by
    have hp := cpPow_cos_sin (Real.pi / 4) 2
    rw [show ((2 : ℕ) : ℝ) * (Real.pi / 4) = Real.pi / 2 by push_cast; ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two] at hp
    simpa [cpPow, cpOne, cpMul] using hp
  have hz8 : cpMul (Real.cos (Real.pi / 8), Real.sin (Real.pi / 8))
      (Real.cos (Real.pi / 8), Real.sin (Real.pi / 8)) =
      (Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)) := by
    have hp := cpPow_cos_sin (Real.pi / 8) 2
    rw [show ((2 : ℕ) : ℝ) * (Real.pi / 8) = Real.pi / 4 by push_cast; ring] at hp
    simpa [cpPow, cpOne, cpMul] using hp
  have hz4_re : Real.cos (Real.pi / 4) ^ 2 - Real.sin (Real.pi / 4) ^ 2 = 0 := by
    have h := congrArg Prod.fst hz4; dsimp [cpMul] at h; linarith
  have hz4_im : 2 * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 := by
    have h := congrArg Prod.snd hz4; dsimp [cpMul] at h; linarith
  have hc8_mul : ∀ u v : Cyc8, cpEmb8 (cyc8Mul u v) = cpMul (cpEmb8 u) (cpEmb8 v) := by
    rintro ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩ ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
    dsimp [cpEmb8, cpEmbG, cyc8Mul, gMul, gAdd, gI, cpAdd, cpMul]
    push_cast
    ext <;> dsimp only
    · linear_combination
        -((b2 : ℝ) * a2 - (b3 : ℝ) * a3) * hz4_re + ((b2 : ℝ) * a3 + (b3 : ℝ) * a2) * hz4_im
    · linear_combination
        -((b2 : ℝ) * a3 + (b3 : ℝ) * a2) * hz4_re - ((b2 : ℝ) * a2 - (b3 : ℝ) * a3) * hz4_im
  have hc8_add : ∀ u v : Cyc8, cpEmb8 (cyc8Add u v) = cpAdd (cpEmb8 u) (cpEmb8 v) := by
    rintro ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩ ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
    dsimp [cpEmb8, cpEmbG, cyc8Add, gAdd, cpAdd, cpMul]; push_cast; ext <;> dsimp only <;> ring
  rcases x with ⟨u1, v1⟩; rcases y with ⟨u2, v2⟩
  dsimp [cpEmb16, cyc16Mul]
  rw [hc8_add, hc8_add, hc8_mul, hc8_mul, hc8_mul, hc8_mul, hc8_mul]
  have hc8_z : cpEmb8 cyc8Zeta = (Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)) := by
    dsimp [cpEmb8, cpEmbG, cyc8Zeta, gZero, gOne, cpAdd, cpMul]; ext <;> simp
  rw [hc8_z, ← hz8]
  dsimp [cpAdd, cpMul]
  ext <;> ring

theorem cpNormSq16_le_8A (x : Cyc16) : cpNormSq (cpEmb16 x) ≤ 8 * (cyc16A x : ℝ) := by
  rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
  have hunit : ∀ θ : ℝ, Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq
  have hc4 : cpNormSq (Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)) = 1 := by
    dsimp [cpNormSq]; nlinarith [hunit (Real.pi / 4)]
  have hc8 : cpNormSq (Real.cos (Real.pi / 8), Real.sin (Real.pi / 8)) = 1 := by
    dsimp [cpNormSq]; nlinarith [hunit (Real.pi / 8)]
  have hsum2 : ∀ a b : ℝ × ℝ, cpNormSq (cpAdd a b) ≤ 2 * (cpNormSq a + cpNormSq b) := by
    rintro ⟨u1, u2⟩ ⟨v1, v2⟩; dsimp [cpNormSq, cpAdd]
    nlinarith [sq_nonneg (u1 - v1), sq_nonneg (u2 - v2)]
  dsimp [cpEmb16, cpEmb8, cpEmbG]
  have hu : cpNormSq (cpAdd ((a0 : ℝ), (a4 : ℝ))
      (cpMul (Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)) ((a2 : ℝ), (a6 : ℝ)))) ≤
      2 * ((a0 : ℝ) ^ 2 + (a4 : ℝ) ^ 2 + (a2 : ℝ) ^ 2 + (a6 : ℝ) ^ 2) := by
    calc cpNormSq _ ≤ 2 * (cpNormSq ((a0 : ℝ), (a4 : ℝ)) +
          cpNormSq (cpMul (Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)) ((a2 : ℝ), (a6 : ℝ)))) :=
          hsum2 _ _
      _ = 2 * ((a0 : ℝ) ^ 2 + (a4 : ℝ) ^ 2 + (a2 : ℝ) ^ 2 + (a6 : ℝ) ^ 2) := by
          rw [cpNormSq_mul, hc4, one_mul]; dsimp [cpNormSq]; ring
  have hv : cpNormSq (cpAdd ((a1 : ℝ), (a5 : ℝ))
      (cpMul (Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)) ((a3 : ℝ), (a7 : ℝ)))) ≤
      2 * ((a1 : ℝ) ^ 2 + (a5 : ℝ) ^ 2 + (a3 : ℝ) ^ 2 + (a7 : ℝ) ^ 2) := by
    calc cpNormSq _ ≤ 2 * (cpNormSq ((a1 : ℝ), (a5 : ℝ)) +
          cpNormSq (cpMul (Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)) ((a3 : ℝ), (a7 : ℝ)))) :=
          hsum2 _ _
      _ = 2 * ((a1 : ℝ) ^ 2 + (a5 : ℝ) ^ 2 + (a3 : ℝ) ^ 2 + (a7 : ℝ) ^ 2) := by
          rw [cpNormSq_mul, hc4, one_mul]; dsimp [cpNormSq]; ring
  have h16 : cpNormSq (cpAdd (cpAdd ((a0 : ℝ), (a4 : ℝ))
      (cpMul (Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)) ((a2 : ℝ), (a6 : ℝ))))
      (cpMul (Real.cos (Real.pi / 8), Real.sin (Real.pi / 8))
        (cpAdd ((a1 : ℝ), (a5 : ℝ))
          (cpMul (Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)) ((a3 : ℝ), (a7 : ℝ)))))) ≤
      4 * ((a0 : ℝ) ^ 2 + (a4 : ℝ) ^ 2 + (a2 : ℝ) ^ 2 + (a6 : ℝ) ^ 2 +
        (a1 : ℝ) ^ 2 + (a5 : ℝ) ^ 2 + (a3 : ℝ) ^ 2 + (a7 : ℝ) ^ 2) := by
    have hmul_c8 : cpNormSq (cpMul (Real.cos (Real.pi / 8), Real.sin (Real.pi / 8))
        (cpAdd ((a1 : ℝ), (a5 : ℝ))
          (cpMul (Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)) ((a3 : ℝ), (a7 : ℝ))))) =
        cpNormSq (cpAdd ((a1 : ℝ), (a5 : ℝ))
          (cpMul (Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)) ((a3 : ℝ), (a7 : ℝ)))) := by
      rw [cpNormSq_mul, hc8, one_mul]
    have htri := hsum2 (cpAdd ((a0 : ℝ), (a4 : ℝ))
        (cpMul (Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)) ((a2 : ℝ), (a6 : ℝ))))
      (cpMul (Real.cos (Real.pi / 8), Real.sin (Real.pi / 8))
        (cpAdd ((a1 : ℝ), (a5 : ℝ))
          (cpMul (Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)) ((a3 : ℝ), (a7 : ℝ)))))
    rw [hmul_c8] at htri
    linarith only [htri, hu, hv]
  dsimp [cyc16A, cyc16Coord]; push_cast
  have hnn : 0 ≤ (a0 : ℝ) ^ 2 + (a4 : ℝ) ^ 2 + (a2 : ℝ) ^ 2 + (a6 : ℝ) ^ 2 +
      (a1 : ℝ) ^ 2 + (a5 : ℝ) ^ 2 + (a3 : ℝ) ^ 2 + (a7 : ℝ) ^ 2 := by positivity
  linarith

/-! ### Collatz Dynamics in `ℤ[ζ_{16}]`: `mod π_{16}` (`N = 2`) Contractive Escape vs `mod 2` (`N = 256`) -/

/-- `𝔽_2`-quotient `mod π_{16}` Collatz step in `ℤ[ζ_{16}]`. -/
def cyc16ModPiStep (m x : Cyc16) : Cyc16 :=
  if cyc16CoordSum x % 2 = 0 then cyc16DivPi x
  else cyc16DivPi (cyc16Add (cyc16Mul m x) cyc16One)

theorem cyc16ModPi_pi_lt_quarter :
    0 < cpNormSq (cpEmb16 cyc16Pi) ∧ cpNormSq (cpEmb16 cyc16Pi) < 1 / 4 := by
  have he : cpEmb16 cyc16Pi = (1 - Real.cos (Real.pi / 8), -Real.sin (Real.pi / 8)) := by
    dsimp [cpEmb16, cpEmb8, cpEmbG, cyc16Pi, cyc16Of8, cpAdd, cpMul]
    ext <;> simp
    ring
  rw [he]
  have hnorm : cpNormSq (1 - Real.cos (Real.pi / 8), -Real.sin (Real.pi / 8)) =
      2 - 2 * Real.cos (Real.pi / 8) := by
    have hs := Real.cos_sq_add_sin_sq (Real.pi / 8)
    dsimp [cpNormSq]; linear_combination hs
  rw [hnorm]
  have hcos_lt1 : Real.cos (Real.pi / 8) < 1 := by
    have h0 : (0 : ℝ) < Real.pi / 8 := by linarith [Real.pi_pos]
    have hle : Real.pi / 8 ≤ Real.pi := by linarith [Real.pi_pos]
    calc Real.cos (Real.pi / 8) < Real.cos 0 := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hle h0
      _ = 1 := Real.cos_zero
  exact ⟨by linarith, by linarith [cos_pi8_gt]⟩

private theorem cyc16CoordSum_add (x y : Cyc16) :
    cyc16CoordSum (cyc16Add x y) = cyc16CoordSum x + cyc16CoordSum y := by
  rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
  rcases y with ⟨⟨⟨b0, b4⟩, ⟨b2, b6⟩⟩, ⟨⟨b1, b5⟩, ⟨b3, b7⟩⟩⟩
  dsimp [cyc16CoordSum, cyc16Add, cyc8Add, gAdd]; ring

private theorem cyc16CoordSum_mul_mod2 (x y : Cyc16) :
    cyc16CoordSum (cyc16Mul x y) % 2 = (cyc16CoordSum x * cyc16CoordSum y) % 2 := by
  rcases x with ⟨u, v⟩; rcases y with ⟨w, z⟩
  have hcs : ∀ p q : Cyc8, cyc16CoordSum (p, q) = cyc8Sum p + cyc8Sum q := by
    rintro ⟨⟨p0, p4⟩, ⟨p2, p6⟩⟩ ⟨⟨q1, q5⟩, ⟨q3, q7⟩⟩
    dsimp [cyc16CoordSum, cyc8Sum]; ring
  have h8add : ∀ a b : Cyc8, cyc8Sum (cyc8Add a b) = cyc8Sum a + cyc8Sum b := by
    rintro ⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩ ⟨⟨b0, b4⟩, ⟨b2, b6⟩⟩
    dsimp [cyc8Sum, cyc8Add, gAdd]; ring
  rw [hcs, hcs, hcs]
  dsimp [cyc16Mul]
  rw [h8add, h8add]
  have huw := cyc8Sum_mul_mod2 u w
  have hvz := cyc8Sum_mul_mod2 v z
  have hzvz := cyc8Sum_mul_mod2 cyc8Zeta (cyc8Mul v z)
  have huz := cyc8Sum_mul_mod2 u z
  have hvw := cyc8Sum_mul_mod2 v w
  rw [show cyc8Sum cyc8Zeta = 1 by decide, one_mul] at hzvz
  have hmod4 : (cyc8Sum (cyc8Mul u w) + cyc8Sum (cyc8Mul cyc8Zeta (cyc8Mul v z)) +
      (cyc8Sum (cyc8Mul u z) + cyc8Sum (cyc8Mul v w))) % 2 =
      ((cyc8Sum (cyc8Mul u w) % 2) + (cyc8Sum (cyc8Mul cyc8Zeta (cyc8Mul v z)) % 2) +
      ((cyc8Sum (cyc8Mul u z) % 2) + (cyc8Sum (cyc8Mul v w) % 2))) % 2 := by omega
  rw [hmod4, huw, hzvz, hvz, huz, hvw]
  have hid : (cyc8Sum u + cyc8Sum v) * (cyc8Sum w + cyc8Sum z) =
      cyc8Sum u * cyc8Sum w + cyc8Sum v * cyc8Sum z +
      (cyc8Sum u * cyc8Sum z + cyc8Sum v * cyc8Sum w) := by ring
  rw [hid]
  omega

theorem cyc16ModPi_classification :
    (∀ m : Cyc16, 1 ≤ cpNormSq (cpEmb16 m) → cyc16CoordSum m % 2 = 1 →
      ∀ z₀ : Cyc16, 9 ≤ cpNormSq (cpEmb16 z₀) →
        ∀ k : ℕ, ((16 / 9 : ℝ) ^ k) * 9 ≤ cpNormSq (cpEmb16 ((cyc16ModPiStep m)^[k] z₀)) ∧
          (cyc16ModPiStep m)^[k] z₀ ≠ cyc16Zero) ∧
    (∀ k : ℕ, 1 ≤ k →
      9 ≤ cpNormSq (cpEmb16 ((cyc16ModPiStep cyc16One)^[k] cyc16One)) ∧
        (cyc16ModPiStep cyc16One)^[k] cyc16One ≠ cyc16Zero) ∧
    ((10 : ℤ) ^ 13 < cyc16A ((cyc16ModPiStep cyc16One)^[20] cyc16One)) ∧
    ((10 : ℤ) ^ 13 < cyc16A ((cyc16ModPiStep cyc16Zeta)^[20] cyc16One)) := by
  have hpi_nz : 0 < cpNormSq (cpEmb16 cyc16Pi) := cyc16ModPi_pi_lt_quarter.1
  have hpi_lt : cpNormSq (cpEmb16 cyc16Pi) < 1 / 4 := cyc16ModPi_pi_lt_quarter.2
  have hone : cpEmb16 cyc16One = (1, 0) := by
    dsimp [cpEmb16, cpEmb8, cpEmbG, cyc16One, cyc8One, cyc8Zero, gOne, gZero, cpAdd, cpMul]
    ext <;> simp
  have hstep : ∀ m z : Cyc16, 1 ≤ cpNormSq (cpEmb16 m) → cyc16CoordSum m % 2 = 1 →
      9 ≤ cpNormSq (cpEmb16 z) →
      (16 / 9 : ℝ) * cpNormSq (cpEmb16 z) < cpNormSq (cpEmb16 (cyc16ModPiStep m z)) := by
    intro m z hm hm_odd hz
    unfold cyc16ModPiStep
    split_ifs with hdiv
    · have hmul := congrArg cpEmb16 (cyc16Pi_mul_divPi hdiv)
      rw [cpEmb16_mul] at hmul
      have hdg := cp_div_growth_of_quarter hpi_nz hpi_lt hz hmul
      nlinarith [cpNormSq_nonneg (cpEmb16 z)]
    · have hsum_odd : cyc16CoordSum z % 2 = 1 := by omega
      have hmz_odd : cyc16CoordSum (cyc16Mul m z) % 2 = 1 := by
        rw [cyc16CoordSum_mul_mod2, Int.mul_emod, hm_odd, hsum_odd]
        decide
      have heven : cyc16CoordSum (cyc16Add (cyc16Mul m z) cyc16One) % 2 = 0 := by
        rw [cyc16CoordSum_add, show cyc16CoordSum cyc16One = 1 by decide]
        omega
      have hmul := congrArg cpEmb16 (cyc16Pi_mul_divPi heven)
      rw [cpEmb16_mul, cpEmb16_add, cpEmb16_mul, hone] at hmul
      exact cp_growth_step_of_quarter hpi_nz hpi_lt hm hz hmul
  have hmain : ∀ m : Cyc16, 1 ≤ cpNormSq (cpEmb16 m) → cyc16CoordSum m % 2 = 1 →
      ∀ z₀ : Cyc16, 9 ≤ cpNormSq (cpEmb16 z₀) →
        ∀ k : ℕ, ((16 / 9 : ℝ) ^ k) * 9 ≤ cpNormSq (cpEmb16 ((cyc16ModPiStep m)^[k] z₀)) ∧
          (cyc16ModPiStep m)^[k] z₀ ≠ cyc16Zero := by
    intro m hm hm_odd z₀ hz₀ k
    have hpow : ∀ n : ℕ, ((16 / 9 : ℝ) ^ n) * 9 ≤ cpNormSq (cpEmb16 ((cyc16ModPiStep m)^[n] z₀)) := by
      intro n; induction n with
      | zero => simpa using hz₀
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have h169 : (1 : ℝ) ≤ (16 / 9 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        have h9 : (9 : ℝ) ≤ cpNormSq (cpEmb16 ((cyc16ModPiStep m)^[n] z₀)) := by
          nlinarith
        have hs := hstep m ((cyc16ModPiStep m)^[n] z₀) hm hm_odd h9
        rw [pow_succ']
        nlinarith
    have hkn := hpow k
    refine ⟨hkn, ?_⟩
    intro hz
    have hzero : cpNormSq (cpEmb16 cyc16Zero) = 0 := by
      dsimp [cpEmb16, cpEmb8, cpEmbG, cyc16Zero, cyc8Zero, gZero, cpAdd, cpMul, cpNormSq]
      norm_num
    rw [hz, hzero] at hkn
    have hpos : (0 : ℝ) < (16 / 9 : ℝ) ^ k * 9 := by positivity
    linarith
  have ho5 : (cyc16ModPiStep cyc16One)^[5] cyc16One = cyc16Of8 46 54 54 46 31 11 (-11) (-31) := by decide
  have ho10 : (cyc16ModPiStep cyc16One)^[5] (cyc16Of8 46 54 54 46 31 11 (-11) (-31)) =
      cyc16Of8 2338 4322 5648 6114 5649 4324 2341 2 := by decide
  have ho15 : (cyc16ModPiStep cyc16One)^[5] (cyc16Of8 2338 4322 5648 6114 5649 4324 2341 2) =
      cyc16Of8 (-132073) 131711 375443 562017 663029 663101 562222 375750 := by decide
  have ho20 : (cyc16ModPiStep cyc16One)^[5]
      (cyc16Of8 (-132073) 131711 375443 562017 663029 663101 562222 375750) =
      cyc16Of8 (-52875826) (-28627236) (-20409) 28589525 52846963 69058930 74757301 69074551 := by decide
  have ho20_eq : (cyc16ModPiStep cyc16One)^[20] cyc16One =
      cyc16Of8 (-52875826) (-28627236) (-20409) 28589525 52846963 69058930 74757301 69074551 := by
    rw [show (20 : ℕ) = 5 + 5 + 5 + 5 from rfl, Function.iterate_add_apply, Function.iterate_add_apply,
      Function.iterate_add_apply, ho5, ho10, ho15, ho20]
  have hz5 : (cyc16ModPiStep cyc16Zeta)^[5] cyc16One = cyc16Of8 (-29) (-12) 7 25 39 47 48 42 := by decide
  have hz10 : (cyc16ModPiStep cyc16Zeta)^[5] (cyc16Of8 (-29) (-12) 7 25 39 47 48 42) =
      cyc16Of8 (-1792) (-3586) (-4834) (-5346) (-5044) (-3974) (-2299) (-274) := by decide
  have hz15 : (cyc16ModPiStep cyc16Zeta)^[5]
      (cyc16Of8 (-1792) (-3586) (-4834) (-5346) (-5044) (-3974) (-2299) (-274)) =
      cyc16Of8 508385 353663 145099 (-85555) (-303184) (-474656) (-573866) (-585710) := by decide
  have hz20 : (cyc16ModPiStep cyc16Zeta)^[5]
      (cyc16Of8 508385 353663 145099 (-85555) (-303184) (-474656) (-573866) (-585710)) =
      cyc16Of8 43848803 59107827 65368220 61676894 48595820 28116473 3356648 (-21914196) := by decide
  have hz20_eq : (cyc16ModPiStep cyc16Zeta)^[20] cyc16One =
      cyc16Of8 43848803 59107827 65368220 61676894 48595820 28116473 3356648 (-21914196) := by
    rw [show (20 : ℕ) = 5 + 5 + 5 + 5 from rfl, Function.iterate_add_apply, Function.iterate_add_apply,
      Function.iterate_add_apply, hz5, hz10, hz15, hz20]
  refine ⟨hmain, ?_, ?_, ?_⟩
  · intro k hk
    have hne : k ≠ 0 := by omega
    rcases Nat.exists_eq_succ_of_ne_zero hne with ⟨k', rfl⟩
    have h1 : cyc16ModPiStep cyc16One cyc16One = cyc16PiCof := by decide
    have hpi_two : cyc16Mul cyc16Pi cyc16PiCof = cyc16Scale 2 cyc16One := by decide
    have hz1 : 9 ≤ cpNormSq (cpEmb16 (cyc16ModPiStep cyc16One cyc16One)) := by
      rw [h1]
      have he := congrArg cpEmb16 hpi_two
      rw [cpEmb16_mul] at he
      have h2 : cpEmb16 (cyc16Scale 2 cyc16One) = (2, 0) := by
        dsimp [cpEmb16, cpEmb8, cpEmbG, cyc16Scale, cyc16One, cyc8Scale, cyc8One, cyc8Zero,
          gScale, gOne, gZero, cpAdd, cpMul]
        ext <;> simp
      rw [h2] at he
      have hmul_norm := congrArg cpNormSq he
      rw [cpNormSq_mul] at hmul_norm
      have h2n : cpNormSq ((2 : ℝ), (0 : ℝ)) = 4 := by dsimp [cpNormSq]; norm_num
      rw [h2n] at hmul_norm
      nlinarith
    have hit : (cyc16ModPiStep cyc16One)^[k' + 1] cyc16One =
        (cyc16ModPiStep cyc16One)^[k'] (cyc16ModPiStep cyc16One cyc16One) := by
      rw [← Function.iterate_succ_apply]
    rw [hit]
    have hm_one : 1 ≤ cpNormSq (cpEmb16 cyc16One) := by rw [hone]; dsimp [cpNormSq]; norm_num
    have hpair := hmain cyc16One hm_one (by decide) (cyc16ModPiStep cyc16One cyc16One) hz1 k'
    have h169 : (1 : ℝ) ≤ (16 / 9 : ℝ) ^ k' := one_le_pow₀ (by norm_num)
    exact ⟨by nlinarith, hpair.2⟩
  · rw [ho20_eq]; decide
  · rw [hz20_eq]; decide

/-- Coordinate-wise parity check for divisibility by `(2)` in `ℤ[ζ_{16}]`. -/
def cyc16IsEven (x : Cyc16) : Bool :=
  (x.1.1.1 % 2 == 0) && (x.1.1.2 % 2 == 0) &&
  (x.1.2.1 % 2 == 0) && (x.1.2.2 % 2 == 0) &&
  (x.2.1.1 % 2 == 0) && (x.2.1.2 % 2 == 0) &&
  (x.2.2.1 % 2 == 0) && (x.2.2.2 % 2 == 0)

/-- Minimal `{0, 1}^8` parity repair representative lifting `-x mod 2` into `2 · ℤ[ζ_{16}]`. -/
def cyc16EvenFix (x : Cyc16) : Cyc16 :=
  (((x.1.1.1 % 2, x.1.1.2 % 2), (x.1.2.1 % 2, x.1.2.2 % 2)),
   ((x.2.1.1 % 2, x.2.1.2 % 2), (x.2.2.1 % 2, x.2.2.2 % 2)))

/-- Normalized `mod 2` (`N = 256`) Collatz step in `ℤ[ζ_{16}]`: halves when `2 ∣ x`, else sends `x` to `(m x + r) / 2` with `r ∈ {0, 1}^8`. -/
def cyc16Mod2Step (m x : Cyc16) : Cyc16 :=
  if cyc16IsEven x then cyc16Div2 x
  else cyc16Div2 (cyc16Add (cyc16Mul m x) (cyc16EvenFix (cyc16Mul m x)))

private theorem cyc16Scale_one (x : Cyc16) : cyc16Scale 1 x = x := by
  rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
  dsimp [cyc16Scale, cyc8Scale, gScale]; ext <;> dsimp only <;> ring

private def intEvenHalf (z : ℤ) : ℤ := if z % 2 = 0 then z / 2 else (z + 1) / 2

private theorem intEvenHalf_formula (z : ℤ) : (z + z % 2) / 2 = intEvenHalf z := by
  dsimp [intEvenHalf]; split_ifs with h <;> omega

private theorem cyc16IsEven_iff (x : Cyc16) :
    cyc16IsEven x = true ↔ ∀ i : Fin 8, cyc16Coord x i % 2 = 0 := by
  rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
  dsimp [cyc16IsEven]
  constructor
  · intro h i
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    fin_cases i <;> dsimp [cyc16Coord] <;> omega
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    dsimp [cyc16Coord] at h0 h1 h2 h3 h4 h5 h6 h7
    simp [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem intEvenHalf_sq_le (z : ℤ) : intEvenHalf z * intEvenHalf z ≤ z * z := by
  dsimp [intEvenHalf]
  split_ifs with h
  · set q := z / 2
    have hm : z = 2 * q := by omega
    rw [hm]; nlinarith [sq_nonneg q]
  · set q := (z + 1) / 2
    have hm : z = 2 * q - 1 := by omega
    rw [hm]; nlinarith [sq_nonneg (q - 1)]

private theorem intEvenHalf_sq_lt {z : ℤ} (hz : z ≤ -2 ∨ 2 ≤ z) :
    intEvenHalf z * intEvenHalf z < z * z := by
  dsimp [intEvenHalf]
  split_ifs with h
  · set q := z / 2
    have hm : z = 2 * q := by omega
    have hq : q ≤ -1 ∨ 1 ≤ q := by omega
    rcases hq with hqm | hqp <;> (rw [hm]; nlinarith)
  · set q := (z + 1) / 2
    have hm : z = 2 * q - 1 := by omega
    have hq : q ≤ -1 ∨ 2 ≤ q := by omega
    rcases hq with hqm | hqp <;> (rw [hm]; nlinarith)

private theorem intEvenHalf_not01_sq_lt {w : ℤ} (hw : ¬ (0 ≤ w ∧ w ≤ 1)) :
    intEvenHalf w * intEvenHalf w < w * w := by
  by_cases hneg1 : w = -1
  · subst hneg1; decide
  · exact intEvenHalf_sq_lt (by omega)

private theorem intEvenHalf_01 {w : ℤ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : intEvenHalf w = w := by
  dsimp [intEvenHalf]; split_ifs with h <;> omega

private theorem intEvenHalf_pm1 {w : ℤ} (h0 : -1 ≤ w) (h1 : w ≤ 1) :
    0 ≤ intEvenHalf w ∧ intEvenHalf w ≤ 1 := by
  dsimp [intEvenHalf]; split_ifs with h <;> omega

private theorem cyc16A_div2_lt {x : Cyc16} (hev : cyc16IsEven x = true) (hne : x ≠ cyc16Zero) :
    cyc16A (cyc16Div2 x) < cyc16A x := by
  have hc := (cyc16IsEven_iff x).mp hev
  rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  have h4 := hc 4; have h5 := hc 5; have h6 := hc 6; have h7 := hc 7
  dsimp [cyc16Coord] at h0 h1 h2 h3 h4 h5 h6 h7
  have heq : cyc16Scale 2 (cyc16Div2 (((a0, a4), (a2, a6)), ((a1, a5), (a3, a7)))) =
      (((a0, a4), (a2, a6)), ((a1, a5), (a3, a7))) := by
    dsimp [cyc16Scale, cyc16Div2, cyc8Scale, gScale]; ext <;> dsimp only <;> omega
  have hsc := cyc16A_scale 2 (cyc16Div2 (((a0, a4), (a2, a6)), ((a1, a5), (a3, a7))))
  rw [heq] at hsc
  have han := cyc16A_nonneg (((a0, a4), (a2, a6)), ((a1, a5), (a3, a7)))
  have hnz : cyc16A (((a0, a4), (a2, a6)), ((a1, a5), (a3, a7))) ≠ 0 :=
    fun h => hne ((cyc16A_eq_zero_iff _).mp h)
  omega

private theorem cyc16A_div2_le {x : Cyc16} (hev : cyc16IsEven x = true) :
    cyc16A (cyc16Div2 x) ≤ cyc16A x := by
  by_cases hne : x = cyc16Zero
  · subst hne; decide
  · exact le_of_lt (cyc16A_div2_lt hev hne)

private theorem cyc16Mod2Step_one_coords (x : Cyc16) :
    cyc16Mod2Step cyc16One x =
      (((intEvenHalf x.1.1.1, intEvenHalf x.1.1.2), (intEvenHalf x.1.2.1, intEvenHalf x.1.2.2)),
       ((intEvenHalf x.2.1.1, intEvenHalf x.2.1.2), (intEvenHalf x.2.2.1, intEvenHalf x.2.2.2))) := by
  rcases h_ev : cyc16IsEven x with _ | _
  · unfold cyc16Mod2Step
    simp only [h_ev, Bool.false_eq_true, ↓reduceIte, cyc16Mul_one_left]
    rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
    dsimp [cyc16Div2, cyc16Add, cyc16EvenFix, cyc8Add, gAdd]
    simp only [intEvenHalf_formula]
  · unfold cyc16Mod2Step
    simp only [h_ev, ↓reduceIte]
    have hc := (cyc16IsEven_iff x).mp h_ev
    rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
    have h4 := hc 4; have h5 := hc 5; have h6 := hc 6; have h7 := hc 7
    dsimp [cyc16Coord] at h0 h1 h2 h3 h4 h5 h6 h7
    dsimp [cyc16Div2, intEvenHalf]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]

private theorem cyc16Mod2Step_negOne_odd_coords {x : Cyc16} (hx : cyc16IsEven x = false) :
    cyc16Mod2Step (cyc16Neg cyc16One) x =
      (((intEvenHalf (-x.1.1.1), intEvenHalf (-x.1.1.2)),
        (intEvenHalf (-x.1.2.1), intEvenHalf (-x.1.2.2))),
       ((intEvenHalf (-x.2.1.1), intEvenHalf (-x.2.1.2)),
        (intEvenHalf (-x.2.2.1), intEvenHalf (-x.2.2.2)))) := by
  have hneg : cyc16Mul (cyc16Neg cyc16One) x = cyc16Neg x := by
    rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
    dsimp [cyc16Mul, cyc16Neg, cyc16One, cyc8Neg, cyc8One, cyc8Zero, cyc8Mul, cyc8Add, cyc8Zeta,
      gMul, gNeg, gAdd, gOne, gZero, gI]
    ext <;> dsimp only <;> ring
  unfold cyc16Mod2Step
  simp only [hx, Bool.false_eq_true, ↓reduceIte, hneg]
  rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
  dsimp [cyc16Div2, cyc16Add, cyc16EvenFix, cyc16Neg, cyc8Add, cyc8Neg, gAdd, gNeg]
  simp only [intEvenHalf_formula]

private theorem cyc16Mod2Step_zeta_odd_coords {x : Cyc16} (hx : cyc16IsEven x = false) :
    cyc16Mod2Step cyc16Zeta x =
      (((intEvenHalf (-x.2.2.2), intEvenHalf x.2.2.1),
        (intEvenHalf x.2.1.1, intEvenHalf x.2.1.2)),
       ((intEvenHalf x.1.1.1, intEvenHalf x.1.1.2),
        (intEvenHalf x.1.2.1, intEvenHalf x.1.2.2))) := by
  have hzeta : cyc16Mul cyc16Zeta x =
      (((-x.2.2.2, x.2.2.1), (x.2.1.1, x.2.1.2)),
       ((x.1.1.1, x.1.1.2), (x.1.2.1, x.1.2.2))) := by
    rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
    dsimp [cyc16Mul, cyc16Zeta, cyc8One, cyc8Zero, cyc8Mul, cyc8Add, cyc8Zeta,
      gMul, gAdd, gOne, gZero, gI]
    ext <;> dsimp only <;> ring
  unfold cyc16Mod2Step
  simp only [hx, Bool.false_eq_true, ↓reduceIte, hzeta]
  rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
  dsimp [cyc16Div2, cyc16Add, cyc16EvenFix, cyc8Add, gAdd]
  simp only [intEvenHalf_formula]

private theorem cyc16Mod2_one_reaches (x : Cyc16) :
    ∃ k : ℕ, ∀ i : Fin 8,
      0 ≤ cyc16Coord ((cyc16Mod2Step cyc16One)^[k] x) i ∧
        cyc16Coord ((cyc16Mod2Step cyc16One)^[k] x) i ≤ 1 := by
  have hind : ∀ n : ℕ, ∀ z : Cyc16, (cyc16A z).natAbs = n →
      ∃ k : ℕ, ∀ i : Fin 8,
        0 ≤ cyc16Coord ((cyc16Mod2Step cyc16One)^[k] z) i ∧
          cyc16Coord ((cyc16Mod2Step cyc16One)^[k] z) i ≤ 1 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro z hn
      by_cases h01 : ∀ i : Fin 8, 0 ≤ cyc16Coord z i ∧ cyc16Coord z i ≤ 1
      · exact ⟨0, h01⟩
      · have hex : ∃ i : Fin 8, ¬ (0 ≤ cyc16Coord z i ∧ cyc16Coord z i ≤ 1) := by
          by_contra hnone; apply h01; intro i; by_contra hi; exact hnone ⟨i, hi⟩
        have hlt : cyc16A (cyc16Mod2Step cyc16One z) < cyc16A z := by
          rw [cyc16Mod2Step_one_coords]
          rcases z with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
          have h0 := intEvenHalf_sq_le a0; have h1 := intEvenHalf_sq_le a1
          have h2 := intEvenHalf_sq_le a2; have h3 := intEvenHalf_sq_le a3
          have h4 := intEvenHalf_sq_le a4; have h5 := intEvenHalf_sq_le a5
          have h6 := intEvenHalf_sq_le a6; have h7 := intEvenHalf_sq_le a7
          dsimp [cyc16A, cyc16Coord] at hex ⊢
          rcases hex with ⟨i, hi⟩
          fin_cases i <;>
            (have hi' := intEvenHalf_not01_sq_lt hi; dsimp [cyc16Coord] at hi'
             linarith only [h0, h1, h2, h3, h4, h5, h6, h7, hi'])
        have hann := cyc16A_nonneg (cyc16Mod2Step cyc16One z)
        have hnat : (cyc16A (cyc16Mod2Step cyc16One z)).natAbs < n := by omega
        rcases ih _ hnat (cyc16Mod2Step cyc16One z) rfl with ⟨k', hk'⟩
        exact ⟨k' + 1, by simpa [Function.iterate_succ_apply] using hk'⟩
  exact hind (cyc16A x).natAbs x rfl

private theorem cyc16Mod2_negOne_le (x : Cyc16) :
    cyc16A (cyc16Mod2Step (cyc16Neg cyc16One) x) ≤ cyc16A x := by
  rcases h_ev : cyc16IsEven x with _ | _
  · rw [cyc16Mod2Step_negOne_odd_coords h_ev]
    rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
    have h0 := intEvenHalf_sq_le (-a0); have h1 := intEvenHalf_sq_le (-a1)
    have h2 := intEvenHalf_sq_le (-a2); have h3 := intEvenHalf_sq_le (-a3)
    have h4 := intEvenHalf_sq_le (-a4); have h5 := intEvenHalf_sq_le (-a5)
    have h6 := intEvenHalf_sq_le (-a6); have h7 := intEvenHalf_sq_le (-a7)
    dsimp [cyc16A, cyc16Coord]
    linarith only [h0, h1, h2, h3, h4, h5, h6, h7]
  · have hstep : cyc16Mod2Step (cyc16Neg cyc16One) x = cyc16Div2 x := by
      unfold cyc16Mod2Step; simp only [h_ev, ↓reduceIte]
    rw [hstep]; exact cyc16A_div2_le h_ev

private theorem cyc16Mod2_negOne_reaches (x : Cyc16) :
    ∃ k : ℕ, (cyc16Mod2Step (cyc16Neg cyc16One))^[k] x = cyc16Zero := by
  have hind : ∀ n : ℕ, ∀ z : Cyc16, (cyc16A z).natAbs = n →
      ∃ k : ℕ, (cyc16Mod2Step (cyc16Neg cyc16One))^[k] z = cyc16Zero := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro z hn
      by_cases hz0 : z = cyc16Zero
      · exact ⟨0, hz0⟩
      · have hlt2 : cyc16A ((cyc16Mod2Step (cyc16Neg cyc16One))^[2] z) < cyc16A z := by
          rw [Function.iterate_succ_apply', Function.iterate_one]
          rcases h_ev1 : cyc16IsEven z with _ | _
          · set w := cyc16Mod2Step (cyc16Neg cyc16One) z
            rcases h_ev2 : cyc16IsEven w with _ | _
            · have hw_eq : w =
                  (((intEvenHalf (-z.1.1.1), intEvenHalf (-z.1.1.2)),
                    (intEvenHalf (-z.1.2.1), intEvenHalf (-z.1.2.2))),
                   ((intEvenHalf (-z.2.1.1), intEvenHalf (-z.2.1.2)),
                    (intEvenHalf (-z.2.2.1), intEvenHalf (-z.2.2.2)))) :=
                cyc16Mod2Step_negOne_odd_coords h_ev1
              have hw2 : cyc16Mod2Step (cyc16Neg cyc16One) w =
                  (((intEvenHalf (-w.1.1.1), intEvenHalf (-w.1.1.2)),
                    (intEvenHalf (-w.1.2.1), intEvenHalf (-w.1.2.2))),
                   ((intEvenHalf (-w.2.1.1), intEvenHalf (-w.2.1.2)),
                    (intEvenHalf (-w.2.2.1), intEvenHalf (-w.2.2.2)))) :=
                cyc16Mod2Step_negOne_odd_coords h_ev2
              rw [hw2, hw_eq]
              have h2 : ∀ t : ℤ,
                  intEvenHalf (-intEvenHalf (-t)) * intEvenHalf (-intEvenHalf (-t)) ≤ t * t ∧
                  (t ≠ 0 → intEvenHalf (-intEvenHalf (-t)) * intEvenHalf (-intEvenHalf (-t)) < t * t) := by
                intro t
                have ha := intEvenHalf_sq_le (-t)
                have hb := intEvenHalf_sq_le (-intEvenHalf (-t))
                have hle : intEvenHalf (-intEvenHalf (-t)) * intEvenHalf (-intEvenHalf (-t)) ≤ t * t := by
                  linarith only [ha, hb, show (-t) * (-t) = t * t by ring,
                    show (-intEvenHalf (-t)) * (-intEvenHalf (-t)) = intEvenHalf (-t) * intEvenHalf (-t) by ring]
                refine ⟨hle, fun ht => ?_⟩
                by_cases hneg1 : t = -1
                · subst hneg1; decide
                · have hlt1 : intEvenHalf (-t) * intEvenHalf (-t) < (-t) * (-t) := by
                    by_cases ht1 : t = 1
                    · subst ht1; decide
                    · exact intEvenHalf_sq_lt (by omega)
                  linarith only [hb, hlt1, show (-t) * (-t) = t * t by ring,
                    show (-intEvenHalf (-t)) * (-intEvenHalf (-t)) = intEvenHalf (-t) * intEvenHalf (-t) by ring]
              rcases z with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
              have h0 := h2 a0; have h1 := h2 a1; have h2' := h2 a2; have h3 := h2 a3
              have h4 := h2 a4; have h5 := h2 a5; have h6 := h2 a6; have h7 := h2 a7
              dsimp [cyc16A, cyc16Coord]
              have hne : a0 ≠ 0 ∨ a4 ≠ 0 ∨ a2 ≠ 0 ∨ a6 ≠ 0 ∨ a1 ≠ 0 ∨ a5 ≠ 0 ∨ a3 ≠ 0 ∨ a7 ≠ 0 := by
                by_contra hall; apply hz0; simp only [not_or, not_ne_iff] at hall
                rcases hall with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
              rcases hne with hne | hne | hne | hne | hne | hne | hne | hne
              · exact by have hs := h0.2 hne; linarith only [hs, h1.1, h2'.1, h3.1, h4.1, h5.1, h6.1, h7.1]
              · exact by have hs := h4.2 hne; linarith only [h0.1, h1.1, h2'.1, h3.1, hs, h5.1, h6.1, h7.1]
              · exact by have hs := h2'.2 hne; linarith only [h0.1, h1.1, hs, h3.1, h4.1, h5.1, h6.1, h7.1]
              · exact by have hs := h6.2 hne; linarith only [h0.1, h1.1, h2'.1, h3.1, h4.1, h5.1, hs, h7.1]
              · exact by have hs := h1.2 hne; linarith only [h0.1, hs, h2'.1, h3.1, h4.1, h5.1, h6.1, h7.1]
              · exact by have hs := h5.2 hne; linarith only [h0.1, h1.1, h2'.1, h3.1, h4.1, hs, h6.1, h7.1]
              · exact by have hs := h3.2 hne; linarith only [h0.1, h1.1, h2'.1, hs, h4.1, h5.1, h6.1, h7.1]
              · exact by have hs := h7.2 hne; linarith only [h0.1, h1.1, h2'.1, h3.1, h4.1, h5.1, h6.1, hs]
            · have hstep2 : cyc16Mod2Step (cyc16Neg cyc16One) w = cyc16Div2 w := by
                unfold cyc16Mod2Step; simp only [h_ev2, ↓reduceIte]
              rw [hstep2]
              have hwle : cyc16A w ≤ cyc16A z := cyc16Mod2_negOne_le z
              by_cases hw0 : w = cyc16Zero
              · rw [hw0]; simp only [show cyc16Div2 cyc16Zero = cyc16Zero by decide]
                have han := cyc16A_nonneg z
                have hnz : cyc16A z ≠ 0 := fun h => hz0 ((cyc16A_eq_zero_iff z).mp h)
                have hzero : cyc16A cyc16Zero = 0 := by decide
                omega
              · have hdiv_lt := cyc16A_div2_lt h_ev2 hw0
                omega
          · have hstep1 : cyc16Mod2Step (cyc16Neg cyc16One) z = cyc16Div2 z := by
              unfold cyc16Mod2Step; simp only [h_ev1, ↓reduceIte]
            rw [hstep1]
            have hle := cyc16Mod2_negOne_le (cyc16Div2 z)
            have hlt := cyc16A_div2_lt h_ev1 hz0
            omega
        have hann := cyc16A_nonneg ((cyc16Mod2Step (cyc16Neg cyc16One))^[2] z)
        have hnat : (cyc16A ((cyc16Mod2Step (cyc16Neg cyc16One))^[2] z)).natAbs < n := by omega
        rcases ih _ hnat ((cyc16Mod2Step (cyc16Neg cyc16One))^[2] z) rfl with ⟨k', hk'⟩
        refine ⟨k' + 2, ?_⟩
        rw [← Function.iterate_add_apply] at hk'
        exact hk'
  exact hind (cyc16A x).natAbs x rfl

private theorem cyc16Mod2_zeta_reaches_box (x : Cyc16) :
    ∃ k : ℕ, ∀ i : Fin 8,
      -1 ≤ cyc16Coord ((cyc16Mod2Step cyc16Zeta)^[k] x) i ∧
        cyc16Coord ((cyc16Mod2Step cyc16Zeta)^[k] x) i ≤ 1 := by
  have hind : ∀ n : ℕ, ∀ z : Cyc16, (cyc16A z).natAbs = n →
      ∃ k : ℕ, ∀ i : Fin 8,
        -1 ≤ cyc16Coord ((cyc16Mod2Step cyc16Zeta)^[k] z) i ∧
          cyc16Coord ((cyc16Mod2Step cyc16Zeta)^[k] z) i ≤ 1 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro z hn
      by_cases hbox : ∀ i : Fin 8, -1 ≤ cyc16Coord z i ∧ cyc16Coord z i ≤ 1
      · exact ⟨0, hbox⟩
      · have hex : ∃ i : Fin 8, cyc16Coord z i ≤ -2 ∨ 2 ≤ cyc16Coord z i := by
          by_contra hnone; apply hbox; intro i; by_contra hnot; apply hnone; exact ⟨i, by omega⟩
        have hdrop : cyc16A (cyc16Mod2Step cyc16Zeta z) < cyc16A z := by
          rcases h_ev : cyc16IsEven z with _ | _
          · rw [cyc16Mod2Step_zeta_odd_coords h_ev]
            rcases z with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
            have h0 := intEvenHalf_sq_le a0; have h1 := intEvenHalf_sq_le a1
            have h2 := intEvenHalf_sq_le a2; have h3 := intEvenHalf_sq_le a3
            have h4 := intEvenHalf_sq_le a4; have h5 := intEvenHalf_sq_le a5
            have h6 := intEvenHalf_sq_le a6; have h7 := intEvenHalf_sq_le (-a7)
            have h7' : intEvenHalf (-a7) * intEvenHalf (-a7) ≤ a7 * a7 := by
              linarith only [h7, show (-a7) * (-a7) = a7 * a7 by ring]
            dsimp [cyc16A, cyc16Coord] at hex ⊢
            rcases hex with ⟨i, hi⟩
            fin_cases i
            · have hi' := intEvenHalf_sq_lt hi; dsimp [cyc16Coord] at hi'
              linarith only [hi', h1, h2, h3, h4, h5, h6, h7']
            · have hi' := intEvenHalf_sq_lt hi; dsimp [cyc16Coord] at hi'
              linarith only [h0, hi', h2, h3, h4, h5, h6, h7']
            · have hi' := intEvenHalf_sq_lt hi; dsimp [cyc16Coord] at hi'
              linarith only [h0, h1, hi', h3, h4, h5, h6, h7']
            · have hi' := intEvenHalf_sq_lt hi; dsimp [cyc16Coord] at hi'
              linarith only [h0, h1, h2, hi', h4, h5, h6, h7']
            · have hi' := intEvenHalf_sq_lt hi; dsimp [cyc16Coord] at hi'
              linarith only [h0, h1, h2, h3, hi', h5, h6, h7']
            · have hi' := intEvenHalf_sq_lt hi; dsimp [cyc16Coord] at hi'
              linarith only [h0, h1, h2, h3, h4, hi', h6, h7']
            · have hi' := intEvenHalf_sq_lt hi; dsimp [cyc16Coord] at hi'
              linarith only [h0, h1, h2, h3, h4, h5, hi', h7']
            · have hi' : (-a7) ≤ -2 ∨ 2 ≤ (-a7) := by dsimp [cyc16Coord] at hi; omega
              have hlt := intEvenHalf_sq_lt hi'
              linarith only [h0, h1, h2, h3, h4, h5, h6, hlt, show (-a7) * (-a7) = a7 * a7 by ring]
          · have hstep : cyc16Mod2Step cyc16Zeta z = cyc16Div2 z := by
              unfold cyc16Mod2Step; simp only [h_ev, ↓reduceIte]
            rw [hstep]
            apply cyc16A_div2_lt h_ev
            rcases hex with ⟨i, hi⟩
            intro heq; rw [heq] at hi
            fin_cases i <;> dsimp [cyc16Coord, cyc16Zero, cyc8Zero, gZero] at hi <;> omega
        have hann := cyc16A_nonneg (cyc16Mod2Step cyc16Zeta z)
        have hnat : (cyc16A (cyc16Mod2Step cyc16Zeta z)).natAbs < n := by omega
        rcases ih _ hnat (cyc16Mod2Step cyc16Zeta z) rfl with ⟨k', hk'⟩
        exact ⟨k' + 1, by simpa [Function.iterate_succ_apply] using hk'⟩
  exact hind (cyc16A x).natAbs x rfl

private theorem cyc16Mod2_zeta_box9 (x : Cyc16)
    (hx : ∀ i : Fin 8, -1 ≤ cyc16Coord x i ∧ cyc16Coord x i ≤ 1) :
    (cyc16Mod2Step cyc16Zeta)^[9] x = cyc16Zero := by
  have hstep1 : ∀ i : Fin 8,
      0 ≤ cyc16Coord (cyc16Mod2Step cyc16Zeta x) i ∧
        cyc16Coord (cyc16Mod2Step cyc16Zeta x) i ≤ 1 := by
    rcases h_ev : cyc16IsEven x with _ | _
    · rw [cyc16Mod2Step_zeta_odd_coords h_ev]
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
      have h4 := hx 4; have h5 := hx 5; have h6 := hx 6; have h7 := hx 7
      rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
      dsimp [cyc16Coord] at h0 h1 h2 h3 h4 h5 h6 h7
      have b0 := intEvenHalf_pm1 h0.1 h0.2
      have b1 := intEvenHalf_pm1 h1.1 h1.2
      have b2 := intEvenHalf_pm1 h2.1 h2.2
      have b3 := intEvenHalf_pm1 h3.1 h3.2
      have b4 := intEvenHalf_pm1 h4.1 h4.2
      have b5 := intEvenHalf_pm1 h5.1 h5.2
      have b6 := intEvenHalf_pm1 h6.1 h6.2
      have b7 := intEvenHalf_pm1 (by omega : -1 ≤ -a7) (by omega : -a7 ≤ 1)
      intro i; fin_cases i <;> dsimp [cyc16Coord] <;> omega
    · have hc := (cyc16IsEven_iff x).mp h_ev
      have hx0 : x = cyc16Zero := by
        have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
        have h4 := hx 4; have h5 := hx 5; have h6 := hx 6; have h7 := hx 7
        have e0 := hc 0; have e1 := hc 1; have e2 := hc 2; have e3 := hc 3
        have e4 := hc 4; have e5 := hc 5; have e6 := hc 6; have e7 := hc 7
        rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
        dsimp [cyc16Coord] at h0 h1 h2 h3 h4 h5 h6 h7 e0 e1 e2 e3 e4 e5 e6 e7
        have z0 : a0 = 0 := by omega
        have z1 : a1 = 0 := by omega
        have z2 : a2 = 0 := by omega
        have z3 : a3 = 0 := by omega
        have z4 : a4 = 0 := by omega
        have z5 : a5 = 0 := by omega
        have z6 : a6 = 0 := by omega
        have z7 : a7 = 0 := by omega
        subst z0 z1 z2 z3 z4 z5 z6 z7; rfl
      subst hx0
      rw [show cyc16Mod2Step cyc16Zeta cyc16Zero = cyc16Zero by decide]
      intro i; fin_cases i <;> decide
  have hshift : ∀ y : Cyc16, (∀ i : Fin 8, 0 ≤ cyc16Coord y i ∧ cyc16Coord y i ≤ 1) →
      cyc16Mod2Step cyc16Zeta y =
        cyc16Of8 0 y.1.1.1 y.2.1.1 y.1.2.1 y.2.2.1 y.1.1.2 y.2.1.2 y.1.2.2 := by
    intro y hy
    rcases h_ev : cyc16IsEven y with _ | _
    · rw [cyc16Mod2Step_zeta_odd_coords h_ev]
      have h0 := hy 0; have h1 := hy 1; have h2 := hy 2; have h3 := hy 3
      have h4 := hy 4; have h5 := hy 5; have h6 := hy 6; have h7 := hy 7
      rcases y with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
      dsimp [cyc16Coord] at h0 h1 h2 h3 h4 h5 h6 h7
      have q0 := intEvenHalf_01 h0.1 h0.2
      have q1 := intEvenHalf_01 h1.1 h1.2
      have q2 := intEvenHalf_01 h2.1 h2.2
      have q3 := intEvenHalf_01 h3.1 h3.2
      have q4 := intEvenHalf_01 h4.1 h4.2
      have q5 := intEvenHalf_01 h5.1 h5.2
      have q6 := intEvenHalf_01 h6.1 h6.2
      have q7 : intEvenHalf (-a7) = 0 := by dsimp [intEvenHalf]; split_ifs with h <;> omega
      dsimp [cyc16Of8]
      rw [q0, q1, q2, q3, q4, q5, q6, q7]
    · have hc := (cyc16IsEven_iff y).mp h_ev
      have hy0 : y = cyc16Zero := by
        have h0 := hy 0; have h1 := hy 1; have h2 := hy 2; have h3 := hy 3
        have h4 := hy 4; have h5 := hy 5; have h6 := hy 6; have h7 := hy 7
        have e0 := hc 0; have e1 := hc 1; have e2 := hc 2; have e3 := hc 3
        have e4 := hc 4; have e5 := hc 5; have e6 := hc 6; have e7 := hc 7
        rcases y with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
        dsimp [cyc16Coord] at h0 h1 h2 h3 h4 h5 h6 h7 e0 e1 e2 e3 e4 e5 e6 e7
        have z0 : a0 = 0 := by omega
        have z1 : a1 = 0 := by omega
        have z2 : a2 = 0 := by omega
        have z3 : a3 = 0 := by omega
        have z4 : a4 = 0 := by omega
        have z5 : a5 = 0 := by omega
        have z6 : a6 = 0 := by omega
        have z7 : a7 = 0 := by omega
        subst z0 z1 z2 z3 z4 z5 z6 z7; rfl
      subst hy0; decide
  have h9 : (cyc16Mod2Step cyc16Zeta)^[9] x =
      (cyc16Mod2Step cyc16Zeta)^[8] (cyc16Mod2Step cyc16Zeta x) := by
    rw [← Function.iterate_succ_apply]
  rw [h9]
  set y1 := cyc16Mod2Step cyc16Zeta x
  have h0 := hstep1 0; have h1 := hstep1 1; have h2 := hstep1 2; have h3 := hstep1 3
  have h4 := hstep1 4; have h5 := hstep1 5; have h6 := hstep1 6; have h7 := hstep1 7
  have hy8 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 : ℤ,
      (0 ≤ a0 ∧ a0 ≤ 1) → (0 ≤ a1 ∧ a1 ≤ 1) → (0 ≤ a2 ∧ a2 ≤ 1) → (0 ≤ a3 ∧ a3 ≤ 1) →
      (0 ≤ a4 ∧ a4 ≤ 1) → (0 ≤ a5 ∧ a5 ≤ 1) → (0 ≤ a6 ∧ a6 ≤ 1) → (0 ≤ a7 ∧ a7 ≤ 1) →
      (cyc16Mod2Step cyc16Zeta)^[8] (cyc16Of8 a0 a1 a2 a3 a4 a5 a6 a7) = cyc16Zero := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
    have step : ∀ p0 p1 p2 p3 p4 p5 p6 p7 : ℤ,
        (0 ≤ p0 ∧ p0 ≤ 1) → (0 ≤ p1 ∧ p1 ≤ 1) → (0 ≤ p2 ∧ p2 ≤ 1) → (0 ≤ p3 ∧ p3 ≤ 1) →
        (0 ≤ p4 ∧ p4 ≤ 1) → (0 ≤ p5 ∧ p5 ≤ 1) → (0 ≤ p6 ∧ p6 ≤ 1) → (0 ≤ p7 ∧ p7 ≤ 1) →
        cyc16Mod2Step cyc16Zeta (cyc16Of8 p0 p1 p2 p3 p4 p5 p6 p7) =
          cyc16Of8 0 p0 p1 p2 p3 p4 p5 p6 := by
      intro p0 p1 p2 p3 p4 p5 p6 p7 q0 q1 q2 q3 q4 q5 q6 q7
      apply hshift
      intro i; fin_cases i <;> dsimp [cyc16Coord, cyc16Of8] <;> assumption
    have hb0 : (0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1 := by omega
    simp only [Nat.iterate]
    rw [step a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7]
    rw [step 0 a0 a1 a2 a3 a4 a5 a6 hb0 b0 b1 b2 b3 b4 b5 b6]
    rw [step 0 0 a0 a1 a2 a3 a4 a5 hb0 hb0 b0 b1 b2 b3 b4 b5]
    rw [step 0 0 0 a0 a1 a2 a3 a4 hb0 hb0 hb0 b0 b1 b2 b3 b4]
    rw [step 0 0 0 0 a0 a1 a2 a3 hb0 hb0 hb0 hb0 b0 b1 b2 b3]
    rw [step 0 0 0 0 0 a0 a1 a2 hb0 hb0 hb0 hb0 hb0 b0 b1 b2]
    rw [step 0 0 0 0 0 0 a0 a1 hb0 hb0 hb0 hb0 hb0 hb0 b0 b1]
    rw [step 0 0 0 0 0 0 0 a0 hb0 hb0 hb0 hb0 hb0 hb0 hb0 b0]
    rfl
  rcases y1 with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
  dsimp [cyc16Coord] at h0 h1 h2 h3 h4 h5 h6 h7
  exact hy8 a0 a1 a2 a3 a4 a5 a6 a7 h0 h1 h2 h3 h4 h5 h6 h7

private theorem cyc16Mod2_u2_hensel (k : ℕ) (q : Cyc16) :
    (cyc16Mod2Step cyc16U2)^[k]
      (cyc16Add (cyc16Of8 (-1) 0 (-1) 0 0 0 1 0) (cyc16Scale ((2 : ℤ) ^ k) q)) =
      cyc16Add (cyc16Of8 (-1) 0 (-1) 0 0 0 1 0) (cyc16Mul (cyc16Pow cyc16U2 k) q) := by
  have hone_step : ∀ r : Cyc16,
      cyc16Mod2Step cyc16U2 (cyc16Add (cyc16Of8 (-1) 0 (-1) 0 0 0 1 0) (cyc16Scale 2 r)) =
        cyc16Add (cyc16Of8 (-1) 0 (-1) 0 0 0 1 0) (cyc16Mul cyc16U2 r) := by
    intro r
    have hne_even : cyc16IsEven (cyc16Add (cyc16Of8 (-1) 0 (-1) 0 0 0 1 0) (cyc16Scale 2 r)) = false := by
      rcases r with ⟨⟨⟨r0, r4⟩, ⟨r2, r6⟩⟩, ⟨⟨r1, r5⟩, ⟨r3, r7⟩⟩⟩
      dsimp [cyc16IsEven, cyc16Add, cyc16Of8, cyc16Scale, cyc8Add, cyc8Scale, gAdd, gScale]
      have hm : (-1 + 2 * r0) % 2 = 1 := by omega
      simp [hm]
    unfold cyc16Mod2Step
    simp only [hne_even, Bool.false_eq_true, ↓reduceIte]
    have hmul_f : cyc16Mul cyc16U2 (cyc16Of8 (-1) 0 (-1) 0 0 0 1 0) =
        cyc16Of8 (-3) 0 (-2) 0 0 0 2 0 := by decide
    have hsc_m : cyc16Mul cyc16U2 (cyc16Scale 2 r) = cyc16Scale 2 (cyc16Mul cyc16U2 r) := by
      rw [cyc16Mul_comm, cyc16Mul_scale_left, cyc16Mul_comm]
    rw [cyc16Mul_add, hmul_f, hsc_m]
    set m_r := cyc16Mul cyc16U2 r
    rcases m_r with ⟨⟨⟨s0, s4⟩, ⟨s2, s6⟩⟩, ⟨⟨s1, s5⟩, ⟨s3, s7⟩⟩⟩
    dsimp [cyc16Div2, cyc16Add, cyc16EvenFix, cyc16Of8, cyc16Scale, cyc8Add, cyc8Scale, gAdd, gScale]
    have p0 : (-3 + 2 * s0) % 2 = 1 := by omega
    have p2 : (-2 + 2 * s2) % 2 = 0 := by omega
    have p6 : (2 + 2 * s6) % 2 = 0 := by omega
    have p1 : (0 + 2 * s1) % 2 = 0 := by omega
    have p3 : (0 + 2 * s3) % 2 = 0 := by omega
    have p4 : (0 + 2 * s4) % 2 = 0 := by omega
    have p5 : (0 + 2 * s5) % 2 = 0 := by omega
    have p7 : (0 + 2 * s7) % 2 = 0 := by omega
    simp only [p0, p1, p2, p3, p4, p5, p6, p7]
    ext <;> dsimp only <;> omega
  revert q
  induction k with
  | zero =>
    intro q
    simp [cyc16Pow, cyc16Scale_one, cyc16Mul_one_left]
  | succ k ih =>
    intro q
    rw [Function.iterate_succ_apply]
    have h2s : cyc16Scale ((2 : ℤ) ^ (k + 1)) q = cyc16Scale 2 (cyc16Scale ((2 : ℤ) ^ k) q) := by
      rcases q with ⟨⟨⟨q0, q4⟩, ⟨q2, q6⟩⟩, ⟨⟨q1, q5⟩, ⟨q3, q7⟩⟩⟩
      dsimp [cyc16Scale, cyc8Scale, gScale]; ext <;> dsimp only <;> ring
    rw [h2s, hone_step]
    have ihq := ih (cyc16Mul cyc16U2 q)
    have hsc_mv : cyc16Scale ((2 : ℤ) ^ k) (cyc16Mul cyc16U2 q) =
        cyc16Mul cyc16U2 (cyc16Scale ((2 : ℤ) ^ k) q) := by
      rw [cyc16Mul_comm cyc16U2, ← cyc16Mul_scale_left, cyc16Mul_comm]
    rw [hsc_mv] at ihq
    rw [ihq]
    congr 1
    rw [← cyc16Mul_assoc]
    rfl

private def cyc16Pell : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => let p := cyc16Pell k; (p.1 + 2 * p.2, p.1 + p.2)

private theorem cyc16Mod2_u2_grow (k : ℕ) : (5 : ℤ) ^ k ≤ 2 * cyc16A (cyc16Pow cyc16U2 k) := by
  have hpell_eq : ∀ m : ℕ, cyc16Pow cyc16U2 m =
      cyc16Add (cyc16Scale (cyc16Pell m).1 cyc16One) (cyc16Scale (cyc16Pell m).2 cyc16Sqrt2) := by
    intro m; induction m with
    | zero => decide
    | succ m ih =>
      have hstep : cyc16Pow cyc16U2 (m + 1) = cyc16Mul (cyc16Pow cyc16U2 m) cyc16U2 := rfl
      rw [hstep, ih]
      dsimp [cyc16Pell]
      set a := (cyc16Pell m).1
      set b := (cyc16Pell m).2
      dsimp [cyc16Add, cyc16Mul, cyc16Scale, cyc16One, cyc16Sqrt2, cyc16U2, cyc16Of8,
        cyc8Add, cyc8Mul, cyc8Scale, cyc8One, cyc8Zero, cyc8Zeta,
        gAdd, gMul, gScale, gOne, gZero, gI]
      ext <;> dsimp only <;> ring
  have hpell_A : ∀ m : ℕ, cyc16A (cyc16Pow cyc16U2 m) = (cyc16Pell m).1 ^ 2 + 2 * (cyc16Pell m).2 ^ 2 := by
    intro m; rw [hpell_eq m]
    dsimp [cyc16A, cyc16Coord, cyc16Add, cyc16Scale, cyc16One, cyc16Sqrt2, cyc16Of8,
      cyc8Add, cyc8Scale, cyc8One, cyc8Zero, gAdd, gScale, gOne, gZero]
    ring
  have hpell_succ_bnd : ∀ m : ℕ,
      1 ≤ (cyc16Pell (m + 1)).2 ∧ (cyc16Pell (m + 1)).2 ≤ (cyc16Pell (m + 1)).1 ∧
        (cyc16Pell (m + 1)).1 ≤ 2 * (cyc16Pell (m + 1)).2 := by
    intro m; induction m with
    | zero => decide
    | succ m ih =>
      have h1 : (cyc16Pell (m + 1 + 1)).1 = (cyc16Pell (m + 1)).1 + 2 * (cyc16Pell (m + 1)).2 := rfl
      have h2 : (cyc16Pell (m + 1 + 1)).2 = (cyc16Pell (m + 1)).1 + (cyc16Pell (m + 1)).2 := rfl
      omega
  rw [hpell_A k]
  rcases k with _ | m
  · decide
  · induction m with
    | zero => decide
    | succ m ih =>
      have hk := hpell_succ_bnd m
      have h1 : (cyc16Pell (m + 1 + 1)).1 = (cyc16Pell (m + 1)).1 + 2 * (cyc16Pell (m + 1)).2 := rfl
      have h2 : (cyc16Pell (m + 1 + 1)).2 = (cyc16Pell (m + 1)).1 + (cyc16Pell (m + 1)).2 := rfl
      rw [h1, h2]
      have hid : ((cyc16Pell (m + 1)).1 + 2 * (cyc16Pell (m + 1)).2) ^ 2 +
          2 * ((cyc16Pell (m + 1)).1 + (cyc16Pell (m + 1)).2) ^ 2 -
          5 * ((cyc16Pell (m + 1)).1 ^ 2 + 2 * (cyc16Pell (m + 1)).2 ^ 2) =
          2 * (((cyc16Pell (m + 1)).1 - (cyc16Pell (m + 1)).2) *
            (3 * (cyc16Pell (m + 1)).2 - (cyc16Pell (m + 1)).1) + (cyc16Pell (m + 1)).2 ^ 2) := by
        ring
      have hp1 : 0 ≤ (cyc16Pell (m + 1)).1 - (cyc16Pell (m + 1)).2 := by omega
      have hp2 : 0 ≤ 3 * (cyc16Pell (m + 1)).2 - (cyc16Pell (m + 1)).1 := by omega
      have hstep_sq : 5 * ((cyc16Pell (m + 1)).1 ^ 2 + 2 * (cyc16Pell (m + 1)).2 ^ 2) ≤
          ((cyc16Pell (m + 1)).1 + 2 * (cyc16Pell (m + 1)).2) ^ 2 +
          2 * ((cyc16Pell (m + 1)).1 + (cyc16Pell (m + 1)).2) ^ 2 := by
        nlinarith [hid, mul_nonneg hp1 hp2, sq_nonneg (cyc16Pell (m + 1)).2]
      rw [pow_succ']
      linarith only [ih, hstep_sq]

theorem cyc16Mod2_classification :
    (∀ x : Cyc16, ∃ k : ℕ, ∀ i : Fin 8,
      0 ≤ cyc16Coord ((cyc16Mod2Step cyc16One)^[k] x) i ∧
        cyc16Coord ((cyc16Mod2Step cyc16One)^[k] x) i ≤ 1) ∧
    (∀ x : Cyc16, cyc16Mod2Step cyc16One x = x ↔
      ∀ i : Fin 8, 0 ≤ cyc16Coord x i ∧ cyc16Coord x i ≤ 1) ∧
    (∀ x : Cyc16, ∃ k : ℕ, (cyc16Mod2Step (cyc16Neg cyc16One))^[k] x = cyc16Zero) ∧
    (∀ x : Cyc16, ∃ k : ℕ, (cyc16Mod2Step cyc16Zeta)^[k] x = cyc16Zero) ∧
    (∀ x : Cyc16, (∀ i : Fin 8, -1 ≤ cyc16Coord x i ∧ cyc16Coord x i ≤ 1) →
      (cyc16Mod2Step cyc16Zeta)^[9] x = cyc16Zero) ∧
    (cyc16Mod2Step cyc16U2 (cyc16Of8 (-1) 0 (-1) 0 0 0 1 0) = cyc16Of8 (-1) 0 (-1) 0 0 0 1 0 ∧
      ∀ k : ℕ, ∀ q : Cyc16,
        (cyc16Mod2Step cyc16U2)^[k]
          (cyc16Add (cyc16Of8 (-1) 0 (-1) 0 0 0 1 0) (cyc16Scale ((2 : ℤ) ^ k) q)) =
          cyc16Add (cyc16Of8 (-1) 0 (-1) 0 0 0 1 0) (cyc16Mul (cyc16Pow cyc16U2 k) q)) ∧
    (∀ k : ℕ, (5 : ℤ) ^ k ≤ 2 * cyc16A (cyc16Pow cyc16U2 k)) ∧
    (∀ a : ℤ, cyc16Mod2Step (cyc16Scale 3 cyc16One) (cyc16Scale a cyc16One) =
      cyc16Scale (if a % 2 = 0 then a / 2 else (3 * a + 1) / 2) cyc16One) := by
  have h1_fix : ∀ x : Cyc16, cyc16Mod2Step cyc16One x = x ↔
      ∀ i : Fin 8, 0 ≤ cyc16Coord x i ∧ cyc16Coord x i ≤ 1 := by
    intro x; rw [cyc16Mod2Step_one_coords]
    have hfix : ∀ w : ℤ, intEvenHalf w = w ↔ 0 ≤ w ∧ w ≤ 1 := by
      intro w; dsimp [intEvenHalf]; split_ifs with h <;> omega
    rcases x with ⟨⟨⟨a0, a4⟩, ⟨a2, a6⟩⟩, ⟨⟨a1, a5⟩, ⟨a3, a7⟩⟩⟩
    constructor
    · intro h i
      have h0 := congrArg (fun p => p.1.1.1) h
      have h1 := congrArg (fun p => p.2.1.1) h
      have h2 := congrArg (fun p => p.1.2.1) h
      have h3 := congrArg (fun p => p.2.2.1) h
      have h4 := congrArg (fun p => p.1.1.2) h
      have h5 := congrArg (fun p => p.2.1.2) h
      have h6 := congrArg (fun p => p.1.2.2) h
      have h7 := congrArg (fun p => p.2.2.2) h
      dsimp only at h0 h1 h2 h3 h4 h5 h6 h7
      rw [hfix] at h0 h1 h2 h3 h4 h5 h6 h7
      fin_cases i <;> dsimp [cyc16Coord] <;> omega
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
      dsimp [cyc16Coord] at h0 h1 h2 h3 h4 h5 h6 h7
      rw [← hfix] at h0 h1 h2 h3 h4 h5 h6 h7
      simp only [h0, h1, h2, h3, h4, h5, h6, h7]
  have hzeta_reach : ∀ x : Cyc16, ∃ k : ℕ, (cyc16Mod2Step cyc16Zeta)^[k] x = cyc16Zero := by
    intro x
    rcases cyc16Mod2_zeta_reaches_box x with ⟨k, hk⟩
    refine ⟨k + 9, ?_⟩
    rw [add_comm, Function.iterate_add_apply]
    exact cyc16Mod2_zeta_box9 _ hk
  have hf2_fix : cyc16Mod2Step cyc16U2 (cyc16Of8 (-1) 0 (-1) 0 0 0 1 0) =
      cyc16Of8 (-1) 0 (-1) 0 0 0 1 0 := by decide
  have hz_sub : ∀ a : ℤ, cyc16Mod2Step (cyc16Scale 3 cyc16One) (cyc16Scale a cyc16One) =
      cyc16Scale (if a % 2 = 0 then a / 2 else (3 * a + 1) / 2) cyc16One := by
    intro a
    by_cases ha : a % 2 = 0
    · have hev : cyc16IsEven (cyc16Scale a cyc16One) = true := by
        dsimp [cyc16IsEven, cyc16Scale, cyc16One, cyc8Scale, cyc8One, cyc8Zero, gScale, gOne, gZero]
        simp [ha]
      unfold cyc16Mod2Step; simp only [hev, ↓reduceIte, ha]
      dsimp [cyc16Div2, cyc16Scale, cyc16One, cyc8Scale, cyc8One, cyc8Zero, gScale, gOne, gZero]
      have hz2 : (0 : ℤ) / 2 = 0 := rfl
      ext <;> dsimp only <;> simp only [mul_one, mul_zero, hz2]
    · have hev : cyc16IsEven (cyc16Scale a cyc16One) = false := by
        dsimp [cyc16IsEven, cyc16Scale, cyc16One, cyc8Scale, cyc8One, cyc8Zero, gScale, gOne, gZero]
        have ha1 : a % 2 = 1 := by omega
        simp [ha1]
      unfold cyc16Mod2Step; simp only [hev, Bool.false_eq_true, ↓reduceIte, ha]
      have hmul : cyc16Mul (cyc16Scale 3 cyc16One) (cyc16Scale a cyc16One) =
          cyc16Scale (3 * a) cyc16One := by
        dsimp [cyc16Mul, cyc16Scale, cyc16One, cyc8Mul, cyc8Add, cyc8Scale, cyc8One, cyc8Zero,
          cyc8Zeta, gMul, gAdd, gScale, gOne, gZero, gI]
        ext <;> dsimp only <;> ring
      rw [hmul]
      dsimp [cyc16Div2, cyc16Add, cyc16EvenFix, cyc16Scale, cyc16One,
        cyc8Add, cyc8Scale, cyc8One, cyc8Zero, gAdd, gScale, gOne, gZero]
      simp only [mul_one, mul_zero]
      ext <;> dsimp only <;> omega
  exact ⟨cyc16Mod2_one_reaches, h1_fix, cyc16Mod2_negOne_reaches, hzeta_reach, cyc16Mod2_zeta_box9,
    ⟨hf2_fix, cyc16Mod2_u2_hensel⟩, cyc16Mod2_u2_grow, hz_sub⟩

end Cyc16Algebra

/-!
===============================================================================
§2. COMPOSITE-CONDUCTOR OCTIC `ℤ[ζ_{15}]` (`Gal ≅ ⟨σ_2⟩ × ⟨σ_{11}⟩`, `(1 - ζ_{15})` UNIT)
===============================================================================
-/

section Cyc15Algebra

/-- Level-1 quartic cyclotomic ring `ℤ[ζ_5]` in integral power basis `{1, ζ_5, ζ_5^2, ζ_5^3}` (`Φ_5(ζ_5) = 0`). -/
abbrev Cyc5 := ℤ × ℤ × ℤ × ℤ

def cyc5Coord (x : Cyc5) : Fin 4 → ℤ
  | 0 => x.1
  | 1 => x.2.1
  | 2 => x.2.2.1
  | 3 => x.2.2.2

def cyc5Zero : Cyc5 := (0, 0, 0, 0)
def cyc5One : Cyc5 := (1, 0, 0, 0)
def cyc5Zeta : Cyc5 := (0, 1, 0, 0)
/-- Quadratic integer `φ = -ζ_5^2 - ζ_5^3` satisfying `φ^2 - φ - 1 = 0`. -/
def cyc5Phi : Cyc5 := (0, 0, -1, -1)

def cyc5Add (x y : Cyc5) : Cyc5 :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

def cyc5Neg (x : Cyc5) : Cyc5 :=
  (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2)

def cyc5Sub (x y : Cyc5) : Cyc5 :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2)

def cyc5Scale (k : ℤ) (x : Cyc5) : Cyc5 :=
  (k * x.1, k * x.2.1, k * x.2.2.1, k * x.2.2.2)

/-- Multiplication in `ℤ[ζ_5]` via `ζ_5^4 = -1 - ζ_5 - ζ_5^2 - ζ_5^3`, `ζ_5^5 = 1`, `ζ_5^6 = ζ_5`. -/
def cyc5Mul (x y : Cyc5) : Cyc5 :=
  let c0 := x.1 * y.1
  let c1 := x.1 * y.2.1 + x.2.1 * y.1
  let c2 := x.1 * y.2.2.1 + x.2.1 * y.2.1 + x.2.2.1 * y.1
  let c3 := x.1 * y.2.2.2 + x.2.1 * y.2.2.1 + x.2.2.1 * y.2.1 + x.2.2.2 * y.1
  let c4 := x.2.1 * y.2.2.2 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.1
  let c5 := x.2.2.1 * y.2.2.2 + x.2.2.2 * y.2.2.1
  let c6 := x.2.2.2 * y.2.2.2
  (c0 - c4 + c5, c1 - c4 + c6, c2 - c4, c3 - c4)

def cyc5Pow (x : Cyc5) : ℕ → Cyc5
  | 0 => cyc5One
  | k + 1 => cyc5Mul (cyc5Pow x k) x

/-- Complex conjugation `σ_4 : ζ_5 ↦ ζ_5^{-1} = -1 - ζ_5 - ζ_5^2 - ζ_5^3` on `ℤ[ζ_5]`. -/
def cyc5Conj (x : Cyc5) : Cyc5 :=
  (x.1 - x.2.1, -x.2.1, x.2.2.2 - x.2.1, x.2.2.1 - x.2.1)

/-- Frobenius `σ_2 : ζ_5 ↦ ζ_5^2` on `ℤ[ζ_5]`. -/
def cyc5Sigma2 (x : Cyc5) : Cyc5 :=
  (x.1 - x.2.2.1, x.2.2.2 - x.2.2.1, x.2.1 - x.2.2.1, -x.2.2.1)

/-- Relative norm `ℤ[ζ_5] → ℤ[φ]`: `x * σ_4(x)`. -/
def cyc5Rel (x : Cyc5) : Cyc5 := cyc5Mul x (cyc5Conj x)

/-- Exact quartic field norm `N_4(x) = w_0^2 - w_0 w_2 - w_2^2` where `cyc5Rel x = (w_0, 0, w_2, w_2)`. -/
def cyc5Norm (x : Cyc5) : ℤ :=
  let w := cyc5Rel x
  w.1 * w.1 - w.1 * w.2.2.1 - w.2.2.1 * w.2.2.1

/-- `ζ_5`-invariant positive-definite trace quadratic form `Q_5(x) = 5 ∑ x_i^2 - (∑ x_i)^2`. -/
def cyc5Q5 (x : Cyc5) : ℤ :=
  5 * (x.1 * x.1 + x.2.1 * x.2.1 + x.2.2.1 * x.2.2.1 + x.2.2.2 * x.2.2.2) -
    (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) * (x.1 + x.2.1 + x.2.2.1 + x.2.2.2)

theorem cyc5Add_comm (x y : Cyc5) : cyc5Add x y = cyc5Add y x := by
  dsimp [cyc5Add]; ext <;> ring

theorem cyc5Add_assoc (x y z : Cyc5) : cyc5Add (cyc5Add x y) z = cyc5Add x (cyc5Add y z) := by
  dsimp [cyc5Add]; ext <;> ring

private theorem cyc5Add_left_comm (x y z : Cyc5) :
    cyc5Add x (cyc5Add y z) = cyc5Add y (cyc5Add x z) := by
  dsimp [cyc5Add]; ext <;> ring

private theorem cyc5Add_zero_right (x : Cyc5) : cyc5Add x cyc5Zero = x := by
  dsimp [cyc5Add, cyc5Zero]; ext <;> ring

private theorem cyc5Mul_zero_left (x : Cyc5) : cyc5Mul cyc5Zero x = cyc5Zero := by
  dsimp [cyc5Mul, cyc5Zero]; ext <;> ring

theorem cyc5Mul_comm (x y : Cyc5) : cyc5Mul x y = cyc5Mul y x := by
  dsimp [cyc5Mul]; ext <;> ring

theorem cyc5Mul_assoc (x y z : Cyc5) : cyc5Mul (cyc5Mul x y) z = cyc5Mul x (cyc5Mul y z) := by
  dsimp [cyc5Mul]; ext <;> ring

private theorem cyc5Mul_left_comm (x y z : Cyc5) :
    cyc5Mul x (cyc5Mul y z) = cyc5Mul y (cyc5Mul x z) := by
  rw [← cyc5Mul_assoc, cyc5Mul_comm x y, cyc5Mul_assoc]

theorem cyc5Mul_one_left (x : Cyc5) : cyc5Mul cyc5One x = x := by
  dsimp [cyc5Mul, cyc5One]; ext <;> ring

theorem cyc5Mul_one_right (x : Cyc5) : cyc5Mul x cyc5One = x := by
  rw [cyc5Mul_comm, cyc5Mul_one_left]

theorem cyc5Mul_add (x y z : Cyc5) :
    cyc5Mul x (cyc5Add y z) = cyc5Add (cyc5Mul x y) (cyc5Mul x z) := by
  dsimp [cyc5Mul, cyc5Add]; ext <;> ring

theorem cyc5Add_mul (x y z : Cyc5) :
    cyc5Mul (cyc5Add x y) z = cyc5Add (cyc5Mul x z) (cyc5Mul y z) := by
  rw [cyc5Mul_comm, cyc5Mul_add, cyc5Mul_comm z x, cyc5Mul_comm z y]

theorem cyc5Mul_scale_left (k : ℤ) (x y : Cyc5) :
    cyc5Mul (cyc5Scale k x) y = cyc5Scale k (cyc5Mul x y) := by
  dsimp [cyc5Mul, cyc5Scale]; ext <;> ring

theorem cyc5Conj_mul (x y : Cyc5) :
    cyc5Conj (cyc5Mul x y) = cyc5Mul (cyc5Conj x) (cyc5Conj y) := by
  dsimp [cyc5Conj, cyc5Mul]; ext <;> ring

theorem cyc5Sigma2_mul (x y : Cyc5) :
    cyc5Sigma2 (cyc5Mul x y) = cyc5Mul (cyc5Sigma2 x) (cyc5Sigma2 y) := by
  dsimp [cyc5Sigma2, cyc5Mul]; ext <;> ring

theorem cyc5Rel_sigma_inv (x : Cyc5) :
    (cyc5Rel x).2.1 = 0 ∧ (cyc5Rel x).2.2.1 = (cyc5Rel x).2.2.2 := by
  dsimp [cyc5Rel, cyc5Mul, cyc5Conj]; constructor <;> ring

theorem cyc5Rel_mul (x y : Cyc5) : cyc5Rel (cyc5Mul x y) = cyc5Mul (cyc5Rel x) (cyc5Rel y) := by
  dsimp [cyc5Rel]
  rw [cyc5Conj_mul, cyc5Mul_assoc, cyc5Mul_left_comm y (cyc5Conj x) (cyc5Conj y), ← cyc5Mul_assoc]

theorem cyc5Norm_mul (x y : Cyc5) : cyc5Norm (cyc5Mul x y) = cyc5Norm x * cyc5Norm y := by
  have hrx := cyc5Rel_sigma_inv x
  have hry := cyc5Rel_sigma_inv y
  dsimp [cyc5Norm]; rw [cyc5Rel_mul]
  set rx := cyc5Rel x
  set ry := cyc5Rel y
  rcases rx with ⟨rx0, rx1, rx2, rx3⟩
  rcases ry with ⟨ry0, ry1, ry2, ry3⟩
  dsimp only at hrx hry
  rcases hrx with ⟨rfl, rfl⟩
  rcases hry with ⟨rfl, rfl⟩
  dsimp [cyc5Mul]; ring

theorem cyc5Norm_pow (x : Cyc5) (k : ℕ) : cyc5Norm (cyc5Pow x k) = (cyc5Norm x) ^ k := by
  induction k with
  | zero => simp [cyc5Pow]; decide
  | succ k ih => rw [cyc5Pow, cyc5Norm_mul, ih, pow_succ]

/-- `k`-th complex Galois embedding `ℤ[ζ_5] → ℂ` via `ζ_5 ↦ e^{2π i k / 5}`. -/
noncomputable def cpEmb5 (k : ℕ) (x : Cyc5) : ℝ × ℝ :=
  let z := (Real.cos (2 * Real.pi * k / 5), Real.sin (2 * Real.pi * k / 5))
  cpAdd (cpAdd ((x.1 : ℝ), 0) (cpScale (x.2.1 : ℝ) z))
    (cpAdd (cpScale (x.2.2.1 : ℝ) (cpPow z 2)) (cpScale (x.2.2.2 : ℝ) (cpPow z 3)))

private theorem cpPow5_root_eq (k : ℕ) (hk : k = 1 ∨ k = 2) :
    let z := (Real.cos (2 * Real.pi * k / 5), Real.sin (2 * Real.pi * k / 5))
    cpPow z 5 = (1, 0) ∧
    cpAdd (cpAdd (1, 0) z) (cpAdd (cpPow z 2) (cpAdd (cpPow z 3) (cpPow z 4))) = (0, 0) ∧
    cpNormSq z = 1 := by
  intro z
  have hz_pow : ∀ n : ℕ, cpPow z n =
      (Real.cos ((n : ℝ) * (2 * Real.pi * k / 5)), Real.sin ((n : ℝ) * (2 * Real.pi * k / 5))) :=
    cpPow_cos_sin (2 * Real.pi * k / 5)
  have h5 : cpPow z 5 = (1, 0) := by
    rw [hz_pow 5]
    rcases hk with rfl | rfl
    · have ht : ((5 : ℕ) : ℝ) * (2 * Real.pi * ((1 : ℕ) : ℝ) / 5) = 2 * Real.pi := by push_cast; ring
      rw [ht, Real.cos_two_pi, Real.sin_two_pi]
    · have ht : ((5 : ℕ) : ℝ) * (2 * Real.pi * ((2 : ℕ) : ℝ) / 5) = 2 * Real.pi + 2 * Real.pi := by
        push_cast; ring
      rw [ht, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_two_pi, Real.sin_two_pi]
  have hcos_lt : Real.cos (2 * Real.pi * k / 5) < 1 := by
    rcases hk with rfl | rfl
    · have h0 : (0 : ℝ) < 2 * Real.pi * ((1 : ℕ) : ℝ) / 5 := by positivity
      have hle : 2 * Real.pi * ((1 : ℕ) : ℝ) / 5 ≤ Real.pi := by linarith [Real.pi_pos]
      calc Real.cos _ < Real.cos 0 := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hle h0
        _ = 1 := Real.cos_zero
    · have h0 : (0 : ℝ) < 2 * Real.pi * ((2 : ℕ) : ℝ) / 5 := by positivity
      have hle : 2 * Real.pi * ((2 : ℕ) : ℝ) / 5 ≤ Real.pi := by linarith [Real.pi_pos]
      calc Real.cos _ < Real.cos 0 := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hle h0
        _ = 1 := Real.cos_zero
  have hne : cpNormSq (cpSub (1, 0) z) ≠ 0 := by
    intro h0
    have he : (1 - z.1) ^ 2 + (-z.2) ^ 2 = 0 := by dsimp [cpNormSq, cpSub] at h0; linarith
    have hz1 : z.1 = 1 := by nlinarith [sq_nonneg (1 - z.1), sq_nonneg (-z.2)]
    dsimp [z] at hz1; linarith
  have hfact : cpMul (cpSub (1, 0) z)
      (cpAdd (cpAdd (1, 0) z) (cpAdd (cpPow z 2) (cpAdd (cpPow z 3) (cpPow z 4)))) =
      cpSub (1, 0) (cpPow z 5) := by
    dsimp [cpPow, cpOne, cpSub, cpAdd, cpMul]; ext <;> ring
  rw [h5, show cpSub ((1 : ℝ), (0 : ℝ)) (1, 0) = (0, 0) by dsimp [cpSub]; ext <;> ring] at hfact
  have hnorm_mul := congrArg cpNormSq hfact
  rw [cpNormSq_mul, show cpNormSq ((0 : ℝ), (0 : ℝ)) = 0 by dsimp [cpNormSq]; norm_num] at hnorm_mul
  have hsum_ns : cpNormSq (cpAdd (cpAdd (1, 0) z) (cpAdd (cpPow z 2) (cpAdd (cpPow z 3) (cpPow z 4)))) = 0 := by
    rcases mul_eq_zero.mp hnorm_mul with h1 | h2
    · exact absurd h1 hne
    · exact h2
  have hsum0 : cpAdd (cpAdd (1, 0) z) (cpAdd (cpPow z 2) (cpAdd (cpPow z 3) (cpPow z 4))) = (0, 0) := by
    set s := cpAdd (cpAdd (1, 0) z) (cpAdd (cpPow z 2) (cpAdd (cpPow z 3) (cpPow z 4)))
    have hs : s.1 * s.1 + s.2 * s.2 = 0 := hsum_ns
    have h1 : s.1 = 0 := by nlinarith [sq_nonneg s.2]
    have h2 : s.2 = 0 := by nlinarith [sq_nonneg s.1]
    exact Prod.ext h1 h2
  have hunit : cpNormSq z = 1 := by
    dsimp [z, cpNormSq]; nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * k / 5)]
  exact ⟨h5, hsum0, hunit⟩

private theorem cpEval5_mul (z : ℝ × ℝ) (h5 : cpPow z 5 = (1, 0))
    (hsum : cpAdd (cpAdd (1, 0) z) (cpAdd (cpPow z 2) (cpAdd (cpPow z 3) (cpPow z 4))) = (0, 0))
    (a b : Cyc5) :
    let eval := fun w : Cyc5 => cpAdd (cpAdd ((w.1 : ℝ), 0) (cpScale (w.2.1 : ℝ) z))
      (cpAdd (cpScale (w.2.2.1 : ℝ) (cpPow z 2)) (cpScale (w.2.2.2 : ℝ) (cpPow z 3)))
    eval (cyc5Mul a b) = cpMul (eval a) (eval b) := by
  have hz11 : cpMul z z = cpPow z 2 := by dsimp [cpPow, cpOne, cpMul]; ext <;> ring
  have hz12 : cpMul z (cpPow z 2) = cpPow z 3 := by dsimp [cpPow, cpOne, cpMul]; ext <;> ring
  have hz13 : cpMul z (cpPow z 3) = cpPow z 4 := by dsimp [cpPow, cpOne, cpMul]; ext <;> ring
  have hz22 : cpMul (cpPow z 2) (cpPow z 2) = cpPow z 4 := by dsimp [cpPow, cpOne, cpMul]; ext <;> ring
  have hz23 : cpMul (cpPow z 2) (cpPow z 3) = (1, 0) := by
    have h : cpMul (cpPow z 2) (cpPow z 3) = cpPow z 5 := by dsimp [cpPow, cpOne, cpMul]; ext <;> ring
    rw [h, h5]
  have hz33 : cpMul (cpPow z 3) (cpPow z 3) = z := by
    have h : cpMul (cpPow z 3) (cpPow z 3) = cpMul (cpPow z 5) z := by
      dsimp [cpPow, cpOne, cpMul]; ext <;> ring
    rw [h, h5]; dsimp [cpMul]; ext <;> ring
  have hz4_eq : cpPow z 4 = cpSub (-1, 0) (cpAdd z (cpAdd (cpPow z 2) (cpPow z 3))) := by
    have hr : (cpPow z 4).1 = -1 - z.1 - (cpPow z 2).1 - (cpPow z 3).1 := by
      have h := congrArg Prod.fst hsum; dsimp [cpAdd] at h; linarith
    have hi : (cpPow z 4).2 = -z.2 - (cpPow z 2).2 - (cpPow z 3).2 := by
      have h := congrArg Prod.snd hsum; dsimp [cpAdd] at h; linarith
    dsimp [cpSub, cpAdd]; ext <;> dsimp only <;> linarith
  have h4r : (cpPow z 4).1 = -1 - z.1 - (cpPow z 2).1 - (cpPow z 3).1 := by
    rw [hz4_eq]; dsimp [cpSub, cpAdd]; ring
  have h4i : (cpPow z 4).2 = -z.2 - (cpPow z 2).2 - (cpPow z 3).2 := by
    rw [hz4_eq]; dsimp [cpSub, cpAdd]; ring
  have hc2r : z.1 * z.1 - z.2 * z.2 = (cpPow z 2).1 := congrArg Prod.fst hz11
  have hc2i : z.1 * z.2 + z.2 * z.1 = (cpPow z 2).2 := congrArg Prod.snd hz11
  have hc3r : z.1 * (cpPow z 2).1 - z.2 * (cpPow z 2).2 = (cpPow z 3).1 := congrArg Prod.fst hz12
  have hc3i : z.1 * (cpPow z 2).2 + z.2 * (cpPow z 2).1 = (cpPow z 3).2 := congrArg Prod.snd hz12
  have hc4r : z.1 * (cpPow z 3).1 - z.2 * (cpPow z 3).2 = -1 - z.1 - (cpPow z 2).1 - (cpPow z 3).1 := by
    rw [← h4r]; exact congrArg Prod.fst hz13
  have hc4i : z.1 * (cpPow z 3).2 + z.2 * (cpPow z 3).1 = -z.2 - (cpPow z 2).2 - (cpPow z 3).2 := by
    rw [← h4i]; exact congrArg Prod.snd hz13
  have hc4_2r : (cpPow z 2).1 * (cpPow z 2).1 - (cpPow z 2).2 * (cpPow z 2).2 =
      -1 - z.1 - (cpPow z 2).1 - (cpPow z 3).1 := by
    rw [← h4r]; exact congrArg Prod.fst hz22
  have hc4_2i : (cpPow z 2).1 * (cpPow z 2).2 + (cpPow z 2).2 * (cpPow z 2).1 =
      -z.2 - (cpPow z 2).2 - (cpPow z 3).2 := by
    rw [← h4i]; exact congrArg Prod.snd hz22
  have hc5r : (cpPow z 2).1 * (cpPow z 3).1 - (cpPow z 2).2 * (cpPow z 3).2 = 1 :=
    congrArg Prod.fst hz23
  have hc5i : (cpPow z 2).1 * (cpPow z 3).2 + (cpPow z 2).2 * (cpPow z 3).1 = 0 :=
    congrArg Prod.snd hz23
  have hc6r : (cpPow z 3).1 * (cpPow z 3).1 - (cpPow z 3).2 * (cpPow z 3).2 = z.1 :=
    congrArg Prod.fst hz33
  have hc6i : (cpPow z 3).1 * (cpPow z 3).2 + (cpPow z 3).2 * (cpPow z 3).1 = z.2 :=
    congrArg Prod.snd hz33
  dsimp [cyc5Mul, cpAdd, cpScale, cpMul]
  push_cast
  ext <;> dsimp only
  · linear_combination
      -(a.2.1 * b.2.1 : ℝ) * hc2r - (a.2.1 * b.2.2.1 + a.2.2.1 * b.2.1 : ℝ) * hc3r -
      (a.2.1 * b.2.2.2 + a.2.2.2 * b.2.1 : ℝ) * hc4r -
      (a.2.2.1 * b.2.2.1 : ℝ) * hc4_2r -
      (a.2.2.1 * b.2.2.2 + a.2.2.2 * b.2.2.1 : ℝ) * hc5r -
      (a.2.2.2 * b.2.2.2 : ℝ) * hc6r
  · linear_combination
      -(a.2.1 * b.2.1 : ℝ) * hc2i - (a.2.1 * b.2.2.1 + a.2.2.1 * b.2.1 : ℝ) * hc3i -
      (a.2.1 * b.2.2.2 + a.2.2.2 * b.2.1 : ℝ) * hc4i -
      (a.2.2.1 * b.2.2.1 : ℝ) * hc4_2i -
      (a.2.2.1 * b.2.2.2 + a.2.2.2 * b.2.2.1 : ℝ) * hc5i -
      (a.2.2.2 * b.2.2.2 : ℝ) * hc6i

theorem cyc5Norm_nonneg (x : Cyc5) : 0 ≤ cyc5Norm x := by
  let z1 : ℝ × ℝ := (Real.cos (2 * Real.pi * (1 : ℕ) / 5), Real.sin (2 * Real.pi * (1 : ℕ) / 5))
  let z2 : ℝ × ℝ := (Real.cos (2 * Real.pi * (2 : ℕ) / 5), Real.sin (2 * Real.pi * (2 : ℕ) / 5))
  have hz1_p := cpPow5_root_eq 1 (Or.inl rfl)
  have hz2_p := cpPow5_root_eq 2 (Or.inr rfl)
  have hz1_5 : cpPow z1 5 = (1, 0) := hz1_p.1
  have hz1_sum : cpAdd (cpAdd (1, 0) z1) (cpAdd (cpPow z1 2) (cpAdd (cpPow z1 3) (cpPow z1 4))) = (0, 0) :=
    hz1_p.2.1
  have hz1_unit : cpNormSq z1 = 1 := hz1_p.2.2
  have hz2_5 : cpPow z2 5 = (1, 0) := hz2_p.1
  have hz2_sum : cpAdd (cpAdd (1, 0) z2) (cpAdd (cpPow z2 2) (cpAdd (cpPow z2 3) (cpPow z2 4))) = (0, 0) :=
    hz2_p.2.1
  have hz2_unit : cpNormSq z2 = 1 := hz2_p.2.2
  have hz_conj : ∀ (z : ℝ × ℝ), cpPow z 5 = (1, 0) → cpNormSq z = 1 →
      cpPow z 4 = (z.1, -z.2) ∧ cpPow z 3 = ((cpPow z 2).1, -(cpPow z 2).2) ∧
      cpPow z 2 = ((cpPow z 3).1, -(cpPow z 3).2) := by
    intro z h5 hu
    have h4 : cpPow z 4 = (z.1, -z.2) := by
      have hmul : cpMul (cpPow z 4) z = cpMul (z.1, -z.2) z := by
        have h1 : cpMul (cpPow z 4) z = (1, 0) := h5
        have h2 : cpMul (z.1, -z.2) z = (1, 0) := by
          dsimp [cpMul]; dsimp [cpNormSq] at hu; ext <;> dsimp only <;> linarith
        rw [h1, h2]
      have hdiff : cpMul (cpSub (cpPow z 4) (z.1, -z.2)) z = (0, 0) := by
        have hd : cpMul (cpSub (cpPow z 4) (z.1, -z.2)) z =
            cpSub (cpMul (cpPow z 4) z) (cpMul (z.1, -z.2) z) := by
          dsimp [cpMul, cpSub]; ext <;> ring
        rw [hd, hmul]; dsimp [cpSub]; ext <;> ring
      have hn := congrArg cpNormSq hdiff
      rw [cpNormSq_mul, hu, mul_one, show cpNormSq ((0 : ℝ), (0 : ℝ)) = 0 by dsimp [cpNormSq]; norm_num] at hn
      have hs1 : (cpPow z 4).1 - z.1 = 0 := by dsimp [cpNormSq, cpSub] at hn; nlinarith [sq_nonneg ((cpPow z 4).2 + z.2)]
      have hs2 : (cpPow z 4).2 + z.2 = 0 := by dsimp [cpNormSq, cpSub] at hn; nlinarith [sq_nonneg ((cpPow z 4).1 - z.1)]
      exact Prod.ext (by linarith) (by linarith)
    have hu2 : cpNormSq (cpPow z 2) = 1 := by
      rw [cpNormSq_pow, hu, one_pow]
    have h3 : cpPow z 3 = ((cpPow z 2).1, -(cpPow z 2).2) := by
      have hmul : cpMul (cpPow z 3) (cpPow z 2) = cpMul ((cpPow z 2).1, -(cpPow z 2).2) (cpPow z 2) := by
        have h1 : cpMul (cpPow z 3) (cpPow z 2) = cpPow z 5 := by
          dsimp [cpPow, cpOne, cpMul]; ext <;> ring
        have h2 : cpMul ((cpPow z 2).1, -(cpPow z 2).2) (cpPow z 2) = (1, 0) := by
          dsimp [cpMul]; dsimp [cpNormSq] at hu2; ext <;> dsimp only <;> linarith
        rw [h1, h5, h2]
      have hdiff : cpMul (cpSub (cpPow z 3) ((cpPow z 2).1, -(cpPow z 2).2)) (cpPow z 2) = (0, 0) := by
        have hd : cpMul (cpSub (cpPow z 3) ((cpPow z 2).1, -(cpPow z 2).2)) (cpPow z 2) =
            cpSub (cpMul (cpPow z 3) (cpPow z 2)) (cpMul ((cpPow z 2).1, -(cpPow z 2).2) (cpPow z 2)) := by
          dsimp [cpMul, cpSub]; ext <;> ring
        rw [hd, hmul]; dsimp [cpSub]; ext <;> ring
      have hn := congrArg cpNormSq hdiff
      rw [cpNormSq_mul, hu2, mul_one, show cpNormSq ((0 : ℝ), (0 : ℝ)) = 0 by dsimp [cpNormSq]; norm_num] at hn
      have hs1 : (cpPow z 3).1 - (cpPow z 2).1 = 0 := by
        dsimp [cpNormSq, cpSub] at hn; nlinarith [sq_nonneg ((cpPow z 3).2 + (cpPow z 2).2)]
      have hs2 : (cpPow z 3).2 + (cpPow z 2).2 = 0 := by
        dsimp [cpNormSq, cpSub] at hn; nlinarith [sq_nonneg ((cpPow z 3).1 - (cpPow z 2).1)]
      exact Prod.ext (by linarith) (by linarith)
    have h2 : cpPow z 2 = ((cpPow z 3).1, -(cpPow z 3).2) := by
      rw [h3]; ext <;> simp
    exact ⟨h4, h3, h2⟩
  have h1c := hz_conj z1 hz1_5 hz1_unit
  have h2c := hz_conj z2 hz2_5 hz2_unit
  have heval_conj : ∀ (z : ℝ × ℝ), cpPow z 5 = (1, 0) →
      cpAdd (cpAdd (1, 0) z) (cpAdd (cpPow z 2) (cpAdd (cpPow z 3) (cpPow z 4))) = (0, 0) →
      cpNormSq z = 1 → ∀ a : Cyc5,
      cpAdd (cpAdd (((cyc5Conj a).1 : ℝ), 0) (cpScale ((cyc5Conj a).2.1 : ℝ) z))
        (cpAdd (cpScale ((cyc5Conj a).2.2.1 : ℝ) (cpPow z 2)) (cpScale ((cyc5Conj a).2.2.2 : ℝ) (cpPow z 3))) =
        ((cpAdd (cpAdd ((a.1 : ℝ), 0) (cpScale (a.2.1 : ℝ) z))
          (cpAdd (cpScale (a.2.2.1 : ℝ) (cpPow z 2)) (cpScale (a.2.2.2 : ℝ) (cpPow z 3)))).1,
         -(cpAdd (cpAdd ((a.1 : ℝ), 0) (cpScale (a.2.1 : ℝ) z))
          (cpAdd (cpScale (a.2.2.1 : ℝ) (cpPow z 2)) (cpScale (a.2.2.2 : ℝ) (cpPow z 3)))).2) := by
    intro z h5 hsum hu a
    have hconj := hz_conj z h5 hu
    have h4r : (cpPow z 4).1 = z.1 := by rw [hconj.1]
    have h3r : (cpPow z 3).1 = (cpPow z 2).1 := by rw [hconj.2.1]
    have h3i : (cpPow z 3).2 = -(cpPow z 2).2 := by rw [hconj.2.1]
    have hsum_r : z.1 + (cpPow z 2).1 + (cpPow z 3).1 + (cpPow z 4).1 = -1 := by
      have h := congrArg Prod.fst hsum; dsimp [cpAdd] at h; linarith
    dsimp [cyc5Conj, cpAdd, cpScale]; push_cast
    ext <;> dsimp only
    · linear_combination -(a.2.1 : ℝ) * (hsum_r - h4r) - ((a.2.2.2 : ℝ) - (a.2.2.1 : ℝ)) * h3r
    · linear_combination ((a.2.2.1 : ℝ) + (a.2.2.2 : ℝ) - (a.2.1 : ℝ)) * h3i
  have heval_rel : ∀ (k : ℕ) (z : ℝ × ℝ), cpPow z 5 = (1, 0) →
      cpAdd (cpAdd (1, 0) z) (cpAdd (cpPow z 2) (cpAdd (cpPow z 3) (cpPow z 4))) = (0, 0) →
      cpNormSq z = 1 →
      (Real.cos (2 * Real.pi * k / 5), Real.sin (2 * Real.pi * k / 5)) = z →
      cpAdd (((cyc5Rel x).1 : ℝ), 0)
        (cpScale ((cyc5Rel x).2.2.1 : ℝ) (cpAdd (cpPow z 2) (cpPow z 3))) =
        (cpNormSq (cpEmb5 k x), 0) := by
    intro k z h5 hsum hu hzeq
    have hc_z : cpPow z 4 = (z.1, -z.2) ∧ cpPow z 3 = ((cpPow z 2).1, -(cpPow z 2).2) ∧
        cpPow z 2 = ((cpPow z 3).1, -(cpPow z 3).2) := hz_conj z h5 hu
    have hemb_eq : ∀ w : Cyc5, cpEmb5 k w =
        cpAdd (cpAdd ((w.1 : ℝ), 0) (cpScale (w.2.1 : ℝ) z))
          (cpAdd (cpScale (w.2.2.1 : ℝ) (cpPow z 2)) (cpScale (w.2.2.2 : ℝ) (cpPow z 3))) := by
      intro w; dsimp [cpEmb5]; rw [hzeq]
    rw [hemb_eq x]
    have hinv := cyc5Rel_sigma_inv x
    set w := cyc5Rel x
    have hw_eq : cpAdd ((w.1 : ℝ), 0) (cpScale (w.2.2.1 : ℝ) (cpAdd (cpPow z 2) (cpPow z 3))) =
        cpAdd (cpAdd ((w.1 : ℝ), 0) (cpScale (w.2.1 : ℝ) z))
          (cpAdd (cpScale (w.2.2.1 : ℝ) (cpPow z 2)) (cpScale (w.2.2.2 : ℝ) (cpPow z 3))) := by
      rw [hinv.1, ← hinv.2]
      dsimp [cpAdd, cpScale]; push_cast; ext <;> ring
    rw [hw_eq]
    dsimp only [w, cyc5Rel]
    have hrel_eval := cpEval5_mul z h5 hsum x (cyc5Conj x)
    dsimp only at hrel_eval
    rw [hrel_eval, heval_conj z h5 hsum hu x]
    dsimp [cpMul, cpNormSq]; ext <;> dsimp only <;> ring
  have h1r := heval_rel 1 z1 hz1_5 hz1_sum hz1_unit rfl
  have h2r := heval_rel 2 z2 hz2_5 hz2_sum hz2_unit rfl
  have hz2_eq : z2 = cpPow z1 2 := by
    have hp := cpPow_cos_sin (2 * Real.pi * (1 : ℕ) / 5) 2
    rw [show ((2 : ℕ) : ℝ) * (2 * Real.pi * ((1 : ℕ) : ℝ) / 5) =
      2 * Real.pi * ((2 : ℕ) : ℝ) / 5 by push_cast; ring] at hp
    exact hp.symm
  have hnorm_prod : cpMul
      (cpAdd (((cyc5Rel x).1 : ℝ), 0)
        (cpScale ((cyc5Rel x).2.2.1 : ℝ) (cpAdd (cpPow z1 2) (cpPow z1 3))))
      (cpAdd (((cyc5Rel x).1 : ℝ), 0)
        (cpScale ((cyc5Rel x).2.2.1 : ℝ) (cpAdd (cpPow z2 2) (cpPow z2 3)))) =
      ((cyc5Norm x : ℝ), 0) := by
    have hz23 : cpPow z2 2 = cpPow z1 4 ∧ cpPow z2 3 = z1 := by
      rw [hz2_eq]
      constructor
      · dsimp [cpPow, cpOne, cpMul]; ext <;> ring
      · have h5r := congrArg Prod.fst hz1_5; have h5i := congrArg Prod.snd hz1_5
        have h : cpPow (cpPow z1 2) 3 = cpMul (cpPow z1 5) z1 := by
          dsimp [cpPow, cpOne, cpMul]; ext <;> ring
        rw [h, hz1_5]; dsimp [cpMul]; ext <;> ring
    rw [hz23.1, hz23.2]
    have ha1_r : (cpPow z1 2).1 + (cpPow z1 3).1 + (cpPow z1 4).1 + z1.1 = -1 := by
      have h := congrArg Prod.fst hz1_sum; dsimp [cpAdd] at h; linarith
    have ha1_i : (cpPow z1 2).2 + (cpPow z1 3).2 + (cpPow z1 4).2 + z1.2 = 0 := by
      have h := congrArg Prod.snd hz1_sum; dsimp [cpAdd] at h; linarith
    have hsq1 : cpMul (cpAdd (cpPow z1 2) (cpPow z1 3)) (cpAdd (cpPow z1 4) z1) = (-1, 0) := by
      have h5e : cpMul (cpPow z1 2) (cpPow z1 3) = (1, 0) := by
        have h : cpMul (cpPow z1 2) (cpPow z1 3) = cpPow z1 5 := by
          dsimp [cpPow, cpOne, cpMul]; ext <;> ring
        rw [h, hz1_5]
      have h6e : cpMul (cpPow z1 2) (cpPow z1 4) = z1 := by
        have h : cpMul (cpPow z1 2) (cpPow z1 4) = cpMul (cpPow z1 5) z1 := by
          dsimp [cpPow, cpOne, cpMul]; ext <;> ring
        rw [h, hz1_5]; dsimp [cpMul]; ext <;> ring
      have h7e : cpMul (cpPow z1 3) (cpPow z1 4) = cpPow z1 2 := by
        have h : cpMul (cpPow z1 3) (cpPow z1 4) = cpMul (cpPow z1 5) (cpPow z1 2) := by
          dsimp [cpPow, cpOne, cpMul]; ext <;> ring
        rw [h, hz1_5]; dsimp [cpMul]; ext <;> ring
      have h3e : cpMul (cpPow z1 2) z1 = cpPow z1 3 := rfl
      have h4e : cpMul (cpPow z1 3) z1 = cpPow z1 4 := rfl
      have h6r := congrArg Prod.fst h6e; have h6i := congrArg Prod.snd h6e
      have h7r := congrArg Prod.fst h7e; have h7i := congrArg Prod.snd h7e
      have h3r := congrArg Prod.fst h3e; have h3i := congrArg Prod.snd h3e
      have h4r := congrArg Prod.fst h4e; have h4i := congrArg Prod.snd h4e
      dsimp [cpMul] at h6r h6i h7r h7i h3r h3i h4r h4i
      dsimp [cpMul, cpAdd]
      ext <;> dsimp only
      · linear_combination h6r + h7r + h3r + h4r + ha1_r
      · linear_combination h6i + h7i + h3i + h4i + ha1_i
    have hsq_r : ((cpPow z1 2).1 + (cpPow z1 3).1) * ((cpPow z1 4).1 + z1.1) -
        ((cpPow z1 2).2 + (cpPow z1 3).2) * ((cpPow z1 4).2 + z1.2) = -1 := by
      have h := congrArg Prod.fst hsq1; dsimp [cpMul, cpAdd] at h; exact h
    have hsq_i : ((cpPow z1 2).1 + (cpPow z1 3).1) * ((cpPow z1 4).2 + z1.2) +
        ((cpPow z1 2).2 + (cpPow z1 3).2) * ((cpPow z1 4).1 + z1.1) = 0 := by
      have h := congrArg Prod.snd hsq1; dsimp [cpMul, cpAdd] at h; exact h
    dsimp [cyc5Norm, cpMul, cpAdd, cpScale]
    push_cast
    ext <;> dsimp only
    · linear_combination
        ((cyc5Rel x).1 * (cyc5Rel x).2.2.1 : ℝ) * ha1_r +
        ((cyc5Rel x).2.2.1 * (cyc5Rel x).2.2.1 : ℝ) * hsq_r
    · linear_combination
        ((cyc5Rel x).1 * (cyc5Rel x).2.2.1 : ℝ) * ha1_i +
        ((cyc5Rel x).2.2.1 * (cyc5Rel x).2.2.1 : ℝ) * hsq_i
  rw [h1r, h2r] at hnorm_prod
  have hprod_r : cpNormSq (cpEmb5 1 x) * cpNormSq (cpEmb5 2 x) = (cyc5Norm x : ℝ) := by
    have h := congrArg Prod.fst hnorm_prod
    dsimp [cpMul] at h
    linarith
  have hnn : (0 : ℝ) ≤ (cyc5Norm x : ℝ) := by
    rw [← hprod_r]
    exact mul_nonneg (cpNormSq_nonneg (cpEmb5 1 x)) (cpNormSq_nonneg (cpEmb5 2 x))
  exact_mod_cast hnn

theorem cyc5Q5_nonneg (x : Cyc5) : 0 ≤ cyc5Q5 x := by
  dsimp [cyc5Q5]
  nlinarith [sq_nonneg (x.1 - x.2.1), sq_nonneg (x.1 - x.2.2.1), sq_nonneg (x.1 - x.2.2.2),
    sq_nonneg (x.2.1 - x.2.2.1), sq_nonneg (x.2.1 - x.2.2.2), sq_nonneg (x.2.2.1 - x.2.2.2),
    sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2.1, sq_nonneg x.2.2.2]

theorem cyc5Q5_sumSq_le (x : Cyc5) :
    x.1 * x.1 + x.2.1 * x.2.1 + x.2.2.1 * x.2.2.1 + x.2.2.2 * x.2.2.2 ≤ cyc5Q5 x := by
  dsimp [cyc5Q5]
  nlinarith [sq_nonneg (x.1 - x.2.1), sq_nonneg (x.1 - x.2.2.1), sq_nonneg (x.1 - x.2.2.2),
    sq_nonneg (x.2.1 - x.2.2.1), sq_nonneg (x.2.1 - x.2.2.2), sq_nonneg (x.2.2.1 - x.2.2.2)]

theorem cyc5Q5_eq_zero_iff (x : Cyc5) : cyc5Q5 x = 0 ↔ x = cyc5Zero := by
  constructor
  · intro h
    have hle := cyc5Q5_sumSq_le x
    rw [h] at hle
    have h0 : x.1 = 0 := by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2.1, sq_nonneg x.2.2.2]
    have h1 : x.2.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2.2.1, sq_nonneg x.2.2.2]
    have h2 : x.2.2.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2.2]
    have h3 : x.2.2.2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2.1, sq_nonneg x.2.2.1]
    rcases x with ⟨a0, a1, a2, a3⟩; dsimp only at h0 h1 h2 h3; subst h0 h1 h2 h3; rfl
  · rintro rfl; rfl

theorem cyc5Q5_zeta_isometry (x : Cyc5) : cyc5Q5 (cyc5Mul cyc5Zeta x) = cyc5Q5 x := by
  dsimp [cyc5Q5, cyc5Mul, cyc5Zeta]; ring

theorem cyc5Q5_scale (k : ℤ) (x : Cyc5) : cyc5Q5 (cyc5Scale k x) = k * k * cyc5Q5 x := by
  dsimp [cyc5Q5, cyc5Scale]; ring

private theorem cyc5Norm_mod2_eq_zero_iff (a0 a1 a2 a3 : ℤ)
    (ha0 : 0 ≤ a0 ∧ a0 ≤ 1) (ha1 : 0 ≤ a1 ∧ a1 ≤ 1)
    (ha2 : 0 ≤ a2 ∧ a2 ≤ 1) (ha3 : 0 ≤ a3 ∧ a3 ≤ 1)
    (hn : cyc5Norm (a0, a1, a2, a3) % 2 = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  have hall : checkNatLt 16 (fun m =>
      let b0 : ℤ := (m % 2 : ℕ)
      let b1 : ℤ := ((m / 2) % 2 : ℕ)
      let b2 : ℤ := ((m / 4) % 2 : ℕ)
      let b3 : ℤ := ((m / 8) % 2 : ℕ)
      decide (cyc5Norm (b0, b1, b2, b3) % 2 = 0 → b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0)) = true := by
    decide
  have hsound := checkNatLt_sound hall
  set m : ℕ := a0.toNat + 2 * a1.toNat + 4 * a2.toNat + 8 * a3.toNat
  have hm : m < 16 := by omega
  have hb : (m % 2 : ℕ) = a0 ∧ ((m / 2) % 2 : ℕ) = a1 ∧
      ((m / 4) % 2 : ℕ) = a2 ∧ ((m / 8) % 2 : ℕ) = a3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hres := hsound m hm
  simp only [decide_eq_true_eq] at hres
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2] at hres
  exact hres hn

theorem cyc5Norm_eq_zero_iff (x : Cyc5) : cyc5Norm x = 0 ↔ x = cyc5Zero := by
  constructor
  · have hind : ∀ n : ℕ, ∀ z : Cyc5, (cyc5Q5 z).natAbs = n → cyc5Norm z = 0 → z = cyc5Zero := by
      intro n; induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro z hn hnorm
        by_cases hz0 : z = cyc5Zero
        · exact hz0
        · rcases z with ⟨a0, a1, a2, a3⟩
          have hmod : cyc5Norm (a0 % 2, a1 % 2, a2 % 2, a3 % 2) % 2 = cyc5Norm (a0, a1, a2, a3) % 2 := by
            set q0 := a0 / 2; set r0 := a0 % 2
            set q1 := a1 / 2; set r1 := a1 % 2
            set q2 := a2 / 2; set r2 := a2 % 2
            set q3 := a3 / 2; set r3 := a3 % 2
            have ha0 : a0 = 2 * q0 + r0 := by omega
            have ha1 : a1 = 2 * q1 + r1 := by omega
            have ha2 : a2 = 2 * q2 + r2 := by omega
            have ha3 : a3 = 2 * q3 + r3 := by omega
            rw [ha0, ha1, ha2, ha3]
            have hrel_step : ∃ wq : Cyc5,
                cyc5Rel (2 * q0 + r0, 2 * q1 + r1, 2 * q2 + r2, 2 * q3 + r3) =
                  cyc5Add (cyc5Scale 2 wq) (cyc5Rel (r0, r1, r2, r3)) := by
              let Q : Cyc5 := (q0, q1, q2, q3)
              let R : Cyc5 := (r0, r1, r2, r3)
              refine ⟨cyc5Add (cyc5Scale 2 (cyc5Mul Q (cyc5Conj Q)))
                (cyc5Add (cyc5Mul R (cyc5Conj Q)) (cyc5Mul Q (cyc5Conj R))), ?_⟩
              dsimp [Q, R, cyc5Rel, cyc5Mul, cyc5Conj, cyc5Add, cyc5Scale]
              ext <;> ring
            rcases hrel_step with ⟨wq, hwq⟩
            dsimp [cyc5Norm]; rw [hwq]
            rcases wq with ⟨w0, w1, w2, w3⟩
            rcases cyc5Rel (r0, r1, r2, r3) with ⟨s0, s1, s2, s3⟩
            dsimp [cyc5Add, cyc5Scale]
            have h2eq : (2 * w0 + s0) * (2 * w0 + s0) - (2 * w0 + s0) * (2 * w2 + s2) -
                (2 * w2 + s2) * (2 * w2 + s2) - (s0 * s0 - s0 * s2 - s2 * s2) =
                2 * (2 * w0 * w0 + 2 * w0 * s0 - 2 * w0 * w2 - w0 * s2 - w2 * s0 -
                  2 * w2 * w2 - 2 * w2 * s2) := by
              ring
            omega
          have hmod0 : cyc5Norm (a0 % 2, a1 % 2, a2 % 2, a3 % 2) % 2 = 0 := by
            rw [hmod, hnorm]; rfl
          have hev := cyc5Norm_mod2_eq_zero_iff (a0 % 2) (a1 % 2) (a2 % 2) (a3 % 2)
            (by omega) (by omega) (by omega) (by omega) hmod0
          set z' : Cyc5 := (a0 / 2, a1 / 2, a2 / 2, a3 / 2)
          have h2z : (a0, a1, a2, a3) = cyc5Scale 2 z' := by
            dsimp [cyc5Scale, z']; ext <;> dsimp only <;> omega
          have hnorm_z' : cyc5Norm z' = 0 := by
            have hmul : cyc5Scale 2 z' = cyc5Mul (cyc5Scale 2 cyc5One) z' := by
              rw [cyc5Mul_scale_left, cyc5Mul_one_left]
            have hn2 := congrArg cyc5Norm h2z
            rw [hnorm, hmul, cyc5Norm_mul, show cyc5Norm (cyc5Scale 2 cyc5One) = 16 by decide] at hn2
            omega
          have hQ_pos : 0 < cyc5Q5 (a0, a1, a2, a3) := by
            have hnn := cyc5Q5_nonneg (a0, a1, a2, a3)
            have hnz : cyc5Q5 (a0, a1, a2, a3) ≠ 0 := fun h => hz0 ((cyc5Q5_eq_zero_iff _).mp h)
            omega
          have hQ_d2 : 4 * cyc5Q5 z' = cyc5Q5 (a0, a1, a2, a3) := by
            have hs := cyc5Q5_scale 2 z'
            rw [← h2z] at hs; linarith
          have hQ_nn : 0 ≤ cyc5Q5 z' := cyc5Q5_nonneg z'
          have hnat : (cyc5Q5 z').natAbs < n := by omega
          have hz'0 := ih _ hnat z' rfl hnorm_z'
          rw [h2z, hz'0]; decide
    intro h; exact hind (cyc5Q5 x).natAbs x rfl h
  · rintro rfl; decide

/-- Level-2 octic cyclotomic ring `ℤ[ζ_{15}] = ℤ[ζ_5] ⊕ ℤ[ζ_5]·ω` (`ω^2 + ω + 1 = 0`). -/
abbrev Cyc15 := Cyc5 × Cyc5

def c15Of8 (u0 u1 u2 u3 v0 v1 v2 v3 : ℤ) : Cyc15 :=
  ((u0, u1, u2, u3), (v0, v1, v2, v3))

def c15Coord (x : Cyc15) : Fin 8 → ℤ
  | 0 => x.1.1
  | 1 => x.1.2.1
  | 2 => x.1.2.2.1
  | 3 => x.1.2.2.2
  | 4 => x.2.1
  | 5 => x.2.2.1
  | 6 => x.2.2.2.1
  | 7 => x.2.2.2.2

def c15Zero : Cyc15 := (cyc5Zero, cyc5Zero)
def c15One : Cyc15 := (cyc5One, cyc5Zero)
def c15Omega : Cyc15 := (cyc5Zero, cyc5One)
def c15Zeta5 : Cyc15 := (cyc5Zeta, cyc5Zero)
/-- Primitive 15th root `ζ_{15} = ζ_5^2 · ω^2 = -ζ_5^2(1 + ω)` (`ζ_{15}^3 = ζ_5`, `ζ_{15}^5 = ω`). -/
def c15Zeta : Cyc15 := ((0, 0, -1, 0), (0, 0, -1, 0))
def c15Phi : Cyc15 := (cyc5Phi, cyc5Zero)
def c15Sqrt5 : Cyc15 := ((-1, 0, -2, -2), cyc5Zero)
def c15SqrtNeg3 : Cyc15 := (cyc5One, (2, 0, 0, 0))
def c15Pi3 : Cyc15 := (cyc5One, (-1, 0, 0, 0))
def c15Pi3Cof : Cyc15 := ((2, 0, 0, 0), cyc5One)
/-- Explicit unit inverse `(1 - ζ_{15})^{-1} = (1 + ζ_5) - (ζ_5^2 + ζ_5^3) ω` in `ℤ[ζ_{15}]`. -/
def c15QInv : Cyc15 := ((1, 1, 0, 0), (0, 0, -1, -1))
def c15E1 : Cyc15 := (cyc5Phi, (-1, 0, 0, 0))
def c15E2 : Cyc15 := ((1, 0, -1, -1), cyc5One)
/-- Non-PID `𝒪_{-15}` element `α` satisfying `α^2 - α + 4 = 0`, principalizing `(2, α) = (φ - ω)`. -/
def c15O15Alpha : Cyc15 := (cyc5Phi, (-1, 0, -2, -2))
def c15Cof2 : Cyc15 := (cyc5One, (2, 0, 1, 1))
/-- Cofactor `C` solving `(2 - (1 - ζ_{15})^{-1}) * C = 151`. -/
def c15Cof151 : Cyc15 := ((87, 28, 9, 8), (2, 18, -5, -38))

def c15Add (x y : Cyc15) : Cyc15 := (cyc5Add x.1 y.1, cyc5Add x.2 y.2)
def c15Neg (x : Cyc15) : Cyc15 := (cyc5Neg x.1, cyc5Neg x.2)
def c15Sub (x y : Cyc15) : Cyc15 := (cyc5Sub x.1 y.1, cyc5Sub x.2 y.2)
def c15Scale (k : ℤ) (x : Cyc15) : Cyc15 := (cyc5Scale k x.1, cyc5Scale k x.2)

/-- Multiplication in `ℤ[ζ_{15}]` via `ℤ[ζ_5] ⊕ ℤ[ζ_5]·ω` (`ω^2 + ω + 1 = 0`). -/
def c15Mul (x y : Cyc15) : Cyc15 :=
  (cyc5Sub (cyc5Mul x.1 y.1) (cyc5Mul x.2 y.2),
   cyc5Sub (cyc5Add (cyc5Mul x.1 y.2) (cyc5Mul x.2 y.1)) (cyc5Mul x.2 y.2))

def c15Pow (x : Cyc15) : ℕ → Cyc15
  | 0 => c15One
  | k + 1 => c15Mul (c15Pow x k) x

/-- Relative norm `ℤ[ζ_{15}] → ℤ[ζ_5]`: `(u + v ω)(u + v ω^2) = u^2 - u v + v^2`. -/
def c15Rel (x : Cyc15) : Cyc5 :=
  cyc5Add (cyc5Sub (cyc5Mul x.1 x.1) (cyc5Mul x.1 x.2)) (cyc5Mul x.2 x.2)

/-- Exact octic field norm `N_8(u + v ω) = N_4(u^2 - u v + v^2) ≥ 0`. -/
def c15Norm (x : Cyc15) : ℤ := cyc5Norm (c15Rel x)

/-- Positive-definite `30`-torsion-invariant trace quadratic form on `ℤ[ζ_{15}]`. -/
def c15TrPos (x : Cyc15) : ℤ :=
  cyc5Q5 x.1 + cyc5Q5 x.2 + cyc5Q5 (cyc5Sub x.1 x.2)

private theorem cyc5Sub_eq_add_neg (a b : Cyc5) : cyc5Sub a b = cyc5Add a (cyc5Neg b) := by
  dsimp [cyc5Sub, cyc5Add, cyc5Neg]; ext <;> ring

private theorem cyc5Add_neg_add (a b c d : Cyc5) :
    cyc5Sub (cyc5Add a b) (cyc5Add c d) = cyc5Add (cyc5Sub a c) (cyc5Sub b d) := by
  dsimp [cyc5Sub, cyc5Add]; ext <;> ring

private theorem cyc5Mul_neg_right (a b : Cyc5) : cyc5Mul a (cyc5Neg b) = cyc5Neg (cyc5Mul a b) := by
  dsimp [cyc5Mul, cyc5Neg]; ext <;> ring

private theorem cyc5Mul_sub (a b c : Cyc5) :
    cyc5Mul a (cyc5Sub b c) = cyc5Sub (cyc5Mul a b) (cyc5Mul a c) := by
  dsimp [cyc5Mul, cyc5Sub]; ext <;> ring

private theorem cyc5Sub_mul (a b c : Cyc5) :
    cyc5Mul (cyc5Sub a b) c = cyc5Sub (cyc5Mul a c) (cyc5Mul b c) := by
  rw [cyc5Mul_comm, cyc5Mul_sub, cyc5Mul_comm c a, cyc5Mul_comm c b]

theorem c15Add_comm (x y : Cyc15) : c15Add x y = c15Add y x := by
  dsimp [c15Add]; rw [cyc5Add_comm x.1 y.1, cyc5Add_comm x.2 y.2]

theorem c15Add_assoc (x y z : Cyc15) : c15Add (c15Add x y) z = c15Add x (c15Add y z) := by
  dsimp [c15Add]; rw [cyc5Add_assoc, cyc5Add_assoc]

theorem c15Mul_comm (x y : Cyc15) : c15Mul x y = c15Mul y x := by
  rcases x with ⟨u1, v1⟩; rcases y with ⟨u2, v2⟩
  dsimp [c15Mul]; rw [Prod.mk.injEq]
  exact ⟨by rw [cyc5Mul_comm u1 u2, cyc5Mul_comm v1 v2],
    by rw [cyc5Mul_comm u1 v2, cyc5Mul_comm v1 u2, cyc5Add_comm (cyc5Mul v2 u1), cyc5Mul_comm v1 v2]⟩

theorem c15Mul_assoc (x y z : Cyc15) : c15Mul (c15Mul x y) z = c15Mul x (c15Mul y z) := by
  rcases x with ⟨u1, v1⟩; rcases y with ⟨u2, v2⟩; rcases z with ⟨u3, v3⟩
  dsimp [c15Mul]; rw [Prod.mk.injEq]
  constructor
  · simp only [cyc5Sub_mul, cyc5Add_mul, cyc5Mul_sub, cyc5Mul_add, cyc5Mul_assoc]
    rcases cyc5Mul u1 (cyc5Mul u2 u3) with ⟨a0, a1, a2, a3⟩
    rcases cyc5Mul v1 (cyc5Mul v2 u3) with ⟨b0, b1, b2, b3⟩
    rcases cyc5Mul u1 (cyc5Mul v2 v3) with ⟨c0, c1, c2, c3⟩
    rcases cyc5Mul v1 (cyc5Mul u2 v3) with ⟨d0, d1, d2, d3⟩
    rcases cyc5Mul v1 (cyc5Mul v2 v3) with ⟨e0, e1, e2, e3⟩
    dsimp [cyc5Sub, cyc5Add]; ext <;> ring
  · simp only [cyc5Sub_mul, cyc5Add_mul, cyc5Mul_sub, cyc5Mul_add, cyc5Mul_assoc]
    rcases cyc5Mul u1 (cyc5Mul u2 v3) with ⟨a0, a1, a2, a3⟩
    rcases cyc5Mul u1 (cyc5Mul v2 u3) with ⟨b0, b1, b2, b3⟩
    rcases cyc5Mul u1 (cyc5Mul v2 v3) with ⟨c0, c1, c2, c3⟩
    rcases cyc5Mul v1 (cyc5Mul u2 u3) with ⟨d0, d1, d2, d3⟩
    rcases cyc5Mul v1 (cyc5Mul v2 u3) with ⟨e0, e1, e2, e3⟩
    rcases cyc5Mul v1 (cyc5Mul u2 v3) with ⟨f0, f1, f2, f3⟩
    rcases cyc5Mul v1 (cyc5Mul v2 v3) with ⟨g0, g1, g2, g3⟩
    dsimp [cyc5Sub, cyc5Add]; ext <;> ring

theorem c15Mul_one_left (x : Cyc15) : c15Mul c15One x = x := by
  rcases x with ⟨u, v⟩
  dsimp [c15Mul, c15One]
  simp only [cyc5Mul_one_left, cyc5Mul_zero_left]
  dsimp [cyc5Sub, cyc5Add, cyc5Zero]; ext <;> ring

theorem c15Mul_one_right (x : Cyc15) : c15Mul x c15One = x := by
  rw [c15Mul_comm, c15Mul_one_left]

theorem c15Mul_add (x y z : Cyc15) :
    c15Mul x (c15Add y z) = c15Add (c15Mul x y) (c15Mul x z) := by
  rcases x with ⟨u1, v1⟩; rcases y with ⟨u2, v2⟩; rcases z with ⟨u3, v3⟩
  dsimp [c15Mul, c15Add]; rw [Prod.mk.injEq]
  constructor
  · simp only [cyc5Mul_add]
    rcases cyc5Mul u1 u2 with ⟨a0, a1, a2, a3⟩
    rcases cyc5Mul u1 u3 with ⟨b0, b1, b2, b3⟩
    rcases cyc5Mul v1 v2 with ⟨c0, c1, c2, c3⟩
    rcases cyc5Mul v1 v3 with ⟨d0, d1, d2, d3⟩
    dsimp [cyc5Sub, cyc5Add]; ext <;> ring
  · simp only [cyc5Mul_add]
    rcases cyc5Mul u1 v2 with ⟨a0, a1, a2, a3⟩
    rcases cyc5Mul u1 v3 with ⟨b0, b1, b2, b3⟩
    rcases cyc5Mul v1 u2 with ⟨c0, c1, c2, c3⟩
    rcases cyc5Mul v1 u3 with ⟨d0, d1, d2, d3⟩
    rcases cyc5Mul v1 v2 with ⟨e0, e1, e2, e3⟩
    rcases cyc5Mul v1 v3 with ⟨f0, f1, f2, f3⟩
    dsimp [cyc5Sub, cyc5Add]; ext <;> ring

theorem c15Add_mul (x y z : Cyc15) :
    c15Mul (c15Add x y) z = c15Add (c15Mul x z) (c15Mul y z) := by
  rw [c15Mul_comm, c15Mul_add, c15Mul_comm z x, c15Mul_comm z y]

theorem c15Mul_scale_left (k : ℤ) (x y : Cyc15) :
    c15Mul (c15Scale k x) y = c15Scale k (c15Mul x y) := by
  rcases x with ⟨u1, v1⟩; rcases y with ⟨u2, v2⟩
  dsimp [c15Mul, c15Scale]
  simp only [cyc5Mul_scale_left]
  dsimp [cyc5Sub, cyc5Add, cyc5Scale]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring

theorem c15Pow_add (x : Cyc15) (m n : ℕ) :
    c15Pow x (m + n) = c15Mul (c15Pow x m) (c15Pow x n) := by
  induction n with
  | zero => rw [Nat.add_zero, c15Pow, c15Mul_one_right]
  | succ n ih => rw [← Nat.add_assoc, c15Pow, c15Pow, ih, c15Mul_assoc]

/-- Complex conjugation / `ℚ(ζ_5)`-fixing involution `σ_{11} : ζ_{15} ↦ ζ_{15}^{11}` (`ζ_5 ↦ ζ_5`, `ω ↦ ω^2 = -1 - ω`). -/
def c15Sigma11 (x : Cyc15) : Cyc15 := (cyc5Sub x.1 x.2, cyc5Neg x.2)

/-- Order-4 Frobenius `σ_2 : ζ_{15} ↦ ζ_{15}^2` (`ζ_5 ↦ ζ_5^2`, `ω ↦ ω^2 = -1 - ω`). -/
def c15Sigma2 (x : Cyc15) : Cyc15 :=
  (cyc5Sub (cyc5Sigma2 x.1) (cyc5Sigma2 x.2), cyc5Neg (cyc5Sigma2 x.2))

theorem c15Sigma11_mul (x y : Cyc15) :
    c15Sigma11 (c15Mul x y) = c15Mul (c15Sigma11 x) (c15Sigma11 y) := by
  rcases x with ⟨u1, v1⟩; rcases y with ⟨u2, v2⟩
  dsimp [c15Sigma11, c15Mul]
  have hnl : ∀ a b : Cyc5, cyc5Mul (cyc5Neg a) b = cyc5Neg (cyc5Mul a b) := by
    intro a b; dsimp [cyc5Mul, cyc5Neg]; ext <;> ring
  have hnr : ∀ a b : Cyc5, cyc5Mul a (cyc5Neg b) = cyc5Neg (cyc5Mul a b) := cyc5Mul_neg_right
  simp only [cyc5Sub_mul, cyc5Mul_sub, hnl, hnr]
  rcases cyc5Mul u1 u2 with ⟨a0, a1, a2, a3⟩
  rcases cyc5Mul u1 v2 with ⟨b0, b1, b2, b3⟩
  rcases cyc5Mul v1 u2 with ⟨c0, c1, c2, c3⟩
  rcases cyc5Mul v1 v2 with ⟨d0, d1, d2, d3⟩
  dsimp [cyc5Sub, cyc5Add, cyc5Neg]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring

theorem c15Sigma2_mul (x y : Cyc15) :
    c15Sigma2 (c15Mul x y) = c15Mul (c15Sigma2 x) (c15Sigma2 y) := by
  rcases x with ⟨u1, v1⟩; rcases y with ⟨u2, v2⟩
  have hadd : ∀ a b : Cyc5, cyc5Sigma2 (cyc5Add a b) = cyc5Add (cyc5Sigma2 a) (cyc5Sigma2 b) := by
    intro a b; dsimp [cyc5Sigma2, cyc5Add]; ext <;> ring
  have hsub : ∀ a b : Cyc5, cyc5Sigma2 (cyc5Sub a b) = cyc5Sub (cyc5Sigma2 a) (cyc5Sigma2 b) := by
    intro a b; dsimp [cyc5Sigma2, cyc5Sub]; ext <;> ring
  have hnl : ∀ a b : Cyc5, cyc5Mul (cyc5Neg a) b = cyc5Neg (cyc5Mul a b) := by
    intro a b; dsimp [cyc5Mul, cyc5Neg]; ext <;> ring
  dsimp [c15Sigma2, c15Mul]
  rw [hsub, hsub, hadd, cyc5Sigma2_mul, cyc5Sigma2_mul, cyc5Sigma2_mul, cyc5Sigma2_mul]
  simp only [cyc5Sub_mul, cyc5Mul_sub, hnl, cyc5Mul_neg_right]
  rcases cyc5Mul (cyc5Sigma2 u1) (cyc5Sigma2 u2) with ⟨a0, a1, a2, a3⟩
  rcases cyc5Mul (cyc5Sigma2 u1) (cyc5Sigma2 v2) with ⟨b0, b1, b2, b3⟩
  rcases cyc5Mul (cyc5Sigma2 v1) (cyc5Sigma2 u2) with ⟨c0, c1, c2, c3⟩
  rcases cyc5Mul (cyc5Sigma2 v1) (cyc5Sigma2 v2) with ⟨d0, d1, d2, d3⟩
  dsimp [cyc5Sub, cyc5Add, cyc5Neg]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring

theorem c15Rel_mul (x y : Cyc15) : c15Rel (c15Mul x y) = cyc5Mul (c15Rel x) (c15Rel y) := by
  have hrel_eq : ∀ z : Cyc15, c15Mul z (c15Sigma11 z) = (c15Rel z, cyc5Zero) := by
    rintro ⟨u, v⟩
    dsimp [c15Mul, c15Sigma11, c15Rel]
    simp only [cyc5Mul_sub, cyc5Mul_neg_right]
    have hvu : cyc5Mul v u = cyc5Mul u v := cyc5Mul_comm v u
    rw [hvu]
    rcases cyc5Mul u u with ⟨a0, a1, a2, a3⟩
    rcases cyc5Mul u v with ⟨b0, b1, b2, b3⟩
    rcases cyc5Mul v v with ⟨d0, d1, d2, d3⟩
    dsimp [cyc5Sub, cyc5Add, cyc5Neg, cyc5Zero]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring
  have hm : c15Mul (c15Mul x y) (c15Sigma11 (c15Mul x y)) =
      c15Mul (c15Mul x (c15Sigma11 x)) (c15Mul y (c15Sigma11 y)) := by
    rw [c15Sigma11_mul, c15Mul_assoc, c15Mul_assoc]
    congr 1
    rw [← c15Mul_assoc y, c15Mul_comm y (c15Sigma11 x), c15Mul_assoc]
  rw [hrel_eq (c15Mul x y), hrel_eq x, hrel_eq y] at hm
  have hprod : c15Mul (c15Rel x, cyc5Zero) (c15Rel y, cyc5Zero) =
      (cyc5Mul (c15Rel x) (c15Rel y), cyc5Zero) := by
    have hzr : ∀ a : Cyc5, cyc5Mul a cyc5Zero = cyc5Zero := by
      intro a; rw [cyc5Mul_comm, cyc5Mul_zero_left]
    dsimp [c15Mul]; simp only [cyc5Mul_zero_left, hzr]
    dsimp [cyc5Sub, cyc5Add, cyc5Zero]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring
  rw [hprod] at hm
  exact (Prod.mk.injEq _ _ _ _).mp hm |>.1

theorem c15Norm_nonneg (x : Cyc15) : 0 ≤ c15Norm x := cyc5Norm_nonneg (c15Rel x)

theorem c15Norm_mul (x y : Cyc15) : c15Norm (c15Mul x y) = c15Norm x * c15Norm y := by
  dsimp [c15Norm]; rw [c15Rel_mul, cyc5Norm_mul]

theorem c15Norm_pow (x : Cyc15) (k : ℕ) : c15Norm (c15Pow x k) = (c15Norm x) ^ k := by
  induction k with
  | zero => simp [c15Pow]; decide
  | succ k ih => rw [c15Pow, c15Norm_mul, ih, pow_succ]

theorem c15TrPos_nonneg (x : Cyc15) : 0 ≤ c15TrPos x := by
  dsimp [c15TrPos]
  linarith [cyc5Q5_nonneg x.1, cyc5Q5_nonneg x.2, cyc5Q5_nonneg (cyc5Sub x.1 x.2)]

theorem c15TrPos_sumSq_le (x : Cyc15) :
    (x.1.1 ^ 2 + x.1.2.1 ^ 2 + x.1.2.2.1 ^ 2 + x.1.2.2.2 ^ 2 +
      x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2.1 ^ 2 + x.2.2.2.2 ^ 2) ≤ c15TrPos x := by
  have h1 := cyc5Q5_sumSq_le x.1
  have h2 := cyc5Q5_sumSq_le x.2
  have h3 := cyc5Q5_nonneg (cyc5Sub x.1 x.2)
  dsimp [c15TrPos]
  nlinarith

theorem c15TrPos_eq_zero_iff (x : Cyc15) : c15TrPos x = 0 ↔ x = c15Zero := by
  constructor
  · intro h
    have h1 := cyc5Q5_nonneg x.1
    have h2 := cyc5Q5_nonneg x.2
    have h3 := cyc5Q5_nonneg (cyc5Sub x.1 x.2)
    dsimp [c15TrPos] at h
    have q1 : cyc5Q5 x.1 = 0 := by omega
    have q2 : cyc5Q5 x.2 = 0 := by omega
    rw [cyc5Q5_eq_zero_iff] at q1 q2
    rcases x with ⟨u, v⟩; dsimp only at q1 q2; subst q1 q2; rfl
  · rintro rfl; rfl

theorem c15TrPos_scale (k : ℤ) (x : Cyc15) : c15TrPos (c15Scale k x) = k * k * c15TrPos x := by
  dsimp [c15TrPos, c15Scale]
  have hsub : cyc5Sub (cyc5Scale k x.1) (cyc5Scale k x.2) = cyc5Scale k (cyc5Sub x.1 x.2) := by
    dsimp [cyc5Sub, cyc5Scale]; ext <;> ring
  rw [hsub, cyc5Q5_scale, cyc5Q5_scale, cyc5Q5_scale]; ring

theorem c15TrPos_neg (x : Cyc15) : c15TrPos (c15Neg x) = c15TrPos x := by
  have h : c15Neg x = c15Scale (-1) x := by
    dsimp [c15Neg, c15Scale, cyc5Neg, cyc5Scale]; ext <;> ring
  rw [h, c15TrPos_scale]; ring

theorem c15TrPos_zeta_isometry (x : Cyc15) : c15TrPos (c15Mul c15Zeta x) = c15TrPos x := by
  rcases x with ⟨u, v⟩
  have hz_mul : c15Mul c15Zeta (u, v) =
      (cyc5Sub (cyc5Mul (0, 0, -1, 0) u) (cyc5Mul (0, 0, -1, 0) v),
       cyc5Sub (cyc5Add (cyc5Mul (0, 0, -1, 0) v) (cyc5Mul (0, 0, -1, 0) u))
         (cyc5Mul (0, 0, -1, 0) v)) := rfl
  have hz_eq : cyc5Mul (0, 0, -1, 0) (cyc5Sub u v) =
      cyc5Sub (cyc5Mul (0, 0, -1, 0) u) (cyc5Mul (0, 0, -1, 0) v) := cyc5Mul_sub _ u v
  have hw_eq : cyc5Sub (cyc5Add (cyc5Mul (0, 0, -1, 0) v) (cyc5Mul (0, 0, -1, 0) u))
      (cyc5Mul (0, 0, -1, 0) v) = cyc5Mul (0, 0, -1, 0) u := by
    dsimp [cyc5Sub, cyc5Add]; ext <;> ring
  have hd_eq : cyc5Sub (cyc5Mul (0, 0, -1, 0) (cyc5Sub u v)) (cyc5Mul (0, 0, -1, 0) u) =
      cyc5Mul (0, 0, -1, 0) (cyc5Neg v) := by
    rw [← cyc5Mul_sub]; congr 1; dsimp [cyc5Sub, cyc5Neg]; ext <;> ring
  have hrot : ∀ a : Cyc5, cyc5Q5 (cyc5Mul (0, 0, -1, 0) a) = cyc5Q5 a := by
    intro a; dsimp [cyc5Q5, cyc5Mul]; ring
  rw [hz_mul]
  dsimp [c15TrPos]
  rw [← hz_eq, hw_eq, hd_eq, hrot, hrot, hrot]
  have hneg_q : cyc5Q5 (cyc5Neg v) = cyc5Q5 v := by dsimp [cyc5Q5, cyc5Neg]; ring
  rw [hneg_q]; ring

theorem c15_galois_tower_structure :
    (∀ x : Cyc15, (c15Sigma2)^[4] x = x) ∧
    (∀ x : Cyc15, (c15Sigma11)^[2] x = x) ∧
    (∀ x : Cyc15, c15Sigma2 (c15Sigma11 x) = c15Sigma11 (c15Sigma2 x)) ∧
    c15Sigma2 c15Zeta = c15Pow c15Zeta 2 ∧
    c15Sigma11 c15Zeta = c15Pow c15Zeta 11 ∧
    c15Sigma11 c15Phi = c15Phi ∧
    c15Sigma11 c15Zeta5 = c15Zeta5 ∧
    c15Sigma2 (c15Sigma2 c15Omega) = c15Omega ∧
    c15Sigma11 c15Sqrt5 = c15Sqrt5 ∧
    c15Sigma2 (c15Sigma2 c15SqrtNeg3) = c15SqrtNeg3 := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rintro ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
    dsimp [Nat.iterate, c15Sigma2, cyc5Sigma2, cyc5Sub, cyc5Neg]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring
  · rintro ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
    dsimp [Nat.iterate, c15Sigma11, cyc5Sub, cyc5Neg]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring
  · rintro ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
    dsimp [c15Sigma2, c15Sigma11, cyc5Sigma2, cyc5Sub, cyc5Neg]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring

/-- Coordinate-wise `(2)` divisibility check in `ℤ[ζ_{15}]`. -/
def c15IsEven (x : Cyc15) : Bool :=
  (x.1.1 % 2 == 0) && (x.1.2.1 % 2 == 0) && (x.1.2.2.1 % 2 == 0) && (x.1.2.2.2 % 2 == 0) &&
  (x.2.1 % 2 == 0) && (x.2.2.1 % 2 == 0) && (x.2.2.2.1 % 2 == 0) && (x.2.2.2.2 % 2 == 0)

def c15Div2 (x : Cyc15) : Cyc15 :=
  ((x.1.1 / 2, x.1.2.1 / 2, x.1.2.2.1 / 2, x.1.2.2.2 / 2),
   (x.2.1 / 2, x.2.2.1 / 2, x.2.2.2.1 / 2, x.2.2.2.2 / 2))

/-- Divisibility check by ramified `π_3 = 1 - ω` (`N_8(π_3) = 81`): `3 ∣ (u_i + v_i)` for `i ∈ 0..3`. -/
def c15IsDivPi3 (x : Cyc15) : Bool :=
  ((x.1.1 + x.2.1) % 3 == 0) && ((x.1.2.1 + x.2.2.1) % 3 == 0) &&
  ((x.1.2.2.1 + x.2.2.2.1) % 3 == 0) && ((x.1.2.2.2 + x.2.2.2.2) % 3 == 0)

/-- Exact quotient by `1 - ω` via `(u + v ω)(2 + ω) / 3 = ((2u - v)/3, (u + v)/3)`. -/
def c15DivPi3 (x : Cyc15) : Cyc15 :=
  (((2 * x.1.1 - x.2.1) / 3, (2 * x.1.2.1 - x.2.2.1) / 3,
    (2 * x.1.2.2.1 - x.2.2.2.1) / 3, (2 * x.1.2.2.2 - x.2.2.2.2) / 3),
   ((x.1.1 + x.2.1) / 3, (x.1.2.1 + x.2.2.1) / 3,
    (x.1.2.2.1 + x.2.2.2.1) / 3, (x.1.2.2.2 + x.2.2.2.2) / 3))

def c15Div3 (x : Cyc15) : Cyc15 :=
  ((x.1.1 / 3, x.1.2.1 / 3, x.1.2.2.1 / 3, x.1.2.2.2 / 3),
   (x.2.1 / 3, x.2.2.1 / 3, x.2.2.2.1 / 3, x.2.2.2.2 / 3))

theorem c15IsDivPi3_iff (x : Cyc15) :
    c15IsDivPi3 x = true ↔
      (x.1.1 + x.2.1) % 3 = 0 ∧ (x.1.2.1 + x.2.2.1) % 3 = 0 ∧
      (x.1.2.2.1 + x.2.2.2.1) % 3 = 0 ∧ (x.1.2.2.2 + x.2.2.2.2) % 3 = 0 := by
  dsimp [c15IsDivPi3]
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem c15Pi3_mul_divPi3 {x : Cyc15} (hx : c15IsDivPi3 x = true) :
    c15Mul c15Pi3 (c15DivPi3 x) = x := by
  rcases (c15IsDivPi3_iff x).mp hx with ⟨h0, h1, h2, h3⟩
  rcases x with ⟨⟨u0, u1, u2, u3⟩, ⟨v0, v1, v2, v3⟩⟩
  dsimp only at h0 h1 h2 h3
  dsimp [c15Mul, c15Pi3, c15DivPi3, cyc5Mul, cyc5Sub, cyc5Add, cyc5One]
  rw [Prod.mk.injEq]; constructor <;> ext <;> dsimp only <;> omega

private theorem cyc5_sq_mod3_eq_zero_iff (r0 r1 r2 r3 : ℤ)
    (hr0 : 0 ≤ r0 ∧ r0 ≤ 2) (hr1 : 0 ≤ r1 ∧ r1 ≤ 2)
    (hr2 : 0 ≤ r2 ∧ r2 ≤ 2) (hr3 : 0 ≤ r3 ∧ r3 ≤ 2)
    (hsq : (cyc5Mul (r0, r1, r2, r3) (r0, r1, r2, r3)).1 % 3 = 0 ∧
           (cyc5Mul (r0, r1, r2, r3) (r0, r1, r2, r3)).2.1 % 3 = 0 ∧
           (cyc5Mul (r0, r1, r2, r3) (r0, r1, r2, r3)).2.2.1 % 3 = 0 ∧
           (cyc5Mul (r0, r1, r2, r3) (r0, r1, r2, r3)).2.2.2 % 3 = 0) :
    r0 = 0 ∧ r1 = 0 ∧ r2 = 0 ∧ r3 = 0 := by
  have hall : checkNatLt 81 (fun m =>
      let b0 : ℤ := (m % 3 : ℕ)
      let b1 : ℤ := ((m / 3) % 3 : ℕ)
      let b2 : ℤ := ((m / 9) % 3 : ℕ)
      let b3 : ℤ := ((m / 27) % 3 : ℕ)
      let sq := cyc5Mul (b0, b1, b2, b3) (b0, b1, b2, b3)
      decide (sq.1 % 3 = 0 ∧ sq.2.1 % 3 = 0 ∧ sq.2.2.1 % 3 = 0 ∧ sq.2.2.2 % 3 = 0 →
        b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0)) = true := by
    decide
  have hsound := checkNatLt_sound hall
  set m : ℕ := r0.toNat + 3 * r1.toNat + 9 * r2.toNat + 27 * r3.toNat
  have hm : m < 81 := by omega
  have hb : (m % 3 : ℕ) = r0 ∧ ((m / 3) % 3 : ℕ) = r1 ∧
      ((m / 9) % 3 : ℕ) = r2 ∧ ((m / 27) % 3 : ℕ) = r3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have hres := hsound m hm
  simp only [decide_eq_true_eq] at hres
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2] at hres
  exact hres hsq

theorem c15Norm_eq_zero_iff (x : Cyc15) : c15Norm x = 0 ↔ x = c15Zero := by
  constructor
  · have hind : ∀ n : ℕ, ∀ z : Cyc15, (c15TrPos z).natAbs = n → c15Norm z = 0 → z = c15Zero := by
      intro n; induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro z hn hnorm
        by_cases hz0 : z = c15Zero
        · exact hz0
        · have hdiv_step : ∀ w : Cyc15, c15Norm w = 0 →
              ∃ w' : Cyc15, w = c15Mul c15Pi3 w' ∧ c15Norm w' = 0 := by
            intro w hw
            have hrel0 : c15Rel w = cyc5Zero := (cyc5Norm_eq_zero_iff (c15Rel w)).mp hw
            rcases w with ⟨u, v⟩
            have huv_id : cyc5Mul (cyc5Add u v) (cyc5Add u v) =
                cyc5Add (cyc5Add (cyc5Sub (cyc5Mul u u) (cyc5Mul u v)) (cyc5Mul v v))
                  (cyc5Scale 3 (cyc5Mul u v)) := by
              dsimp [cyc5Mul, cyc5Add, cyc5Sub, cyc5Scale]; ext <;> ring
            have hrel_uv : cyc5Add (cyc5Sub (cyc5Mul u u) (cyc5Mul u v)) (cyc5Mul v v) = cyc5Zero :=
              hrel0
            rw [hrel_uv, show ∀ a : Cyc5, cyc5Add cyc5Zero a = a by
              intro a; dsimp [cyc5Add, cyc5Zero]; ext <;> ring] at huv_id
            rcases u with ⟨u0, u1, u2, u3⟩; rcases v with ⟨v0, v1, v2, v3⟩
            set s0 := u0 + v0; set s1 := u1 + v1; set s2 := u2 + v2; set s3 := u3 + v3
            set r0 := s0 % 3; set r1 := s1 % 3; set r2 := s2 % 3; set r3 := s3 % 3
            have hs_mod : (cyc5Mul (r0, r1, r2, r3) (r0, r1, r2, r3)).1 % 3 = 0 ∧
                (cyc5Mul (r0, r1, r2, r3) (r0, r1, r2, r3)).2.1 % 3 = 0 ∧
                (cyc5Mul (r0, r1, r2, r3) (r0, r1, r2, r3)).2.2.1 % 3 = 0 ∧
                (cyc5Mul (r0, r1, r2, r3) (r0, r1, r2, r3)).2.2.2 % 3 = 0 := by
              set q0 := s0 / 3; set q1 := s1 / 3; set q2 := s2 / 3; set q3 := s3 / 3
              have hq0 : s0 = 3 * q0 + r0 := by omega
              have hq1 : s1 = 3 * q1 + r1 := by omega
              have hq2 : s2 = 3 * q2 + r2 := by omega
              have hq3 : s3 = 3 * q3 + r3 := by omega
              have heq_add : cyc5Add (u0, u1, u2, u3) (v0, v1, v2, v3) = (s0, s1, s2, s3) := rfl
              rw [heq_add, hq0, hq1, hq2, hq3] at huv_id
              have h3diff : cyc5Mul (3 * q0 + r0, 3 * q1 + r1, 3 * q2 + r2, 3 * q3 + r3)
                  (3 * q0 + r0, 3 * q1 + r1, 3 * q2 + r2, 3 * q3 + r3) =
                  cyc5Add (cyc5Scale 3 (cyc5Add
                    (cyc5Scale 3 (cyc5Mul (q0, q1, q2, q3) (q0, q1, q2, q3)))
                    (cyc5Scale 2 (cyc5Mul (q0, q1, q2, q3) (r0, r1, r2, r3)))))
                    (cyc5Mul (r0, r1, r2, r3) (r0, r1, r2, r3)) := by
                dsimp [cyc5Mul, cyc5Add, cyc5Scale]; ext <;> ring
              rw [h3diff] at huv_id
              rcases cyc5Add (cyc5Scale 3 (cyc5Mul (q0, q1, q2, q3) (q0, q1, q2, q3)))
                (cyc5Scale 2 (cyc5Mul (q0, q1, q2, q3) (r0, r1, r2, r3))) with ⟨w0, w1, w2, w3⟩
              rcases cyc5Mul (u0, u1, u2, u3) (v0, v1, v2, v3) with ⟨z0, z1, z2, z3⟩
              have h0 := congrArg Prod.fst huv_id
              have h1 := congrArg (fun a => a.2.1) huv_id
              have h2 := congrArg (fun a => a.2.2.1) huv_id
              have h3 := congrArg (fun a => a.2.2.2) huv_id
              dsimp [cyc5Add, cyc5Scale] at h0 h1 h2 h3
              exact ⟨by omega, by omega, by omega, by omega⟩
            have hrz := cyc5_sq_mod3_eq_zero_iff r0 r1 r2 r3 (by omega) (by omega) (by omega) (by omega) hs_mod
            rcases hrz with ⟨hrz0, hrz1, hrz2, hrz3⟩
            dsimp only [r0, r1, r2, r3, s0, s1, s2, s3] at hrz0 hrz1 hrz2 hrz3
            have hdiv : c15IsDivPi3 ((u0, u1, u2, u3), (v0, v1, v2, v3)) = true := by
              rw [c15IsDivPi3_iff]
              exact ⟨by omega, by omega, by omega, by omega⟩
            refine ⟨c15DivPi3 ((u0, u1, u2, u3), (v0, v1, v2, v3)), (c15Pi3_mul_divPi3 hdiv).symm, ?_⟩
            have hnm := congrArg c15Norm (c15Pi3_mul_divPi3 hdiv)
            rw [c15Norm_mul, show c15Norm c15Pi3 = 81 by decide, hw] at hnm
            omega
          rcases hdiv_step z hnorm with ⟨z1, rfl, h1⟩
          rcases hdiv_step z1 h1 with ⟨z2, rfl, _⟩
          have hpi2 : c15Mul c15Pi3 (c15Mul c15Pi3 z2) =
              c15Scale 3 (c15Div3 (c15Mul c15Pi3 (c15Mul c15Pi3 z2))) := by
            have hpi_sq : c15Mul c15Pi3 c15Pi3 = c15Scale (-3) c15Omega := by decide
            rw [← c15Mul_assoc, hpi_sq, c15Mul_scale_left]
            set m_z := c15Mul c15Omega z2
            rcases m_z with ⟨⟨m0, m1, m2, m3⟩, ⟨n0, n1, n2, n3⟩⟩
            dsimp [c15Scale, c15Div3, cyc5Scale]; rw [Prod.mk.injEq]; constructor <;> ext <;> dsimp only <;> omega
          have hnorm_d3 : c15Norm (c15Div3 (c15Mul c15Pi3 (c15Mul c15Pi3 z2))) = 0 := by
            have h3m : c15Scale 3 (c15Div3 (c15Mul c15Pi3 (c15Mul c15Pi3 z2))) =
                c15Mul (c15Scale 3 c15One) (c15Div3 (c15Mul c15Pi3 (c15Mul c15Pi3 z2))) := by
              rw [c15Mul_scale_left, c15Mul_one_left]
            have hnm := congrArg c15Norm hpi2
            rw [hnorm, h3m, c15Norm_mul, show c15Norm (c15Scale 3 c15One) = 6561 by decide] at hnm
            omega
          have hT_pos : 0 < c15TrPos (c15Mul c15Pi3 (c15Mul c15Pi3 z2)) := by
            have hnn := c15TrPos_nonneg (c15Mul c15Pi3 (c15Mul c15Pi3 z2))
            have hw_nz : c15Mul c15Pi3 (c15Mul c15Pi3 z2) ≠ c15Zero := hz0
            have hne : c15TrPos (c15Mul c15Pi3 (c15Mul c15Pi3 z2)) ≠ 0 :=
              fun h => hw_nz ((c15TrPos_eq_zero_iff _).mp h)
            omega
          have hT_d3 : 9 * c15TrPos (c15Div3 (c15Mul c15Pi3 (c15Mul c15Pi3 z2))) =
              c15TrPos (c15Mul c15Pi3 (c15Mul c15Pi3 z2)) := by
            have hs := c15TrPos_scale 3 (c15Div3 (c15Mul c15Pi3 (c15Mul c15Pi3 z2)))
            rw [← hpi2] at hs; linarith
          change (c15TrPos (c15Mul c15Pi3 (c15Mul c15Pi3 z2))).natAbs = n at hn
          have hT_nn := c15TrPos_nonneg (c15Div3 (c15Mul c15Pi3 (c15Mul c15Pi3 z2)))
          have hnat : (c15TrPos (c15Div3 (c15Mul c15Pi3 (c15Mul c15Pi3 z2)))).natAbs < n := by omega
          have hdz := ih _ hnat _ rfl hnorm_d3
          rw [hpi2, hdz]; decide
    intro hx; exact hind (c15TrPos x).natAbs x rfl hx
  · rintro rfl; decide

theorem c15Mul_cancel_left {c a b : Cyc15} (hc : c ≠ c15Zero) (h : c15Mul c a = c15Mul c b) :
    a = b := by
  have hmul_sub : ∀ x y z : Cyc15, c15Mul x (c15Sub y z) = c15Sub (c15Mul x y) (c15Mul x z) := by
    rintro ⟨u1, v1⟩ ⟨u2, v2⟩ ⟨u3, v3⟩
    dsimp [c15Mul, c15Sub]; simp only [cyc5Mul_sub]
    rcases cyc5Mul u1 u2 with ⟨a0, a1, a2, a3⟩
    rcases cyc5Mul u1 u3 with ⟨b0, b1, b2, b3⟩
    rcases cyc5Mul v1 v2 with ⟨c0, c1, c2, c3⟩
    rcases cyc5Mul v1 v3 with ⟨d0, d1, d2, d3⟩
    rcases cyc5Mul u1 v2 with ⟨e0, e1, e2, e3⟩
    rcases cyc5Mul u1 v3 with ⟨f0, f1, f2, f3⟩
    rcases cyc5Mul v1 u2 with ⟨g0, g1, g2, g3⟩
    rcases cyc5Mul v1 u3 with ⟨h0, h1, h2, h3⟩
    dsimp [cyc5Sub, cyc5Add]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring
  have hsub_self : ∀ z : Cyc15, c15Sub z z = c15Zero := by
    rintro ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
    dsimp [c15Sub, cyc5Sub, c15Zero, cyc5Zero]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring
  have hsub : c15Mul c (c15Sub a b) = c15Zero := by rw [hmul_sub, h, hsub_self]
  have hnm : c15Norm c * c15Norm (c15Sub a b) = 0 := by rw [← c15Norm_mul, hsub]; rfl
  have hc_pos : 0 < c15Norm c := by
    have hn := c15Norm_nonneg c
    have hne : c15Norm c ≠ 0 := fun hz => hc ((c15Norm_eq_zero_iff c).mp hz)
    omega
  have hab_norm : c15Norm (c15Sub a b) = 0 := by
    nlinarith only [hc_pos, hnm, c15Norm_nonneg (c15Sub a b)]
  have hab0 := (c15Norm_eq_zero_iff (c15Sub a b)).mp hab_norm
  have hadd_sub : a = c15Add (c15Sub a b) b := by
    rcases a with ⟨⟨a0, a1, a2, a3⟩, ⟨a4, a5, a6, a7⟩⟩
    rcases b with ⟨⟨b0, b1, b2, b3⟩, ⟨b4, b5, b6, b7⟩⟩
    dsimp [c15Add, c15Sub, cyc5Add, cyc5Sub]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring
  have hzero_add : c15Add c15Zero b = b := by
    rcases b with ⟨⟨b0, b1, b2, b3⟩, ⟨b4, b5, b6, b7⟩⟩
    dsimp [c15Add, c15Zero, cyc5Add, cyc5Zero]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring
  rw [hadd_sub, hab0, hzero_add]

/-- Core arithmetic dichotomy, `30` torsion units, `(2)` splitting `𝔽_{16} × 𝔽_{16}`, `𝒪_{-15}` principalization, and `(3)` ramification in `ℤ[ζ_{15}]`. -/
theorem c15_octic_structure_and_dichotomy :
    c15Add (c15Sub (c15Add (c15Sub (c15Add (c15Sub (c15Pow c15Zeta 8) (c15Pow c15Zeta 7))
      (c15Pow c15Zeta 5)) (c15Pow c15Zeta 4)) (c15Pow c15Zeta 3)) c15Zeta) c15One = c15Zero ∧
    c15Pow c15Zeta 3 = c15Zeta5 ∧
    c15Pow c15Zeta 5 = c15Omega ∧
    c15Add (c15Add (c15Mul c15Omega c15Omega) c15Omega) c15One = c15Zero ∧
    c15Mul c15Sqrt5 c15Sqrt5 = c15Scale 5 c15One ∧
    c15Mul c15SqrtNeg3 c15SqrtNeg3 = c15Scale (-3) c15One ∧
    (∀ k : ℕ, k < 30 → c15Norm (c15Pow (c15Neg c15Zeta) k) = 1 ∧
      c15Pow (c15Pow (c15Neg c15Zeta) k) 30 = c15One) ∧
    (c15Norm (c15Sub c15One c15Zeta) = 1 ∧ c15Norm c15QInv = 1 ∧
      c15Mul (c15Sub c15One c15Zeta) c15QInv = c15One) ∧
    (c15Norm c15E1 = 16 ∧ c15Norm c15E2 = 16 ∧
      c15IsEven (c15Sub (c15Add c15E1 c15E2) c15One) = true ∧
      c15IsEven (c15Mul c15E1 c15E2) = true ∧
      c15IsEven (c15Sub (c15Mul c15E1 c15E1) c15E1) = true ∧
      c15IsEven (c15Sub (c15Mul c15E2 c15E2) c15E2) = true ∧
      c15IsEven c15E1 = false ∧ c15IsEven c15E2 = false ∧
      c15IsEven (c15Sub c15E1 c15E2) = false) ∧
    (c15Add (c15Sub (c15Mul c15O15Alpha c15O15Alpha) c15O15Alpha) (c15Scale 4 c15One) = c15Zero ∧
      c15Mul c15E1 c15Cof2 = c15Scale 2 c15One ∧
      c15Mul c15E1 (c15Add c15One (c15Mul c15Phi (c15Mul c15Omega c15Cof2))) = c15O15Alpha) ∧
    (c15Mul c15Pi3 c15Pi3Cof = c15Scale 3 c15One ∧
      c15Mul c15Pi3 c15Pi3 = c15Scale (-3) c15Omega ∧
      c15Norm c15Pi3 = 81) := by
  have hpow_mul : ∀ (x : Cyc15) (a b : ℕ), c15Pow (c15Pow x a) b = c15Pow x (a * b) := by
    intro x a b; induction b with
    | zero => simp [c15Pow]
    | succ b ih => rw [c15Pow, ih, ← c15Pow_add, Nat.mul_succ]
  have hz6 : c15Pow (c15Neg c15Zeta) 6 = ((0, 0, 1, 0), cyc5Zero) := by decide
  have h65 : c15Pow ((0, 0, 1, 0), cyc5Zero) 5 = c15One := by decide
  have hz30 : c15Pow (c15Neg c15Zeta) 30 = c15One := by
    rw [show (30 : ℕ) = 6 * 5 from rfl, ← hpow_mul, hz6, h65]
  have hone_pow : ∀ n : ℕ, c15Pow c15One n = c15One := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [c15Pow, ih, c15Mul_one_left]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_,
    ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩⟩
  intro k hk
  refine ⟨?_, ?_⟩
  · rw [c15Norm_pow, show c15Norm (c15Neg c15Zeta) = 1 by decide, one_pow]
  · rw [hpow_mul, Nat.mul_comm, ← hpow_mul, hz30, hone_pow]

/-! ### Collatz Dynamics in `ℤ[ζ_{15}]`: `mod (1 - ω)` (`N = 81`) vs `mod 2` (`N = 256`) -/

/-- Balanced mod-3 repair lift in `{-1, 0, 1}` satisfying `3 ∣ (s + r)`. -/
def c15Fix3Int (s : ℤ) : ℤ :=
  if s % 3 = 0 then 0 else if s % 3 = 1 then -1 else 1

/-- Canonical `{-1, 0, 1}^4 ⊂ ℤ[ζ_5]` residue representative lifting `-y mod (1 - ω)`. -/
def c15ModPi3Fix (y : Cyc15) : Cyc15 :=
  ((c15Fix3Int (y.1.1 + y.2.1), c15Fix3Int (y.1.2.1 + y.2.2.1),
    c15Fix3Int (y.1.2.2.1 + y.2.2.2.1), c15Fix3Int (y.1.2.2.2 + y.2.2.2.2)),
   cyc5Zero)

/-- Normalized `mod (1 - ω)` (`N_8 = 81`) Collatz step in `ℤ[ζ_{15}]`. -/
def c15ModPi3Step (m x : Cyc15) : Cyc15 :=
  if c15IsDivPi3 x then c15DivPi3 x
  else c15DivPi3 (c15Add (c15Mul m x) (c15ModPi3Fix (c15Mul m x)))

private def c15PairNorm (a b : ℤ) : ℤ := a * a - a * b + b * b

private def c15PairStep (a b : ℤ) : ℤ × ℤ :=
  let r := c15Fix3Int (a + b)
  ((2 * (a + r) - b) / 3, (a + r + b) / 3)

private def c15QuadSum (x : Cyc15) : ℤ :=
  c15PairNorm x.1.1 x.2.1 + c15PairNorm x.1.2.1 x.2.2.1 +
    c15PairNorm x.1.2.2.1 x.2.2.2.1 + c15PairNorm x.1.2.2.2 x.2.2.2.2

private theorem c15PairNorm_nonneg (a b : ℤ) : 0 ≤ c15PairNorm a b := by
  dsimp [c15PairNorm]; nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]

private theorem c15QuadSum_nonneg (x : Cyc15) : 0 ≤ c15QuadSum x := by
  dsimp [c15QuadSum]
  linarith [c15PairNorm_nonneg x.1.1 x.2.1, c15PairNorm_nonneg x.1.2.1 x.2.2.1,
    c15PairNorm_nonneg x.1.2.2.1 x.2.2.2.1, c15PairNorm_nonneg x.1.2.2.2 x.2.2.2.2]

private theorem c15PairStep_norm_lt {a b : ℤ} (hq : 2 ≤ c15PairNorm a b) :
    c15PairNorm (c15PairStep a b).1 (c15PairStep a b).2 < c15PairNorm a b := by
  dsimp [c15PairStep, c15PairNorm] at hq ⊢
  set r := c15Fix3Int (a + b)
  have hr_spec : (a + r + b) % 3 = 0 ∧ (r = 0 ∨ r = -1 ∨ r = 1) := by
    dsimp [r, c15Fix3Int]; split_ifs <;> omega
  set p := (2 * (a + r) - b) / 3
  set q := (a + r + b) / 3
  have hp3 : 3 * p = 2 * (a + r) - b := by omega
  have hq3 : 3 * q = a + r + b := by omega
  have hid : 9 * (p * p - p * q + q * q) = 3 * ((a + r) * (a + r) - (a + r) * b + b * b) := by
    rw [show 9 * (p * p - p * q + q * q) = (3 * p) ^ 2 - (3 * p) * (3 * q) + (3 * q) ^ 2 by ring,
      hp3, hq3]
    ring
  have hlin : 3 * (p * p - p * q + q * q) = a * a - a * b + b * b + r * (2 * a - b) + r * r := by
    linarith
  have hbnd : (2 * a - b) ^ 2 ≤ 4 * (a * a - a * b + b * b) := by
    nlinarith [sq_nonneg b]
  have hQ : 4 * (a * a - a * b + b * b) < (2 * (a * a - a * b + b * b) - 1) ^ 2 := by
    nlinarith
  have hsq : (2 * a - b) ^ 2 < (2 * (a * a - a * b + b * b) - 1) ^ 2 := lt_of_le_of_lt hbnd hQ
  have hQpos : 3 ≤ 2 * (a * a - a * b + b * b) - 1 := by omega
  have habs1 : -(2 * (a * a - a * b + b * b) - 1) < 2 * a - b := by
    by_contra h; nlinarith
  have habs2 : 2 * a - b < 2 * (a * a - a * b + b * b) - 1 := by
    by_contra h; nlinarith
  rcases hr_spec.2 with h0 | hm1 | hp1
  · rw [h0] at hlin; omega
  · rw [hm1] at hlin; omega
  · rw [hp1] at hlin; omega

private theorem c15PairStep_small_box :
    ∀ x y : ℤ, (-1 ≤ x ∧ x ≤ 1) → (-1 ≤ y ∧ y ≤ 1) → c15PairNorm x y ≤ 1 →
      c15PairNorm (c15PairStep x y).1 (c15PairStep x y).2 ≤ c15PairNorm x y ∧
      ((c15PairStep (c15PairStep x y).1 (c15PairStep x y).2).1 =
        (c15PairStep (c15PairStep x y).1 (c15PairStep x y).2).2 ∧
       -1 ≤ (c15PairStep (c15PairStep x y).1 (c15PairStep x y).2).1 ∧
       (c15PairStep (c15PairStep x y).1 (c15PairStep x y).2).1 ≤ 1) ∧
      ((c15PairStep (-(c15PairStep (-x) (-y)).1) (-(c15PairStep (-x) (-y)).2)).1 =
        (c15PairStep (-(c15PairStep (-x) (-y)).1) (-(c15PairStep (-x) (-y)).2)).2 ∧
       -1 ≤ (c15PairStep (-(c15PairStep (-x) (-y)).1) (-(c15PairStep (-x) (-y)).2)).1 ∧
       (c15PairStep (-(c15PairStep (-x) (-y)).1) (-(c15PairStep (-x) (-y)).2)).1 ≤ 1) := by
  have hall : checkNatLt 9 (fun m =>
      let x : ℤ := (m % 3 : ℕ) - 1
      let y : ℤ := (m / 3 : ℕ) - 1
      let p2 := c15PairStep (c15PairStep x y).1 (c15PairStep x y).2
      let q1 := c15PairStep (-x) (-y)
      let q2 := c15PairStep (-q1.1) (-q1.2)
      decide (c15PairNorm x y ≤ 1 →
        c15PairNorm (c15PairStep x y).1 (c15PairStep x y).2 ≤ c15PairNorm x y ∧
        (p2.1 = p2.2 ∧ -1 ≤ p2.1 ∧ p2.1 ≤ 1) ∧
        (q2.1 = q2.2 ∧ -1 ≤ q2.1 ∧ q2.1 ≤ 1))) = true := by
    decide
  have hsound := checkNatLt_sound hall
  intro x y hx hy hq
  set m : ℕ := (x + 1).toNat + 3 * (y + 1).toNat
  have hm : m < 9 := by omega
  have hx_eq : ((m % 3 : ℕ) : ℤ) - 1 = x := by omega
  have hy_eq : ((m / 3 : ℕ) : ℤ) - 1 = y := by omega
  have hres := hsound m hm
  simp only [decide_eq_true_eq] at hres
  rw [hx_eq, hy_eq] at hres
  exact hres hq

private theorem c15PairStep_norm_le_one {a b : ℤ} (hq : c15PairNorm a b ≤ 1) :
    -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 ∧
      c15PairNorm (c15PairStep a b).1 (c15PairStep a b).2 ≤ c15PairNorm a b := by
  dsimp [c15PairNorm] at hq
  have hb2 : 3 * b * b ≤ 4 := by nlinarith [sq_nonneg (2 * a - b)]
  have hb_bnd : -1 ≤ b ∧ b ≤ 1 := ⟨by by_contra h; nlinarith, by by_contra h; nlinarith⟩
  have ha2 : (2 * a - b) ^ 2 ≤ 4 := by nlinarith [sq_nonneg b]
  have ha_bnd : -1 ≤ a ∧ a ≤ 1 := ⟨by by_contra h; nlinarith, by by_contra h; nlinarith⟩
  exact ⟨ha_bnd.1, ha_bnd.2, hb_bnd.1, hb_bnd.2, (c15PairStep_small_box a b ha_bnd hb_bnd hq).1⟩

private theorem c15ModPi3Step_one_pairs (x : Cyc15) :
    c15ModPi3Step c15One x =
      ((c15PairStep x.1.1 x.2.1 |>.1, c15PairStep x.1.2.1 x.2.2.1 |>.1,
        c15PairStep x.1.2.2.1 x.2.2.2.1 |>.1, c15PairStep x.1.2.2.2 x.2.2.2.2 |>.1),
       (c15PairStep x.1.1 x.2.1 |>.2, c15PairStep x.1.2.1 x.2.2.1 |>.2,
        c15PairStep x.1.2.2.1 x.2.2.2.1 |>.2, c15PairStep x.1.2.2.2 x.2.2.2.2 |>.2)) := by
  rcases hdiv : c15IsDivPi3 x with _ | _
  · unfold c15ModPi3Step
    simp only [hdiv, Bool.false_eq_true, ↓reduceIte, c15Mul_one_left]
    rcases x with ⟨⟨u0, u1, u2, u3⟩, ⟨v0, v1, v2, v3⟩⟩
    dsimp [c15DivPi3, c15Add, c15ModPi3Fix, c15PairStep, cyc5Add, cyc5Zero]
    simp only [add_zero]
  · unfold c15ModPi3Step
    simp only [hdiv, ↓reduceIte]
    rcases (c15IsDivPi3_iff x).mp hdiv with ⟨h0, h1, h2, h3⟩
    rcases x with ⟨⟨u0, u1, u2, u3⟩, ⟨v0, v1, v2, v3⟩⟩
    dsimp only at h0 h1 h2 h3
    dsimp [c15DivPi3, c15PairStep, c15Fix3Int]
    simp only [h0, h1, h2, h3, ↓reduceIte, add_zero]

private theorem c15ModPi3_one_reaches_small (x : Cyc15) :
    ∃ k : ℕ, c15PairNorm ((c15ModPi3Step c15One)^[k] x).1.1 ((c15ModPi3Step c15One)^[k] x).2.1 ≤ 1 ∧
      c15PairNorm ((c15ModPi3Step c15One)^[k] x).1.2.1 ((c15ModPi3Step c15One)^[k] x).2.2.1 ≤ 1 ∧
      c15PairNorm ((c15ModPi3Step c15One)^[k] x).1.2.2.1 ((c15ModPi3Step c15One)^[k] x).2.2.2.1 ≤ 1 ∧
      c15PairNorm ((c15ModPi3Step c15One)^[k] x).1.2.2.2 ((c15ModPi3Step c15One)^[k] x).2.2.2.2 ≤ 1 := by
  have hind : ∀ n : ℕ, ∀ z : Cyc15, (c15QuadSum z).natAbs = n →
      ∃ k : ℕ,
        c15PairNorm ((c15ModPi3Step c15One)^[k] z).1.1 ((c15ModPi3Step c15One)^[k] z).2.1 ≤ 1 ∧
        c15PairNorm ((c15ModPi3Step c15One)^[k] z).1.2.1 ((c15ModPi3Step c15One)^[k] z).2.2.1 ≤ 1 ∧
        c15PairNorm ((c15ModPi3Step c15One)^[k] z).1.2.2.1 ((c15ModPi3Step c15One)^[k] z).2.2.2.1 ≤ 1 ∧
        c15PairNorm ((c15ModPi3Step c15One)^[k] z).1.2.2.2 ((c15ModPi3Step c15One)^[k] z).2.2.2.2 ≤ 1 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro z hn
      by_cases hq0 : c15PairNorm z.1.1 z.2.1 ≤ 1 ∧ c15PairNorm z.1.2.1 z.2.2.1 ≤ 1 ∧
          c15PairNorm z.1.2.2.1 z.2.2.2.1 ≤ 1 ∧ c15PairNorm z.1.2.2.2 z.2.2.2.2 ≤ 1
      · exact ⟨0, hq0⟩
      · have hle : ∀ a b : ℤ,
            c15PairNorm (c15PairStep a b).1 (c15PairStep a b).2 ≤ c15PairNorm a b := by
          intro a b
          by_cases h2 : 2 ≤ c15PairNorm a b
          · exact le_of_lt (c15PairStep_norm_lt h2)
          · exact (c15PairStep_norm_le_one (by omega)).2.2.2.2
        have hstep : c15QuadSum (c15ModPi3Step c15One z) < c15QuadSum z := by
          rw [c15ModPi3Step_one_pairs]
          rcases z with ⟨⟨u0, u1, u2, u3⟩, ⟨v0, v1, v2, v3⟩⟩
          have l0 := hle u0 v0; have l1 := hle u1 v1; have l2 := hle u2 v2; have l3 := hle u3 v3
          dsimp [c15QuadSum] at hq0 ⊢
          by_cases c0 : 2 ≤ c15PairNorm u0 v0
          · have s0 := c15PairStep_norm_lt c0; linarith only [s0, l1, l2, l3]
          · by_cases c1 : 2 ≤ c15PairNorm u1 v1
            · have s1 := c15PairStep_norm_lt c1; linarith only [l0, s1, l2, l3]
            · by_cases c2 : 2 ≤ c15PairNorm u2 v2
              · have s2 := c15PairStep_norm_lt c2; linarith only [l0, l1, s2, l3]
              · have c3 : 2 ≤ c15PairNorm u3 v3 := by omega
                have s3 := c15PairStep_norm_lt c3; linarith only [l0, l1, l2, s3]
        have hann := c15QuadSum_nonneg (c15ModPi3Step c15One z)
        have hnat : (c15QuadSum (c15ModPi3Step c15One z)).natAbs < n := by omega
        rcases ih _ hnat (c15ModPi3Step c15One z) rfl with ⟨k', hk'⟩
        exact ⟨k' + 1, by simpa [Function.iterate_succ_apply] using hk'⟩
  exact hind (c15QuadSum x).natAbs x rfl

private theorem c15ModPi3_one_attractor_pair (a b : ℤ) (hq : c15PairNorm a b ≤ 1) :
    let p2 := c15PairStep (c15PairStep a b).1 (c15PairStep a b).2
    p2.1 = p2.2 ∧ -1 ≤ p2.1 ∧ p2.1 ≤ 1 := by
  have hb := c15PairStep_norm_le_one hq
  exact (c15PairStep_small_box a b ⟨hb.1, hb.2.1⟩ ⟨hb.2.2.1, hb.2.2.2.1⟩ hq).2.1

private theorem c15ModPi3_negOne_step_pairs (x : Cyc15) :
    (c15IsDivPi3 x = false → c15ModPi3Step (c15Neg c15One) x =
      ((c15PairStep (-x.1.1) (-x.2.1) |>.1, c15PairStep (-x.1.2.1) (-x.2.2.1) |>.1,
        c15PairStep (-x.1.2.2.1) (-x.2.2.2.1) |>.1, c15PairStep (-x.1.2.2.2) (-x.2.2.2.2) |>.1),
       (c15PairStep (-x.1.1) (-x.2.1) |>.2, c15PairStep (-x.1.2.1) (-x.2.2.1) |>.2,
        c15PairStep (-x.1.2.2.1) (-x.2.2.2.1) |>.2, c15PairStep (-x.1.2.2.2) (-x.2.2.2.2) |>.2))) ∧
    (c15IsDivPi3 x = true → c15ModPi3Step (c15Neg c15One) x =
      ((c15PairStep x.1.1 x.2.1 |>.1, c15PairStep x.1.2.1 x.2.2.1 |>.1,
        c15PairStep x.1.2.2.1 x.2.2.2.1 |>.1, c15PairStep x.1.2.2.2 x.2.2.2.2 |>.1),
       (c15PairStep x.1.1 x.2.1 |>.2, c15PairStep x.1.2.1 x.2.2.1 |>.2,
        c15PairStep x.1.2.2.1 x.2.2.2.1 |>.2, c15PairStep x.1.2.2.2 x.2.2.2.2 |>.2))) := by
  have hneg : c15Mul (c15Neg c15One) x = c15Neg x := by
    rcases x with ⟨⟨u0, u1, u2, u3⟩, ⟨v0, v1, v2, v3⟩⟩
    dsimp [c15Mul, c15Neg, c15One, cyc5Mul, cyc5Sub, cyc5Add, cyc5Neg, cyc5One, cyc5Zero]
    rw [Prod.mk.injEq]; constructor <;> ext <;> ring
  constructor
  · intro hne
    unfold c15ModPi3Step
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hneg]
    rcases x with ⟨⟨u0, u1, u2, u3⟩, ⟨v0, v1, v2, v3⟩⟩
    dsimp [c15DivPi3, c15Add, c15ModPi3Fix, c15PairStep, c15Neg, cyc5Add, cyc5Neg, cyc5Zero]
    simp only [add_zero]
  · intro hev
    unfold c15ModPi3Step
    simp only [hev, ↓reduceIte]
    rcases (c15IsDivPi3_iff x).mp hev with ⟨h0, h1, h2, h3⟩
    rcases x with ⟨⟨u0, u1, u2, u3⟩, ⟨v0, v1, v2, v3⟩⟩
    dsimp only at h0 h1 h2 h3
    dsimp [c15DivPi3, c15PairStep, c15Fix3Int]
    simp only [h0, h1, h2, h3, ↓reduceIte, add_zero]

private theorem c15ModPi3_negOne_reaches (x : Cyc15) :
    ∃ k : ℕ, ∃ u : Cyc5, (c15ModPi3Step (c15Neg c15One))^[k] x = (u, u) ∧
      (∀ i : Fin 4, -1 ≤ cyc5Coord u i ∧ cyc5Coord u i ≤ 1) := by
  have hind : ∀ n : ℕ, ∀ z : Cyc15, (c15QuadSum z).natAbs = n →
      ∃ k : ℕ, c15PairNorm ((c15ModPi3Step (c15Neg c15One))^[k] z).1.1 ((c15ModPi3Step (c15Neg c15One))^[k] z).2.1 ≤ 1 ∧
        c15PairNorm ((c15ModPi3Step (c15Neg c15One))^[k] z).1.2.1 ((c15ModPi3Step (c15Neg c15One))^[k] z).2.2.1 ≤ 1 ∧
        c15PairNorm ((c15ModPi3Step (c15Neg c15One))^[k] z).1.2.2.1 ((c15ModPi3Step (c15Neg c15One))^[k] z).2.2.2.1 ≤ 1 ∧
        c15PairNorm ((c15ModPi3Step (c15Neg c15One))^[k] z).1.2.2.2 ((c15ModPi3Step (c15Neg c15One))^[k] z).2.2.2.2 ≤ 1 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro z hn
      by_cases hq0 : c15PairNorm z.1.1 z.2.1 ≤ 1 ∧ c15PairNorm z.1.2.1 z.2.2.1 ≤ 1 ∧
          c15PairNorm z.1.2.2.1 z.2.2.2.1 ≤ 1 ∧ c15PairNorm z.1.2.2.2 z.2.2.2.2 ≤ 1
      · exact ⟨0, hq0⟩
      · have hle_p : ∀ a b : ℤ, c15PairNorm (c15PairStep a b).1 (c15PairStep a b).2 ≤ c15PairNorm a b := by
          intro a b; by_cases h2 : 2 ≤ c15PairNorm a b
          · exact le_of_lt (c15PairStep_norm_lt h2)
          · exact (c15PairStep_norm_le_one (by omega)).2.2.2.2
        have hneg_q : ∀ a b : ℤ, c15PairNorm (-a) (-b) = c15PairNorm a b := by
          intro a b; dsimp [c15PairNorm]; ring
        have hlt : c15QuadSum (c15ModPi3Step (c15Neg c15One) z) < c15QuadSum z := by
          rcases hdiv : c15IsDivPi3 z with _ | _
          · rw [(c15ModPi3_negOne_step_pairs z).1 hdiv]
            rcases z with ⟨⟨u0, u1, u2, u3⟩, ⟨v0, v1, v2, v3⟩⟩
            have l0 : c15PairNorm (c15PairStep (-u0) (-v0)).1 (c15PairStep (-u0) (-v0)).2 ≤ c15PairNorm u0 v0 := by
              rw [← hneg_q u0 v0]; exact hle_p _ _
            have l1 : c15PairNorm (c15PairStep (-u1) (-v1)).1 (c15PairStep (-u1) (-v1)).2 ≤ c15PairNorm u1 v1 := by
              rw [← hneg_q u1 v1]; exact hle_p _ _
            have l2 : c15PairNorm (c15PairStep (-u2) (-v2)).1 (c15PairStep (-u2) (-v2)).2 ≤ c15PairNorm u2 v2 := by
              rw [← hneg_q u2 v2]; exact hle_p _ _
            have l3 : c15PairNorm (c15PairStep (-u3) (-v3)).1 (c15PairStep (-u3) (-v3)).2 ≤ c15PairNorm u3 v3 := by
              rw [← hneg_q u3 v3]; exact hle_p _ _
            dsimp [c15QuadSum] at hq0 ⊢
            by_cases c0 : 2 ≤ c15PairNorm u0 v0
            · have s0 := c15PairStep_norm_lt (by rw [hneg_q]; exact c0); rw [hneg_q] at s0; linarith only [s0, l1, l2, l3]
            · by_cases c1 : 2 ≤ c15PairNorm u1 v1
              · have s1 := c15PairStep_norm_lt (by rw [hneg_q]; exact c1); rw [hneg_q] at s1; linarith only [l0, s1, l2, l3]
              · by_cases c2 : 2 ≤ c15PairNorm u2 v2
                · have s2 := c15PairStep_norm_lt (by rw [hneg_q]; exact c2); rw [hneg_q] at s2; linarith only [l0, l1, s2, l3]
                · have c3 : 2 ≤ c15PairNorm u3 v3 := by omega
                  have s3 := c15PairStep_norm_lt (by rw [hneg_q]; exact c3); rw [hneg_q] at s3; linarith only [l0, l1, l2, s3]
          · rw [(c15ModPi3_negOne_step_pairs z).2 hdiv]
            rcases z with ⟨⟨u0, u1, u2, u3⟩, ⟨v0, v1, v2, v3⟩⟩
            have l0 := hle_p u0 v0; have l1 := hle_p u1 v1; have l2 := hle_p u2 v2; have l3 := hle_p u3 v3
            dsimp [c15QuadSum] at hq0 ⊢
            by_cases c0 : 2 ≤ c15PairNorm u0 v0
            · have s0 := c15PairStep_norm_lt c0; linarith only [s0, l1, l2, l3]
            · by_cases c1 : 2 ≤ c15PairNorm u1 v1
              · have s1 := c15PairStep_norm_lt c1; linarith only [l0, s1, l2, l3]
              · by_cases c2 : 2 ≤ c15PairNorm u2 v2
                · have s2 := c15PairStep_norm_lt c2; linarith only [l0, l1, s2, l3]
                · have c3 : 2 ≤ c15PairNorm u3 v3 := by omega
                  have s3 := c15PairStep_norm_lt c3; linarith only [l0, l1, l2, s3]
        have hann := c15QuadSum_nonneg (c15ModPi3Step (c15Neg c15One) z)
        have hnat : (c15QuadSum (c15ModPi3Step (c15Neg c15One) z)).natAbs < n := by omega
        rcases ih _ hnat (c15ModPi3Step (c15Neg c15One) z) rfl with ⟨k', hk'⟩
        exact ⟨k' + 1, by simpa [Function.iterate_succ_apply] using hk'⟩
  rcases hind (c15QuadSum x).natAbs x rfl with ⟨k, h0, h1, h2, h3⟩
  set y := (c15ModPi3Step (c15Neg c15One))^[k] x
  have hsmall_n : ∀ a b : ℤ, c15PairNorm a b ≤ 1 →
      (a + b) % 3 = 0 → a = 0 ∧ b = 0 := by
    intro a b hq hab
    have hb := c15PairStep_norm_le_one hq
    rcases (by omega : a = -1 ∨ a = 0 ∨ a = 1) with rfl | rfl | rfl <;>
      rcases (by omega : b = -1 ∨ b = 0 ∨ b = 1) with rfl | rfl | rfl <;>
      dsimp [c15PairNorm] at hq <;> omega
  have htwo_step : ∀ y0 : Cyc15,
      c15PairNorm y0.1.1 y0.2.1 ≤ 1 → c15PairNorm y0.1.2.1 y0.2.2.1 ≤ 1 →
      c15PairNorm y0.1.2.2.1 y0.2.2.2.1 ≤ 1 → c15PairNorm y0.1.2.2.2 y0.2.2.2.2 ≤ 1 →
      ∃ u : Cyc5, (c15ModPi3Step (c15Neg c15One))^[2] y0 = (u, u) ∧
        ∀ i : Fin 4, -1 ≤ cyc5Coord u i ∧ cyc5Coord u i ≤ 1 := by
    intro y0 q0 q1 q2 q3
    by_cases hy0 : y0 = c15Zero
    · subst hy0; exact ⟨cyc5Zero, by decide, by intro i; fin_cases i <;> decide⟩
    · have hndiv : c15IsDivPi3 y0 = false := by
        rcases hev : c15IsDivPi3 y0 with _ | _
        · rfl
        · rcases (c15IsDivPi3_iff y0).mp hev with ⟨e0, e1, e2, e3⟩
          rcases hsmall_n _ _ q0 e0 with ⟨z0, w0⟩
          rcases hsmall_n _ _ q1 e1 with ⟨z1, w1⟩
          rcases hsmall_n _ _ q2 e2 with ⟨z2, w2⟩
          rcases hsmall_n _ _ q3 e3 with ⟨z3, w3⟩
          exfalso; apply hy0
          rcases y0 with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
          dsimp only at z0 w0 z1 w1 z2 w2 z3 w3
          subst z0 w0 z1 w1 z2 w2 z3 w3; rfl
      set y1 := c15ModPi3Step (c15Neg c15One) y0
      have hy1_eq := (c15ModPi3_negOne_step_pairs y0).1 hndiv
      have hneg_q : ∀ a b : ℤ, c15PairNorm (-a) (-b) = c15PairNorm a b := fun a b => by dsimp [c15PairNorm]; ring
      have q' : ∀ a b : ℤ, c15PairNorm a b ≤ 1 →
          c15PairNorm (c15PairStep (-a) (-b)).1 (c15PairStep (-a) (-b)).2 ≤ 1 := by
        intro a b hq
        have := (c15PairStep_norm_le_one (by rw [hneg_q]; exact hq)).2.2.2.2
        rw [hneg_q] at this; linarith
      have q1_0 : c15PairNorm y1.1.1 y1.2.1 ≤ 1 := by dsimp only [y1]; rw [hy1_eq]; exact q' _ _ q0
      have q1_1 : c15PairNorm y1.1.2.1 y1.2.2.1 ≤ 1 := by dsimp only [y1]; rw [hy1_eq]; exact q' _ _ q1
      have q1_2 : c15PairNorm y1.1.2.2.1 y1.2.2.2.1 ≤ 1 := by dsimp only [y1]; rw [hy1_eq]; exact q' _ _ q2
      have q1_3 : c15PairNorm y1.1.2.2.2 y1.2.2.2.2 ≤ 1 := by dsimp only [y1]; rw [hy1_eq]; exact q' _ _ q3
      have hy2_step : ∀ z : Cyc15,
          c15PairNorm z.1.1 z.2.1 ≤ 1 → c15PairNorm z.1.2.1 z.2.2.1 ≤ 1 →
          c15PairNorm z.1.2.2.1 z.2.2.2.1 ≤ 1 → c15PairNorm z.1.2.2.2 z.2.2.2.2 ≤ 1 →
          c15ModPi3Step (c15Neg c15One) z =
            ((c15PairStep (-z.1.1) (-z.2.1) |>.1, c15PairStep (-z.1.2.1) (-z.2.2.1) |>.1,
              c15PairStep (-z.1.2.2.1) (-z.2.2.2.1) |>.1, c15PairStep (-z.1.2.2.2) (-z.2.2.2.2) |>.1),
             (c15PairStep (-z.1.1) (-z.2.1) |>.2, c15PairStep (-z.1.2.1) (-z.2.2.1) |>.2,
              c15PairStep (-z.1.2.2.1) (-z.2.2.2.1) |>.2, c15PairStep (-z.1.2.2.2) (-z.2.2.2.2) |>.2)) := by
        intro z zs0 zs1 zs2 zs3
        by_cases hz0 : z = c15Zero
        · subst hz0; decide
        · have hznd : c15IsDivPi3 z = false := by
            rcases hev : c15IsDivPi3 z with _ | _
            · rfl
            · rcases (c15IsDivPi3_iff z).mp hev with ⟨e0, e1, e2, e3⟩
              rcases hsmall_n _ _ zs0 e0 with ⟨a0, b0⟩
              rcases hsmall_n _ _ zs1 e1 with ⟨a1, b1⟩
              rcases hsmall_n _ _ zs2 e2 with ⟨a2, b2⟩
              rcases hsmall_n _ _ zs3 e3 with ⟨a3, b3⟩
              exfalso; apply hz0
              rcases z with ⟨⟨p0, p1, p2, p3⟩, ⟨r0, r1, r2, r3⟩⟩
              dsimp only at a0 b0 a1 b1 a2 b2 a3 b3
              subst a0 b0 a1 b1 a2 b2 a3 b3; rfl
          exact (c15ModPi3_negOne_step_pairs z).1 hznd
      have h2neg : ∀ a b : ℤ, c15PairNorm a b ≤ 1 →
          let p1 := c15PairStep (-a) (-b)
          let p2 := c15PairStep (-p1.1) (-p1.2)
          p2.1 = p2.2 ∧ -1 ≤ p2.1 ∧ p2.1 ≤ 1 := by
        intro a b hq
        have hb := c15PairStep_norm_le_one hq
        exact (c15PairStep_small_box a b ⟨hb.1, hb.2.1⟩ ⟨hb.2.2.1, hb.2.2.2.1⟩ hq).2.2
      rw [Function.iterate_succ_apply', Function.iterate_one]
      have hy2 := hy2_step y1 q1_0 q1_1 q1_2 q1_3
      change c15ModPi3Step (c15Neg c15One) y1 = _ at hy2
      rw [hy2]; dsimp only [y1]; rw [hy1_eq]
      have p0 := h2neg _ _ q0; have p1 := h2neg _ _ q1; have p2 := h2neg _ _ q2; have p3 := h2neg _ _ q3
      refine ⟨((c15PairStep (-(c15PairStep (-y0.1.1) (-y0.2.1)).1) (-(c15PairStep (-y0.1.1) (-y0.2.1)).2)).1,
        (c15PairStep (-(c15PairStep (-y0.1.2.1) (-y0.2.2.1)).1) (-(c15PairStep (-y0.1.2.1) (-y0.2.2.1)).2)).1,
        (c15PairStep (-(c15PairStep (-y0.1.2.2.1) (-y0.2.2.2.1)).1) (-(c15PairStep (-y0.1.2.2.1) (-y0.2.2.2.1)).2)).1,
        (c15PairStep (-(c15PairStep (-y0.1.2.2.2) (-y0.2.2.2.2)).1) (-(c15PairStep (-y0.1.2.2.2) (-y0.2.2.2.2)).2)).1),
        ?_, ?_⟩
      · rw [Prod.mk.injEq]; exact ⟨rfl, by ext <;> dsimp only <;> linarith [p0.1, p1.1, p2.1, p3.1]⟩
      · intro i; fin_cases i <;> dsimp [cyc5Coord] <;> omega
  rcases htwo_step y h0 h1 h2 h3 with ⟨u, hu, hbnd⟩
  refine ⟨k + 2, u, ?_, hbnd⟩
  rw [add_comm, Function.iterate_add_apply]
  exact hu

/-- Complete `mod (1 - ω)` (`N_8 = 81`) Collatz classification on `ℤ[ζ_{15}]`. -/
theorem c15ModPi3_classification :
    (∀ x : Cyc15, ∃ k : ℕ, ∃ u : Cyc5, (c15ModPi3Step c15One)^[k] x = (u, u) ∧
      ∀ i : Fin 4, -1 ≤ cyc5Coord u i ∧ cyc5Coord u i ≤ 1) ∧
    (∀ x : Cyc15, c15ModPi3Step c15One x = x ↔
      x.1 = x.2 ∧ ∀ i : Fin 4, -1 ≤ cyc5Coord x.1 i ∧ cyc5Coord x.1 i ≤ 1) ∧
    (∀ x : Cyc15, ∃ k : ℕ, ∃ u : Cyc5, (c15ModPi3Step (c15Neg c15One))^[k] x = (u, u) ∧
      ∀ i : Fin 4, -1 ≤ cyc5Coord u i ∧ cyc5Coord u i ≤ 1) ∧
    (∀ u : Cyc5, (∀ i : Fin 4, -1 ≤ cyc5Coord u i ∧ cyc5Coord u i ≤ 1) →
      (c15ModPi3Step (c15Neg c15One))^[2] (u, u) = (u, u)) ∧
    (c15ModPi3Step (c15Scale 2 c15One) (c15Neg c15Omega) = c15Neg c15Omega ∧
      ∀ k : ℕ, ∀ q : Cyc15,
        (c15ModPi3Step (c15Scale 2 c15One))^[k]
          (c15Add (c15Neg c15Omega) (c15Mul (c15Pow c15Pi3 k) q)) =
          c15Add (c15Neg c15Omega) (c15Scale ((2 : ℤ) ^ k) q)) ∧
    (∀ s a b : ℤ, ∃ a' b' : ℤ,
      c15ModPi3Step (c15Scale s c15One) ((a, 0, 0, 0), (b, 0, 0, 0)) =
        ((a', 0, 0, 0), (b', 0, 0, 0))) := by
  have h1_reach : ∀ x : Cyc15, ∃ k : ℕ, ∃ u : Cyc5, (c15ModPi3Step c15One)^[k] x = (u, u) ∧
      ∀ i : Fin 4, -1 ≤ cyc5Coord u i ∧ cyc5Coord u i ≤ 1 := by
    intro x
    rcases c15ModPi3_one_reaches_small x with ⟨k, q0, q1, q2, q3⟩
    set y := (c15ModPi3Step c15One)^[k] x
    have a0 := c15ModPi3_one_attractor_pair y.1.1 y.2.1 q0
    have a1 := c15ModPi3_one_attractor_pair y.1.2.1 y.2.2.1 q1
    have a2 := c15ModPi3_one_attractor_pair y.1.2.2.1 y.2.2.2.1 q2
    have a3 := c15ModPi3_one_attractor_pair y.1.2.2.2 y.2.2.2.2 q3
    refine ⟨k + 2,
      ((c15PairStep (c15PairStep y.1.1 y.2.1).1 (c15PairStep y.1.1 y.2.1).2).1,
       (c15PairStep (c15PairStep y.1.2.1 y.2.2.1).1 (c15PairStep y.1.2.1 y.2.2.1).2).1,
       (c15PairStep (c15PairStep y.1.2.2.1 y.2.2.2.1).1 (c15PairStep y.1.2.2.1 y.2.2.2.1).2).1,
       (c15PairStep (c15PairStep y.1.2.2.2 y.2.2.2.2).1 (c15PairStep y.1.2.2.2 y.2.2.2.2).2).1),
      ?_, ?_⟩
    · rw [add_comm, Function.iterate_add_apply, Function.iterate_succ_apply', Function.iterate_one,
        c15ModPi3Step_one_pairs, c15ModPi3Step_one_pairs]
      rw [Prod.mk.injEq]; exact ⟨rfl, by ext <;> dsimp only <;> linarith [a0.1, a1.1, a2.1, a3.1]⟩
    · intro i; fin_cases i <;> dsimp [cyc5Coord] <;> omega
  have h1_fix : ∀ x : Cyc15, c15ModPi3Step c15One x = x ↔
      x.1 = x.2 ∧ ∀ i : Fin 4, -1 ≤ cyc5Coord x.1 i ∧ cyc5Coord x.1 i ≤ 1 := by
    intro x
    have hpfix : ∀ a b : ℤ, c15PairStep a b = (a, b) ↔ a = b ∧ -1 ≤ a ∧ a ≤ 1 := by
      intro a b; constructor
      · intro h
        have h1 : (2 * (a + c15Fix3Int (a + b)) - b) / 3 = a := congrArg Prod.fst h
        have h2 : (a + c15Fix3Int (a + b) + b) / 3 = b := congrArg Prod.snd h
        dsimp [c15Fix3Int] at h1 h2
        split_ifs at h1 h2 <;> omega
      · rintro ⟨rfl, h1, h2⟩
        rcases (by omega : a = -1 ∨ a = 0 ∨ a = 1) with rfl | rfl | rfl <;> decide
    rw [c15ModPi3Step_one_pairs]
    rcases x with ⟨⟨u0, u1, u2, u3⟩, ⟨v0, v1, v2, v3⟩⟩
    constructor
    · intro h
      have f0 : c15PairStep u0 v0 = (u0, v0) := Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2.1) h)
      have f1 : c15PairStep u1 v1 = (u1, v1) := Prod.ext (congrArg (fun z => z.1.2.1) h) (congrArg (fun z => z.2.2.1) h)
      have f2 : c15PairStep u2 v2 = (u2, v2) := Prod.ext (congrArg (fun z => z.1.2.2.1) h) (congrArg (fun z => z.2.2.2.1) h)
      have f3 : c15PairStep u3 v3 = (u3, v3) := Prod.ext (congrArg (fun z => z.1.2.2.2) h) (congrArg (fun z => z.2.2.2.2) h)
      rw [hpfix] at f0 f1 f2 f3
      exact ⟨by ext <;> dsimp only <;> linarith [f0.1, f1.1, f2.1, f3.1],
        fun i => by fin_cases i <;> dsimp [cyc5Coord] <;> omega⟩
    · rintro ⟨heq, hbnd⟩
      have h0 := hbnd 0; have h1 := hbnd 1; have h2 := hbnd 2; have h3 := hbnd 3
      dsimp [cyc5Coord] at h0 h1 h2 h3
      have e0 : u0 = v0 := congrArg Prod.fst heq
      have e1 : u1 = v1 := congrArg (fun a => a.2.1) heq
      have e2 : u2 = v2 := congrArg (fun a => a.2.2.1) heq
      have e3 : u3 = v3 := congrArg (fun a => a.2.2.2) heq
      subst e0 e1 e2 e3
      have g0 := (hpfix u0 u0).mpr ⟨rfl, h0.1, h0.2⟩
      have g1 := (hpfix u1 u1).mpr ⟨rfl, h1.1, h1.2⟩
      have g2 := (hpfix u2 u2).mpr ⟨rfl, h2.1, h2.2⟩
      have g3 := (hpfix u3 u3).mpr ⟨rfl, h3.1, h3.2⟩
      rw [Prod.mk.injEq]; constructor <;> ext <;> dsimp only <;>
        [exact congrArg Prod.fst g0; exact congrArg Prod.fst g1; exact congrArg Prod.fst g2; exact congrArg Prod.fst g3;
         exact congrArg Prod.snd g0; exact congrArg Prod.snd g1; exact congrArg Prod.snd g2; exact congrArg Prod.snd g3]
  have hn1_two : ∀ u : Cyc5, (∀ i : Fin 4, -1 ≤ cyc5Coord u i ∧ cyc5Coord u i ≤ 1) →
      (c15ModPi3Step (c15Neg c15One))^[2] (u, u) = (u, u) := by
    intro u hu
    rcases u with ⟨u0, u1, u2, u3⟩
    have h0 := hu 0; have h1 := hu 1; have h2 := hu 2; have h3 := hu 3
    dsimp [cyc5Coord] at h0 h1 h2 h3
    by_cases hz : u0 = 0 ∧ u1 = 0 ∧ u2 = 0 ∧ u3 = 0
    · rcases hz with ⟨rfl, rfl, rfl, rfl⟩; decide
    · have hnd1 : c15IsDivPi3 ((u0, u1, u2, u3), (u0, u1, u2, u3)) = false := by
        rcases hev : c15IsDivPi3 ((u0, u1, u2, u3), (u0, u1, u2, u3)) with _ | _
        · rfl
        · rcases (c15IsDivPi3_iff _).mp hev with ⟨e0, e1, e2, e3⟩
          dsimp only at e0 e1 e2 e3
          exfalso; apply hz; exact ⟨by omega, by omega, by omega, by omega⟩
      have hflip : ∀ t : ℤ, -1 ≤ t → t ≤ 1 → c15PairStep (-t) (-t) = (-t, -t) := by
        intro t ht1 ht2; rcases (by omega : t = -1 ∨ t = 0 ∨ t = 1) with rfl | rfl | rfl <;> decide
      have hst1 : c15ModPi3Step (c15Neg c15One) ((u0, u1, u2, u3), (u0, u1, u2, u3)) =
          ((-u0, -u1, -u2, -u3), (-u0, -u1, -u2, -u3)) := by
        rw [(c15ModPi3_negOne_step_pairs _).1 hnd1]
        rw [hflip u0 h0.1 h0.2, hflip u1 h1.1 h1.2, hflip u2 h2.1 h2.2, hflip u3 h3.1 h3.2]
      have hnd2 : c15IsDivPi3 ((-u0, -u1, -u2, -u3), (-u0, -u1, -u2, -u3)) = false := by
        rcases hev : c15IsDivPi3 ((-u0, -u1, -u2, -u3), (-u0, -u1, -u2, -u3)) with _ | _
        · rfl
        · rcases (c15IsDivPi3_iff _).mp hev with ⟨e0, e1, e2, e3⟩
          dsimp only at e0 e1 e2 e3
          exfalso; apply hz; exact ⟨by omega, by omega, by omega, by omega⟩
      have hst2 : c15ModPi3Step (c15Neg c15One) ((-u0, -u1, -u2, -u3), (-u0, -u1, -u2, -u3)) =
          ((u0, u1, u2, u3), (u0, u1, u2, u3)) := by
        rw [(c15ModPi3_negOne_step_pairs _).1 hnd2]
        have f0 := hflip (-u0) (by omega) (by omega)
        have f1 := hflip (-u1) (by omega) (by omega)
        have f2 := hflip (-u2) (by omega) (by omega)
        have f3 := hflip (-u3) (by omega) (by omega)
        simp only [neg_neg] at f0 f1 f2 f3
        simp only [neg_neg, f0, f1, f2, f3]
      rw [Function.iterate_succ_apply', Function.iterate_one, hst1, hst2]
  have hm2_fix : c15ModPi3Step (c15Scale 2 c15One) (c15Neg c15Omega) = c15Neg c15Omega := by decide
  have hm2_hensel : ∀ k : ℕ, ∀ q : Cyc15,
      (c15ModPi3Step (c15Scale 2 c15One))^[k]
        (c15Add (c15Neg c15Omega) (c15Mul (c15Pow c15Pi3 k) q)) =
        c15Add (c15Neg c15Omega) (c15Scale ((2 : ℤ) ^ k) q) := by
    have hone_step : ∀ r : Cyc15,
        c15ModPi3Step (c15Scale 2 c15One) (c15Add (c15Neg c15Omega) (c15Mul c15Pi3 r)) =
          c15Add (c15Neg c15Omega) (c15Scale 2 r) := by
      intro r
      have hpi3_r : ∀ z : Cyc15, c15IsDivPi3 (c15Mul c15Pi3 z) = true := by
        rintro ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
        rw [c15IsDivPi3_iff]
        dsimp [c15Mul, c15Pi3, cyc5Mul, cyc5Sub, cyc5Add, cyc5One]
        refine ⟨by omega, by omega, by omega, by omega⟩
      have hndiv : c15IsDivPi3 (c15Add (c15Neg c15Omega) (c15Mul c15Pi3 r)) = false := by
        set u := c15Mul c15Pi3 r
        have hp := (c15IsDivPi3_iff u).mp (hpi3_r r)
        rcases hp with ⟨hp0, -, -, -⟩
        change c15IsDivPi3 (c15Add (c15Neg c15Omega) u) = false
        dsimp [c15IsDivPi3, c15Add, c15Neg, c15Omega, cyc5Add, cyc5Neg, cyc5Zero, cyc5One]
        simp only [zero_add]
        have hm0 : (u.1.1 + (-1 + u.2.1)) % 3 = 2 := by omega
        simp [hm0]
      unfold c15ModPi3Step
      simp only [hndiv, Bool.false_eq_true, ↓reduceIte]
      have hm2_mul : ∀ z : Cyc15, c15Mul (c15Scale 2 c15One) z = c15Scale 2 z := by
        intro z; rw [c15Mul_scale_left, c15Mul_one_left]
      rw [hm2_mul]
      have h2_dist : c15Scale 2 (c15Add (c15Neg c15Omega) (c15Mul c15Pi3 r)) =
          c15Add (c15Scale (-2) c15Omega) (c15Mul c15Pi3 (c15Scale 2 r)) := by
        have hc : ∀ (x y : Cyc15), c15Scale 2 (c15Add x y) = c15Add (c15Scale 2 x) (c15Scale 2 y) := by
          rintro ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩ ⟨⟨c0, c1, c2, c3⟩, ⟨d0, d1, d2, d3⟩⟩
          dsimp [c15Scale, c15Add, cyc5Scale, cyc5Add]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring
        have hcm : c15Mul c15Pi3 (c15Scale 2 r) = c15Scale 2 (c15Mul c15Pi3 r) := by
          rw [c15Mul_comm, c15Mul_scale_left, c15Mul_comm]
        rw [hc, hcm]; congr 1
      rw [h2_dist]
      set pr := c15Mul c15Pi3 (c15Scale 2 r)
      have hfix : c15ModPi3Fix (c15Add (c15Scale (-2) c15Omega) pr) = c15Neg c15One := by
        have hpr := (c15IsDivPi3_iff pr).mp (hpi3_r (c15Scale 2 r))
        rcases pr with ⟨⟨p0, p1, p2, p3⟩, ⟨q0, q1, q2, q3⟩⟩
        change (p0 + q0) % 3 = 0 ∧ (p1 + q1) % 3 = 0 ∧ (p2 + q2) % 3 = 0 ∧ (p3 + q3) % 3 = 0 at hpr
        dsimp [c15ModPi3Fix, c15Add, c15Scale, c15Omega, c15Neg, c15One,
          cyc5Add, cyc5Scale, cyc5Zero, cyc5One, cyc5Neg, c15Fix3Int]
        simp only [zero_add]
        have f0 : (p0 + (-2 + q0)) % 3 = 1 := by omega
        have f1 : (p1 + q1) % 3 = 0 := by omega
        have f2 : (p2 + q2) % 3 = 0 := by omega
        have f3 : (p3 + q3) % 3 = 0 := by omega
        simp only [f0, f1, f2, f3, ↓reduceIte]
        decide
      rw [hfix]
      have hdiv_w : c15Add (c15Add (c15Scale (-2) c15Omega) pr) (c15Neg c15One) =
          c15Mul c15Pi3 (c15Add (c15Neg c15Omega) (c15Scale 2 r)) := by
        have hadd_pi : c15Mul c15Pi3 (c15Neg c15Omega) = c15Add (c15Neg c15One) (c15Scale (-2) c15Omega) := by
          decide
        rw [c15Mul_add, hadd_pi]
        change c15Add (c15Add (c15Scale (-2) c15Omega) pr) (c15Neg c15One) =
          c15Add (c15Add (c15Neg c15One) (c15Scale (-2) c15Omega)) pr
        rcases pr with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
        dsimp [c15Add, c15Neg, c15Scale, c15One, c15Omega, cyc5Add, cyc5Neg, cyc5Scale, cyc5One, cyc5Zero]
        rw [Prod.mk.injEq]; constructor <;> ext <;> ring
      have hdiv_y : c15IsDivPi3 (c15Mul c15Pi3 (c15Add (c15Neg c15Omega) (c15Scale 2 r))) = true :=
        hpi3_r _
      rw [hdiv_w]
      apply c15Mul_cancel_left (by decide : c15Pi3 ≠ c15Zero)
      exact c15Pi3_mul_divPi3 hdiv_y
    intro k
    induction k with
    | zero =>
      intro q
      have hs1 : ∀ z : Cyc15, c15Scale 1 z = z := by
        rintro ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
        dsimp [c15Scale, cyc5Scale]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring
      simp [c15Pow, c15Mul_one_left, hs1]
    | succ k ih =>
      intro q
      rw [Function.iterate_succ_apply]
      have hpi_split : c15Mul (c15Pow c15Pi3 (k + 1)) q = c15Mul c15Pi3 (c15Mul (c15Pow c15Pi3 k) q) := by
        have hc : c15Pow c15Pi3 (k + 1) = c15Mul c15Pi3 (c15Pow c15Pi3 k) := by
          rw [c15Pow, c15Mul_comm]
        rw [hc, c15Mul_assoc]
      rw [hpi_split, hone_step]
      have hadd_sc : c15Add (c15Neg c15Omega) (c15Scale 2 (c15Mul (c15Pow c15Pi3 k) q)) =
          c15Add (c15Neg c15Omega) (c15Mul (c15Pow c15Pi3 k) (c15Scale 2 q)) := by
        congr 1; rw [c15Mul_comm (c15Pow c15Pi3 k) (c15Scale 2 q), c15Mul_scale_left, c15Mul_comm q]
      rw [hadd_sc, ih (c15Scale 2 q)]
      congr 1
      rcases q with ⟨⟨q0, q1, q2, q3⟩, ⟨r0, r1, r2, r3⟩⟩
      dsimp [c15Scale, cyc5Scale]; rw [Prod.mk.injEq]; constructor <;> ext <;> dsimp only <;> ring
  have hzw_sub : ∀ s a b : ℤ, ∃ a' b' : ℤ,
      c15ModPi3Step (c15Scale s c15One) ((a, 0, 0, 0), (b, 0, 0, 0)) =
        ((a', 0, 0, 0), (b', 0, 0, 0)) := by
    intro s a b
    by_cases hdiv : c15IsDivPi3 ((a, 0, 0, 0), (b, 0, 0, 0)) = true
    · refine ⟨(2 * a - b) / 3, (a + b) / 3, ?_⟩
      unfold c15ModPi3Step; simp only [hdiv, ↓reduceIte]
      dsimp [c15DivPi3]
    · have hmul : c15Mul (c15Scale s c15One) ((a, 0, 0, 0), (b, 0, 0, 0)) =
          ((s * a, 0, 0, 0), (s * b, 0, 0, 0)) := by
        dsimp [c15Mul, c15Scale, c15One, cyc5Mul, cyc5Scale, cyc5One, cyc5Zero, cyc5Sub, cyc5Add]
        rw [Prod.mk.injEq]; constructor <;> ext <;> ring
      refine ⟨(2 * (s * a + c15Fix3Int (s * a + s * b)) - s * b) / 3,
        (s * a + c15Fix3Int (s * a + s * b) + s * b) / 3, ?_⟩
      unfold c15ModPi3Step
      have hfalse : c15IsDivPi3 ((a, 0, 0, 0), (b, 0, 0, 0)) = false := Bool.eq_false_iff.mpr hdiv
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, hmul]
      dsimp [c15DivPi3, c15Add, c15ModPi3Fix, cyc5Add, cyc5Zero]
      simp only [add_zero]
      rw [Prod.mk.injEq]; constructor <;> ext <;> rfl
  exact ⟨h1_reach, h1_fix, c15ModPi3_negOne_reaches, hn1_two, ⟨hm2_fix, hm2_hensel⟩, hzw_sub⟩

/-- Tower complex embedding `ℤ[ζ_{15}] → ℂ` via `ζ_5 ↦ e^{2πi/5}`, `ω ↦ e^{2πi/3}`. -/
noncomputable def cpEmb15 (x : Cyc15) : ℝ × ℝ :=
  cpAdd (cpEmb5 1 x.1) (cpMul (Real.cos (2 * Real.pi / 3), Real.sin (2 * Real.pi / 3)) (cpEmb5 1 x.2))

theorem cpEmb15_add (x y : Cyc15) : cpEmb15 (c15Add x y) = cpAdd (cpEmb15 x) (cpEmb15 y) := by
  have he5 : ∀ a b : Cyc5, cpEmb5 1 (cyc5Add a b) = cpAdd (cpEmb5 1 a) (cpEmb5 1 b) := by
    rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
    dsimp [cpEmb5, cyc5Add, cpAdd, cpScale]; push_cast; ext <;> ring
  dsimp [cpEmb15, c15Add]; rw [he5, he5]
  dsimp [cpAdd, cpMul]; ext <;> ring

private theorem cpOmega_sq :
    let w := (Real.cos (2 * Real.pi / 3), Real.sin (2 * Real.pi / 3))
    cpMul w w = cpAdd (-1, 0) (cpNeg w) ∧ cpNormSq w = 1 := by
  intro w
  have hw_pow := cpPow_cos_sin (2 * Real.pi / 3)
  have h3 : cpPow w 3 = (1, 0) := by
    rw [hw_pow 3, show ((3 : ℕ) : ℝ) * (2 * Real.pi / 3) = 2 * Real.pi by push_cast; ring,
      Real.cos_two_pi, Real.sin_two_pi]
  have hcos_lt : Real.cos (2 * Real.pi / 3) < 1 := by
    have h0 : (0 : ℝ) < 2 * Real.pi / 3 := by positivity
    have hle : 2 * Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
    calc Real.cos (2 * Real.pi / 3) < Real.cos 0 := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hle h0
      _ = 1 := Real.cos_zero
  have hne : cpNormSq (cpSub (1, 0) w) ≠ 0 := by
    intro h0
    have he : (1 - w.1) ^ 2 + (-w.2) ^ 2 = 0 := by dsimp [cpNormSq, cpSub] at h0; linarith
    have hw1 : w.1 = 1 := by nlinarith [sq_nonneg (1 - w.1), sq_nonneg (-w.2)]
    dsimp [w] at hw1; linarith
  have hfact : cpMul (cpSub (1, 0) w) (cpAdd (1, 0) (cpAdd w (cpMul w w))) =
      cpSub (1, 0) (cpPow w 3) := by
    dsimp [cpPow, cpOne, cpSub, cpAdd, cpMul]; ext <;> ring
  rw [h3, show cpSub ((1 : ℝ), (0 : ℝ)) (1, 0) = (0, 0) by dsimp [cpSub]; ext <;> ring] at hfact
  have hnorm := congrArg cpNormSq hfact
  rw [cpNormSq_mul, show cpNormSq ((0 : ℝ), (0 : ℝ)) = 0 by dsimp [cpNormSq]; norm_num] at hnorm
  have hsum0 : cpNormSq (cpAdd (1, 0) (cpAdd w (cpMul w w))) = 0 := by
    rcases mul_eq_zero.mp hnorm with h1 | h2
    · exact absurd h1 hne
    · exact h2
  have hs1 : (cpAdd (1, 0) (cpAdd w (cpMul w w))).1 = 0 := by
    dsimp [cpNormSq] at hsum0; nlinarith [sq_nonneg (cpAdd (1, 0) (cpAdd w (cpMul w w))).2]
  have hs2 : (cpAdd (1, 0) (cpAdd w (cpMul w w))).2 = 0 := by
    dsimp [cpNormSq] at hsum0; nlinarith [sq_nonneg (cpAdd (1, 0) (cpAdd w (cpMul w w))).1]
  have hsq : cpMul w w = cpAdd (-1, 0) (cpNeg w) := by
    dsimp [cpAdd, cpNeg] at hs1 hs2 ⊢; ext <;> dsimp only <;> linarith
  have hu : cpNormSq w = 1 := by
    dsimp [w, cpNormSq]; nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi / 3)]
  exact ⟨hsq, hu⟩

theorem cpEmb15_mul (x y : Cyc15) : cpEmb15 (c15Mul x y) = cpMul (cpEmb15 x) (cpEmb15 y) := by
  have hz1_p := cpPow5_root_eq 1 (Or.inl rfl)
  have he5_mul : ∀ a b : Cyc5, cpEmb5 1 (cyc5Mul a b) = cpMul (cpEmb5 1 a) (cpEmb5 1 b) := by
    intro a b
    have he := cpEval5_mul _ hz1_p.1 hz1_p.2.1 a b
    simpa [cpEmb5, mul_one] using he
  have he5_sub : ∀ a b : Cyc5, cpEmb5 1 (cyc5Sub a b) = cpSub (cpEmb5 1 a) (cpEmb5 1 b) := by
    rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
    dsimp [cpEmb5, cyc5Sub, cpSub, cpAdd, cpScale]; push_cast; ext <;> ring
  have he5_add : ∀ a b : Cyc5, cpEmb5 1 (cyc5Add a b) = cpAdd (cpEmb5 1 a) (cpEmb5 1 b) := by
    rintro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩
    dsimp [cpEmb5, cyc5Add, cpAdd, cpScale]; push_cast; ext <;> ring
  set w := (Real.cos (2 * Real.pi / 3), Real.sin (2 * Real.pi / 3))
  have hw2 := cpOmega_sq.1
  have hw2r : w.1 * w.1 - w.2 * w.2 = -1 - w.1 := by
    have h := congrArg Prod.fst hw2; dsimp [cpMul, cpAdd, cpNeg] at h; linarith
  have hw2i : w.1 * w.2 + w.2 * w.1 = -w.2 := by
    have h := congrArg Prod.snd hw2; dsimp [cpMul, cpAdd, cpNeg] at h; linarith
  rcases x with ⟨u1, v1⟩; rcases y with ⟨u2, v2⟩
  dsimp [cpEmb15, c15Mul]
  rw [he5_sub, he5_sub, he5_add, he5_mul, he5_mul, he5_mul, he5_mul]
  set U1 := cpEmb5 1 u1; set V1 := cpEmb5 1 v1
  set U2 := cpEmb5 1 u2; set V2 := cpEmb5 1 v2
  dsimp [cpAdd, cpSub, cpMul]
  ext <;> dsimp only
  · linear_combination -(V1.1 * V2.1 - V1.2 * V2.2) * hw2r + (V1.1 * V2.2 + V1.2 * V2.1) * hw2i
  · linear_combination -(V1.1 * V2.2 + V1.2 * V2.1) * hw2r - (V1.1 * V2.1 - V1.2 * V2.2) * hw2i

theorem cpEmb15_zeta :
    cpEmb15 c15Zeta = (Real.cos (2 * Real.pi / 15), Real.sin (2 * Real.pi / 15)) := by
  let z1 : ℝ × ℝ := (Real.cos (2 * Real.pi * (1 : ℕ) / 5), Real.sin (2 * Real.pi * (1 : ℕ) / 5))
  let w : ℝ × ℝ := (Real.cos (2 * Real.pi / 3), Real.sin (2 * Real.pi / 3))
  have hw2 := cpOmega_sq.1
  have hw_pow2 : cpPow w 2 = (Real.cos (4 * Real.pi / 3), Real.sin (4 * Real.pi / 3)) := by
    have hp := cpPow_cos_sin (2 * Real.pi / 3) 2
    rw [show ((2 : ℕ) : ℝ) * (2 * Real.pi / 3) = 4 * Real.pi / 3 by push_cast; ring] at hp
    exact hp
  have hz_pow2 : cpPow z1 2 = (Real.cos (4 * Real.pi / 5), Real.sin (4 * Real.pi / 5)) := by
    have hp := cpPow_cos_sin (2 * Real.pi * (1 : ℕ) / 5) 2
    rw [show ((2 : ℕ) : ℝ) * (2 * Real.pi * ((1 : ℕ) : ℝ) / 5) = 4 * Real.pi / 5 by push_cast; ring] at hp
    exact hp
  have h1pw : cpAdd (1, 0) w = cpNeg (cpPow w 2) := by
    have hmw : cpPow w 2 = cpMul w w := by dsimp [cpPow, cpOne, cpMul]; ext <;> ring
    rw [hmw, hw2]; dsimp [cpAdd, cpNeg]; ext <;> ring
  have he5 : cpEmb5 1 (0, 0, -1, 0) = cpNeg (cpPow z1 2) := by
    dsimp [cpEmb5, cpAdd, cpScale, cpNeg, z1]; push_cast; ext <;> ring
  have he15 : cpEmb15 c15Zeta = cpMul (cpPow z1 2) (cpPow w 2) := by
    dsimp [cpEmb15, c15Zeta]
    rw [he5]
    have hm1 : cpAdd (cpNeg (cpPow z1 2)) (cpMul w (cpNeg (cpPow z1 2))) =
        cpMul (cpNeg (cpPow z1 2)) (cpAdd (1, 0) w) := by
      dsimp [cpAdd, cpMul, cpNeg]; ext <;> ring
    rw [hm1, h1pw]
    dsimp [cpMul, cpNeg]; ext <;> ring
  rw [he15, hz_pow2, hw_pow2]
  have hcos : Real.cos (4 * Real.pi / 5) * Real.cos (4 * Real.pi / 3) -
      Real.sin (4 * Real.pi / 5) * Real.sin (4 * Real.pi / 3) = Real.cos (2 * Real.pi / 15) := by
    rw [← Real.cos_add, show 4 * Real.pi / 5 + 4 * Real.pi / 3 = 2 * Real.pi / 15 + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  have hsin : Real.cos (4 * Real.pi / 5) * Real.sin (4 * Real.pi / 3) +
      Real.sin (4 * Real.pi / 5) * Real.cos (4 * Real.pi / 3) = Real.sin (2 * Real.pi / 15) := by
    rw [add_comm (Real.cos _ * Real.sin _), ← Real.sin_add,
      show 4 * Real.pi / 5 + 4 * Real.pi / 3 = 2 * Real.pi / 15 + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
  dsimp [cpMul]; exact Prod.ext hcos hsin

theorem cpNormSq15_le_8TrPos (x : Cyc15) : cpNormSq (cpEmb15 x) ≤ 8 * (c15TrPos x : ℝ) := by
  have hsum2 : ∀ a b : ℝ × ℝ, cpNormSq (cpAdd a b) ≤ 2 * (cpNormSq a + cpNormSq b) := by
    rintro ⟨u1, u2⟩ ⟨v1, v2⟩; dsimp [cpNormSq, cpAdd]
    nlinarith [sq_nonneg (u1 - v1), sq_nonneg (u2 - v2)]
  have hz1_u : cpNormSq (Real.cos (2 * Real.pi * (1 : ℕ) / 5), Real.sin (2 * Real.pi * (1 : ℕ) / 5)) = 1 :=
    (cpPow5_root_eq 1 (Or.inl rfl)).2.2
  have hw_u : cpNormSq (Real.cos (2 * Real.pi / 3), Real.sin (2 * Real.pi / 3)) = 1 := cpOmega_sq.2
  have hc5_le : ∀ u : Cyc5, cpNormSq (cpEmb5 1 u) ≤
      4 * ((u.1 : ℝ) ^ 2 + (u.2.1 : ℝ) ^ 2 + (u.2.2.1 : ℝ) ^ 2 + (u.2.2.2 : ℝ) ^ 2) := by
    rintro ⟨u0, u1, u2, u3⟩
    dsimp [cpEmb5]
    set z := (Real.cos (2 * Real.pi * (1 : ℕ) / 5), Real.sin (2 * Real.pi * (1 : ℕ) / 5))
    have hsc : ∀ (r : ℝ) (p : ℝ × ℝ), cpNormSq p = 1 → cpNormSq (cpScale r p) = r ^ 2 := by
      rintro r ⟨p1, p2⟩ hp; dsimp [cpNormSq, cpScale] at hp ⊢
      have hid : (r * p1) * (r * p1) + (r * p2) * (r * p2) = r ^ 2 * (p1 * p1 + p2 * p2) := by ring
      rw [hid, hp, mul_one]
    have h0 : cpNormSq ((u0 : ℝ), (0 : ℝ)) = (u0 : ℝ) ^ 2 := by dsimp [cpNormSq]; ring
    have h1 : cpNormSq (cpScale (u1 : ℝ) z) = (u1 : ℝ) ^ 2 := hsc _ z hz1_u
    have h2 : cpNormSq (cpScale (u2 : ℝ) (cpPow z 2)) = (u2 : ℝ) ^ 2 := by
      apply hsc; rw [cpNormSq_pow, hz1_u, one_pow]
    have h3 : cpNormSq (cpScale (u3 : ℝ) (cpPow z 3)) = (u3 : ℝ) ^ 2 := by
      apply hsc; rw [cpNormSq_pow, hz1_u, one_pow]
    have t1 := hsum2 ((u0 : ℝ), (0 : ℝ)) (cpScale (u1 : ℝ) z)
    have t2 := hsum2 (cpScale (u2 : ℝ) (cpPow z 2)) (cpScale (u3 : ℝ) (cpPow z 3))
    have t3 := hsum2 (cpAdd ((u0 : ℝ), (0 : ℝ)) (cpScale (u1 : ℝ) z))
      (cpAdd (cpScale (u2 : ℝ) (cpPow z 2)) (cpScale (u3 : ℝ) (cpPow z 3)))
    linarith only [t1, t2, t3, h0, h1, h2, h3]
  dsimp [cpEmb15]
  have t15 := hsum2 (cpEmb5 1 x.1)
    (cpMul (Real.cos (2 * Real.pi / 3), Real.sin (2 * Real.pi / 3)) (cpEmb5 1 x.2))
  rw [cpNormSq_mul, hw_u, one_mul] at t15
  have hu := hc5_le x.1
  have hv := hc5_le x.2
  have htr := c15TrPos_sumSq_le x
  have htr_r : (x.1.1 : ℝ) ^ 2 + (x.1.2.1 : ℝ) ^ 2 + (x.1.2.2.1 : ℝ) ^ 2 + (x.1.2.2.2 : ℝ) ^ 2 +
      (x.2.1 : ℝ) ^ 2 + (x.2.2.1 : ℝ) ^ 2 + (x.2.2.2.1 : ℝ) ^ 2 + (x.2.2.2.2 : ℝ) ^ 2 ≤ (c15TrPos x : ℝ) := by
    exact_mod_cast htr
  linarith only [t15, hu, hv, htr_r]

/-- Minimal `{0, 1}^8` parity repair representative lifting `-x mod 2` into `2 · ℤ[ζ_{15}]`. -/
def c15EvenFix (x : Cyc15) : Cyc15 :=
  ((x.1.1 % 2, x.1.2.1 % 2, x.1.2.2.1 % 2, x.1.2.2.2 % 2),
   (x.2.1 % 2, x.2.2.1 % 2, x.2.2.2.1 % 2, x.2.2.2.2 % 2))

/-- Normalized `mod 2` (`N_8 = 256`) Collatz step in `ℤ[ζ_{15}]`. -/
def c15Mod2Step (m x : Cyc15) : Cyc15 :=
  if c15IsEven x then c15Div2 x
  else c15Div2 (c15Add (c15Mul m x) (c15EvenFix (c15Mul m x)))

private theorem c15IsEven_iff (x : Cyc15) :
    c15IsEven x = true ↔ ∀ i : Fin 8, c15Coord x i % 2 = 0 := by
  rcases x with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
  dsimp [c15IsEven]
  constructor
  · intro h i
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    fin_cases i <;> dsimp [c15Coord] <;> omega
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
    dsimp [c15Coord] at h0 h1 h2 h3 h4 h5 h6 h7
    simp [h0, h1, h2, h3, h4, h5, h6, h7]

private def c15SqSum (x : Cyc15) : ℤ :=
  x.1.1 * x.1.1 + x.1.2.1 * x.1.2.1 + x.1.2.2.1 * x.1.2.2.1 + x.1.2.2.2 * x.1.2.2.2 +
  x.2.1 * x.2.1 + x.2.2.1 * x.2.2.1 + x.2.2.2.1 * x.2.2.2.1 + x.2.2.2.2 * x.2.2.2.2

private theorem c15SqSum_nonneg (x : Cyc15) : 0 ≤ c15SqSum x := by
  dsimp [c15SqSum]
  nlinarith [sq_nonneg x.1.1, sq_nonneg x.1.2.1, sq_nonneg x.1.2.2.1, sq_nonneg x.1.2.2.2,
    sq_nonneg x.2.1, sq_nonneg x.2.2.1, sq_nonneg x.2.2.2.1, sq_nonneg x.2.2.2.2]

private theorem c15SqSum_eq_zero_iff (x : Cyc15) : c15SqSum x = 0 ↔ x = c15Zero := by
  constructor
  · intro h
    rcases x with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
    dsimp [c15SqSum] at h
    have z0 : a0 = 0 := by nlinarith [sq_nonneg a1, sq_nonneg a2, sq_nonneg a3, sq_nonneg b0, sq_nonneg b1, sq_nonneg b2, sq_nonneg b3]
    have z1 : a1 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg a2, sq_nonneg a3, sq_nonneg b0, sq_nonneg b1, sq_nonneg b2, sq_nonneg b3]
    have z2 : a2 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a3, sq_nonneg b0, sq_nonneg b1, sq_nonneg b2, sq_nonneg b3]
    have z3 : a3 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg b0, sq_nonneg b1, sq_nonneg b2, sq_nonneg b3]
    have w0 : b0 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3, sq_nonneg b1, sq_nonneg b2, sq_nonneg b3]
    have w1 : b1 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3, sq_nonneg b0, sq_nonneg b2, sq_nonneg b3]
    have w2 : b2 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3, sq_nonneg b0, sq_nonneg b1, sq_nonneg b3]
    have w3 : b3 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg a1, sq_nonneg a2, sq_nonneg a3, sq_nonneg b0, sq_nonneg b1, sq_nonneg b2]
    subst z0 z1 z2 z3 w0 w1 w2 w3; rfl
  · rintro rfl; rfl

private theorem c15SqSum_div2_lt {x : Cyc15} (hev : c15IsEven x = true) (hne : x ≠ c15Zero) :
    c15SqSum (c15Div2 x) < c15SqSum x := by
  have hc := (c15IsEven_iff x).mp hev
  rcases x with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  have h4 := hc 4; have h5 := hc 5; have h6 := hc 6; have h7 := hc 7
  dsimp [c15Coord] at h0 h1 h2 h3 h4 h5 h6 h7
  have h4s : 4 * c15SqSum (c15Div2 ((a0, a1, a2, a3), (b0, b1, b2, b3))) =
      c15SqSum ((a0, a1, a2, a3), (b0, b1, b2, b3)) := by
    set p0 := a0 / 2; set p1 := a1 / 2; set p2 := a2 / 2; set p3 := a3 / 2
    set p4 := b0 / 2; set p5 := b1 / 2; set p6 := b2 / 2; set p7 := b3 / 2
    have q0 : a0 = 2 * p0 := by omega
    have q1 : a1 = 2 * p1 := by omega
    have q2 : a2 = 2 * p2 := by omega
    have q3 : a3 = 2 * p3 := by omega
    have q4 : b0 = 2 * p4 := by omega
    have q5 : b1 = 2 * p5 := by omega
    have q6 : b2 = 2 * p6 := by omega
    have q7 : b3 = 2 * p7 := by omega
    dsimp [c15SqSum, c15Div2]
    change 4 * (p0 * p0 + p1 * p1 + p2 * p2 + p3 * p3 + p4 * p4 + p5 * p5 + p6 * p6 + p7 * p7) =
      a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3 + b0 * b0 + b1 * b1 + b2 * b2 + b3 * b3
    rw [q0, q1, q2, q3, q4, q5, q6, q7]; ring
  have hpos : 0 < c15SqSum ((a0, a1, a2, a3), (b0, b1, b2, b3)) := by
    have hnn := c15SqSum_nonneg ((a0, a1, a2, a3), (b0, b1, b2, b3))
    have hnz : c15SqSum ((a0, a1, a2, a3), (b0, b1, b2, b3)) ≠ 0 :=
      fun h => hne ((c15SqSum_eq_zero_iff _).mp h)
    omega
  omega

private theorem c15Mod2Step_one_coords (x : Cyc15) :
    c15Mod2Step c15One x =
      ((intEvenHalf x.1.1, intEvenHalf x.1.2.1, intEvenHalf x.1.2.2.1, intEvenHalf x.1.2.2.2),
       (intEvenHalf x.2.1, intEvenHalf x.2.2.1, intEvenHalf x.2.2.2.1, intEvenHalf x.2.2.2.2)) := by
  rcases h_ev : c15IsEven x with _ | _
  · unfold c15Mod2Step
    simp only [h_ev, Bool.false_eq_true, ↓reduceIte, c15Mul_one_left]
    rcases x with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
    dsimp [c15Div2, c15Add, c15EvenFix, cyc5Add]
    simp only [intEvenHalf_formula]
  · unfold c15Mod2Step; simp only [h_ev, ↓reduceIte]
    have hc := (c15IsEven_iff x).mp h_ev
    rcases x with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
    have h4 := hc 4; have h5 := hc 5; have h6 := hc 6; have h7 := hc 7
    dsimp [c15Coord] at h0 h1 h2 h3 h4 h5 h6 h7
    dsimp [c15Div2, intEvenHalf]
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]

private theorem c15Mod2Step_negOne_odd_coords {x : Cyc15} (hx : c15IsEven x = false) :
    c15Mod2Step (c15Neg c15One) x =
      ((intEvenHalf (-x.1.1), intEvenHalf (-x.1.2.1), intEvenHalf (-x.1.2.2.1), intEvenHalf (-x.1.2.2.2)),
       (intEvenHalf (-x.2.1), intEvenHalf (-x.2.2.1), intEvenHalf (-x.2.2.2.1), intEvenHalf (-x.2.2.2.2))) := by
  have hneg : c15Mul (c15Neg c15One) x = c15Neg x := by
    rcases x with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
    dsimp [c15Mul, c15Neg, c15One, cyc5Mul, cyc5Sub, cyc5Add, cyc5Neg, cyc5One, cyc5Zero]
    rw [Prod.mk.injEq]; constructor <;> ext <;> ring
  unfold c15Mod2Step
  simp only [hx, Bool.false_eq_true, ↓reduceIte, hneg]
  rcases x with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
  dsimp [c15Div2, c15Add, c15EvenFix, c15Neg, cyc5Add, cyc5Neg]
  simp only [intEvenHalf_formula]

private theorem c15Mod2_one_reaches (x : Cyc15) :
    ∃ k : ℕ, ∀ i : Fin 8,
      0 ≤ c15Coord ((c15Mod2Step c15One)^[k] x) i ∧
        c15Coord ((c15Mod2Step c15One)^[k] x) i ≤ 1 := by
  have hind : ∀ n : ℕ, ∀ z : Cyc15, (c15SqSum z).natAbs = n →
      ∃ k : ℕ, ∀ i : Fin 8,
        0 ≤ c15Coord ((c15Mod2Step c15One)^[k] z) i ∧
          c15Coord ((c15Mod2Step c15One)^[k] z) i ≤ 1 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro z hn
      by_cases h01 : ∀ i : Fin 8, 0 ≤ c15Coord z i ∧ c15Coord z i ≤ 1
      · exact ⟨0, h01⟩
      · have hex : ∃ i : Fin 8, ¬ (0 ≤ c15Coord z i ∧ c15Coord z i ≤ 1) := by
          by_contra hnone; apply h01; intro i; by_contra hi; exact hnone ⟨i, hi⟩
        have hlt : c15SqSum (c15Mod2Step c15One z) < c15SqSum z := by
          rw [c15Mod2Step_one_coords]
          rcases z with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
          have h0 := intEvenHalf_sq_le a0; have h1 := intEvenHalf_sq_le a1
          have h2 := intEvenHalf_sq_le a2; have h3 := intEvenHalf_sq_le a3
          have h4 := intEvenHalf_sq_le b0; have h5 := intEvenHalf_sq_le b1
          have h6 := intEvenHalf_sq_le b2; have h7 := intEvenHalf_sq_le b3
          dsimp [c15SqSum, c15Coord] at hex ⊢
          rcases hex with ⟨i, hi⟩
          fin_cases i <;>
            (have hi' := intEvenHalf_not01_sq_lt hi; dsimp [c15Coord] at hi'
             linarith only [h0, h1, h2, h3, h4, h5, h6, h7, hi'])
        have hnn := c15SqSum_nonneg (c15Mod2Step c15One z)
        have hnat : (c15SqSum (c15Mod2Step c15One z)).natAbs < n := by omega
        rcases ih _ hnat (c15Mod2Step c15One z) rfl with ⟨k', hk'⟩
        exact ⟨k' + 1, by simpa [Function.iterate_succ_apply] using hk'⟩
  exact hind (c15SqSum x).natAbs x rfl

private theorem c15Mod2_negOne_le (x : Cyc15) :
    c15SqSum (c15Mod2Step (c15Neg c15One) x) ≤ c15SqSum x := by
  rcases h_ev : c15IsEven x with _ | _
  · rw [c15Mod2Step_negOne_odd_coords h_ev]
    rcases x with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
    have h0 := intEvenHalf_sq_le (-a0); have h1 := intEvenHalf_sq_le (-a1)
    have h2 := intEvenHalf_sq_le (-a2); have h3 := intEvenHalf_sq_le (-a3)
    have h4 := intEvenHalf_sq_le (-b0); have h5 := intEvenHalf_sq_le (-b1)
    have h6 := intEvenHalf_sq_le (-b2); have h7 := intEvenHalf_sq_le (-b3)
    dsimp [c15SqSum]
    linarith only [h0, h1, h2, h3, h4, h5, h6, h7]
  · have hstep : c15Mod2Step (c15Neg c15One) x = c15Div2 x := by
      unfold c15Mod2Step; simp only [h_ev, ↓reduceIte]
    rw [hstep]
    by_cases hne : x = c15Zero
    · subst hne; decide
    · exact le_of_lt (c15SqSum_div2_lt h_ev hne)

private theorem c15Mod2_negOne_reaches (x : Cyc15) :
    ∃ k : ℕ, (c15Mod2Step (c15Neg c15One))^[k] x = c15Zero := by
  have hind : ∀ n : ℕ, ∀ z : Cyc15, (c15SqSum z).natAbs = n →
      ∃ k : ℕ, (c15Mod2Step (c15Neg c15One))^[k] z = c15Zero := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro z hn
      by_cases hz0 : z = c15Zero
      · exact ⟨0, hz0⟩
      · have hlt2 : c15SqSum ((c15Mod2Step (c15Neg c15One))^[2] z) < c15SqSum z := by
          rw [Function.iterate_succ_apply', Function.iterate_one]
          rcases h_ev1 : c15IsEven z with _ | _
          · set w := c15Mod2Step (c15Neg c15One) z
            rcases h_ev2 : c15IsEven w with _ | _
            · have hw_eq := c15Mod2Step_negOne_odd_coords h_ev1
              have hw2 := c15Mod2Step_negOne_odd_coords h_ev2
              change c15Mod2Step (c15Neg c15One) w = _ at hw2
              change w = _ at hw_eq
              rw [hw2, hw_eq]
              have h2 : ∀ t : ℤ,
                  intEvenHalf (-intEvenHalf (-t)) * intEvenHalf (-intEvenHalf (-t)) ≤ t * t ∧
                  (t ≠ 0 → intEvenHalf (-intEvenHalf (-t)) * intEvenHalf (-intEvenHalf (-t)) < t * t) := by
                intro t
                have ha := intEvenHalf_sq_le (-t)
                have hb := intEvenHalf_sq_le (-intEvenHalf (-t))
                have hle : intEvenHalf (-intEvenHalf (-t)) * intEvenHalf (-intEvenHalf (-t)) ≤ t * t := by
                  linarith only [ha, hb, show (-t) * (-t) = t * t by ring,
                    show (-intEvenHalf (-t)) * (-intEvenHalf (-t)) = intEvenHalf (-t) * intEvenHalf (-t) by ring]
                refine ⟨hle, fun ht => ?_⟩
                by_cases hneg1 : t = -1
                · subst hneg1; decide
                · have hlt1 : intEvenHalf (-t) * intEvenHalf (-t) < (-t) * (-t) := by
                    by_cases ht1 : t = 1
                    · subst ht1; decide
                    · exact intEvenHalf_sq_lt (by omega)
                  linarith only [hb, hlt1, show (-t) * (-t) = t * t by ring,
                    show (-intEvenHalf (-t)) * (-intEvenHalf (-t)) = intEvenHalf (-t) * intEvenHalf (-t) by ring]
              rcases z with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
              have h0 := h2 a0; have h1 := h2 a1; have h2' := h2 a2; have h3 := h2 a3
              have h4 := h2 b0; have h5 := h2 b1; have h6 := h2 b2; have h7 := h2 b3
              dsimp [c15SqSum]
              have hne : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0 ∨ b0 ≠ 0 ∨ b1 ≠ 0 ∨ b2 ≠ 0 ∨ b3 ≠ 0 := by
                by_contra hall; apply hz0; simp only [not_or, not_ne_iff] at hall
                rcases hall with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
              rcases hne with hne | hne | hne | hne | hne | hne | hne | hne
              · have hs := h0.2 hne; linarith only [hs, h1.1, h2'.1, h3.1, h4.1, h5.1, h6.1, h7.1]
              · have hs := h1.2 hne; linarith only [h0.1, hs, h2'.1, h3.1, h4.1, h5.1, h6.1, h7.1]
              · have hs := h2'.2 hne; linarith only [h0.1, h1.1, hs, h3.1, h4.1, h5.1, h6.1, h7.1]
              · have hs := h3.2 hne; linarith only [h0.1, h1.1, h2'.1, hs, h4.1, h5.1, h6.1, h7.1]
              · have hs := h4.2 hne; linarith only [h0.1, h1.1, h2'.1, h3.1, hs, h5.1, h6.1, h7.1]
              · have hs := h5.2 hne; linarith only [h0.1, h1.1, h2'.1, h3.1, h4.1, hs, h6.1, h7.1]
              · have hs := h6.2 hne; linarith only [h0.1, h1.1, h2'.1, h3.1, h4.1, h5.1, hs, h7.1]
              · have hs := h7.2 hne; linarith only [h0.1, h1.1, h2'.1, h3.1, h4.1, h5.1, h6.1, hs]
            · have hstep2 : c15Mod2Step (c15Neg c15One) w = c15Div2 w := by
                unfold c15Mod2Step; simp only [h_ev2, ↓reduceIte]
              rw [hstep2]
              have hwle := c15Mod2_negOne_le z
              change c15SqSum w ≤ c15SqSum z at hwle
              by_cases hw0 : w = c15Zero
              · rw [hw0]; simp only [show c15Div2 c15Zero = c15Zero by decide]
                have hnn := c15SqSum_nonneg z
                have hnz : c15SqSum z ≠ 0 := fun h => hz0 ((c15SqSum_eq_zero_iff z).mp h)
                have hzero : c15SqSum c15Zero = 0 := by decide
                omega
              · have hdiv_lt := c15SqSum_div2_lt h_ev2 hw0
                omega
          · have hstep1 : c15Mod2Step (c15Neg c15One) z = c15Div2 z := by
              unfold c15Mod2Step; simp only [h_ev1, ↓reduceIte]
            rw [hstep1]
            have hle := c15Mod2_negOne_le (c15Div2 z)
            have hlt := c15SqSum_div2_lt h_ev1 hz0
            omega
        have hnn := c15SqSum_nonneg ((c15Mod2Step (c15Neg c15One))^[2] z)
        have hnat : (c15SqSum ((c15Mod2Step (c15Neg c15One))^[2] z)).natAbs < n := by omega
        rcases ih _ hnat ((c15Mod2Step (c15Neg c15One))^[2] z) rfl with ⟨k', hk'⟩
        refine ⟨k' + 2, ?_⟩
        rw [← Function.iterate_add_apply] at hk'
        exact hk'
  exact hind (c15SqSum x).natAbs x rfl

private theorem c15Mod2_torsion_bound (k : ℕ) (x : Cyc15) :
    (∃ N : ℕ, ∀ n ≥ N, c15TrPos ((c15Mod2Step (c15Pow (c15Neg c15Zeta) k))^[n] x) ≤ 32) ∧
    (c15TrPos x ≤ 32 → c15TrPos (c15Mod2Step (c15Pow (c15Neg c15Zeta) k) x) ≤ 32) := by
  set m := c15Pow (c15Neg c15Zeta) k
  have hm_iso : ∀ z : Cyc15, c15TrPos (c15Mul m z) = c15TrPos z := by
    intro z
    have hk : ∀ j : ℕ, ∀ w : Cyc15, c15TrPos (c15Mul (c15Pow (c15Neg c15Zeta) j) w) = c15TrPos w := by
      intro j; induction j with
      | zero => intro w; simp [c15Pow, c15Mul_one_left]
      | succ j ih =>
        intro w
        have hsp : c15Mul (c15Pow (c15Neg c15Zeta) (j + 1)) w =
            c15Mul (c15Pow (c15Neg c15Zeta) j) (c15Mul (c15Neg c15Zeta) w) := by
          rw [c15Pow, c15Mul_assoc]
        have hnegz : c15Mul (c15Neg c15Zeta) w = c15Neg (c15Mul c15Zeta w) := by
          rcases w with ⟨u, v⟩
          dsimp [c15Mul, c15Neg, c15Zeta, cyc5Mul, cyc5Sub, cyc5Add, cyc5Neg]
          rw [Prod.mk.injEq]; constructor <;> ext <;> ring
        rw [hsp, ih, hnegz, c15TrPos_neg, c15TrPos_zeta_isometry]
    exact hk k z
  have htr_para : ∀ a b : Cyc15, c15TrPos (c15Add a b) ≤ 2 * (c15TrPos a + c15TrPos b) := by
    intro a b
    have hq5_para : ∀ p q : Cyc5, cyc5Q5 (cyc5Add p q) ≤ 2 * (cyc5Q5 p + cyc5Q5 q) := by
      intro p q
      have hnn := cyc5Q5_nonneg (cyc5Sub p q)
      have hid : 2 * (cyc5Q5 p + cyc5Q5 q) - cyc5Q5 (cyc5Add p q) = cyc5Q5 (cyc5Sub p q) := by
        dsimp [cyc5Q5, cyc5Add, cyc5Sub]; ring
      linarith
    dsimp [c15TrPos, c15Add]
    have hsub : cyc5Sub (cyc5Add a.1 b.1) (cyc5Add a.2 b.2) =
        cyc5Add (cyc5Sub a.1 a.2) (cyc5Sub b.1 b.2) := by
      dsimp [cyc5Sub, cyc5Add]; ext <;> ring
    rw [hsub]
    linarith [hq5_para a.1 b.1, hq5_para a.2 b.2, hq5_para (cyc5Sub a.1 a.2) (cyc5Sub b.1 b.2)]
  have hfix_bnd : ∀ y : Cyc15, c15TrPos (c15EvenFix y) ≤ 32 := by
    intro y
    have h01_q5 : ∀ r0 r1 r2 r3 : ℤ, (0 ≤ r0 ∧ r0 ≤ 1) → (0 ≤ r1 ∧ r1 ≤ 1) →
        (0 ≤ r2 ∧ r2 ≤ 1) → (0 ≤ r3 ∧ r3 ≤ 1) → cyc5Q5 (r0, r1, r2, r3) ≤ 6 := by
      intro r0 r1 r2 r3 b0 b1 b2 b3
      rcases (by omega : r0 = 0 ∨ r0 = 1) with rfl | rfl <;>
        rcases (by omega : r1 = 0 ∨ r1 = 1) with rfl | rfl <;>
        rcases (by omega : r2 = 0 ∨ r2 = 1) with rfl | rfl <;>
        rcases (by omega : r3 = 0 ∨ r3 = 1) with rfl | rfl <;> decide
    have hpm1_q5 : ∀ d0 d1 d2 d3 : ℤ, (-1 ≤ d0 ∧ d0 ≤ 1) → (-1 ≤ d1 ∧ d1 ≤ 1) →
        (-1 ≤ d2 ∧ d2 ≤ 1) → (-1 ≤ d3 ∧ d3 ≤ 1) → cyc5Q5 (d0, d1, d2, d3) ≤ 20 := by
      intro d0 d1 d2 d3 b0 b1 b2 b3
      dsimp [cyc5Q5]
      have s0 : d0 * d0 ≤ 1 := by nlinarith
      have s1 : d1 * d1 ≤ 1 := by nlinarith
      have s2 : d2 * d2 ≤ 1 := by nlinarith
      have s3 : d3 * d3 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (d0 + d1 + d2 + d3)]
    rcases y with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
    dsimp [c15TrPos, c15EvenFix, cyc5Sub]
    have q1 := h01_q5 (a0 % 2) (a1 % 2) (a2 % 2) (a3 % 2) (by omega) (by omega) (by omega) (by omega)
    have q2 := h01_q5 (b0 % 2) (b1 % 2) (b2 % 2) (b3 % 2) (by omega) (by omega) (by omega) (by omega)
    have q3 := hpm1_q5 (a0 % 2 - b0 % 2) (a1 % 2 - b1 % 2) (a2 % 2 - b2 % 2) (a3 % 2 - b3 % 2)
      (by omega) (by omega) (by omega) (by omega)
    omega
  have hstep_4 : ∀ z : Cyc15, 4 * c15TrPos (c15Mod2Step m z) ≤ 2 * c15TrPos z + 64 ∧
      (33 ≤ c15TrPos z → c15TrPos (c15Mod2Step m z) < c15TrPos z) := by
    intro z
    have hdiv2_4 : ∀ w : Cyc15, c15IsEven w = true → 4 * c15TrPos (c15Div2 w) = c15TrPos w := by
      intro w hev
      have hc := (c15IsEven_iff w).mp hev
      rcases w with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
      have e0 := hc 0; have e1 := hc 1; have e2 := hc 2; have e3 := hc 3
      have e4 := hc 4; have e5 := hc 5; have e6 := hc 6; have e7 := hc 7
      dsimp [c15Coord] at e0 e1 e2 e3 e4 e5 e6 e7
      have heq : ((a0, a1, a2, a3), (b0, b1, b2, b3)) =
          c15Scale 2 (c15Div2 ((a0, a1, a2, a3), (b0, b1, b2, b3))) := by
        dsimp [c15Scale, c15Div2, cyc5Scale]; rw [Prod.mk.injEq]; constructor <;> ext <;> dsimp only <;> omega
      have hs := c15TrPos_scale 2 (c15Div2 ((a0, a1, a2, a3), (b0, b1, b2, b3)))
      rw [← heq] at hs; linarith
    have hle : 4 * c15TrPos (c15Mod2Step m z) ≤ 2 * c15TrPos z + 64 := by
      rcases h_ev : c15IsEven z with _ | _
      · unfold c15Mod2Step; simp only [h_ev, Bool.false_eq_true, ↓reduceIte]
        have hev_add : c15IsEven (c15Add (c15Mul m z) (c15EvenFix (c15Mul m z))) = true := by
          rcases c15Mul m z with ⟨⟨p0, p1, p2, p3⟩, ⟨q0, q1, q2, q3⟩⟩
          dsimp [c15IsEven, c15Add, c15EvenFix, cyc5Add]
          have hm : ∀ t : ℤ, (t + t % 2) % 2 = 0 := fun t => by omega
          simp [hm]
        rw [hdiv2_4 _ hev_add]
        have hp := htr_para (c15Mul m z) (c15EvenFix (c15Mul m z))
        rw [hm_iso z] at hp
        have hr := hfix_bnd (c15Mul m z)
        omega
      · unfold c15Mod2Step; simp only [h_ev, ↓reduceIte]
        rw [hdiv2_4 z h_ev]
        have hnn := c15TrPos_nonneg z
        omega
    exact ⟨hle, fun h33 => by omega⟩
  have hinv : ∀ z : Cyc15, c15TrPos z ≤ 32 → c15TrPos (c15Mod2Step m z) ≤ 32 := fun z hz => by
    have h := (hstep_4 z).1; omega
  have hinv_n : ∀ z : Cyc15, c15TrPos z ≤ 32 → ∀ n : ℕ, c15TrPos ((c15Mod2Step m)^[n] z) ≤ 32 := by
    intro z hz n; induction n with
    | zero => exact hz
    | succ n ih => rw [Function.iterate_succ_apply']; exact hinv _ ih
  have hreach : ∃ N : ℕ, c15TrPos ((c15Mod2Step m)^[N] x) ≤ 32 := by
    have hind : ∀ t : ℕ, ∀ z : Cyc15, (c15TrPos z).natAbs = t →
        ∃ N : ℕ, c15TrPos ((c15Mod2Step m)^[N] z) ≤ 32 := by
      intro t; induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro z hz
        by_cases h32 : c15TrPos z ≤ 32
        · exact ⟨0, h32⟩
        · have hdrop := (hstep_4 z).2 (by omega)
          have hnn := c15TrPos_nonneg (c15Mod2Step m z)
          have hnat : (c15TrPos (c15Mod2Step m z)).natAbs < t := by omega
          rcases ih _ hnat (c15Mod2Step m z) rfl with ⟨N', hN'⟩
          exact ⟨N' + 1, by simpa [Function.iterate_succ_apply] using hN'⟩
    exact hind (c15TrPos x).natAbs x rfl
  rcases hreach with ⟨N, hN⟩
  refine ⟨⟨N, fun n hn => ?_⟩, hinv x⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, Function.iterate_add_apply]
  exact hinv_n _ hN d

private def c15Fib : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => let p := c15Fib k; (p.2, p.1 + p.2)

private theorem c15Mod2_phi_hensel (k : ℕ) (q : Cyc15) :
    (c15Mod2Step c15Phi)^[k] (c15Add (c15Add c15One c15Phi) (c15Scale ((2 : ℤ) ^ k) q)) =
      c15Add (c15Add c15One c15Phi) (c15Mul (c15Pow c15Phi k) q) := by
  have hone_step : ∀ r : Cyc15,
      c15Mod2Step c15Phi (c15Add (c15Add c15One c15Phi) (c15Scale 2 r)) =
        c15Add (c15Add c15One c15Phi) (c15Mul c15Phi r) := by
    intro r
    have hnd : c15IsEven (c15Add (c15Add c15One c15Phi) (c15Scale 2 r)) = false := by
      rcases r with ⟨⟨r0, r1, r2, r3⟩, ⟨s0, s1, s2, s3⟩⟩
      dsimp [c15IsEven, c15Add, c15One, c15Phi, c15Scale, cyc5Add, cyc5One, cyc5Phi, cyc5Zero, cyc5Scale]
      have hm : (1 + 2 * r0) % 2 = 1 := by omega
      simp [hm]
    unfold c15Mod2Step; simp only [hnd, Bool.false_eq_true, ↓reduceIte]
    have hfp : c15Mul c15Phi (c15Add c15One c15Phi) =
        ((1, 0, -2, -2), cyc5Zero) := by decide
    have hsc_m : c15Mul c15Phi (c15Scale 2 r) = c15Scale 2 (c15Mul c15Phi r) := by
      rw [c15Mul_comm, c15Mul_scale_left, c15Mul_comm]
    rw [c15Mul_add, hfp, hsc_m]
    rcases c15Mul c15Phi r with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
    dsimp [c15Div2, c15Add, c15EvenFix, c15One, c15Phi, c15Scale, cyc5Add, cyc5One, cyc5Phi, cyc5Zero, cyc5Scale]
    have p0 : (1 + 2 * a0) % 2 = 1 := by omega
    have p1 : (0 + 2 * a1) % 2 = 0 := by omega
    have p2 : (-2 + 2 * a2) % 2 = 0 := by omega
    have p3 : (-2 + 2 * a3) % 2 = 0 := by omega
    have p4 : (0 + 2 * b0) % 2 = 0 := by omega
    have p5 : (0 + 2 * b1) % 2 = 0 := by omega
    have p6 : (0 + 2 * b2) % 2 = 0 := by omega
    have p7 : (0 + 2 * b3) % 2 = 0 := by omega
    simp only [p0, p1, p2, p3, p4, p5, p6, p7]
    rw [Prod.mk.injEq]; constructor <;> ext <;> dsimp only <;> omega
  revert q; induction k with
  | zero =>
    intro q
    have hs1 : ∀ z : Cyc15, c15Scale 1 z = z := by
      rintro ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
      dsimp [c15Scale, cyc5Scale]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring
    simp [c15Pow, hs1, c15Mul_one_left]
  | succ k ih =>
    intro q
    rw [Function.iterate_succ_apply]
    have h2s : c15Scale ((2 : ℤ) ^ (k + 1)) q = c15Scale 2 (c15Scale ((2 : ℤ) ^ k) q) := by
      rcases q with ⟨⟨q0, q1, q2, q3⟩, ⟨s0, s1, s2, s3⟩⟩
      dsimp [c15Scale, cyc5Scale]; rw [Prod.mk.injEq]; constructor <;> ext <;> dsimp only <;> ring
    rw [h2s, hone_step]
    have ihq := ih (c15Mul c15Phi q)
    have hsc_mv : c15Scale ((2 : ℤ) ^ k) (c15Mul c15Phi q) =
        c15Mul c15Phi (c15Scale ((2 : ℤ) ^ k) q) := by
      rw [c15Mul_comm c15Phi, ← c15Mul_scale_left, c15Mul_comm]
    rw [hsc_mv] at ihq
    rw [ihq]; congr 1; rw [← c15Mul_assoc]; rfl

private theorem c15Mod2_phi_grow :
    ∀ B : ℕ, ∃ N : ℕ, ∀ k ≥ N, (B : ℤ) < c15TrPos (c15Pow c15Phi k) := by
  have hfib_eq : ∀ k : ℕ, c15Pow c15Phi k =
      c15Add (c15Scale (c15Fib k).1 c15One) (c15Scale (c15Fib k).2 c15Phi) := by
    intro k; induction k with
    | zero => decide
    | succ k ih =>
      have hst : c15Pow c15Phi (k + 1) = c15Mul (c15Pow c15Phi k) c15Phi := rfl
      rw [hst, ih]
      dsimp [c15Fib]
      have h1 : c15Mul c15One c15Phi = c15Phi := by decide
      have h2 : c15Mul c15Phi c15Phi = c15Add c15One c15Phi := by decide
      rw [c15Add_mul, c15Mul_scale_left, c15Mul_scale_left, h1, h2]
      dsimp [c15Add, c15Scale, c15One, c15Phi, cyc5Add, cyc5Scale, cyc5One, cyc5Phi, cyc5Zero]
      rw [Prod.mk.injEq]; constructor <;> ext <;> dsimp only <;> ring
  have hfib_pos : ∀ k : ℕ, 0 ≤ (c15Fib k).1 ∧ 0 ≤ (c15Fib k).2 ∧
      (k : ℤ) ≤ (c15Fib k).1 + (c15Fib k).2 ∧ (1 ≤ k → 1 ≤ (c15Fib k).2) := by
    intro k; induction k with
    | zero => decide
    | succ k ih =>
      have h1 : (c15Fib (k + 1)).1 = (c15Fib k).2 := rfl
      have h2 : (c15Fib (k + 1)).2 = (c15Fib k).1 + (c15Fib k).2 := rfl
      by_cases hk0 : k = 0
      · subst hk0; decide
      · have hk1 : 1 ≤ k := by omega
        have hb := ih.2.2.2 hk1
        omega
  have htr_lb : ∀ k : ℕ, (k : ℤ) * (k : ℤ) ≤ c15TrPos (c15Pow c15Phi k) := by
    intro k
    rw [hfib_eq k]
    set a := (c15Fib k).1; set b := (c15Fib k).2
    have hp := hfib_pos k
    have htr : c15TrPos (c15Add (c15Scale a c15One) (c15Scale b c15Phi)) =
        2 * (4 * a * a + 4 * a * b + 6 * b * b) := by
      dsimp [c15TrPos, c15Add, c15Scale, c15One, c15Phi, cyc5Q5, cyc5Add, cyc5Scale,
        cyc5One, cyc5Phi, cyc5Zero, cyc5Sub]
      ring
    rw [htr]
    have hsq : (k : ℤ) * (k : ℤ) ≤ (a + b) * (a + b) := by
      nlinarith only [hp.1, hp.2.1, hp.2.2.1]
    nlinarith only [hsq, sq_nonneg a, sq_nonneg b, mul_nonneg hp.1 hp.2.1]
  intro B
  refine ⟨B + 1, fun k hk => ?_⟩
  have hk' : (B : ℤ) + 1 ≤ (k : ℤ) := by omega
  have hlb := htr_lb k
  nlinarith only [hk', hlb]

/-- Canonical rational multiplier `k_t = (2^{15t} - 1) / 151` for `mod 2` `15t`-step Hensel orbits under `(1 - ζ_{15})^{-1}`. -/
def c15KT (t : ℕ) : ℤ := ((2 : ℤ) ^ (15 * t) - 1) / 151

private theorem c15KT_mul (t : ℕ) : 151 * c15KT t = (2 : ℤ) ^ (15 * t) - 1 := by
  have hdvd : ∃ m : ℤ, (2 : ℤ) ^ (15 * t) - 1 = 151 * m := by
    induction t with
    | zero => exact ⟨0, by decide⟩
    | succ t ih =>
      rcases ih with ⟨m, hm⟩
      refine ⟨(2 : ℤ) ^ 15 * m + 217, ?_⟩
      have hpow : (2 : ℤ) ^ (15 * (t + 1)) = (2 : ℤ) ^ 15 * (2 : ℤ) ^ (15 * t) := by
        rw [Nat.mul_add, Nat.mul_one, pow_add, mul_comm]
      have h32768 : (2 : ℤ) ^ 15 = 151 * 217 + 1 := by decide
      rw [hpow]
      have hm' : (2 : ℤ) ^ (15 * t) = 151 * m + 1 := by linarith
      rw [hm']
      linarith [h32768]
  rcases hdvd with ⟨m, hm⟩
  dsimp [c15KT]
  omega

private theorem c15_151_odd_of_rel (X C U : Cyc15) (hc0 : C.1.1 = 87)
    (h : c15Add (c15Scale 151 X) (c15Neg C) = c15Neg (c15Scale 2 U)) :
    c15IsEven X = false := by
  have h0 := congrArg (fun z => z.1.1) h
  dsimp [c15Add, c15Scale, c15Neg, cyc5Add, cyc5Scale, cyc5Neg] at h0
  rw [hc0] at h0
  have hx0 : X.1.1 % 2 = 1 := by omega
  rcases X with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
  dsimp only at hx0
  dsimp [c15IsEven]; simp [hx0]

private theorem int_151_add1_even (y c u : ℤ) (h : 151 * (y + 1) + -(2 * c) = -(2 * u)) :
    (y + 1) % 2 = 0 := by omega

private theorem int_151_even (y c u : ℤ) (h : 151 * (y + 0) + -(2 * c) = -(2 * u)) :
    y % 2 = 0 := by omega

private theorem c15_151_even_of_add_one_rel (Y C U : Cyc15)
    (h : c15Add (c15Scale 151 (c15Add Y c15One)) (c15Neg (c15Scale 2 C)) = c15Neg (c15Scale 2 U)) :
    c15IsEven (c15Add Y c15One) = true := by
  rcases Y with ⟨⟨y0, y1, y2, y3⟩, ⟨z0, z1, z2, z3⟩⟩
  rcases C with ⟨⟨c0, c1, c2, c3⟩, ⟨d0, d1, d2, d3⟩⟩
  rcases U with ⟨⟨u0, u1, u2, u3⟩, ⟨v0, v1, v2, v3⟩⟩
  have h0 := congrArg (fun z => z.1.1) h; have h1 := congrArg (fun z => z.1.2.1) h
  have h2 := congrArg (fun z => z.1.2.2.1) h; have h3 := congrArg (fun z => z.1.2.2.2) h
  have h4 := congrArg (fun z => z.2.1) h; have h5 := congrArg (fun z => z.2.2.1) h
  have h6 := congrArg (fun z => z.2.2.2.1) h; have h7 := congrArg (fun z => z.2.2.2.2) h
  dsimp [c15Add, c15Scale, c15Neg, c15One, cyc5Add, cyc5Scale, cyc5Neg, cyc5One, cyc5Zero]
    at h0 h1 h2 h3 h4 h5 h6 h7
  dsimp [c15IsEven, c15Add, c15One, cyc5Add, cyc5One, cyc5Zero]
  have e0 := int_151_add1_even y0 c0 u0 h0
  have e1 := int_151_even y1 c1 u1 h1
  have e2 := int_151_even y2 c2 u2 h2
  have e3 := int_151_even y3 c3 u3 h3
  have e4 := int_151_even z0 d0 v0 h4
  have e5 := int_151_even z1 d1 v1 h5
  have e6 := int_151_even z2 d2 v2 h6
  have e7 := int_151_even z3 d3 v3 h7
  simp [e0, e1, e2, e3, e4, e5, e6, e7]

private theorem c15EvenFix_eq_one_of_add_one_even (Y : Cyc15)
    (hev : c15IsEven (c15Add Y c15One) = true) :
    c15EvenFix Y = c15One := by
  have hc := (c15IsEven_iff (c15Add Y c15One)).mp hev
  rcases Y with ⟨⟨y0, y1, y2, y3⟩, ⟨z0, z1, z2, z3⟩⟩
  have e0 := hc 0; have e1 := hc 1; have e2 := hc 2; have e3 := hc 3
  have e4 := hc 4; have e5 := hc 5; have e6 := hc 6; have e7 := hc 7
  dsimp [c15Coord, c15Add, c15One, cyc5Add, cyc5One, cyc5Zero] at e0 e1 e2 e3 e4 e5 e6 e7
  dsimp [c15EvenFix, c15One, cyc5One, cyc5Zero]
  have f0 : y0 % 2 = 1 := by omega
  have f1 : y1 % 2 = 0 := by omega
  have f2 : y2 % 2 = 0 := by omega
  have f3 : y3 % 2 = 0 := by omega
  have f4 : z0 % 2 = 0 := by omega
  have f5 : z1 % 2 = 0 := by omega
  have f6 : z2 % 2 = 0 := by omega
  have f7 : z3 % 2 = 0 := by omega
  simp [f0, f1, f2, f3, f4, f5, f6, f7]

private theorem c15Scale2_div2 (Z : Cyc15) (hev : c15IsEven Z = true) :
    c15Scale 2 (c15Div2 Z) = Z := by
  have hc := (c15IsEven_iff Z).mp hev
  rcases Z with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
  have e0 := hc 0; have e1 := hc 1; have e2 := hc 2; have e3 := hc 3
  have e4 := hc 4; have e5 := hc 5; have e6 := hc 6; have e7 := hc 7
  dsimp [c15Coord] at e0 e1 e2 e3 e4 e5 e6 e7
  dsimp [c15Scale, c15Div2, cyc5Scale]; rw [Prod.mk.injEq]; constructor <;> ext <;> dsimp only <;> omega

private theorem c15Mod2_qInv_hensel_gen (m : ℕ) :
    ∀ x w : Cyc15,
      c15Add (c15Scale 151 x) (c15Neg c15Cof151) = c15Neg (c15Scale ((2 : ℤ) ^ m) w) →
      ∀ j : ℕ, j ≤ m →
        c15Add (c15Scale 151 ((c15Mod2Step c15QInv)^[j] x)) (c15Neg c15Cof151) =
          c15Neg (c15Scale ((2 : ℤ) ^ (m - j)) (c15Mul (c15Pow c15QInv j) w)) := by
  have h151_cof : c15Mul c15QInv c15Cof151 = c15Sub (c15Scale 2 c15Cof151) (c15Scale 151 c15One) := by
    decide
  have hs151 : ∀ z : Cyc15, c15Scale 151 z = c15Mul (c15Scale 151 c15One) z := by
    intro z; rw [c15Mul_scale_left, c15Mul_one_left]
  have hsc_id_gen : ∀ y C : Cyc15,
      c15Add (c15Scale 151 y) (c15Neg (c15Sub (c15Scale 2 C) (c15Scale 151 c15One))) =
        c15Add (c15Scale 151 (c15Add y c15One)) (c15Neg (c15Scale 2 C)) := by
    intro y C
    rcases y with ⟨⟨y0, y1, y2, y3⟩, ⟨z0, z1, z2, z3⟩⟩
    rcases C with ⟨⟨c0, c1, c2, c3⟩, ⟨d0, d1, d2, d3⟩⟩
    dsimp [c15Add, c15Scale, c15Neg, c15Sub, c15One,
      cyc5Add, cyc5Scale, cyc5Neg, cyc5Sub, cyc5One, cyc5Zero]
    rw [Prod.mk.injEq]; constructor <;> ext <;> ring
  have hsc2_dist : ∀ a b : Cyc15,
      c15Scale 2 (c15Add (c15Scale 151 a) (c15Neg b)) =
        c15Add (c15Scale 151 (c15Scale 2 a)) (c15Neg (c15Scale 2 b)) := by
    intro a b
    rcases a with ⟨⟨a0, a1, a2, a3⟩, ⟨a4, a5, a6, a7⟩⟩
    rcases b with ⟨⟨b0, b1, b2, b3⟩, ⟨b4, b5, b6, b7⟩⟩
    dsimp [c15Add, c15Scale, c15Neg, cyc5Add, cyc5Scale, cyc5Neg]
    rw [Prod.mk.injEq]; constructor <;> ext <;> ring
  have hscale2_inj : ∀ a b : Cyc15, c15Scale 2 a = c15Scale 2 b → a = b := by
    rintro ⟨⟨a0, a1, a2, a3⟩, ⟨a4, a5, a6, a7⟩⟩ ⟨⟨b0, b1, b2, b3⟩, ⟨b4, b5, b6, b7⟩⟩ h
    have p0 := congrArg (fun z => z.1.1) h; have p1 := congrArg (fun z => z.1.2.1) h
    have p2 := congrArg (fun z => z.1.2.2.1) h; have p3 := congrArg (fun z => z.1.2.2.2) h
    have p4 := congrArg (fun z => z.2.1) h; have p5 := congrArg (fun z => z.2.2.1) h
    have p6 := congrArg (fun z => z.2.2.2.1) h; have p7 := congrArg (fun z => z.2.2.2.2) h
    dsimp [c15Scale, cyc5Scale] at p0 p1 p2 p3 p4 p5 p6 p7
    rw [Prod.mk.injEq]; constructor <;> ext <;> dsimp only <;> omega
  have step1 : ∀ (r : ℕ) (xr wr : Cyc15), 1 ≤ r →
      c15Add (c15Scale 151 xr) (c15Neg c15Cof151) = c15Neg (c15Scale ((2 : ℤ) ^ r) wr) →
      c15Add (c15Scale 151 (c15Mod2Step c15QInv xr)) (c15Neg c15Cof151) =
        c15Neg (c15Scale ((2 : ℤ) ^ (r - 1)) (c15Mul c15QInv wr)) := by
    intro r xr wr hr hrel
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
    have h2pow : (2 : ℤ) ^ (r' + 1) = 2 * (2 : ℤ) ^ r' := by rw [pow_succ']
    set W := c15Scale ((2 : ℤ) ^ r') wr
    have hrel' : c15Add (c15Scale 151 xr) (c15Neg c15Cof151) = c15Neg (c15Scale 2 W) := by
      rw [hrel]; dsimp [W]
      rcases wr with ⟨⟨w0, w1, w2, w3⟩, ⟨w4, w5, w6, w7⟩⟩
      dsimp [c15Neg, c15Scale, cyc5Neg, cyc5Scale]; rw [Prod.mk.injEq]; constructor <;> ext <;> dsimp only <;>
        (rw [h2pow]; ring)
    have hxr_odd : c15IsEven xr = false := c15_151_odd_of_rel xr c15Cof151 W rfl hrel'
    have hmul_q : c15Add (c15Scale 151 (c15Mul c15QInv xr)) (c15Neg (c15Mul c15QInv c15Cof151)) =
        c15Neg (c15Scale 2 (c15Mul c15QInv W)) := by
      have hlin : c15Add (c15Scale 151 (c15Mul c15QInv xr)) (c15Neg (c15Mul c15QInv c15Cof151)) =
          c15Mul c15QInv (c15Add (c15Scale 151 xr) (c15Neg c15Cof151)) := by
        rw [hs151 (c15Mul c15QInv xr), hs151 xr]
        have hc : ∀ a b : Cyc15, c15Add a (c15Neg b) = c15Sub a b := by
          rintro ⟨⟨a0, a1, a2, a3⟩, ⟨a4, a5, a6, a7⟩⟩ ⟨⟨b0, b1, b2, b3⟩, ⟨b4, b5, b6, b7⟩⟩
          dsimp [c15Add, c15Neg, c15Sub, cyc5Add, cyc5Neg, cyc5Sub]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring
        have hms : ∀ a b c : Cyc15, c15Mul a (c15Sub b c) = c15Sub (c15Mul a b) (c15Mul a c) := by
          rintro ⟨u1, v1⟩ ⟨u2, v2⟩ ⟨u3, v3⟩
          dsimp [c15Mul, c15Sub]; simp only [cyc5Mul_sub]
          rcases cyc5Mul u1 u2; rcases cyc5Mul u1 u3; rcases cyc5Mul v1 v2; rcases cyc5Mul v1 v3
          rcases cyc5Mul u1 v2; rcases cyc5Mul u1 v3; rcases cyc5Mul v1 u2; rcases cyc5Mul v1 u3
          dsimp [cyc5Sub, cyc5Add]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring
        rw [hc, hc, hms]
        congr 1
        rw [← c15Mul_assoc, ← c15Mul_assoc, c15Mul_comm (c15Scale 151 c15One) c15QInv]
      rw [hlin, hrel']
      have hn : ∀ a : Cyc15, c15Mul c15QInv (c15Neg a) = c15Neg (c15Mul c15QInv a) := by
        intro a; rcases a with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
        dsimp [c15Mul, c15Neg, cyc5Mul, cyc5Sub, cyc5Add, cyc5Neg]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring
      rw [hn, c15Mul_comm c15QInv (c15Scale 2 W), c15Mul_scale_left, c15Mul_comm W c15QInv]
    rw [h151_cof] at hmul_q
    set y := c15Mul c15QInv xr
    have hy_ev1 : c15IsEven (c15Add y c15One) = true := by
      have hq := hmul_q
      rw [hsc_id_gen y c15Cof151] at hq
      exact c15_151_even_of_add_one_rel y c15Cof151 (c15Mul c15QInv W) hq
    have hy_fix : c15EvenFix y = c15One := c15EvenFix_eq_one_of_add_one_even y hy_ev1
    have hstep_eq : c15Mod2Step c15QInv xr = c15Div2 (c15Add y c15One) := by
      unfold c15Mod2Step; simp only [hxr_odd, Bool.false_eq_true, ↓reduceIte]; rw [hy_fix]
    have h2div : c15Scale 2 (c15Div2 (c15Add y c15One)) = c15Add y c15One :=
      c15Scale2_div2 _ hy_ev1
    rw [hstep_eq]
    set nxt := c15Div2 (c15Add y c15One)
    have hr1 : r' + 1 - 1 = r' := by omega
    rw [hr1]
    apply hscale2_inj
    have hL : c15Scale 2 (c15Add (c15Scale 151 nxt) (c15Neg c15Cof151)) =
        c15Add (c15Scale 151 (c15Add y c15One)) (c15Neg (c15Scale 2 c15Cof151)) := by
      rw [hsc2_dist nxt c15Cof151, h2div]
    rw [hL, ← hsc_id_gen y c15Cof151, hmul_q]
    dsimp [W]
    have hcm : c15Mul c15QInv (c15Scale ((2 : ℤ) ^ r') wr) =
        c15Scale ((2 : ℤ) ^ r') (c15Mul c15QInv wr) := by
      rw [c15Mul_comm, c15Mul_scale_left, c15Mul_comm]
    rw [hcm]
    rcases c15Mul c15QInv wr with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
    dsimp [c15Scale, c15Neg, cyc5Scale, cyc5Neg]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring
  intro x w hx j hj
  induction j with
  | zero =>
    simp only [Nat.iterate, Nat.sub_zero, c15Pow, c15Mul_one_left]
    exact hx
  | succ j ih =>
    have hj' : j ≤ m := by omega
    have hr : 1 ≤ m - j := by omega
    have hih := ih hj'
    rw [Function.iterate_succ_apply']
    have hs := step1 (m - j) ((c15Mod2Step c15QInv)^[j] x) (c15Mul (c15Pow c15QInv j) w) hr hih
    have hsub_eq : m - j - 1 = m - (j + 1) := by omega
    rw [hsub_eq] at hs
    have hp_eq : c15Mul c15QInv (c15Mul (c15Pow c15QInv j) w) =
        c15Mul (c15Pow c15QInv (j + 1)) w := by
      rw [← c15Mul_assoc, c15Mul_comm c15QInv, ← c15Pow]
    rw [hp_eq] at hs
    exact hs

private theorem c15Mod2_qInv_hensel_and_grow (t : ℕ) :
    let x0 := c15Scale (-c15KT t) c15Cof151
    let xt := (c15Mod2Step c15QInv)^[15 * t] x0
    c15Add (c15Scale 151 xt) (c15Neg c15Cof151) =
      c15Neg (c15Mul (c15Pow c15QInv (15 * t)) c15Cof151) ∧
    ((4 : ℝ) ^ (15 * t) / 2 - 1) ≤ (151 : ℝ) ^ 2 * 8 * (c15TrPos xt : ℝ) := by
  intro x0 xt
  have hx0_rel : c15Add (c15Scale 151 x0) (c15Neg c15Cof151) =
      c15Neg (c15Scale ((2 : ℤ) ^ (15 * t)) c15Cof151) := by
    have hkt := c15KT_mul t
    dsimp [x0]
    rcases c15Cof151 with ⟨⟨c0, c1, c2, c3⟩, ⟨d0, d1, d2, d3⟩⟩
    dsimp [c15Add, c15Scale, c15Neg, cyc5Add, cyc5Scale, cyc5Neg]
    rw [Prod.mk.injEq]; constructor <;> ext <;> dsimp only <;>
      [linear_combination -c0 * hkt; linear_combination -c1 * hkt; linear_combination -c2 * hkt; linear_combination -c3 * hkt;
       linear_combination -d0 * hkt; linear_combination -d1 * hkt; linear_combination -d2 * hkt; linear_combination -d3 * hkt]
  have hgen := c15Mod2_qInv_hensel_gen (15 * t) x0 c15Cof151 hx0_rel (15 * t) (le_refl _)
  rw [Nat.sub_self, pow_zero] at hgen
  have hs1 : ∀ z : Cyc15, c15Scale 1 z = z := by
    rintro ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
    dsimp [c15Scale, cyc5Scale]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring
  rw [hs1] at hgen
  have hlt_q : (4 : ℝ) < cpNormSq (cpEmb15 c15QInv) := by
    have hunit : cpEmb15 (c15Sub c15One c15Zeta) =
        (1 - Real.cos (2 * Real.pi / 15), -Real.sin (2 * Real.pi / 15)) := by
      have hsub : cpEmb15 (c15Sub c15One c15Zeta) = cpSub (cpEmb15 c15One) (cpEmb15 c15Zeta) := by
        have h := cpEmb15_add (c15Sub c15One c15Zeta) c15Zeta
        have hid : c15Add (c15Sub c15One c15Zeta) c15Zeta = c15One := by
          dsimp [c15Add, c15Sub, cyc5Add, cyc5Sub]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring
        rw [hid] at h
        have hc := congrArg (fun p => cpSub p (cpEmb15 c15Zeta)) h
        have hc1 := congrArg Prod.fst hc
        have hc2 := congrArg Prod.snd hc
        dsimp [cpAdd, cpSub] at hc1 hc2
        ext <;> dsimp [cpSub] <;> linarith
      have h1 : cpEmb15 c15One = (1, 0) := by
        dsimp [cpEmb15, c15One, cpEmb5, cyc5One, cyc5Zero, cpAdd, cpScale, cpMul]; ext <;> simp
      rw [hsub, h1, cpEmb15_zeta]; dsimp [cpSub]; ext <;> ring
    have hns : cpNormSq (cpEmb15 (c15Sub c15One c15Zeta)) = 2 - 2 * Real.cos (2 * Real.pi / 15) := by
      rw [hunit]
      have hs := Real.cos_sq_add_sin_sq (2 * Real.pi / 15)
      dsimp [cpNormSq]; linear_combination hs
    have hpos : 0 < cpNormSq (cpEmb15 (c15Sub c15One c15Zeta)) := by
      rw [hns]
      have h0 : (0 : ℝ) < 2 * Real.pi / 15 := by positivity
      have hle : 2 * Real.pi / 15 ≤ Real.pi := by linarith [Real.pi_pos]
      have hlt : Real.cos (2 * Real.pi / 15) < 1 := by
        calc Real.cos (2 * Real.pi / 15) < Real.cos 0 := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hle h0
          _ = 1 := Real.cos_zero
      linarith
    have hq_lt : cpNormSq (cpEmb15 (c15Sub c15One c15Zeta)) < 1 / 4 := by
      rw [hns]; linarith [cos_2pi15_gt]
    have hmul1 : c15Mul (c15Sub c15One c15Zeta) c15QInv = c15One := by decide
    have he1 := congrArg cpEmb15 hmul1
    rw [cpEmb15_mul, show cpEmb15 c15One = (1, 0) by
      dsimp [cpEmb15, c15One, cpEmb5, cyc5One, cyc5Zero, cpAdd, cpScale, cpMul]; ext <;> simp] at he1
    have hmn := congrArg cpNormSq he1
    rw [cpNormSq_mul, show cpNormSq ((1 : ℝ), (0 : ℝ)) = 1 by dsimp [cpNormSq]; norm_num] at hmn
    have hnq := cpNormSq_nonneg (cpEmb15 c15QInv)
    nlinarith only [hpos, hq_lt, hmn, hnq]
  have hC_ge1 : 1 ≤ cpNormSq (cpEmb15 c15Cof151) := by
    have h2q : c15Mul (c15Sub (c15Scale 2 c15One) c15QInv) c15Cof151 = c15Scale 151 c15One := by decide
    have he := congrArg cpEmb15 h2q
    have hsc151 : cpEmb15 (c15Scale 151 c15One) = (151, 0) := by
      dsimp [cpEmb15, c15Scale, c15One, cpEmb5, cyc5Scale, cyc5One, cyc5Zero, cpAdd, cpScale, cpMul]
      ext <;> simp
    rw [cpEmb15_mul, hsc151] at he
    have hmn := congrArg cpNormSq he
    rw [cpNormSq_mul, show cpNormSq ((151 : ℝ), (0 : ℝ)) = 22801 by dsimp [cpNormSq]; norm_num] at hmn
    have hle : cpNormSq (cpEmb15 (c15Sub (c15Scale 2 c15One) c15QInv)) ≤
        8 * (c15TrPos (c15Sub (c15Scale 2 c15One) c15QInv) : ℝ) := cpNormSq15_le_8TrPos _
    have hval : c15TrPos (c15Sub (c15Scale 2 c15One) c15QInv) = 32 := by decide
    rw [hval, show (8 : ℝ) * ((32 : ℤ) : ℝ) = 256 by norm_num] at hle
    have hnn := cpNormSq_nonneg (cpEmb15 (c15Sub (c15Scale 2 c15One) c15QInv))
    have hnc := cpNormSq_nonneg (cpEmb15 c15Cof151)
    nlinarith only [hmn, hle, hnn, hnc]
  have hq_pow : cpEmb15 (c15Mul (c15Pow c15QInv (15 * t)) c15Cof151) =
      cpMul (cpPow (cpEmb15 c15QInv) (15 * t)) (cpEmb15 c15Cof151) := by
    rw [cpEmb15_mul]
    congr 1
    induction (15 * t) with
    | zero =>
      dsimp [c15Pow, cpPow, cpOne, cpEmb15, c15One, cpEmb5, cyc5One, cyc5Zero, cpAdd, cpScale, cpMul]
      ext <;> simp
    | succ n ih =>
      rw [c15Pow, cpPow, cpEmb15_mul, ih]
  have hnorm_rhs : (4 : ℝ) ^ (15 * t) * cpNormSq (cpEmb15 c15Cof151) ≤
      cpNormSq (cpEmb15 (c15Mul (c15Pow c15QInv (15 * t)) c15Cof151)) := by
    rw [hq_pow, cpNormSq_mul, cpNormSq_pow]
    have h4pow : (4 : ℝ) ^ (15 * t) ≤ (cpNormSq (cpEmb15 c15QInv)) ^ (15 * t) :=
      pow_le_pow_left₀ (by norm_num) (le_of_lt hlt_q) _
    exact mul_le_mul_of_nonneg_right h4pow (cpNormSq_nonneg _)
  have hemb_rel := congrArg cpEmb15 hgen
  have hsc_e : ∀ z : Cyc15, cpEmb15 (c15Scale 151 z) = cpScale 151 (cpEmb15 z) := by
    intro z
    have hc : c15Scale 151 z = c15Mul (c15Scale 151 c15One) z := by rw [c15Mul_scale_left, c15Mul_one_left]
    rw [hc, cpEmb15_mul]
    have h151 : cpEmb15 (c15Scale 151 c15One) = (151, 0) := by
      dsimp [cpEmb15, c15Scale, c15One, cpEmb5, cyc5Scale, cyc5One, cyc5Zero, cpAdd, cpScale, cpMul]
      ext <;> simp
    rw [h151]; dsimp [cpMul, cpScale]; ext <;> ring
  have hneg_e : ∀ z : Cyc15, cpEmb15 (c15Neg z) = cpNeg (cpEmb15 z) := by
    intro z
    have h0 := cpEmb15_add z (c15Neg z)
    have hz : c15Add z (c15Neg z) = c15Zero := by
      rcases z with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
      dsimp [c15Add, c15Neg, c15Zero, cyc5Add, cyc5Neg, cyc5Zero]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring
    have he0 : cpEmb15 c15Zero = (0, 0) := by
      dsimp [cpEmb15, c15Zero, cpEmb5, cyc5Zero, cpAdd, cpScale, cpMul]; ext <;> simp
    rw [hz, he0] at h0
    have h0r := congrArg Prod.fst h0
    have h0i := congrArg Prod.snd h0
    dsimp [cpAdd] at h0r h0i
    dsimp [cpNeg]; ext <;> dsimp only <;> linarith
  rw [cpEmb15_add, hsc_e, hneg_e, hneg_e] at hemb_rel
  have htri : cpNormSq (cpEmb15 (c15Mul (c15Pow c15QInv (15 * t)) c15Cof151)) ≤
      2 * (cpNormSq (cpEmb15 c15Cof151) + (151 : ℝ) ^ 2 * cpNormSq (cpEmb15 xt)) := by
    have heq_neg : cpEmb15 (c15Mul (c15Pow c15QInv (15 * t)) c15Cof151) =
        cpAdd (cpEmb15 c15Cof151) (cpNeg (cpScale 151 (cpEmb15 xt))) := by
      have hr := congrArg Prod.fst hemb_rel
      have hi := congrArg Prod.snd hemb_rel
      dsimp [cpAdd, cpNeg] at hr hi
      dsimp [cpAdd, cpNeg]; ext <;> dsimp only <;> linarith
    rw [heq_neg]
    have hsum2 : ∀ a b : ℝ × ℝ, cpNormSq (cpAdd a b) ≤ 2 * (cpNormSq a + cpNormSq b) := by
      rintro ⟨u1, u2⟩ ⟨v1, v2⟩; dsimp [cpNormSq, cpAdd]
      nlinarith [sq_nonneg (u1 - v1), sq_nonneg (u2 - v2)]
    have hb := hsum2 (cpEmb15 c15Cof151) (cpNeg (cpScale 151 (cpEmb15 xt)))
    have hns_sc : cpNormSq (cpNeg (cpScale 151 (cpEmb15 xt))) = (151 : ℝ) ^ 2 * cpNormSq (cpEmb15 xt) := by
      dsimp [cpNormSq, cpNeg, cpScale]; ring
    rw [hns_sc] at hb; exact hb
  have htr_x := cpNormSq15_le_8TrPos xt
  have hlow : ((4 : ℝ) ^ (15 * t) / 2 - 1) * cpNormSq (cpEmb15 c15Cof151) ≤
      (151 : ℝ) ^ 2 * 8 * (c15TrPos xt : ℝ) := by
    nlinarith only [hnorm_rhs, htri, htr_x]
  have h4p : (0 : ℝ) ≤ (4 : ℝ) ^ (15 * t) / 2 - 1 ∨ (4 : ℝ) ^ (15 * t) / 2 - 1 < 0 := le_or_gt _ _
  refine ⟨hgen, ?_⟩
  rcases h4p with hp | hn
  · nlinarith only [hlow, hC_ge1, hp]
  · have htr_nn : (0 : ℝ) ≤ (c15TrPos xt : ℝ) := by exact_mod_cast c15TrPos_nonneg xt
    nlinarith only [hn, htr_nn]

/-- Complete `mod 2` (`N_8 = 256`) Collatz classification on `ℤ[ζ_{15}]`, contrasting `30`-torsion contraction with `φ` and `(1 - ζ_{15})^{-1}` exponential Hensel blowups. -/
theorem c15Mod2_classification :
    (∀ x : Cyc15, ∃ k : ℕ, ∀ i : Fin 8,
      0 ≤ c15Coord ((c15Mod2Step c15One)^[k] x) i ∧
        c15Coord ((c15Mod2Step c15One)^[k] x) i ≤ 1) ∧
    (∀ x : Cyc15, c15Mod2Step c15One x = x ↔
      ∀ i : Fin 8, 0 ≤ c15Coord x i ∧ c15Coord x i ≤ 1) ∧
    (∀ x : Cyc15, ∃ k : ℕ, (c15Mod2Step (c15Neg c15One))^[k] x = c15Zero) ∧
    (∀ k : ℕ, ∀ x : Cyc15,
      (∃ N : ℕ, ∀ n ≥ N, c15TrPos ((c15Mod2Step (c15Pow (c15Neg c15Zeta) k))^[n] x) ≤ 32) ∧
      (c15TrPos x ≤ 32 → c15TrPos (c15Mod2Step (c15Pow (c15Neg c15Zeta) k) x) ≤ 32)) ∧
    ((c15Mod2Step c15Zeta)^[2] c15One = c15Zero) ∧
    (c15Mod2Step c15Phi (c15Add c15One c15Phi) = c15Add c15One c15Phi ∧
      ∀ k : ℕ, ∀ q : Cyc15,
        (c15Mod2Step c15Phi)^[k] (c15Add (c15Add c15One c15Phi) (c15Scale ((2 : ℤ) ^ k) q)) =
          c15Add (c15Add c15One c15Phi) (c15Mul (c15Pow c15Phi k) q)) ∧
    (∀ B : ℕ, ∃ N : ℕ, ∀ k ≥ N, (B : ℤ) < c15TrPos (c15Pow c15Phi k)) ∧
    (∀ t : ℕ,
      let x0 := c15Scale (-c15KT t) c15Cof151
      let xt := (c15Mod2Step c15QInv)^[15 * t] x0
      c15Add (c15Scale 151 xt) (c15Neg c15Cof151) =
        c15Neg (c15Mul (c15Pow c15QInv (15 * t)) c15Cof151) ∧
      ((4 : ℝ) ^ (15 * t) / 2 - 1) ≤ (151 : ℝ) ^ 2 * 8 * (c15TrPos xt : ℝ)) ∧
    (∀ m0 u : Cyc5, ∃ u' : Cyc5,
      c15Mod2Step (m0, cyc5Zero) (u, cyc5Zero) = (u', cyc5Zero)) ∧
    (∀ m0 m1 a b : ℤ, ∃ a' b' : ℤ,
      c15Mod2Step ((m0, 0, 0, 0), (m1, 0, 0, 0)) ((a, 0, 0, 0), (b, 0, 0, 0)) =
        ((a', 0, 0, 0), (b', 0, 0, 0))) ∧
    (∀ a : ℤ, c15Mod2Step (c15Scale 3 c15One) (c15Scale a c15One) =
      c15Scale (if a % 2 = 0 then a / 2 else (3 * a + 1) / 2) c15One) := by
  have h1_fix : ∀ x : Cyc15, c15Mod2Step c15One x = x ↔
      ∀ i : Fin 8, 0 ≤ c15Coord x i ∧ c15Coord x i ≤ 1 := by
    intro x; rw [c15Mod2Step_one_coords]
    have hfix : ∀ w : ℤ, intEvenHalf w = w ↔ 0 ≤ w ∧ w ≤ 1 := by
      intro w; dsimp [intEvenHalf]; split_ifs with h <;> omega
    rcases x with ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩⟩
    constructor
    · intro h i
      have h0 := congrArg (fun p => p.1.1) h
      have h1 := congrArg (fun p => p.1.2.1) h
      have h2 := congrArg (fun p => p.1.2.2.1) h
      have h3 := congrArg (fun p => p.1.2.2.2) h
      have h4 := congrArg (fun p => p.2.1) h
      have h5 := congrArg (fun p => p.2.2.1) h
      have h6 := congrArg (fun p => p.2.2.2.1) h
      have h7 := congrArg (fun p => p.2.2.2.2) h
      dsimp only at h0 h1 h2 h3 h4 h5 h6 h7
      rw [hfix] at h0 h1 h2 h3 h4 h5 h6 h7
      fin_cases i <;> dsimp [c15Coord] <;> omega
    · intro h
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
      dsimp [c15Coord] at h0 h1 h2 h3 h4 h5 h6 h7
      rw [← hfix] at h0 h1 h2 h3 h4 h5 h6 h7
      rw [Prod.mk.injEq]; constructor <;> ext <;> dsimp only <;>
        [exact h0; exact h1; exact h2; exact h3; exact h4; exact h5; exact h6; exact h7]
  have hz5_sub : ∀ m0 u : Cyc5, ∃ u' : Cyc5,
      c15Mod2Step (m0, cyc5Zero) (u, cyc5Zero) = (u', cyc5Zero) := by
    intro m0 u
    by_cases hev : c15IsEven (u, cyc5Zero) = true
    · refine ⟨(u.1 / 2, u.2.1 / 2, u.2.2.1 / 2, u.2.2.2 / 2), ?_⟩
      unfold c15Mod2Step; simp only [hev, ↓reduceIte]
      dsimp [c15Div2, cyc5Zero]
    · have hfalse : c15IsEven (u, cyc5Zero) = false := Bool.eq_false_iff.mpr hev
      have hmul : c15Mul (m0, cyc5Zero) (u, cyc5Zero) = (cyc5Mul m0 u, cyc5Zero) := by
        have hzr : ∀ a : Cyc5, cyc5Mul a cyc5Zero = cyc5Zero := by
          intro a; rw [cyc5Mul_comm, cyc5Mul_zero_left]
        dsimp [c15Mul]; simp only [cyc5Mul_zero_left, hzr]
        dsimp [cyc5Sub, cyc5Add, cyc5Zero]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring
      set p := cyc5Mul m0 u
      refine ⟨((p.1 + p.1 % 2) / 2, (p.2.1 + p.2.1 % 2) / 2,
        (p.2.2.1 + p.2.2.1 % 2) / 2, (p.2.2.2 + p.2.2.2 % 2) / 2), ?_⟩
      unfold c15Mod2Step; simp only [hfalse, Bool.false_eq_true, ↓reduceIte, hmul]
      dsimp [c15Div2, c15Add, c15EvenFix, cyc5Add, cyc5Zero]
  have hzw_sub : ∀ m0 m1 a b : ℤ, ∃ a' b' : ℤ,
      c15Mod2Step ((m0, 0, 0, 0), (m1, 0, 0, 0)) ((a, 0, 0, 0), (b, 0, 0, 0)) =
        ((a', 0, 0, 0), (b', 0, 0, 0)) := by
    intro m0 m1 a b
    by_cases hev : c15IsEven ((a, 0, 0, 0), (b, 0, 0, 0)) = true
    · refine ⟨a / 2, b / 2, ?_⟩
      unfold c15Mod2Step; simp only [hev, ↓reduceIte]
      dsimp [c15Div2]
    · have hfalse : c15IsEven ((a, 0, 0, 0), (b, 0, 0, 0)) = false := Bool.eq_false_iff.mpr hev
      have hmul : c15Mul ((m0, 0, 0, 0), (m1, 0, 0, 0)) ((a, 0, 0, 0), (b, 0, 0, 0)) =
          ((m0 * a - m1 * b, 0, 0, 0), (m0 * b + m1 * a - m1 * b, 0, 0, 0)) := by
        dsimp [c15Mul, cyc5Mul, cyc5Sub, cyc5Add]; rw [Prod.mk.injEq]; constructor <;> ext <;> ring
      set pa := m0 * a - m1 * b; set pb := m0 * b + m1 * a - m1 * b
      refine ⟨(pa + pa % 2) / 2, (pb + pb % 2) / 2, ?_⟩
      unfold c15Mod2Step; simp only [hfalse, Bool.false_eq_true, ↓reduceIte, hmul]
      dsimp [c15Div2, c15Add, c15EvenFix, cyc5Add]
  have hz_sub : ∀ a : ℤ, c15Mod2Step (c15Scale 3 c15One) (c15Scale a c15One) =
      c15Scale (if a % 2 = 0 then a / 2 else (3 * a + 1) / 2) c15One := by
    intro a
    by_cases ha : a % 2 = 0
    · have hev : c15IsEven (c15Scale a c15One) = true := by
        dsimp [c15IsEven, c15Scale, c15One, cyc5Scale, cyc5One, cyc5Zero]; simp [ha]
      unfold c15Mod2Step; simp only [hev, ↓reduceIte, ha]
      dsimp [c15Div2, c15Scale, c15One, cyc5Scale, cyc5One, cyc5Zero]
      have hz2 : (0 : ℤ) / 2 = 0 := rfl
      rw [Prod.mk.injEq]; constructor <;> ext <;> simp [hz2]
    · have hev : c15IsEven (c15Scale a c15One) = false := by
        dsimp [c15IsEven, c15Scale, c15One, cyc5Scale, cyc5One, cyc5Zero]
        have ha1 : a % 2 = 1 := by omega
        simp [ha1]
      unfold c15Mod2Step; simp only [hev, Bool.false_eq_true, ↓reduceIte, ha]
      have hmul : c15Mul (c15Scale 3 c15One) (c15Scale a c15One) = c15Scale (3 * a) c15One := by
        dsimp [c15Mul, c15Scale, c15One, cyc5Mul, cyc5Sub, cyc5Add, cyc5Scale, cyc5One, cyc5Zero]
        rw [Prod.mk.injEq]; constructor <;> ext <;> ring
      rw [hmul]
      dsimp [c15Div2, c15Add, c15EvenFix, c15Scale, c15One, cyc5Add, cyc5Scale, cyc5One, cyc5Zero]
      simp only [mul_one, mul_zero]
      rw [Prod.mk.injEq]; constructor <;> ext <;> dsimp only <;> omega
  exact ⟨c15Mod2_one_reaches, h1_fix, c15Mod2_negOne_reaches, c15Mod2_torsion_bound,
    by decide, ⟨by decide, c15Mod2_phi_hensel⟩, c15Mod2_phi_grow,
    c15Mod2_qInv_hensel_and_grow, hz5_sub, hzw_sub, hz_sub⟩

end Cyc15Algebra

/-!
===============================================================================
§3. MASTER CAPSTONE: OCTIC CYCLOTOMIC COLLATZ DUALITY `ℤ[ζ_{16}]` vs `ℤ[ζ_{15}]`
===============================================================================
-/

/-- **Master Capstone Theorem (`Phase 21 Wave 3`)**: Unifies the prime-power octic tower `ℤ[ζ_{16}]`
    (`Gal ≅ ℤ/4ℤ × ℤ/2ℤ`, total `2`-ramification `N_8(1 - ζ_{16}) = 2`, `mod π_{16}` contractive
    escape `(16/9)^k` vs `mod 2` `ζ_{16}` collapse and `1 + √2` Hensel blowup) with the composite
    octic tower `ℤ[ζ_{15}]` (`Gal ≅ ⟨σ_2⟩ × ⟨σ_{11}⟩`, `(1 - ζ_{15})` unit dichotomy `N_8 = 1`,
    `(2)` splitting `𝔽_{16} × 𝔽_{16}`, non-PID `𝒪_{-15}` `(2, α)` principalization as `(φ - ω)`,
    `(3) = -(1 - ω)^2 ω`, `mod (1 - ω)` decoupling onto `81` attractors vs `2`-blowup, and `mod 2`
    `30`-torsion `c15TrPos ≤ 32` contraction vs `φ` and `151`-cofactor `(1 - ζ_{15})^{-1}`
    `4^{15t}` exponential escapes). -/
theorem cyclotomic_fifteenth_and_sixteenth_octic_collatz_master :
    (cyc16Add (cyc16Pow cyc16Zeta 8) cyc16One = cyc16Zero ∧
      cyc16Norm cyc16Pi = 2 ∧
      cyc16Mul cyc16URam (cyc16Pow cyc16Pi 8) = cyc16Scale 2 cyc16One ∧
      (∀ x : Cyc16, (cyc16Sigma 3)^[4] x = x ∧ (cyc16Sigma 15)^[2] x = x) ∧
      (∀ m : Cyc16, 1 ≤ cpNormSq (cpEmb16 m) → cyc16CoordSum m % 2 = 1 →
        ∀ z₀ : Cyc16, 9 ≤ cpNormSq (cpEmb16 z₀) →
          ∀ k : ℕ, ((16 / 9 : ℝ) ^ k) * 9 ≤ cpNormSq (cpEmb16 ((cyc16ModPiStep m)^[k] z₀))) ∧
      (∀ x : Cyc16, ∃ k : ℕ, (cyc16Mod2Step cyc16Zeta)^[k] x = cyc16Zero) ∧
      (∀ x : Cyc16, (∀ i : Fin 8, -1 ≤ cyc16Coord x i ∧ cyc16Coord x i ≤ 1) →
        (cyc16Mod2Step cyc16Zeta)^[9] x = cyc16Zero) ∧
      (∀ k : ℕ, (5 : ℤ) ^ k ≤ 2 * cyc16A (cyc16Pow cyc16U2 k))) ∧
    (c15Norm (c15Sub c15One c15Zeta) = 1 ∧
      c15Mul (c15Sub c15One c15Zeta) c15QInv = c15One ∧
      c15Norm c15E1 = 16 ∧ c15Norm c15E2 = 16 ∧
      c15Add (c15Sub (c15Mul c15O15Alpha c15O15Alpha) c15O15Alpha) (c15Scale 4 c15One) = c15Zero ∧
      c15Mul c15E1 c15Cof2 = c15Scale 2 c15One ∧
      c15Mul c15Pi3 c15Pi3 = c15Scale (-3) c15Omega ∧ c15Norm c15Pi3 = 81 ∧
      (∀ x : Cyc15, (c15Sigma2)^[4] x = x ∧ (c15Sigma11)^[2] x = x) ∧
      (∀ x : Cyc15, ∃ k : ℕ, ∃ u : Cyc5, (c15ModPi3Step c15One)^[k] x = (u, u) ∧
        ∀ i : Fin 4, -1 ≤ cyc5Coord u i ∧ cyc5Coord u i ≤ 1) ∧
      (∀ k : ℕ, ∀ x : Cyc15,
        ∃ N : ℕ, ∀ n ≥ N, c15TrPos ((c15Mod2Step (c15Pow (c15Neg c15Zeta) k))^[n] x) ≤ 32) ∧
      (∀ B : ℕ, ∃ N : ℕ, ∀ k ≥ N, (B : ℤ) < c15TrPos (c15Pow c15Phi k)) ∧
      (∀ t : ℕ,
        let x0 := c15Scale (-c15KT t) c15Cof151
        let xt := (c15Mod2Step c15QInv)^[15 * t] x0
        c15Add (c15Scale 151 xt) (c15Neg c15Cof151) =
          c15Neg (c15Mul (c15Pow c15QInv (15 * t)) c15Cof151) ∧
        ((4 : ℝ) ^ (15 * t) / 2 - 1) ≤ (151 : ℝ) ^ 2 * 8 * (c15TrPos xt : ℝ))) := by
  have h16_min := cyc16_minimal_polynomial_and_subrings
  have h16_gal := cyc16_galois_klein_tower_structure
  have h16_ram := cyc16_ramification_and_units
  have h16_pi := cyc16ModPi_classification
  have h16_m2 := cyc16Mod2_classification
  have h15_str := c15_octic_structure_and_dichotomy
  have h15_gal := c15_galois_tower_structure
  have h15_pi3 := c15ModPi3_classification
  have h15_m2 := c15Mod2_classification
  exact ⟨⟨h16_min.1, h16_ram.1, h16_ram.2.2.1, fun x => ⟨h16_gal.1 x, h16_gal.2.1 x⟩,
      fun m hm hm_o z₀ hz₀ k => (h16_pi.1 m hm hm_o z₀ hz₀ k).1,
      h16_m2.2.2.2.1, h16_m2.2.2.2.2.1, h16_m2.2.2.2.2.2.2.1⟩,
    ⟨h15_str.2.2.2.2.2.2.2.1.1, h15_str.2.2.2.2.2.2.2.1.2.2,
      h15_str.2.2.2.2.2.2.2.2.1.1, h15_str.2.2.2.2.2.2.2.2.1.2.1,
      h15_str.2.2.2.2.2.2.2.2.2.1.1, h15_str.2.2.2.2.2.2.2.2.2.1.2.1,
      h15_str.2.2.2.2.2.2.2.2.2.2.2.1, h15_str.2.2.2.2.2.2.2.2.2.2.2.2,
      fun x => ⟨h15_gal.1 x, h15_gal.2.1 x⟩,
      h15_pi3.1,
      fun k x => (h15_m2.2.2.2.1 k x).1,
      h15_m2.2.2.2.2.2.2.1,
      h15_m2.2.2.2.2.2.2.2.1⟩⟩

end Collatz.CyclotomicFifteenthAndSixteenthOcticCollatz

end
