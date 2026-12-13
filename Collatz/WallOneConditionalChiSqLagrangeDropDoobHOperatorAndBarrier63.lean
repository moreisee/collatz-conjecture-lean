module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Wall 1 — Pure-Algebra Conditional `χ²_cond` Dominance, Lagrange Variance-Drop, Doob-`h` Operator `M_L`, & Formal Barriers `#63`–`#64` (Wave 36)

Self-contained pure-`ℝ` formalization (`0` `ℂ`, `0` `Collatz/` dependencies, `0` finite lookup tables,
`0` linter overrides) establishing:
1. **§0**: Exact single-`3^L`-cycle algebra of `A(y) = 4 y + 1` on `ZMod (3^L)`, exact finite-sum
   resolvent `res4`, projective `3`-adic Syracuse transfer density `syrDens3 p v_min L` (`∀ L, p ∈ (0, 1), v_min`),
   exact projective martingale consistency, exact `r : 1` `mod 3` scaling symmetry, physical `L^∞` box
   `-1 ≤ R_L - 1 ≤ +2`, and exact minimal-`v` fixed-point bounds `(3 p)^L ≤ h_L(x_*) ≤ (3 / (1 + r))^L`.
2. **§1 (`[MW3A]`)**: Universal pure-algebra `f`-divergence sandwich `0 ≤ H²_cond(L) ≤ δ_L ≤ χ²_cond(L)`
   (zero derivatives), finite-horizon pure-algebra Stage-647 reduction `∑ δ_L ≤ ∑ χ²_cond(L)`, exact
   `r : 1` stratum law across EVERY `f`-divergence, exact `L = 1` closed-form formulas, and the
   unconditional exponential floor `χ²_cond(L) ≥ ((3 p - 1)^2 / 3) · p^{L - 1}` for all `p ∈ (1/3, 1)`.
3. **§2 (`[MW3A / MX3A]`)**: Exact scale-shifting Doob-`h` Markov operator `M_L : L^2(ν_L) → L^2(ν_{L+1})`,
   exact adjoint `M_L^*`, exact `W_L → W_{L+1}` wavelet invariance, exact action `M_L^{(k)}(R_L - 1) = R_{L+k} - 1`,
   unified convex `f`-divergence data-processing inequality (`D_f(L + 1) ≤ D_f(L)` simultaneously for
   `δ_L`, `χ²_cond`, and `H²_cond`), and the exact pure-algebra Lagrange variance-drop identity
   `χ²_cond(L) - χ²_cond(L + 1) = E[Var_{w_L}(R_L ∘ A^• ∘ φ_{v_0})] ≥ 0`.
4. **§3 (`[MX3A / MY3A]`)**: **Formal Barrier `#63A`** (100% unconditional `O(9^{-L})` spectral-gap
   collapse on the single `(4x + 1)`-cycle `g_cyc(y) = cos(2π τ_L(y) / 3^L) ∈ W_L` with exact
   `‖g_cyc‖_L^2 = 1 / 2` and `|g_cyc| ≤ 1 ≤ √2 ‖g_cyc‖_L`), **Formal Barrier `#63B`** (exact `1`-fiber
   delta ratio formula, `[+2, -1, -1]` `2`-ray even-wavelet parity invariance, peak-isolation non-contraction
   limit `→ 1`, and unconditional exponential `L^∞` spike blowup `≥ √(2/3) (1 + r)^{(L-1)/2}` vs physical
   `[-1, +2]` box & exponentially decaying `2`-ray share), and **Formal Barrier `#64`** (degree-`0`
   Rayleigh scale-invariance trap + crest-factor `K = √2 < 2` non-contraction).
5. **§4–§5 (`[MY3B / MW3A]`)**: Exact Wall-1 ↔ Wall-2 geometric-mean plug-in identity with sharp
   pure-algebra bound `0 ≤ E[1 - GM_3(R_L)] ≤ 2 χ²_cond(L)`, exact `L = 2` (`ZMod 9`, `p = 1/2`)
   `TRUE` vs `SHIFT` `χ²_cond` coincidence (`2/3 → 2/7`, Lagrange drop `8/21`) vs strict `δ_2`
   separation (`> 25/1000`), and the unified Wave 36 Master Capstone.
-/

@[expose] public section

namespace WallOneConditionalChiSqLagrangeDropDoobHOperatorAndBarrier63

open scoped BigOperators

/-!
## Section 0: Exact `(4y + 1)` Single `3^L`-Cycle, Finite-Sum Resolvent, & Projective `3`-Adic Syracuse Density `h_L`
-/

/-- Canonical projection ring homomorphism `ZMod (3^L) →+* ZMod (3^m)` for `m ≤ L`. -/
def proj3 (m L : ℕ) (h : m ≤ L) : ZMod (3 ^ L) →+* ZMod (3 ^ m) :=
  ZMod.castHom (Nat.pow_dvd_pow 3 h) (ZMod (3 ^ m))

/-- One-step projection `ZMod (3^(L + 1)) →+* ZMod (3^L)`. -/
def proj3Step (L : ℕ) : ZMod (3 ^ (L + 1)) →+* ZMod (3 ^ L) :=
  proj3 L (L + 1) (Nat.le_succ L)

/-- Canonical modular inverse of `2` in `ZMod (3^L)`: `(3^L + 1) / 2`. -/
def inv2_3 (L : ℕ) : ZMod (3 ^ L) :=
  (((3 ^ L + 1) / 2 : ℕ) : ZMod (3 ^ L))

/-- Canonical lift `y ↦ 3 y + 1` from `ZMod (3^L)` into `ZMod (3^(L + 1))`. -/
def qLift3 (L : ℕ) (y : ZMod (3 ^ L)) : ZMod (3 ^ (L + 1)) :=
  ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (L + 1)))

/-- Backward Syracuse map `φ_v(u) = (2^v u - 1) / 3` from `ZMod (3^(L + 1))` to `ZMod (3^L)`. -/
def phi3 (L v : ℕ) (u : ZMod (3 ^ (L + 1))) : ZMod (3 ^ L) :=
  ((((((2 : ZMod (3 ^ (L + 1))) ^ v * u - 1).val) / 3 : ℕ) : ZMod (3 ^ L)))

/-- Affine `(4y + 1)` shift on `ZMod (3^L)`. -/
def aff4 (L : ℕ) (y : ZMod (3 ^ L)) : ZMod (3 ^ L) :=
  4 * y + 1

/-- Iterated `(4y + 1)` shift `A^t(y)` on `ZMod (3^L)`. -/
def aff4Iter (L : ℕ) : ℕ → ZMod (3 ^ L) → ZMod (3 ^ L)
  | 0, y => y
  | t + 1, y => aff4 L (aff4Iter L t y)

/-- Inverse affine shift `A^{-1}(y) = 4^{-1}(y - 1)` on `ZMod (3^L)`. -/
def aff4Inv (L : ℕ) (y : ZMod (3 ^ L)) : ZMod (3 ^ L) :=
  (inv2_3 L) ^ 2 * (y - 1)

/-- Iterated inverse affine shift `A^{-t}(y)` on `ZMod (3^L)`. -/
def aff4InvIter (L : ℕ) : ℕ → ZMod (3 ^ L) → ZMod (3 ^ L)
  | 0, y => y
  | t + 1, y => aff4Inv L (aff4InvIter L t y)

/-- Exact minimal admissible exponent `v_0(u) ∈ {v_min, v_min + 1}` for `u ≢ 0 (mod 3)`. -/
def v0Mod3 (v_min : ℕ) (u_val : ℕ) : ℕ :=
  if (2 ^ v_min * u_val) % 3 = 1 then v_min else v_min + 1

/-- Exact minimal-`v` fixed point `x_*^{(L)} = (2^{v_min} - 3)^{-1}` in `ZMod (3^L)`. -/
noncomputable def syrFixedPt (v_min L : ℕ) : ZMod (3 ^ L) :=
  ((2 : ZMod (3 ^ L)) ^ v_min - 3)⁻¹

/-- Exact finite-sum resolvent `(I - r^2 A)^{-1} f` on `ZMod (3^L)` along the single `3^L`-cycle `A`. -/
noncomputable def res4 (L : ℕ) (r : ℝ) (f : ZMod (3 ^ L) → ℝ) (y : ZMod (3 ^ L)) : ℝ :=
  (1 - r ^ (2 * 3 ^ L))⁻¹ * ∑ t : Fin (3 ^ L), r ^ (2 * t.val) * f (aff4Iter L t.val y)

/-- Exact projective `3`-adic Syracuse transfer density `h_L : ZMod (3^L) → ℝ`
normalized to `∑ u, h_L u = 3^L` (`μ_L(u) = h_L(u) / 3^L`). -/
noncomputable def syrDens3 (p : ℝ) (v_min : ℕ) : (L : ℕ) → ZMod (3 ^ L) → ℝ
  | 0, _ => 1
  | L + 1, u =>
      if u.val % 3 = 0 then 0
      else if (2 ^ v_min * u.val) % 3 = 1 then
        3 * p * res4 L (1 - p) (syrDens3 p v_min L) (phi3 L v_min u)
      else
        3 * p * (1 - p) * res4 L (1 - p) (syrDens3 p v_min L) (phi3 L (v_min + 1) u)

/-- Normalized probability law `μ_L(u) = h_L(u) / 3^L` on `ZMod (3^L)`. -/
noncomputable def syrProb3 (p : ℝ) (v_min L : ℕ) (u : ZMod (3 ^ L)) : ℝ :=
  syrDens3 p v_min L u / (3 ^ L : ℝ)

/-- Exact conditional fiber ratio `R_L(u) = h_L(u) / h_{L-1}(π u)` (`0` when `h_{L-1}(π u) = 0`). -/
noncomputable def condRatio3 (p : ℝ) (v_min L : ℕ) (u : ZMod (3 ^ (L + 1))) : ℝ :=
  if syrDens3 p v_min L (proj3Step L u) = 0 then 0
  else syrDens3 p v_min (L + 1) u / syrDens3 p v_min L (proj3Step L u)

/-- Exact centered conditional wavelet `g_L(u) = R_L(u) - 1` on support (`0` when `h_{L-1}(π u) = 0`). -/
noncomputable def physWavelet3 (p : ℝ) (v_min L : ℕ) (u : ZMod (3 ^ (L + 1))) : ℝ :=
  if syrDens3 p v_min L (proj3Step L u) = 0 then 0
  else condRatio3 p v_min L u - 1

private lemma three_pow_neZero (L : ℕ) : NeZero (3 ^ L) :=
  ⟨Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 3))⟩

local instance (L : ℕ) : NeZero (3 ^ L) := three_pow_neZero L

private lemma zmod_three_pow_zero_eq (x : ZMod (3 ^ 0)) : x = 0 := by
  have h1 : (3 ^ 0 : ℕ) = 1 := rfl
  have hx : x.val < 1 := by simpa [h1] using x.val_lt
  have hv : x.val = 0 := by omega
  rw [← ZMod.natCast_zmod_val x, hv, Nat.cast_zero]

private lemma three_pow_odd (L : ℕ) : 3 ^ L % 2 = 1 := by
  induction L with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma two_pow_mod3 (v : ℕ) : 2 ^ v % 3 = 1 ∨ 2 ^ v % 3 = 2 := by
  induction v with
  | zero => left; rfl
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

private lemma val_div_three_pow_lt (L : ℕ) (u : ZMod (3 ^ (L + 1))) : u.val / 3 ^ L < 3 := by
  refine Nat.div_lt_of_lt_mul ?_
  have h1 : u.val < 3 ^ (L + 1) := u.val_lt
  have h2 : 3 ^ (L + 1) = 3 * 3 ^ L := pow_succ' 3 L
  linarith

private lemma inv2_3_mul_two (L : ℕ) : inv2_3 L * 2 = 1 := by
  unfold inv2_3
  have hodd : 3 ^ L % 2 = 1 := three_pow_odd L
  have h2 : (3 ^ L + 1) / 2 * 2 = 3 ^ L + 1 := by omega
  have htwo : (2 : ZMod (3 ^ L)) = ((2 : ℕ) : ZMod (3 ^ L)) := rfl
  rw [htwo, ← Nat.cast_mul, h2, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private lemma two_mul_inv2_3 (L : ℕ) : 2 * inv2_3 L = 1 := by
  rw [mul_comm]; exact inv2_3_mul_two L

private lemma two_pow_mul_inv2_3_pow (L v : ℕ) : (2 : ZMod (3 ^ L)) ^ v * (inv2_3 L) ^ v = 1 := by
  rw [← mul_pow, two_mul_inv2_3, one_pow]

private lemma inv2_3_pow_mul_two_pow (L v : ℕ) : (inv2_3 L) ^ v * (2 : ZMod (3 ^ L)) ^ v = 1 := by
  rw [mul_comm]; exact two_pow_mul_inv2_3_pow L v

private lemma four_mul_inv2_3_sq (L : ℕ) : (4 : ZMod (3 ^ L)) * (inv2_3 L) ^ 2 = 1 := by
  have h4 : (4 : ZMod (3 ^ L)) = (2 : ZMod (3 ^ L)) ^ 2 := by norm_num
  rw [h4]; exact two_pow_mul_inv2_3_pow L 2

private lemma inv2_3_sq_mul_four (L : ℕ) : (inv2_3 L) ^ 2 * (4 : ZMod (3 ^ L)) = 1 := by
  rw [mul_comm]; exact four_mul_inv2_3_sq L

private lemma proj3Step_val (L : ℕ) (u : ZMod (3 ^ (L + 1))) :
    (proj3Step L u).val = u.val % 3 ^ L := by
  unfold proj3Step proj3
  conv_lhs => rw [← ZMod.natCast_zmod_val u]
  rw [map_natCast, ZMod.val_natCast]

private lemma proj3Step_mod3 (L : ℕ) (hL : 1 ≤ L) (u : ZMod (3 ^ (L + 1))) :
    (proj3Step L u).val % 3 = u.val % 3 := by
  rw [proj3Step_val]
  have hdvd : 3 ∣ 3 ^ L := dvd_pow_self 3 (by omega)
  exact Nat.mod_mod_of_dvd u.val hdvd

private lemma proj3Step_inv2 (L : ℕ) : proj3Step L (inv2_3 (L + 1)) = inv2_3 L := by
  have h := congrArg (proj3Step L) (two_mul_inv2_3 (L + 1))
  rw [map_mul, map_ofNat, map_one] at h
  calc proj3Step L (inv2_3 (L + 1))
      = inv2_3 L * (2 * proj3Step L (inv2_3 (L + 1))) := by
        rw [← mul_assoc, inv2_3_mul_two, one_mul]
    _ = inv2_3 L := by rw [h, mul_one]

private lemma proj3Step_aff4 (L : ℕ) (y : ZMod (3 ^ (L + 1))) :
    proj3Step L (aff4 (L + 1) y) = aff4 L (proj3Step L y) := by
  unfold aff4; rw [map_add, map_mul, map_ofNat, map_one]

private lemma proj3Step_aff4Iter (L t : ℕ) (y : ZMod (3 ^ (L + 1))) :
    proj3Step L (aff4Iter (L + 1) t y) = aff4Iter L t (proj3Step L y) := by
  induction t with
  | zero => rfl
  | succ k ih => simp only [aff4Iter, proj3Step_aff4, ih]

private lemma aff4_inv (L : ℕ) (y : ZMod (3 ^ L)) : aff4Inv L (aff4 L y) = y := by
  unfold aff4Inv aff4
  have h1 : 4 * y + 1 - 1 = 4 * y := by ring
  rw [h1, ← mul_assoc, inv2_3_sq_mul_four, one_mul]

private lemma aff4_inv_right (L : ℕ) (y : ZMod (3 ^ L)) : aff4 L (aff4Inv L y) = y := by
  unfold aff4 aff4Inv
  calc 4 * ((inv2_3 L) ^ 2 * (y - 1)) + 1
      = (4 * (inv2_3 L) ^ 2) * (y - 1) + 1 := by ring
    _ = y := by rw [four_mul_inv2_3_sq, one_mul]; ring

private lemma aff4_bijective (L : ℕ) : Function.Bijective (aff4 L) :=
  Function.bijective_iff_has_inverse.mpr ⟨aff4Inv L, aff4_inv L, aff4_inv_right L⟩

private lemma aff4Iter_add (L s t : ℕ) (y : ZMod (3 ^ L)) :
    aff4Iter L (s + t) y = aff4Iter L s (aff4Iter L t y) := by
  induction s with
  | zero => simp [aff4Iter]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [aff4Iter, ih]

private lemma aff4Iter_bijective (L t : ℕ) : Function.Bijective (aff4Iter L t) := by
  induction t with
  | zero => exact Function.bijective_id
  | succ k ih => exact (aff4_bijective L).comp ih

private lemma aff4InvIter_left (L t : ℕ) (y : ZMod (3 ^ L)) :
    aff4InvIter L t (aff4Iter L t y) = y := by
  induction t generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [show aff4Iter L (k + 1) y = aff4 L (aff4Iter L k y) from rfl]
    have hcomm : ∀ n (z : ZMod (3 ^ L)), aff4InvIter L (n + 1) z = aff4InvIter L n (aff4Inv L z) := by
      intro n
      induction n with
      | zero => intro z; rfl
      | succ m ihm => intro z; change aff4Inv L (aff4InvIter L (m + 1) z) = aff4Inv L (aff4InvIter L m (aff4Inv L z)); rw [ihm]
    rw [hcomm, aff4_inv, ih]

private lemma aff4InvIter_right (L t : ℕ) (y : ZMod (3 ^ L)) :
    aff4Iter L t (aff4InvIter L t y) = y := by
  induction t generalizing y with
  | zero => rfl
  | succ k ih =>
    have hcomm : ∀ n (z : ZMod (3 ^ L)), aff4Iter L (n + 1) z = aff4Iter L n (aff4 L z) := by
      intro n
      induction n with
      | zero => intro z; rfl
      | succ m ihm => intro z; change aff4 L (aff4Iter L (m + 1) z) = aff4 L (aff4Iter L m (aff4 L z)); rw [ihm]
    rw [hcomm, show aff4InvIter L (k + 1) y = aff4Inv L (aff4InvIter L k y) from rfl,
      aff4_inv_right, ih]

/-- **Elementary Lifting-The-Exponent Identity**: `∀ L : ℕ, ∃ k, 4^(3^L) = 1 + 3^(L + 1) * (3 k + 1)`. -/
private lemma four_pow_three_pow_lte (L : ℕ) :
    ∃ k : ℕ, 4 ^ (3 ^ L) = 1 + 3 ^ (L + 1) * (3 * k + 1) := by
  induction L with
  | zero => exact ⟨0, by norm_num⟩
  | succ n ih =>
    rcases ih with ⟨k, hk⟩
    set m := 3 * k + 1
    refine ⟨k + 3 ^ n * m ^ 2 + 3 ^ (2 * n) * m ^ 3, ?_⟩
    have hpow : 4 ^ (3 ^ (n + 1)) = (4 ^ (3 ^ n)) ^ 3 := by rw [pow_succ, pow_mul]
    rw [hpow, hk]
    have h1 : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
    have h2 : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := pow_succ' 3 (n + 1)
    have h3 : 3 ^ (2 * n) = (3 ^ n) ^ 2 := by rw [mul_comm, pow_mul]
    rw [h3]
    have hstep : (1 + 3 ^ (n + 1) * m) ^ 3 =
        1 + 3 * 3 ^ (n + 1) * m + 3 * (3 ^ (n + 1)) ^ 2 * m ^ 2 + (3 ^ (n + 1)) ^ 3 * m ^ 3 := by ring
    rw [hstep, h2, h1]
    dsimp only [m]
    ring

private lemma qLift3_val (L : ℕ) (y : ZMod (3 ^ L)) :
    (qLift3 L y).val = 3 * y.val + 1 := by
  unfold qLift3
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have hy : y.val < 3 ^ L := y.val_lt
  rw [pow_succ']; omega

private lemma qLift3_injective (L : ℕ) : Function.Injective (qLift3 L) := by
  intro a b hab
  have hv := congrArg ZMod.val hab
  rw [qLift3_val, qLift3_val] at hv
  have hval : a.val = b.val := by omega
  rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, hval]

private lemma qLift3_aff4 (L : ℕ) (y : ZMod (3 ^ L)) :
    qLift3 L (aff4 L y) = 4 * qLift3 L y := by
  unfold qLift3 aff4
  have hval : (4 * y + 1).val = (4 * y.val + 1) % 3 ^ L := by
    have hcast : (4 * y + 1 : ZMod (3 ^ L)) = ((4 * y.val + 1 : ℕ) : ZMod (3 ^ L)) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [hcast, ZMod.val_natCast]
  rw [hval]
  set n := y.val
  set q := (4 * n + 1) / 3 ^ L
  set rem := (4 * n + 1) % 3 ^ L
  have hdm : 4 * n + 1 = 3 ^ L * q + rem := (Nat.div_add_mod _ _).symm
  have hnat : 4 * (3 * n + 1) = 3 ^ (L + 1) * q + (3 * rem + 1) := by
    have hp : 3 ^ (L + 1) = 3 * 3 ^ L := pow_succ' 3 L
    calc 4 * (3 * n + 1) = 3 * (4 * n + 1) + 1 := by ring
      _ = 3 * (3 ^ L * q + rem) + 1 := by rw [hdm]
      _ = 3 * 3 ^ L * q + (3 * rem + 1) := by ring
      _ = 3 ^ (L + 1) * q + (3 * rem + 1) := by rw [← hp]
  have hcast : (4 : ZMod (3 ^ (L + 1))) * ((3 * n + 1 : ℕ) : ZMod (3 ^ (L + 1))) =
      ((4 * (3 * n + 1) : ℕ) : ZMod (3 ^ (L + 1))) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
  have hz : ((3 ^ (L + 1) : ℕ) : ZMod (3 ^ (L + 1))) = 0 := ZMod.natCast_self (3 ^ (L + 1))
  conv_rhs => rw [hcast, hnat, Nat.cast_add, Nat.cast_mul, hz, zero_mul, zero_add]

private lemma qLift3_aff4Iter (L t : ℕ) (y : ZMod (3 ^ L)) :
    qLift3 L (aff4Iter L t y) = (4 : ZMod (3 ^ (L + 1))) ^ t * qLift3 L y := by
  induction t with
  | zero => simp [aff4Iter]
  | succ k ih =>
    simp only [aff4Iter, qLift3_aff4, ih, pow_succ', mul_assoc]

/-- **Exact `3^L`-Periodicity of `A(y) = 4y + 1` on `ZMod (3^L)`**. -/
private lemma aff4Iter_period (L : ℕ) (y : ZMod (3 ^ L)) :
    aff4Iter L (3 ^ L) y = y := by
  apply qLift3_injective L
  rw [qLift3_aff4Iter]
  rcases four_pow_three_pow_lte L with ⟨k, hk⟩
  have h4 : (4 : ZMod (3 ^ (L + 1))) ^ (3 ^ L) = 1 := by
    have hc : ((4 ^ (3 ^ L) : ℕ) : ZMod (3 ^ (L + 1))) = (4 : ZMod (3 ^ (L + 1))) ^ (3 ^ L) := by
      push_cast; rfl
    rw [← hc, hk, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, Nat.cast_one]
  rw [h4, one_mul]

private lemma aff4Iter_mod_period (L t : ℕ) (y : ZMod (3 ^ L)) :
    aff4Iter L t y = aff4Iter L (t % 3 ^ L) y := by
  have hdm : t = t % 3 ^ L + 3 ^ L * (t / 3 ^ L) := by
    have := Nat.div_add_mod t (3 ^ L); omega
  conv_lhs => rw [hdm]
  rw [aff4Iter_add]
  have hmul : ∀ m (z : ZMod (3 ^ L)), aff4Iter L (3 ^ L * m) z = z := by
    intro m
    induction m with
    | zero => intro z; simp [aff4Iter]
    | succ k ih =>
      intro z
      rw [Nat.mul_succ, aff4Iter_add, aff4Iter_period, ih]
  rw [hmul]

/-- **Exact Fiber-Shift Identity**: `A^{3^L}(y) = y + 3^L` in `ZMod (3^(L + 1))`. -/
private lemma aff4Iter_fiber_shift (L : ℕ) (y : ZMod (3 ^ (L + 1))) :
    aff4Iter (L + 1) (3 ^ L) y = y + ((3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) := by
  apply qLift3_injective (L + 1)
  rw [qLift3_aff4Iter]
  rcases four_pow_three_pow_lte L with ⟨k, hk⟩
  have h4 : (4 : ZMod (3 ^ (L + 2))) ^ (3 ^ L) =
      1 + ((3 ^ (L + 1) * (3 * k + 1) : ℕ) : ZMod (3 ^ (L + 2))) := by
    have hc : ((4 ^ (3 ^ L) : ℕ) : ZMod (3 ^ (L + 2))) = (4 : ZMod (3 ^ (L + 2))) ^ (3 ^ L) := by
      push_cast; rfl
    rw [← hc, hk, Nat.cast_add, Nat.cast_one]
  -- Compute qLift3 (L + 1) (y + 3^L) = qLift3 (L + 1) y + 3^(L + 1)
  have hlift_add : qLift3 (L + 1) (y + ((3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) =
      qLift3 (L + 1) y + ((3 ^ (L + 1) : ℕ) : ZMod (3 ^ (L + 2))) := by
    unfold qLift3
    have hv : (y + ((3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))).val = (y.val + 3 ^ L) % 3 ^ (L + 1) := by
      have hc : y + ((3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) = ((y.val + 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) := by
        simp only [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast]
    rw [hv]
    set n := y.val
    set q := (n + 3 ^ L) / 3 ^ (L + 1)
    set rem := (n + 3 ^ L) % 3 ^ (L + 1)
    have hdm : n + 3 ^ L = 3 ^ (L + 1) * q + rem := (Nat.div_add_mod _ _).symm
    have hnat : (3 * n + 1) + 3 ^ (L + 1) =
        3 ^ (L + 2) * q + (3 * rem + 1) := by
      have hp1 : 3 ^ (L + 1) = 3 * 3 ^ L := pow_succ' 3 L
      have hp2 : 3 ^ (L + 2) = 3 * 3 ^ (L + 1) := pow_succ' 3 (L + 1)
      calc (3 * n + 1) + 3 ^ (L + 1)
          = 3 * (n + 3 ^ L) + 1 := by rw [hp1]; ring
        _ = 3 * (3 ^ (L + 1) * q + rem) + 1 := by rw [hdm]
        _ = 3 ^ (L + 2) * q + (3 * rem + 1) := by rw [hp2]; ring
    have hz : ((3 ^ (L + 2) : ℕ) : ZMod (3 ^ (L + 2))) = 0 := ZMod.natCast_self (3 ^ (L + 2))
    conv_rhs => rw [← Nat.cast_add, hnat, Nat.cast_add, Nat.cast_mul, hz, zero_mul, zero_add]
  rw [hlift_add, h4, add_mul, one_mul]
  congr 1
  unfold qLift3
  rw [← Nat.cast_mul]
  have hnat2 : 3 ^ (L + 1) * (3 * k + 1) * (3 * y.val + 1) =
      3 ^ (L + 2) * (k * (3 * y.val + 1) + y.val) + 3 ^ (L + 1) := by
    have hp2 : 3 ^ (L + 2) = 3 * 3 ^ (L + 1) := pow_succ' 3 (L + 1)
    rw [hp2]; ring
  rw [hnat2, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]

private lemma aff4Iter_fiber_shift_mul (L s : ℕ) (y : ZMod (3 ^ (L + 1))) :
    aff4Iter (L + 1) (s * 3 ^ L) y = y + ((s * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) := by
  induction s with
  | zero => simp [aff4Iter]
  | succ k ih =>
    rw [Nat.succ_mul, add_comm (k * 3 ^ L) (3 ^ L), aff4Iter_add, aff4Iter_fiber_shift, ih]
    have h1 : ((k * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) + ((3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) =
        (((k * 3 ^ L + 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) := by push_cast; rfl
    rw [add_assoc, h1, add_comm (k * 3 ^ L) (3 ^ L)]

/-- **Exact Single `3^L`-Cycle Bijection Theorem**: `t : Fin (3^L) ↦ A^t(0)` is a bijection `Fin (3^L) ≃ ZMod (3^L)`. -/
theorem aff4Iter_zero_bijective (L : ℕ) :
    Function.Bijective (fun t : Fin (3 ^ L) => aff4Iter L t.val 0) := by
  have hinj : Function.Injective (fun t : Fin (3 ^ L) => aff4Iter L t.val 0) := by
    induction L with
    | zero =>
      intro a b _
      ext; omega
    | succ k ih =>
      intro a b hab
      have hproj := congrArg (proj3Step k) hab
      simp only [proj3Step_aff4Iter, map_zero] at hproj
      rw [aff4Iter_mod_period k a.val 0, aff4Iter_mod_period k b.val 0] at hproj
      have hmod : a.val % 3 ^ k = b.val % 3 ^ k := by
        have hlt_a : a.val % 3 ^ k < 3 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
        have hlt_b : b.val % 3 ^ k < 3 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
        have heq := ih (a₁ := ⟨a.val % 3 ^ k, hlt_a⟩) (a₂ := ⟨b.val % 3 ^ k, hlt_b⟩) hproj
        exact congrArg Fin.val heq
      set r := a.val % 3 ^ k
      set qa := a.val / 3 ^ k
      set qb := b.val / 3 ^ k
      have ha_eq : a.val = qa * 3 ^ k + r := by
        have hdm := Nat.div_add_mod a.val (3 ^ k); dsimp only [qa, r]; linarith
      have hb_eq : b.val = qb * 3 ^ k + r := by
        have hdm := Nat.div_add_mod b.val (3 ^ k)
        rw [mul_comm] at hdm
        rw [hmod]
        dsimp only [qb]
        exact hdm.symm
      have hqa_lt : qa < 3 := by
        refine Nat.div_lt_of_lt_mul ?_
        have hlt := a.isLt; have hp : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k; linarith
      have hqb_lt : qb < 3 := by
        refine Nat.div_lt_of_lt_mul ?_
        have hlt := b.isLt; have hp : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k; linarith
      have hab' : aff4Iter (k + 1) (qa * 3 ^ k + r) 0 = aff4Iter (k + 1) (qb * 3 ^ k + r) 0 := by
        rw [← ha_eq, ← hb_eq]; exact hab
      rw [aff4Iter_add, aff4Iter_add, aff4Iter_fiber_shift_mul, aff4Iter_fiber_shift_mul] at hab'
      have hcancel : ((qa * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) = ((qb * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) :=
        add_left_cancel hab'
      have hval := congrArg ZMod.val hcancel
      rw [ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right hqa_lt (Nat.pow_pos (by decide))),
        Nat.mod_eq_of_lt (by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right hqb_lt (Nat.pow_pos (by decide)))] at hval
      have hqeq : qa = qb := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) hval
      ext; omega
  have hcard : Fintype.card (Fin (3 ^ L)) = Fintype.card (ZMod (3 ^ L)) := by
    rw [Fintype.card_fin, ZMod.card]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- Exact equivalence `Fin (3^L) ≃ ZMod (3^L)` given by `t ↦ A^t(0)`. -/
noncomputable def aff4CycleEquiv (L : ℕ) : Fin (3 ^ L) ≃ ZMod (3 ^ L) :=
  Equiv.ofBijective (fun t : Fin (3 ^ L) => aff4Iter L t.val 0) (aff4Iter_zero_bijective L)

/-- Exact cycle index `τ_L : ZMod (3^L) → Fin (3^L)` satisfying `A^{τ_L(y)}(0) = y`. -/
noncomputable def cycleIdx (L : ℕ) (y : ZMod (3 ^ L)) : Fin (3 ^ L) :=
  (aff4CycleEquiv L).symm y

private lemma aff4Iter_cycleIdx (L : ℕ) (y : ZMod (3 ^ L)) :
    aff4Iter L (cycleIdx L y).val 0 = y :=
  (aff4CycleEquiv L).apply_symm_apply y

private lemma cycleIdx_aff4Iter_zero (L : ℕ) (t : Fin (3 ^ L)) :
    cycleIdx L (aff4Iter L t.val 0) = t :=
  (aff4CycleEquiv L).symm_apply_apply t

private lemma cycleIdx_aff4Iter_val (L t : ℕ) (y : ZMod (3 ^ L)) :
    (cycleIdx L (aff4Iter L t y)).val = (t + (cycleIdx L y).val) % 3 ^ L := by
  have h : aff4Iter L ((t + (cycleIdx L y).val) % 3 ^ L) 0 = aff4Iter L t y := by
    rw [← aff4Iter_mod_period, aff4Iter_add, aff4Iter_cycleIdx]
  have hlt : (t + (cycleIdx L y).val) % 3 ^ L < 3 ^ L := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have heq : cycleIdx L (aff4Iter L t y) = ⟨(t + (cycleIdx L y).val) % 3 ^ L, hlt⟩ := by
    rw [← h]; exact cycleIdx_aff4Iter_zero L ⟨_, hlt⟩
  exact congrArg Fin.val heq

private lemma cycleIdx_fiber_shift_val (L s : ℕ) (y : ZMod (3 ^ (L + 1))) :
    (cycleIdx (L + 1) (y + ((s * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))))).val =
      (s * 3 ^ L + (cycleIdx (L + 1) y).val) % 3 ^ (L + 1) := by
  rw [← aff4Iter_fiber_shift_mul, cycleIdx_aff4Iter_val]

/-! ### Exact Resolvent Identities for `res4` -/

private lemma one_sub_pow_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {n : ℕ} (hn : 1 ≤ n) :
    0 < 1 - r ^ n := by
  have hlt : r ^ n < 1 := by
    have h1 : r ^ n ≤ r ^ 1 := pow_le_pow_of_le_one hr0 (le_of_lt hr1) hn
    linarith [pow_one r]
  linarith

private lemma res4_eq (L : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : ZMod (3 ^ L) → ℝ) (y : ZMod (3 ^ L)) :
    res4 L r f y - r ^ 2 * res4 L r f (aff4 L y) = f y := by
  let M := 3 ^ L
  have hM : 1 ≤ M := Nat.pow_pos (by decide)
  have hden : 0 < 1 - r ^ (2 * M) := one_sub_pow_pos hr0 hr1 (by omega)
  have hden_ne : 1 - r ^ (2 * M) ≠ 0 := ne_of_gt hden
  -- Rewrite second sum by shifting index t ↦ t + 1
  have hshift : (∑ t : Fin M, r ^ (2 * t.val) * f (aff4Iter L t.val y)) -
      r ^ 2 * (∑ t : Fin M, r ^ (2 * t.val) * f (aff4Iter L t.val (aff4 L y))) =
      (1 - r ^ (2 * M)) * f y := by
    have hpull : r ^ 2 * (∑ t : Fin M, r ^ (2 * t.val) * f (aff4Iter L t.val (aff4 L y))) =
        ∑ t : Fin M, r ^ (2 * (t.val + 1)) * f (aff4Iter L (t.val + 1) y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      have ha : aff4Iter L t.val (aff4 L y) = aff4Iter L (t.val + 1) y := by
        have := aff4Iter_add L t.val 1 y
        simpa [aff4Iter] using this.symm
      rw [ha, ← mul_assoc, show 2 * (t.val + 1) = 2 + 2 * t.val by omega, pow_add]
    rw [hpull]
    rw [Fin.sum_univ_eq_sum_range (fun k => r ^ (2 * k) * f (aff4Iter L k y)) M,
      Fin.sum_univ_eq_sum_range (fun k => r ^ (2 * (k + 1)) * f (aff4Iter L (k + 1) y)) M]
    have hsplit1 : ∑ k ∈ Finset.range M, r ^ (2 * k) * f (aff4Iter L k y) =
        f y + ∑ k ∈ Finset.range (M - 1), r ^ (2 * (k + 1)) * f (aff4Iter L (k + 1) y) := by
      have hM_eq : M = (M - 1) + 1 := by omega
      conv_lhs => rw [hM_eq]
      rw [Finset.sum_range_succ']
      simp only [Nat.mul_zero, pow_zero, one_mul, aff4Iter, add_comm]
    have hsplit2 : ∑ k ∈ Finset.range M, r ^ (2 * (k + 1)) * f (aff4Iter L (k + 1) y) =
        (∑ k ∈ Finset.range (M - 1), r ^ (2 * (k + 1)) * f (aff4Iter L (k + 1) y)) +
        r ^ (2 * M) * f y := by
      have hM_eq : M = (M - 1) + 1 := by omega
      conv_lhs => rw [hM_eq]
      rw [Finset.sum_range_succ]
      have hM1 : (M - 1) + 1 = M := by omega
      rw [hM1, aff4Iter_period]
    rw [hsplit1, hsplit2]; ring
  calc res4 L r f y - r ^ 2 * res4 L r f (aff4 L y)
      = (1 - r ^ (2 * M))⁻¹ *
          ((∑ t : Fin M, r ^ (2 * t.val) * f (aff4Iter L t.val y)) -
            r ^ 2 * (∑ t : Fin M, r ^ (2 * t.val) * f (aff4Iter L t.val (aff4 L y)))) := by
        unfold res4; dsimp only [M]; ring
    _ = (1 - r ^ (2 * M))⁻¹ * ((1 - r ^ (2 * M)) * f y) := by rw [hshift]
    _ = f y := by rw [← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]

private lemma res4_unique (L : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f G : ZMod (3 ^ L) → ℝ)
    (hG : ∀ y, G y - r ^ 2 * G (aff4 L y) = f y) :
    ∀ y, G y = res4 L r f y := by
  let M := 3 ^ L
  have hM : 1 ≤ M := Nat.pow_pos (by decide)
  have hden : 1 - r ^ (2 * M) ≠ 0 := ne_of_gt (one_sub_pow_pos hr0 hr1 (by omega))
  intro y
  have htele : ∑ t : Fin M, r ^ (2 * t.val) * f (aff4Iter L t.val y) = (1 - r ^ (2 * M)) * G y := by
    have hsub : ∀ t : Fin M, r ^ (2 * t.val) * f (aff4Iter L t.val y) =
        r ^ (2 * t.val) * G (aff4Iter L t.val y) -
        r ^ (2 * (t.val + 1)) * G (aff4Iter L (t.val + 1) y) := fun t => by
      have ha : aff4Iter L (t.val + 1) y = aff4 L (aff4Iter L t.val y) := rfl
      have hGt : G (aff4Iter L t.val y) - r ^ 2 * G (aff4 L (aff4Iter L t.val y)) = f (aff4Iter L t.val y) :=
        hG (aff4Iter L t.val y)
      rw [ha, show 2 * (t.val + 1) = 2 * t.val + 2 by omega, pow_add]
      have hmul := congrArg (fun z => r ^ (2 * t.val) * z) hGt
      linarith [hmul]
    rw [Finset.sum_congr rfl (fun t _ => hsub t), Finset.sum_sub_distrib]
    rw [Fin.sum_univ_eq_sum_range (fun k => r ^ (2 * k) * G (aff4Iter L k y)) M,
      Fin.sum_univ_eq_sum_range (fun k => r ^ (2 * (k + 1)) * G (aff4Iter L (k + 1) y)) M]
    have h1 : ∑ k ∈ Finset.range M, r ^ (2 * k) * G (aff4Iter L k y) =
        G y + ∑ k ∈ Finset.range (M - 1), r ^ (2 * (k + 1)) * G (aff4Iter L (k + 1) y) := by
      have hMeq : M = (M - 1) + 1 := by omega
      conv_lhs => rw [hMeq]; rw [Finset.sum_range_succ']
      simp only [Nat.mul_zero, pow_zero, one_mul, aff4Iter, add_comm]
    have h2 : ∑ k ∈ Finset.range M, r ^ (2 * (k + 1)) * G (aff4Iter L (k + 1) y) =
        (∑ k ∈ Finset.range (M - 1), r ^ (2 * (k + 1)) * G (aff4Iter L (k + 1) y)) +
        r ^ (2 * M) * G y := by
      have hMeq : M = (M - 1) + 1 := by omega
      conv_lhs => rw [hMeq]; rw [Finset.sum_range_succ]
      have hM1 : (M - 1) + 1 = M := by omega
      rw [hM1, aff4Iter_period]
    rw [h1, h2]; ring
  calc G y = (1 - r ^ (2 * M))⁻¹ * ((1 - r ^ (2 * M)) * G y) := by
        rw [← mul_assoc, inv_mul_cancel₀ hden, one_mul]
    _ = (1 - r ^ (2 * M))⁻¹ * ∑ t : Fin M, r ^ (2 * t.val) * f (aff4Iter L t.val y) := by rw [← htele]
    _ = res4 L r f y := by unfold res4; rfl

private lemma res4_sum (L : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (f : ZMod (3 ^ L) → ℝ) :
    ∑ y : ZMod (3 ^ L), res4 L r f y = (1 - r ^ 2)⁻¹ * ∑ y : ZMod (3 ^ L), f y := by
  have h1 : ∑ y : ZMod (3 ^ L), (res4 L r f y - r ^ 2 * res4 L r f (aff4 L y)) =
      ∑ y : ZMod (3 ^ L), f y :=
    Finset.sum_congr rfl (fun y _ => res4_eq L hr0 hr1 f y)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  have hbij : ∑ y : ZMod (3 ^ L), res4 L r f (aff4 L y) = ∑ y : ZMod (3 ^ L), res4 L r f y :=
    Fintype.sum_bijective (aff4 L) (aff4_bijective L) _ _ (fun _ => rfl)
  rw [hbij] at h1
  have hne : 1 - r ^ 2 ≠ 0 := ne_of_gt (one_sub_pow_pos hr0 hr1 (by omega))
  have hfac : (1 - r ^ 2) * ∑ y : ZMod (3 ^ L), res4 L r f y = ∑ y : ZMod (3 ^ L), f y := by linarith
  calc ∑ y : ZMod (3 ^ L), res4 L r f y
      = (1 - r ^ 2)⁻¹ * ((1 - r ^ 2) * ∑ y : ZMod (3 ^ L), res4 L r f y) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = (1 - r ^ 2)⁻¹ * ∑ y : ZMod (3 ^ L), f y := by rw [hfac]

private lemma res4_nonneg (L : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {f : ZMod (3 ^ L) → ℝ} (hf : ∀ y, 0 ≤ f y) (y : ZMod (3 ^ L)) :
    0 ≤ res4 L r f y := by
  unfold res4
  have hden : 0 < 1 - r ^ (2 * 3 ^ L) := one_sub_pow_pos hr0 hr1 (by have := Nat.pow_pos (a := 3) (n := L) (by decide); omega)
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt hden))
    (Finset.sum_nonneg (fun t _ => mul_nonneg (pow_nonneg hr0 _) (hf _)))

private lemma res4_pos_of_exists_pos (L : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : ZMod (3 ^ L) → ℝ} (hf : ∀ y, 0 ≤ f y) {y0 : ZMod (3 ^ L)} (hy0 : 0 < f y0)
    (y : ZMod (3 ^ L)) :
    0 < res4 L r f y := by
  unfold res4
  have hden : 0 < 1 - r ^ (2 * 3 ^ L) := one_sub_pow_pos (le_of_lt hr0) hr1
    (by have := Nat.pow_pos (a := 3) (n := L) (by decide); omega)
  apply mul_pos (inv_pos.mpr hden)
  -- Find t : Fin (3^L) such that aff4Iter L t.val y = y0
  set t0 : Fin (3 ^ L) :=
    ⟨((cycleIdx L y0).val + 3 ^ L - (cycleIdx L y).val) % 3 ^ L,
     Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have hhit : aff4Iter L t0.val y = y0 := by
    apply (aff4CycleEquiv L).symm.injective
    change cycleIdx L (aff4Iter L t0.val y) = cycleIdx L y0
    ext
    rw [cycleIdx_aff4Iter_val]
    have hlt1 : (cycleIdx L y).val < 3 ^ L := (cycleIdx L y).isLt
    have hlt2 : (cycleIdx L y0).val < 3 ^ L := (cycleIdx L y0).isLt
    have hmod : (((cycleIdx L y0).val + 3 ^ L - (cycleIdx L y).val) % 3 ^ L + (cycleIdx L y).val) % 3 ^ L =
        ((cycleIdx L y0).val + 3 ^ L) % 3 ^ L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
  have hterm : 0 < r ^ (2 * t0.val) * f (aff4Iter L t0.val y) := by
    rw [hhit]; exact mul_pos (pow_pos hr0 _) hy0
  have hle : r ^ (2 * t0.val) * f (aff4Iter L t0.val y) ≤
      ∑ t : Fin (3 ^ L), r ^ (2 * t.val) * f (aff4Iter L t.val y) :=
    Finset.single_le_sum (f := fun t : Fin (3 ^ L) => r ^ (2 * t.val) * f (aff4Iter L t.val y))
      (fun t _ => mul_nonneg (pow_nonneg (le_of_lt hr0) _) (hf _)) (Finset.mem_univ t0)
  linarith

private lemma res4_pullback_proj (L : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (ψ : ZMod (3 ^ L) → ℝ) (y : ZMod (3 ^ (L + 1))) :
    res4 (L + 1) r (fun z => ψ (proj3Step L z)) y = res4 L r ψ (proj3Step L y) := by
  have hG : ∀ z : ZMod (3 ^ (L + 1)),
      res4 L r ψ (proj3Step L z) - r ^ 2 * res4 L r ψ (proj3Step L (aff4 (L + 1) z)) =
        ψ (proj3Step L z) := fun z => by
    rw [proj3Step_aff4]
    exact res4_eq L hr0 hr1 ψ (proj3Step L z)
  exact (res4_unique (L + 1) hr0 hr1 (fun z => ψ (proj3Step L z)) (fun z => res4 L r ψ (proj3Step L z)) hG y).symm

private lemma res4_le_const (L : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {f : ZMod (3 ^ L) → ℝ} {C : ℝ} (hC : ∀ y, f y ≤ C) (y : ZMod (3 ^ L)) :
    res4 L r f y ≤ C / (1 - r ^ 2) := by
  have hconst : res4 L r (fun _ => C) y = C / (1 - r ^ 2) := by
    have hG : ∀ z : ZMod (3 ^ L), C / (1 - r ^ 2) - r ^ 2 * (C / (1 - r ^ 2)) = C := fun _ => by
      have hne : 1 - r ^ 2 ≠ 0 := ne_of_gt (one_sub_pow_pos hr0 hr1 (by omega))
      field_simp
    exact (res4_unique L hr0 hr1 (fun _ => C) (fun _ => C / (1 - r ^ 2)) hG y).symm
  rw [← hconst]
  unfold res4
  have hden : 0 < 1 - r ^ (2 * 3 ^ L) := one_sub_pow_pos hr0 hr1
    (by have := Nat.pow_pos (a := 3) (n := L) (by decide); omega)
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hC _) (pow_nonneg hr0 _)))
    (inv_nonneg.mpr (le_of_lt hden))

/-! ### Exact `phi3` / `qLift3` Bijections & Fiber Decomposition -/

private lemma phi3_qLift3_inv2 (L v : ℕ) (y : ZMod (3 ^ L)) :
    phi3 L v ((inv2_3 (L + 1)) ^ v * qLift3 L y) = y := by
  unfold phi3
  have h1 : (2 : ZMod (3 ^ (L + 1))) ^ v * ((inv2_3 (L + 1)) ^ v * qLift3 L y) = qLift3 L y := by
    rw [← mul_assoc, two_pow_mul_inv2_3_pow, one_mul]
  rw [h1]
  have hsub : qLift3 L y - 1 = ((3 * y.val : ℕ) : ZMod (3 ^ (L + 1))) := by
    unfold qLift3; push_cast; ring
  rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left y.val_lt (by decide))]
  rw [Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]

private lemma two_pow_val_mod3 (L v : ℕ) (u : ZMod (3 ^ (L + 1))) :
    (((2 : ZMod (3 ^ (L + 1))) ^ v * u).val) % 3 = (2 ^ v * u.val) % 3 := by
  have hc : (2 : ZMod (3 ^ (L + 1))) ^ v * u = ((2 ^ v * u.val : ℕ) : ZMod (3 ^ (L + 1))) := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  rw [hc, ZMod.val_natCast]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero L))

private lemma qLift3_phi3 (L v : ℕ) (u : ZMod (3 ^ (L + 1)))
    (h1 : (2 ^ v * u.val) % 3 = 1) :
    qLift3 L (phi3 L v u) = (2 : ZMod (3 ^ (L + 1))) ^ v * u := by
  set w : ZMod (3 ^ (L + 1)) := (2 : ZMod (3 ^ (L + 1))) ^ v * u - 1
  have hw_mod : w.val % 3 = 0 := by
    set n := ((2 : ZMod (3 ^ (L + 1))) ^ v * u).val
    have hn_lt : n < 3 ^ (L + 1) := ((2 : ZMod (3 ^ (L + 1))) ^ v * u).val_lt
    have h2 : n % 3 = 1 := by dsimp only [n]; rw [two_pow_val_mod3]; exact h1
    have hpos : 1 ≤ n := by omega
    have hw_eq : w = ((n - 1 : ℕ) : ZMod (3 ^ (L + 1))) := by
      dsimp only [w, n]
      rw [Nat.cast_sub hpos, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [hw_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : n - 1 < 3 ^ (L + 1))]
    omega
  have hdiv_lt : w.val / 3 < 3 ^ L := by
    have hlt := w.val_lt; have hp : 3 ^ (L + 1) = 3 * 3 ^ L := pow_succ' 3 L; omega
  have hphi_val : (phi3 L v u).val = w.val / 3 := by
    unfold phi3; change (((w.val / 3 : ℕ) : ZMod (3 ^ L))).val = w.val / 3
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
  unfold qLift3
  rw [hphi_val, show 3 * (w.val / 3) = w.val by omega, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  dsimp only [w]; ring

private lemma phi3_shift_two (L v : ℕ) (u : ZMod (3 ^ (L + 1))) :
    phi3 L (v + 1) u = phi3 L v (2 * u) := by
  unfold phi3
  have h : (2 : ZMod (3 ^ (L + 1))) ^ (v + 1) * u = (2 : ZMod (3 ^ (L + 1))) ^ v * (2 * u) := by
    rw [pow_succ (2 : ZMod (3 ^ (L + 1))) v]; ring
  rw [h]

private lemma phi3_add_two (L v : ℕ) (u : ZMod (3 ^ (L + 1)))
    (h1 : (2 ^ v * u.val) % 3 = 1) :
    phi3 L (v + 2) u = aff4 L (phi3 L v u) := by
  apply qLift3_injective L
  have h1' : (2 ^ (v + 2) * u.val) % 3 = 1 := by
    have h4mod : (4 : ℕ) % 3 = 1 := by decide
    rw [pow_add, show (2 ^ 2 : ℕ) = 4 by decide, mul_assoc, Nat.mul_mod, Nat.mul_mod 4, h4mod, one_mul,
      Nat.mod_mod, ← Nat.mul_mod]
    exact h1
  rw [qLift3_phi3 L (v + 2) u h1', qLift3_aff4, qLift3_phi3 L v u h1]
  rw [pow_add (2 : ZMod (3 ^ (L + 1))) v 2]; norm_num; ring

private lemma proj3Step_phi3 (L v : ℕ) (u : ZMod (3 ^ (L + 2)))
    (h1 : (2 ^ v * u.val) % 3 = 1) :
    proj3Step L (phi3 (L + 1) v u) = phi3 L v (proj3Step (L + 1) u) := by
  apply qLift3_injective L
  have h1p : (2 ^ v * (proj3Step (L + 1) u).val) % 3 = 1 := by
    rw [Nat.mul_mod, proj3Step_mod3 (L + 1) (by omega), ← Nat.mul_mod]; exact h1
  rw [qLift3_phi3 L v (proj3Step (L + 1) u) h1p]
  have hq := congrArg (proj3Step (L + 1)) (qLift3_phi3 (L + 1) v u h1)
  rw [map_mul, map_pow, map_ofNat] at hq
  rw [← hq]
  unfold qLift3
  rw [map_natCast]
  have hval : (proj3Step L (phi3 (L + 1) v u)).val = (phi3 (L + 1) v u).val % 3 ^ L :=
    proj3Step_val L _
  rw [hval]
  set n := (phi3 (L + 1) v u).val
  set q := n / 3 ^ L
  set rem := n % 3 ^ L
  have hdm : n = 3 ^ L * q + rem := (Nat.div_add_mod _ _).symm
  have hnat : 3 * n + 1 = 3 ^ (L + 1) * q + (3 * rem + 1) := by
    have hp : 3 ^ (L + 1) = 3 * 3 ^ L := pow_succ' 3 L
    calc 3 * n + 1 = 3 * (3 ^ L * q + rem) + 1 := by rw [hdm]
      _ = 3 * 3 ^ L * q + (3 * rem + 1) := by ring
      _ = 3 ^ (L + 1) * q + (3 * rem + 1) := by rw [← hp]
  have hz : ((3 ^ (L + 1) : ℕ) : ZMod (3 ^ (L + 1))) = 0 := ZMod.natCast_self (3 ^ (L + 1))
  conv_rhs => rw [hnat, Nat.cast_add, Nat.cast_mul, hz, zero_mul, zero_add]

/-- Fiber lift `lift3 L x s = x + s * 3^L` in `ZMod (3^(L + 1))` for `s : Fin 3`. -/
def lift3 (L : ℕ) (x : ZMod (3 ^ L)) (s : Fin 3) : ZMod (3 ^ (L + 1)) :=
  ((x.val + s.val * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))

private lemma lift3_val (L : ℕ) (x : ZMod (3 ^ L)) (s : Fin 3) :
    (lift3 L x s).val = x.val + s.val * 3 ^ L := by
  unfold lift3
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have hx := x.val_lt
  have hs := s.isLt
  rw [pow_succ']
  nlinarith

private lemma proj3Step_lift3 (L : ℕ) (x : ZMod (3 ^ L)) (s : Fin 3) :
    proj3Step L (lift3 L x s) = x := by
  unfold proj3Step proj3 lift3
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]

private lemma sum_zmod_fibers (L : ℕ) (f : ZMod (3 ^ (L + 1)) → ℝ) :
    ∑ u : ZMod (3 ^ (L + 1)), f u = ∑ x : ZMod (3 ^ L), ∑ s : Fin 3, f (lift3 L x s) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun p : ZMod (3 ^ L) × Fin 3 => lift3 L p.1 p.2) ?_ _ _ (fun _ => rfl)).symm
  have hinj : Function.Injective (fun p : ZMod (3 ^ L) × Fin 3 => lift3 L p.1 p.2) := by
    intro a b hab
    have hv := congrArg ZMod.val hab
    rw [lift3_val, lift3_val] at hv
    have hx1 : a.1.val = b.1.val := by
      have h1 := congrArg (· % 3 ^ L) hv
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt a.1.val_lt, Nat.mod_eq_of_lt b.1.val_lt] at h1
      exact h1
    have hs1 : a.2.val = b.2.val := by
      have hmul : a.2.val * 3 ^ L = b.2.val * 3 ^ L := by omega
      exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) hmul
    ext
    · rw [← ZMod.natCast_zmod_val a.1, ← ZMod.natCast_zmod_val b.1, hx1]
    · exact hs1
  have hcard : Fintype.card (ZMod (3 ^ L) × Fin 3) = Fintype.card (ZMod (3 ^ (L + 1))) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, ZMod.card, pow_succ]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- Bijection between `ZMod (3^L)` and the residue-`1` stratum `{u : 2^v u ≡ 1 (mod 3)}`. -/
private lemma stratum_sum_eq (L v : ℕ) (F : ZMod (3 ^ L) → ℝ) :
    ∑ u : ZMod (3 ^ (L + 1)),
      (if u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1 then F (phi3 L v u) else 0) =
    ∑ y : ZMod (3 ^ L), F y := by
  let ψ : ZMod (3 ^ L) → ZMod (3 ^ (L + 1)) := fun y => (inv2_3 (L + 1)) ^ v * qLift3 L y
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    have h := congrArg (phi3 L v) hab
    simpa [ψ, phi3_qLift3_inv2] using h
  have hψ_mod : ∀ y : ZMod (3 ^ L), (ψ y).val % 3 ≠ 0 ∧ (2 ^ v * (ψ y).val) % 3 = 1 := fun y => by
    have h2 : (2 : ZMod (3 ^ (L + 1))) ^ v * ψ y = qLift3 L y := by
      dsimp only [ψ]; rw [← mul_assoc, two_pow_mul_inv2_3_pow, one_mul]
    have hm : (2 ^ v * (ψ y).val) % 3 = 1 := by
      rw [← two_pow_val_mod3, h2, qLift3_val]; omega
    refine ⟨?_, hm⟩
    intro h0
    rw [Nat.mul_mod, h0, mul_zero] at hm
    omega
  have hmem : ∀ u : ZMod (3 ^ (L + 1)),
      (u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1) ↔ ∃ y : ZMod (3 ^ L), ψ y = u := fun u => by
    constructor
    · intro ⟨_, h1⟩
      refine ⟨phi3 L v u, ?_⟩
      dsimp only [ψ]
      rw [qLift3_phi3 L v u h1, ← mul_assoc, inv2_3_pow_mul_two_pow, one_mul]
    · rintro ⟨y, rfl⟩; exact hψ_mod y
  symm
  calc ∑ y : ZMod (3 ^ L), F y
      = ∑ y : ZMod (3 ^ L),
          if (ψ y).val % 3 ≠ 0 ∧ (2 ^ v * (ψ y).val) % 3 = 1 then F (phi3 L v (ψ y)) else 0 := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have hcond : ((ψ y).val % 3 ≠ 0 ∧ (2 ^ v * (ψ y).val) % 3 = 1) ↔ True :=
          iff_true_intro (hψ_mod y)
        simp only [hcond, ↓reduceIte, ψ, phi3_qLift3_inv2]
    _ = ∑ u ∈ Finset.univ.image ψ,
          if u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1 then F (phi3 L v u) else 0 := by
        rw [Finset.sum_image (fun a _ b _ h => hψ_inj h)]
    _ = ∑ u : ZMod (3 ^ (L + 1)),
          if u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1 then F (phi3 L v u) else 0 := by
        refine Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => ?_)
        have hnot : ¬ (u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1) := by
          intro hc
          rcases (hmem u).mp hc with ⟨y, rfl⟩
          exact hu (Finset.mem_image_of_mem ψ (Finset.mem_univ y))
        have hf : (u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1) ↔ False := iff_false_intro hnot
        simp only [hf, ↓reduceIte]

private lemma stratum2_sum_eq (L v : ℕ) (F : ZMod (3 ^ L) → ℝ) :
    ∑ u : ZMod (3 ^ (L + 1)),
      (if u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 ≠ 1 then F (phi3 L (v + 1) u) else 0) =
    ∑ y : ZMod (3 ^ L), F y := by
  have hcond_eq : ∀ u : ZMod (3 ^ (L + 1)),
      (u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 ≠ 1) ↔
      (u.val % 3 ≠ 0 ∧ (2 ^ (v + 1) * u.val) % 3 = 1) := fun u => by
    have h2v : 2 ^ v % 3 = 1 ∨ 2 ^ v % 3 = 2 := two_pow_mod3 v
    have hstep : (2 ^ (v + 1) * u.val) % 3 = (2 * ((2 ^ v * u.val) % 3)) % 3 := by
      rw [pow_succ', mul_assoc, Nat.mul_mod, Nat.mul_mod (2 ^ v)]
    constructor
    · rintro ⟨hu0, hne1⟩
      refine ⟨hu0, ?_⟩
      have hne0 : (2 ^ v * u.val) % 3 ≠ 0 := by
        rw [Nat.mul_mod]
        rcases h2v with h | h <;> rw [h] <;> omega
      have h2 : (2 ^ v * u.val) % 3 = 2 := by omega
      rw [hstep, h2]
    · rintro ⟨hu0, h1⟩
      refine ⟨hu0, ?_⟩
      intro heq
      rw [hstep, heq] at h1
      omega
  have hsum : ∑ u : ZMod (3 ^ (L + 1)),
        (if u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 ≠ 1 then F (phi3 L (v + 1) u) else 0) =
      ∑ u : ZMod (3 ^ (L + 1)),
        (if u.val % 3 ≠ 0 ∧ (2 ^ (v + 1) * u.val) % 3 = 1 then F (phi3 L (v + 1) u) else 0) :=
    Finset.sum_congr rfl (fun u _ => by simp only [hcond_eq u])
  rw [hsum]
  exact stratum_sum_eq L (v + 1) F

/-- For any `x : ZMod (3^(L + 1))` with `2^v x ≡ 1 (mod 3)`, `s ↦ phi3 (L + 1) v (lift3 (L + 1) x s)`
bijects `Fin 3` onto the 3 lifts `lift3 L (phi3 L v x) ·`. -/
private lemma sum_fiber_phi3 (L v : ℕ) (x : ZMod (3 ^ (L + 1)))
    (h1 : (2 ^ v * x.val) % 3 = 1) (F : ZMod (3 ^ (L + 1)) → ℝ) :
    ∑ s : Fin 3, F (phi3 (L + 1) v (lift3 (L + 1) x s)) =
    ∑ t : Fin 3, F (lift3 L (phi3 L v x) t) := by
  -- Define the permutation on Fin 3 induced by multiplication by 2^v mod 3
  let σ : Fin 3 → Fin 3 := fun s =>
    ⟨((2 ^ v * s.val) + (2 ^ v * x.val - 1) / 3 ^ (L + 1) % 3 * 0) % 3, Nat.mod_lt _ (by decide)⟩
  -- Even simpler: prove s ↦ phi3 (L + 1) v (lift3 (L + 1) x s) is injective and lands in the 3 lifts!
  have hproj : ∀ s : Fin 3, proj3Step L (phi3 (L + 1) v (lift3 (L + 1) x s)) = phi3 L v x := fun s => by
    have h1s : (2 ^ v * (lift3 (L + 1) x s).val) % 3 = 1 := by
      rw [lift3_val, Nat.mul_add, Nat.add_mod,
        show (2 ^ v * (s.val * 3 ^ (L + 1))) % 3 = 0 by
          have : 3 ∣ 3 ^ (L + 1) := dvd_pow_self 3 (Nat.succ_ne_zero L)
          exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right this _) _),
        add_zero, Nat.mod_mod]
      exact h1
    rw [proj3Step_phi3 L v (lift3 (L + 1) x s) h1s, proj3Step_lift3]
  have hland : ∀ s : Fin 3, ∃ t : Fin 3, phi3 (L + 1) v (lift3 (L + 1) x s) = lift3 L (phi3 L v x) t := fun s => by
    set w := phi3 (L + 1) v (lift3 (L + 1) x s)
    refine ⟨⟨w.val / 3 ^ L, val_div_three_pow_lt L w⟩, ?_⟩
    apply ZMod.val_injective
    rw [lift3_val]
    have hmod : (phi3 L v x).val = w.val % 3 ^ L := by
      rw [← hproj s, proj3Step_val]
    rw [hmod]
    have hdm := Nat.div_add_mod w.val (3 ^ L); linarith
  let τ : Fin 3 → Fin 3 := fun s =>
    ⟨(phi3 (L + 1) v (lift3 (L + 1) x s)).val / 3 ^ L, val_div_three_pow_lt L _⟩
  have hτ_eq : ∀ s : Fin 3, phi3 (L + 1) v (lift3 (L + 1) x s) = lift3 L (phi3 L v x) (τ s) := fun s => by
    rcases hland s with ⟨t, ht⟩
    have hv := congrArg ZMod.val ht
    rw [lift3_val] at hv
    have ht_eq : τ s = t := by
      ext; dsimp only [τ]
      rw [hv]
      have hxlt := (phi3 L v x).val_lt
      have h1 : (phi3 L v x).val / 3 ^ L = 0 := Nat.div_eq_of_lt hxlt
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), h1, zero_add]
    rw [ht_eq]; exact ht
  have hτ_inj : Function.Injective τ := by
    intro s1 s2 hs
    have hphi : phi3 (L + 1) v (lift3 (L + 1) x s1) = phi3 (L + 1) v (lift3 (L + 1) x s2) := by
      rw [hτ_eq s1, hτ_eq s2, hs]
    have h1s : ∀ s : Fin 3, (2 ^ v * (lift3 (L + 1) x s).val) % 3 = 1 := fun s => by
      rw [lift3_val, Nat.mul_add, Nat.add_mod,
        show (2 ^ v * (s.val * 3 ^ (L + 1))) % 3 = 0 by
          have : 3 ∣ 3 ^ (L + 1) := dvd_pow_self 3 (Nat.succ_ne_zero L)
          exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right this _) _),
        add_zero, Nat.mod_mod]
      exact h1
    have hq := congrArg (qLift3 (L + 1)) hphi
    rw [qLift3_phi3 (L + 1) v _ (h1s s1), qLift3_phi3 (L + 1) v _ (h1s s2)] at hq
    have hl : lift3 (L + 1) x s1 = lift3 (L + 1) x s2 := by
      have := congrArg ((inv2_3 (L + 2)) ^ v * ·) hq
      simpa [← mul_assoc, inv2_3_pow_mul_two_pow] using this
    have hv := congrArg ZMod.val hl
    rw [lift3_val, lift3_val] at hv
    have hmul : s1.val * 3 ^ (L + 1) = s2.val * 3 ^ (L + 1) := by omega
    ext; exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) hmul
  have hτ_bij : Function.Bijective τ := (Fintype.bijective_iff_injective_and_card τ).mpr ⟨hτ_inj, rfl⟩
  calc ∑ s : Fin 3, F (phi3 (L + 1) v (lift3 (L + 1) x s))
      = ∑ s : Fin 3, F (lift3 L (phi3 L v x) (τ s)) :=
        Finset.sum_congr rfl (fun s _ => by rw [hτ_eq s])
    _ = ∑ t : Fin 3, F (lift3 L (phi3 L v x) t) :=
        Fintype.sum_bijective τ hτ_bij _ _ (fun _ => rfl)

/-- For any `x : ZMod (3^L)`, `s ↦ aff4 (L + 1) (lift3 L x s)` bijects `Fin 3` onto the 3 lifts of `aff4 L x`. -/
private lemma sum_fiber_aff4 (L : ℕ) (x : ZMod (3 ^ L)) (F : ZMod (3 ^ (L + 1)) → ℝ) :
    ∑ s : Fin 3, F (aff4 (L + 1) (lift3 L x s)) = ∑ t : Fin 3, F (lift3 L (aff4 L x) t) := by
  let τ : Fin 3 → Fin 3 := fun s =>
    ⟨(aff4 (L + 1) (lift3 L x s)).val / 3 ^ L, val_div_three_pow_lt L _⟩
  have hproj : ∀ s : Fin 3, proj3Step L (aff4 (L + 1) (lift3 L x s)) = aff4 L x := fun s => by
    rw [proj3Step_aff4, proj3Step_lift3]
  have hτ_eq : ∀ s : Fin 3, aff4 (L + 1) (lift3 L x s) = lift3 L (aff4 L x) (τ s) := fun s => by
    apply ZMod.val_injective
    rw [lift3_val]
    have hmod : (aff4 L x).val = (aff4 (L + 1) (lift3 L x s)).val % 3 ^ L := by
      rw [← hproj s, proj3Step_val]
    rw [hmod]
    have hdm := Nat.div_add_mod (aff4 (L + 1) (lift3 L x s)).val (3 ^ L)
    dsimp only [τ]; linarith
  have hτ_inj : Function.Injective τ := by
    intro s1 s2 hs
    have h1 : aff4 (L + 1) (lift3 L x s1) = aff4 (L + 1) (lift3 L x s2) := by
      rw [hτ_eq s1, hτ_eq s2, hs]
    have h2 : lift3 L x s1 = lift3 L x s2 := (aff4_bijective (L + 1)).1 h1
    have hv := congrArg ZMod.val h2
    rw [lift3_val, lift3_val] at hv
    have hmul : s1.val * 3 ^ L = s2.val * 3 ^ L := by omega
    ext; exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) hmul
  have hτ_bij : Function.Bijective τ := (Fintype.bijective_iff_injective_and_card τ).mpr ⟨hτ_inj, rfl⟩
  calc ∑ s : Fin 3, F (aff4 (L + 1) (lift3 L x s))
      = ∑ s : Fin 3, F (lift3 L (aff4 L x) (τ s)) :=
        Finset.sum_congr rfl (fun s _ => by rw [hτ_eq s])
    _ = ∑ t : Fin 3, F (lift3 L (aff4 L x) t) :=
        Fintype.sum_bijective τ hτ_bij _ _ (fun _ => rfl)

private lemma res4_fiber_avg (L : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : ZMod (3 ^ (L + 1)) → ℝ) (g : ZMod (3 ^ L) → ℝ)
    (havg : ∀ x : ZMod (3 ^ L), (∑ s : Fin 3, f (lift3 L x s)) / 3 = g x) :
    ∀ x : ZMod (3 ^ L), (∑ s : Fin 3, res4 (L + 1) r f (lift3 L x s)) / 3 = res4 L r g x := by
  let G : ZMod (3 ^ L) → ℝ := fun x => (∑ s : Fin 3, res4 (L + 1) r f (lift3 L x s)) / 3
  have hG : ∀ x : ZMod (3 ^ L), G x - r ^ 2 * G (aff4 L x) = g x := fun x => by
    dsimp only [G]
    rw [← sum_fiber_aff4 L x (res4 (L + 1) r f)]
    have h1 : (∑ s : Fin 3, res4 (L + 1) r f (lift3 L x s)) / 3 -
        r ^ 2 * ((∑ s : Fin 3, res4 (L + 1) r f (aff4 (L + 1) (lift3 L x s))) / 3) =
        (∑ s : Fin 3, (res4 (L + 1) r f (lift3 L x s) -
          r ^ 2 * res4 (L + 1) r f (aff4 (L + 1) (lift3 L x s)))) / 3 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    rw [h1]
    have h2 : ∑ s : Fin 3, (res4 (L + 1) r f (lift3 L x s) -
        r ^ 2 * res4 (L + 1) r f (aff4 (L + 1) (lift3 L x s))) =
        ∑ s : Fin 3, f (lift3 L x s) :=
      Finset.sum_congr rfl (fun s _ => res4_eq (L + 1) hr0 hr1 f (lift3 L x s))
    rw [h2]; exact havg x
  exact res4_unique L hr0 hr1 g G hG

/-! ### Exact Structural Properties of `syrDens3 p v_min L` -/

private lemma syrDens3_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min : ℕ) :
    ∀ (L : ℕ) (u : ZMod (3 ^ L)), 0 ≤ syrDens3 p v_min L u := by
  intro L
  induction L with
  | zero => intro u; simp [syrDens3]
  | succ k ih =>
    intro u
    simp only [syrDens3]
    split_ifs
    · exact le_refl 0
    · exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hp0))
        (res4_nonneg k (by linarith) (by linarith) ih _)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hp0)) (by linarith))
        (res4_nonneg k (by linarith) (by linarith) ih _)

private lemma syrDens3_zero_of_mod3 {p : ℝ} (v_min L : ℕ) (u : ZMod (3 ^ (L + 1)))
    (h0 : u.val % 3 = 0) : syrDens3 p v_min (L + 1) u = 0 := by
  simp only [syrDens3, h0, ↓reduceIte]

private lemma syrDens3_pos_of_ne_mod3 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min : ℕ) :
    ∀ (L : ℕ) (u : ZMod (3 ^ (L + 1))), u.val % 3 ≠ 0 → 0 < syrDens3 p v_min (L + 1) u := by
  intro L
  induction L with
  | zero =>
    intro u hu
    simp only [syrDens3]
    have hf : (u.val % 3 = 0) ↔ False := iff_false_intro hu
    simp only [hf, ↓reduceIte]
    have hres : 0 < res4 0 (1 - p) (syrDens3 p v_min 0) (phi3 0 v_min u) :=
      res4_pos_of_exists_pos 0 (by linarith) (by linarith) (syrDens3_nonneg hp0 hp1 v_min 0)
        (y0 := 0) (by simp [syrDens3]) _
    have hres2 : 0 < res4 0 (1 - p) (syrDens3 p v_min 0) (phi3 0 (v_min + 1) u) :=
      res4_pos_of_exists_pos 0 (by linarith) (by linarith) (syrDens3_nonneg hp0 hp1 v_min 0)
        (y0 := 0) (by simp [syrDens3]) _
    split_ifs
    · exact mul_pos (mul_pos (by norm_num) hp0) hres
    · exact mul_pos (mul_pos (mul_pos (by norm_num) hp0) (by linarith)) hres2
  | succ k ih =>
    intro u hu
    simp only [syrDens3]
    have hf : (u.val % 3 = 0) ↔ False := iff_false_intro hu
    simp only [hf, ↓reduceIte]
    have hy0_ne : ((1 : ZMod (3 ^ (k + 1))).val % 3) ≠ 0 := by
      have hgt : 1 < 3 ^ (k + 1) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (Nat.succ_le_succ (Nat.zero_le k))
        omega
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hgt]; decide
    have hy0 : 0 < syrDens3 p v_min (k + 1) 1 := ih 1 hy0_ne
    have hres1 : 0 < res4 (k + 1) (1 - p) (syrDens3 p v_min (k + 1)) (phi3 (k + 1) v_min u) :=
      res4_pos_of_exists_pos (k + 1) (by linarith) (by linarith)
        (syrDens3_nonneg hp0 hp1 v_min (k + 1)) hy0 _
    have hres2 : 0 < res4 (k + 1) (1 - p) (syrDens3 p v_min (k + 1)) (phi3 (k + 1) (v_min + 1) u) :=
      res4_pos_of_exists_pos (k + 1) (by linarith) (by linarith)
        (syrDens3_nonneg hp0 hp1 v_min (k + 1)) hy0 _
    split_ifs
    · exact mul_pos (mul_pos (by norm_num) hp0) hres1
    · exact mul_pos (mul_pos (mul_pos (by norm_num) hp0) (by linarith)) hres2

/-- **Exact Normalization `∑ u, h_L(u) = 3^L`** (`∀ p ∈ (0, 1), v_min, L`). -/
private lemma syrDens3_sum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min : ℕ) :
    ∀ L : ℕ, ∑ u : ZMod (3 ^ L), syrDens3 p v_min L u = (3 ^ L : ℝ) := by
  intro L
  induction L with
  | zero =>
    rw [Fintype.sum_eq_single (0 : ZMod (3 ^ 0)) (fun z hz => absurd (zmod_three_pow_zero_eq z) hz)]
    simp [syrDens3]
  | succ k ih =>
    have hsplit : ∀ u : ZMod (3 ^ (k + 1)),
        syrDens3 p v_min (k + 1) u =
          (if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 = 1 then
            3 * p * res4 k (1 - p) (syrDens3 p v_min k) (phi3 k v_min u) else 0) +
          (if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1 then
            3 * p * (1 - p) * res4 k (1 - p) (syrDens3 p v_min k) (phi3 k (v_min + 1) u) else 0) := fun u => by
      simp only [syrDens3]
      by_cases h0 : u.val % 3 = 0
      · simp [h0]
      · by_cases h1 : (2 ^ v_min * u.val) % 3 = 1
        · simp [h0, h1]
        · simp [h0, h1]
    rw [Finset.sum_congr rfl (fun u _ => hsplit u), Finset.sum_add_distrib]
    rw [stratum_sum_eq k v_min (fun y => 3 * p * res4 k (1 - p) (syrDens3 p v_min k) y),
      stratum2_sum_eq k v_min (fun y => 3 * p * (1 - p) * res4 k (1 - p) (syrDens3 p v_min k) y),
      ← Finset.mul_sum, ← Finset.mul_sum, res4_sum k (by linarith) (by linarith), ih]
    have hden : 1 - (1 - p) ^ 2 = p * (2 - p) := by ring
    have hp_ne : p ≠ 0 := ne_of_gt hp0
    have h2p_ne : (2 - p : ℝ) ≠ 0 := by linarith
    rw [hden, pow_succ]
    field_simp
    ring

/-- **Exact Projective Martingale Consistency**: `(1/3) ∑_{s : Fin 3} h_{L+1}(lift3 L x s) = h_L(x)`. -/
private lemma syrDens3_projective {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min : ℕ) :
    ∀ (L : ℕ) (x : ZMod (3 ^ L)),
      (∑ s : Fin 3, syrDens3 p v_min (L + 1) (lift3 L x s)) / 3 = syrDens3 p v_min L x := by
  intro L
  induction L with
  | zero =>
    intro x
    have hx : x = 0 := zmod_three_pow_zero_eq x
    rw [hx]
    have hsum := syrDens3_sum hp0 hp1 v_min 1
    rw [sum_zmod_fibers 0] at hsum
    have h0 : ∑ z : ZMod (3 ^ 0), ∑ s : Fin 3, syrDens3 p v_min 1 (lift3 0 z s) =
        ∑ s : Fin 3, syrDens3 p v_min 1 (lift3 0 0 s) := by
      rw [Fintype.sum_eq_single (0 : ZMod (3 ^ 0)) (fun z hz => absurd (zmod_three_pow_zero_eq z) hz)]
    rw [h0] at hsum
    simp only [syrDens3, pow_one] at hsum ⊢
    linarith
  | succ k ih =>
    intro x
    have hmod_s : ∀ s : Fin 3, (lift3 (k + 1) x s).val % 3 = x.val % 3 := fun s => by
      rw [lift3_val, Nat.add_mod,
        show (s.val * 3 ^ (k + 1)) % 3 = 0 by
          exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (dvd_pow_self 3 (Nat.succ_ne_zero k)) _),
        add_zero, Nat.mod_mod]
    by_cases hx0 : x.val % 3 = 0
    · have hzero : ∀ s : Fin 3, syrDens3 p v_min (k + 2) (lift3 (k + 1) x s) = 0 := fun s =>
        syrDens3_zero_of_mod3 v_min (k + 1) _ (by rw [hmod_s s, hx0])
      rw [Finset.sum_congr rfl (fun s _ => hzero s), Finset.sum_const_zero, zero_div,
        syrDens3_zero_of_mod3 v_min k x hx0]
    · by_cases hx1 : (2 ^ v_min * x.val) % 3 = 1
      · have hval_s : ∀ s : Fin 3, syrDens3 p v_min (k + 2) (lift3 (k + 1) x s) =
            3 * p * res4 (k + 1) (1 - p) (syrDens3 p v_min (k + 1)) (phi3 (k + 1) v_min (lift3 (k + 1) x s)) := fun s => by
          simp only [syrDens3]
          have h0f : ((lift3 (k + 1) x s).val % 3 = 0) ↔ False :=
            iff_false_intro (by rw [hmod_s s]; exact hx0)
          have h1t : ((2 ^ v_min * (lift3 (k + 1) x s).val) % 3 = 1) ↔ True :=
            iff_true_intro (by rw [Nat.mul_mod, hmod_s s, ← Nat.mul_mod]; exact hx1)
          simp only [h0f, h1t, ↓reduceIte]
        rw [Finset.sum_congr rfl (fun s _ => hval_s s), ← Finset.mul_sum,
          sum_fiber_phi3 k v_min x hx1 (res4 (k + 1) (1 - p) (syrDens3 p v_min (k + 1))),
          mul_div_assoc, res4_fiber_avg k (by linarith) (by linarith) _ _ ih]
        simp only [syrDens3]
        have h0f : (x.val % 3 = 0) ↔ False := iff_false_intro hx0
        have h1t : ((2 ^ v_min * x.val) % 3 = 1) ↔ True := iff_true_intro hx1
        simp only [h0f, h1t, ↓reduceIte]
      · have h1' : (2 ^ (v_min + 1) * x.val) % 3 = 1 := by
          have h2v : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := two_pow_mod3 v_min
          have hne0 : (2 ^ v_min * x.val) % 3 ≠ 0 := by
            rw [Nat.mul_mod]; rcases h2v with h | h <;> rw [h] <;> omega
          have h2 : (2 ^ v_min * x.val) % 3 = 2 := by omega
          rw [pow_succ', mul_assoc, Nat.mul_mod, h2]
        have hval_s : ∀ s : Fin 3, syrDens3 p v_min (k + 2) (lift3 (k + 1) x s) =
            3 * p * (1 - p) * res4 (k + 1) (1 - p) (syrDens3 p v_min (k + 1)) (phi3 (k + 1) (v_min + 1) (lift3 (k + 1) x s)) := fun s => by
          simp only [syrDens3]
          have h0f : ((lift3 (k + 1) x s).val % 3 = 0) ↔ False :=
            iff_false_intro (by rw [hmod_s s]; exact hx0)
          have h1f : ((2 ^ v_min * (lift3 (k + 1) x s).val) % 3 = 1) ↔ False :=
            iff_false_intro (by rw [Nat.mul_mod, hmod_s s, ← Nat.mul_mod]; exact hx1)
          simp only [h0f, h1f, ↓reduceIte]
        rw [Finset.sum_congr rfl (fun s _ => hval_s s), ← Finset.mul_sum,
          sum_fiber_phi3 k (v_min + 1) x h1' (res4 (k + 1) (1 - p) (syrDens3 p v_min (k + 1))),
          mul_div_assoc, res4_fiber_avg k (by linarith) (by linarith) _ _ ih]
        simp only [syrDens3]
        have h0f : (x.val % 3 = 0) ↔ False := iff_false_intro hx0
        have h1f : ((2 ^ v_min * x.val) % 3 = 1) ↔ False := iff_false_intro hx1
        simp only [h0f, h1f, ↓reduceIte]

/-- **Exact `mod 3` Scaling Symmetry**: whenever `u ≢ 0 (mod 3)` and `2^{v_min} u ≢ 1 (mod 3)`,
`h_L(u) = (1 - p) * h_L(2 * u)`. -/
private lemma syrDens3_mod3_symmetry (p : ℝ) (v_min L : ℕ) (u : ZMod (3 ^ (L + 1)))
    (hu0 : u.val % 3 ≠ 0) (hu2 : (2 ^ v_min * u.val) % 3 ≠ 1) :
    syrDens3 p v_min (L + 1) u = (1 - p) * syrDens3 p v_min (L + 1) (2 * u) := by
  have h2u_mod : (2 * u).val % 3 = (2 * u.val) % 3 := by
    have hc : (2 * u : ZMod (3 ^ (L + 1))) = ((2 * u.val : ℕ) : ZMod (3 ^ (L + 1))) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast]
    exact Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero L))
  have h2u_ne0 : (2 * u).val % 3 ≠ 0 := by rw [h2u_mod]; omega
  have h2u_eq1 : (2 ^ v_min * (2 * u).val) % 3 = 1 := by
    have h2v : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := two_pow_mod3 v_min
    have hne0 : (2 ^ v_min * u.val) % 3 ≠ 0 := by
      rw [Nat.mul_mod]; rcases h2v with h | h <;> rw [h] <;> omega
    have h2 : (2 ^ v_min * u.val) % 3 = 2 := by omega
    rw [Nat.mul_mod, h2u_mod, ← Nat.mul_mod, ← mul_assoc, mul_comm (2 ^ v_min) 2, mul_assoc,
      Nat.mul_mod, h2]
  simp only [syrDens3]
  have h0f : (u.val % 3 = 0) ↔ False := iff_false_intro hu0
  have h1f : ((2 ^ v_min * u.val) % 3 = 1) ↔ False := iff_false_intro hu2
  have h2f : ((2 * u).val % 3 = 0) ↔ False := iff_false_intro h2u_ne0
  have h2t : ((2 ^ v_min * (2 * u).val) % 3 = 1) ↔ True := iff_true_intro h2u_eq1
  simp only [h0f, h1f, h2f, h2t, ↓reduceIte, phi3_shift_two]
  ring

/-- **Exact `R_L(2 * u) = R_L(u)` Invariance** (`∀ L ≥ 1, u ≢ 0 (mod 3)`). -/
private lemma condRatio3_mul_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (u : ZMod (3 ^ (L + 2))) (hu0 : u.val % 3 ≠ 0) (hu2 : (2 ^ v_min * u.val) % 3 ≠ 1) :
    condRatio3 p v_min (L + 1) (2 * u) = condRatio3 p v_min (L + 1) u := by
  unfold condRatio3
  have hπ0 : (proj3Step (L + 1) u).val % 3 ≠ 0 := by
    rw [proj3Step_mod3 (L + 1) (by omega)]; exact hu0
  have hπ2 : (2 ^ v_min * (proj3Step (L + 1) u).val) % 3 ≠ 1 := by
    rw [Nat.mul_mod, proj3Step_mod3 (L + 1) (by omega), ← Nat.mul_mod]; exact hu2
  have h2u_mod : (2 * u).val % 3 = (2 * u.val) % 3 := by
    have hc : (2 * u : ZMod (3 ^ (L + 2))) = ((2 * u.val : ℕ) : ZMod (3 ^ (L + 2))) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast]
    exact Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero (L + 1)))
  have hπ2u0 : (proj3Step (L + 1) (2 * u)).val % 3 ≠ 0 := by
    rw [proj3Step_mod3 (L + 1) (by omega), h2u_mod]; omega
  have hp_pos : 0 < syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) :=
    syrDens3_pos_of_ne_mod3 hp0 hp1 v_min L _ hπ0
  have hp2_pos : 0 < syrDens3 p v_min (L + 1) (proj3Step (L + 1) (2 * u)) :=
    syrDens3_pos_of_ne_mod3 hp0 hp1 v_min L _ hπ2u0
  have hf1 : (syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) = 0) ↔ False :=
    iff_false_intro (ne_of_gt hp_pos)
  have hf2 : (syrDens3 p v_min (L + 1) (proj3Step (L + 1) (2 * u)) = 0) ↔ False :=
    iff_false_intro (ne_of_gt hp2_pos)
  simp only [hf1, hf2, ↓reduceIte]
  rw [syrDens3_mod3_symmetry p v_min (L + 1) u hu0 hu2]
  have hmap : proj3Step (L + 1) (2 * u) = 2 * proj3Step (L + 1) u := by rw [map_mul, map_ofNat]
  rw [syrDens3_mod3_symmetry p v_min L (proj3Step (L + 1) u) hπ0 hπ2, hmap]
  have hrne : (1 - p : ℝ) ≠ 0 := by linarith
  field_simp

/-- **Universal Physical `L^∞` Box Constraint**: `0 ≤ R_L(u) ≤ 3` and `-1 ≤ g_L(u) ≤ +2`
(with strict `-1 < g_L(u) < +2` for all `L ≥ 1` and `u ≢ 0 (mod 3)`). -/
private lemma condRatio3_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (u : ZMod (3 ^ (L + 1))) :
    0 ≤ condRatio3 p v_min L u ∧ condRatio3 p v_min L u ≤ 3 ∧
    -1 ≤ physWavelet3 p v_min L u ∧ physWavelet3 p v_min L u ≤ 2 := by
  unfold physWavelet3 condRatio3
  by_cases hz : syrDens3 p v_min L (proj3Step L u) = 0
  · simp only [hz, ↓reduceIte]; norm_num
  · have hf : (syrDens3 p v_min L (proj3Step L u) = 0) ↔ False := iff_false_intro hz
    simp only [hf, ↓reduceIte]
    have hden_pos : 0 < syrDens3 p v_min L (proj3Step L u) :=
      lt_of_le_of_ne (syrDens3_nonneg hp0 hp1 v_min L _) (Ne.symm hz)
    have hnum_nn : 0 ≤ syrDens3 p v_min (L + 1) u := syrDens3_nonneg hp0 hp1 v_min (L + 1) u
    set x := proj3Step L u
    set s0 : Fin 3 := ⟨u.val / 3 ^ L, val_div_three_pow_lt L u⟩
    have hu_eq : u = lift3 L x s0 := by
      apply ZMod.val_injective
      rw [lift3_val]
      have hx : x.val = u.val % 3 ^ L := proj3Step_val L u
      rw [hx]; dsimp only [s0]
      have hdm := Nat.div_add_mod u.val (3 ^ L); linarith
    have hsum3 : ∑ s : Fin 3, syrDens3 p v_min (L + 1) (lift3 L x s) = 3 * syrDens3 p v_min L x := by
      have hp := syrDens3_projective hp0 hp1 v_min L x
      linarith
    have hle3 : syrDens3 p v_min (L + 1) u ≤ 3 * syrDens3 p v_min L x := by
      rw [← hsum3, hu_eq]
      exact Finset.single_le_sum (f := fun s : Fin 3 => syrDens3 p v_min (L + 1) (lift3 L x s))
        (fun s _ => syrDens3_nonneg hp0 hp1 v_min (L + 1) _) (Finset.mem_univ s0)
    have hr0 : 0 ≤ syrDens3 p v_min (L + 1) u / syrDens3 p v_min L x :=
      div_nonneg hnum_nn (le_of_lt hden_pos)
    have hr3 : syrDens3 p v_min (L + 1) u / syrDens3 p v_min L x ≤ 3 :=
      (div_le_iff₀ hden_pos).mpr hle3
    exact ⟨hr0, hr3, by linarith, by linarith⟩

private lemma condRatio3_strict_bounds_ge2 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (u : ZMod (3 ^ (L + 2))) (hu0 : u.val % 3 ≠ 0) :
    0 < condRatio3 p v_min (L + 1) u ∧ condRatio3 p v_min (L + 1) u < 3 ∧
    -1 < physWavelet3 p v_min (L + 1) u ∧ physWavelet3 p v_min (L + 1) u < 2 := by
  unfold physWavelet3 condRatio3
  set x := proj3Step (L + 1) u
  have hx0 : x.val % 3 ≠ 0 := by dsimp only [x]; rw [proj3Step_mod3 (L + 1) (by omega)]; exact hu0
  have hden_pos : 0 < syrDens3 p v_min (L + 1) x := syrDens3_pos_of_ne_mod3 hp0 hp1 v_min L x hx0
  have hf : (syrDens3 p v_min (L + 1) x = 0) ↔ False := iff_false_intro (ne_of_gt hden_pos)
  simp only [hf, ↓reduceIte]
  have hnum_pos : 0 < syrDens3 p v_min (L + 2) u := syrDens3_pos_of_ne_mod3 hp0 hp1 v_min (L + 1) u hu0
  set s0 : Fin 3 := ⟨u.val / 3 ^ (L + 1), val_div_three_pow_lt (L + 1) u⟩
  have hu_eq : u = lift3 (L + 1) x s0 := by
    apply ZMod.val_injective
    rw [lift3_val]
    have hx : x.val = u.val % 3 ^ (L + 1) := proj3Step_val (L + 1) u
    rw [hx]; dsimp only [s0]
    have hdm := Nat.div_add_mod u.val (3 ^ (L + 1)); linarith
  have hsum3 : ∑ s : Fin 3, syrDens3 p v_min (L + 2) (lift3 (L + 1) x s) = 3 * syrDens3 p v_min (L + 1) x := by
    have hp := syrDens3_projective hp0 hp1 v_min (L + 1) x; linarith
  have hall_pos : ∀ s : Fin 3, 0 < syrDens3 p v_min (L + 2) (lift3 (L + 1) x s) := fun s => by
    apply syrDens3_pos_of_ne_mod3 hp0 hp1 v_min (L + 1)
    rw [lift3_val, Nat.add_mod,
      show (s.val * 3 ^ (L + 1)) % 3 = 0 by
        exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (dvd_pow_self 3 (Nat.succ_ne_zero L)) _),
      add_zero, Nat.mod_mod]
    exact hx0
  have hlt3 : syrDens3 p v_min (L + 2) u < 3 * syrDens3 p v_min (L + 1) x := by
    rw [← hsum3, hu_eq]
    rw [Fin.sum_univ_three]
    have h0 := hall_pos 0; have h1 := hall_pos 1; have h2 := hall_pos 2
    rcases Fin.eq_zero_or_eq_succ s0 with hs | ⟨s1, hs⟩
    · rw [hs]; linarith
    · rcases Fin.eq_zero_or_eq_succ s1 with hs1 | ⟨s2, hs1⟩
      · rw [hs, hs1]; change syrDens3 p v_min (L + 2) (lift3 (L + 1) x 1) < _; linarith
      · have hs2 : s2 = 0 := Fin.eq_zero s2
        rw [hs, hs1, hs2]; change syrDens3 p v_min (L + 2) (lift3 (L + 1) x 2) < _; linarith
  have hr0 : 0 < syrDens3 p v_min (L + 2) u / syrDens3 p v_min (L + 1) x := div_pos hnum_pos hden_pos
  have hr3 : syrDens3 p v_min (L + 2) u / syrDens3 p v_min (L + 1) x < 3 := (div_lt_iff₀ hden_pos).mpr hlt3
  exact ⟨hr0, hr3, by linarith, by linarith⟩

/-- **Exact Universal `L^∞` Upper Bound**: `∀ L, u, h_L(u) ≤ (3 / (2 - p))^L` (equivalently `μ_L(u) ≤ (1 + r)^{-L}`). -/
private lemma syrDens3_upper_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min : ℕ) :
    ∀ (L : ℕ) (u : ZMod (3 ^ L)), syrDens3 p v_min L u ≤ (3 / (2 - p)) ^ L := by
  intro L
  induction L with
  | zero => intro u; simp [syrDens3]
  | succ k ih =>
    intro u
    have hres : ∀ y : ZMod (3 ^ k), res4 k (1 - p) (syrDens3 p v_min k) y ≤
        (3 / (2 - p)) ^ k / (1 - (1 - p) ^ 2) := fun y =>
      res4_le_const k (by linarith) (by linarith) ih y
    have hstep_eq : 3 * p * ((3 / (2 - p)) ^ k / (1 - (1 - p) ^ 2)) = (3 / (2 - p)) ^ (k + 1) := by
      have hden : 1 - (1 - p) ^ 2 = p * (2 - p) := by ring
      have hp_ne : p ≠ 0 := ne_of_gt hp0
      have h2p_ne : 2 - p ≠ 0 := by linarith
      rw [hden, pow_succ']; field_simp
    simp only [syrDens3]
    have h2p_pos : (0 : ℝ) < 2 - p := by linarith
    split_ifs
    · exact pow_nonneg (div_nonneg (by norm_num) (le_of_lt h2p_pos)) _
    · calc 3 * p * res4 k (1 - p) (syrDens3 p v_min k) (phi3 k v_min u)
          ≤ 3 * p * ((3 / (2 - p)) ^ k / (1 - (1 - p) ^ 2)) :=
            mul_le_mul_of_nonneg_left (hres _) (by positivity)
        _ = (3 / (2 - p)) ^ (k + 1) := hstep_eq
    · calc 3 * p * (1 - p) * res4 k (1 - p) (syrDens3 p v_min k) (phi3 k (v_min + 1) u)
          ≤ 3 * p * 1 * res4 k (1 - p) (syrDens3 p v_min k) (phi3 k (v_min + 1) u) := by
            have hnn := res4_nonneg k (r := 1 - p) (by linarith) (by linarith)
              (syrDens3_nonneg hp0 hp1 v_min k) (phi3 k (v_min + 1) u)
            exact mul_le_mul_of_nonneg_right (by nlinarith : 3 * p * (1 - p) ≤ 3 * p * 1) hnn
        _ = 3 * p * res4 k (1 - p) (syrDens3 p v_min k) (phi3 k (v_min + 1) u) := by ring
        _ ≤ 3 * p * ((3 / (2 - p)) ^ k / (1 - (1 - p) ^ 2)) :=
            mul_le_mul_of_nonneg_left (hres _) (by positivity)
        _ = (3 / (2 - p)) ^ (k + 1) := hstep_eq

/-! ### Exact Minimal-`v` Fixed-Point Algebra (`x_*^{(L)} = (2^{v_min} - 3)^{-1}`) -/

private lemma two_pow_sub_three_isUnit (v_min L : ℕ) :
    IsUnit ((2 : ZMod (3 ^ L)) ^ v_min - 3) := by
  set b : ZMod (3 ^ L) := (inv2_3 L) ^ v_min
  have hab : (2 : ZMod (3 ^ L)) ^ v_min * b = 1 := two_pow_mul_inv2_3_pow L v_min
  refine isUnit_iff_exists_inv.mpr ⟨b * ∑ j ∈ Finset.range L, (3 * b) ^ j, ?_⟩
  have h1 : ((2 : ZMod (3 ^ L)) ^ v_min - 3) * (b * ∑ j ∈ Finset.range L, (3 * b) ^ j) =
      (1 - 3 * b) * ∑ j ∈ Finset.range L, (3 * b) ^ j := by
    have : ((2 : ZMod (3 ^ L)) ^ v_min - 3) * b = 1 - 3 * b := by
      rw [sub_mul, hab]
    rw [← mul_assoc, this]
  rw [h1]
  have hgeom : (1 - 3 * b) * ∑ j ∈ Finset.range L, (3 * b) ^ j = 1 - (3 * b) ^ L := by
    have := mul_geom_sum (3 * b) L
    linear_combination -this
  rw [hgeom, mul_pow]
  have h3 : (3 : ZMod (3 ^ L)) ^ L = 0 := by
    have hc : ((3 ^ L : ℕ) : ZMod (3 ^ L)) = (3 : ZMod (3 ^ L)) ^ L := by push_cast; rfl
    rw [← hc, ZMod.natCast_self]
  rw [h3, zero_mul, sub_zero]

private lemma syrFixedPt_mul_eq (v_min L : ℕ) :
    ((2 : ZMod (3 ^ L)) ^ v_min - 3) * syrFixedPt v_min L = 1 := by
  unfold syrFixedPt
  exact ZMod.mul_inv_of_unit _ (two_pow_sub_three_isUnit v_min L)

private lemma syrFixedPt_eq_lift (v_min L : ℕ) :
    (2 : ZMod (3 ^ (L + 1))) ^ v_min * syrFixedPt v_min (L + 1) =
      3 * syrFixedPt v_min (L + 1) + 1 := by
  have h := syrFixedPt_mul_eq v_min (L + 1)
  linear_combination h

private lemma proj3Step_syrFixedPt (v_min L : ℕ) :
    proj3Step L (syrFixedPt v_min (L + 1)) = syrFixedPt v_min L := by
  have h := congrArg (proj3Step L) (syrFixedPt_mul_eq v_min (L + 1))
  rw [map_mul, map_sub, map_pow, map_ofNat, map_ofNat, map_one] at h
  calc proj3Step L (syrFixedPt v_min (L + 1))
      = syrFixedPt v_min L * (((2 : ZMod (3 ^ L)) ^ v_min - 3) * proj3Step L (syrFixedPt v_min (L + 1))) := by
        rw [← mul_assoc, mul_comm (syrFixedPt v_min L), syrFixedPt_mul_eq, one_mul]
    _ = syrFixedPt v_min L := by rw [h, mul_one]

private lemma syrFixedPt_mod3 (v_min L : ℕ) :
    (syrFixedPt v_min (L + 1)).val % 3 ≠ 0 ∧
    (2 ^ v_min * (syrFixedPt v_min (L + 1)).val) % 3 = 1 := by
  have h := syrFixedPt_eq_lift v_min L
  have hm : (2 ^ v_min * (syrFixedPt v_min (L + 1)).val) % 3 = 1 := by
    rw [← two_pow_val_mod3, h]
    have hc : (3 * syrFixedPt v_min (L + 1) + 1 : ZMod (3 ^ (L + 1))) =
        ((3 * (syrFixedPt v_min (L + 1)).val + 1 : ℕ) : ZMod (3 ^ (L + 1))) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero L))]
    omega
  refine ⟨?_, hm⟩
  intro h0
  rw [Nat.mul_mod, h0, mul_zero] at hm
  omega

private lemma phi3_syrFixedPt (v_min L : ℕ) :
    phi3 L v_min (syrFixedPt v_min (L + 1)) = syrFixedPt v_min L := by
  apply qLift3_injective L
  rw [qLift3_phi3 L v_min _ (syrFixedPt_mod3 v_min L).2, syrFixedPt_eq_lift]
  unfold qLift3
  rw [← proj3Step_syrFixedPt v_min L, proj3Step_val]
  set v := (syrFixedPt v_min (L + 1)).val
  set q := v / 3 ^ L
  set rem := v % 3 ^ L
  have hdm : v = 3 ^ L * q + rem := (Nat.div_add_mod v (3 ^ L)).symm
  have hnat : 3 * v + 1 = 3 ^ (L + 1) * q + (3 * rem + 1) := by
    have hp : 3 ^ (L + 1) = 3 * 3 ^ L := pow_succ' 3 L
    calc 3 * v + 1 = 3 * (3 ^ L * q + rem) + 1 := by rw [hdm]
      _ = 3 * 3 ^ L * q + (3 * rem + 1) := by ring
      _ = 3 ^ (L + 1) * q + (3 * rem + 1) := by rw [← hp]
  have hc : (3 : ZMod (3 ^ (L + 1))) * syrFixedPt v_min (L + 1) + 1 = ((3 * v + 1 : ℕ) : ZMod (3 ^ (L + 1))) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, v, ZMod.natCast_zmod_val]
  have hz : ((3 ^ (L + 1) : ℕ) : ZMod (3 ^ (L + 1))) = 0 := ZMod.natCast_self (3 ^ (L + 1))
  rw [hc, hnat, Nat.cast_add, Nat.cast_mul, hz, zero_mul, zero_add]

/-- **Exact Minimal-`v` Fixed-Point Density & Ratio Lower Bounds**:
`∀ L, h_{L+1}(x_*) ≥ 3 p * h_L(x_*)`, `h_L(x_*) ≥ (3 p)^L`, and `3 p ≤ R_L(x_*) ≤ 3`. -/
private lemma syrDens3_syrFixedPt_step {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    3 * p * syrDens3 p v_min L (syrFixedPt v_min L) ≤
      syrDens3 p v_min (L + 1) (syrFixedPt v_min (L + 1)) := by
  have hmod := syrFixedPt_mod3 v_min L
  simp only [syrDens3]
  have h0f : ((syrFixedPt v_min (L + 1)).val % 3 = 0) ↔ False := iff_false_intro hmod.1
  have h1t : ((2 ^ v_min * (syrFixedPt v_min (L + 1)).val) % 3 = 1) ↔ True := iff_true_intro hmod.2
  simp only [h0f, h1t, ↓reduceIte, phi3_syrFixedPt]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold res4
  have hden_pos : 0 < 1 - (1 - p) ^ (2 * 3 ^ L) :=
    one_sub_pow_pos (by linarith) (by linarith) (by have := Nat.pow_pos (a := 3) (n := L) (by decide); omega)
  have hden_le1 : 1 - (1 - p) ^ (2 * 3 ^ L) ≤ 1 := by
    have : 0 ≤ (1 - p) ^ (2 * 3 ^ L) := pow_nonneg (by linarith) _
    linarith
  have hinv_ge1 : 1 ≤ (1 - (1 - p) ^ (2 * 3 ^ L))⁻¹ := (one_le_inv₀ hden_pos).mpr hden_le1
  have h0_le : syrDens3 p v_min L (syrFixedPt v_min L) ≤
      ∑ t : Fin (3 ^ L), (1 - p) ^ (2 * t.val) * syrDens3 p v_min L (aff4Iter L t.val (syrFixedPt v_min L)) := by
    have ht0 : syrDens3 p v_min L (syrFixedPt v_min L) =
        (1 - p) ^ (2 * (⟨0, Nat.pow_pos (by decide)⟩ : Fin (3 ^ L)).val) *
          syrDens3 p v_min L (aff4Iter L (⟨0, Nat.pow_pos (by decide)⟩ : Fin (3 ^ L)).val (syrFixedPt v_min L)) := by
      simp [aff4Iter]
    rw [ht0]
    exact Finset.single_le_sum
      (f := fun t : Fin (3 ^ L) => (1 - p) ^ (2 * t.val) * syrDens3 p v_min L (aff4Iter L t.val (syrFixedPt v_min L)))
      (fun t _ => mul_nonneg (pow_nonneg (by linarith) _) (syrDens3_nonneg hp0 hp1 v_min L _))
      (Finset.mem_univ _)
  calc syrDens3 p v_min L (syrFixedPt v_min L)
      = 1 * syrDens3 p v_min L (syrFixedPt v_min L) := (one_mul _).symm
    _ ≤ (1 - (1 - p) ^ (2 * 3 ^ L))⁻¹ *
          ∑ t : Fin (3 ^ L), (1 - p) ^ (2 * t.val) * syrDens3 p v_min L (aff4Iter L t.val (syrFixedPt v_min L)) :=
        mul_le_mul hinv_ge1 h0_le (syrDens3_nonneg hp0 hp1 v_min L _) (inv_nonneg.mpr (le_of_lt hden_pos))

private lemma syrDens3_syrFixedPt_lower {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min : ℕ) :
    ∀ L : ℕ, (3 * p) ^ L ≤ syrDens3 p v_min L (syrFixedPt v_min L) := by
  intro L
  induction L with
  | zero => simp [syrDens3]
  | succ k ih =>
    calc (3 * p) ^ (k + 1) = (3 * p) * (3 * p) ^ k := pow_succ' _ k
      _ ≤ (3 * p) * syrDens3 p v_min k (syrFixedPt v_min k) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ syrDens3 p v_min (k + 1) (syrFixedPt v_min (k + 1)) := syrDens3_syrFixedPt_step hp0 hp1 v_min k

private lemma condRatio3_syrFixedPt_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    3 * p ≤ condRatio3 p v_min L (syrFixedPt v_min (L + 1)) := by
  unfold condRatio3
  rw [proj3Step_syrFixedPt]
  have hpos : 0 < syrDens3 p v_min L (syrFixedPt v_min L) :=
    lt_of_lt_of_le (pow_pos (by positivity) L) (syrDens3_syrFixedPt_lower hp0 hp1 v_min L)
  have hf : (syrDens3 p v_min L (syrFixedPt v_min L) = 0) ↔ False := iff_false_intro (ne_of_gt hpos)
  simp only [hf, ↓reduceIte]
  exact (le_div_iff₀ hpos).mpr (syrDens3_syrFixedPt_step hp0 hp1 v_min L)


/-!
## Section 1 (`[MW3A]`): Pure-Algebra `f`-Divergence Sandwich `H²_cond ≤ δ_L ≤ χ²_cond`, `r : 1` Stratum Law, & Stage-647 Summability Reduction
-/

/-- Scale-`L` Shannon entropy `H(μ_L) = -∑ μ_L(u) log(μ_L(u))` (`0 * log 0 = 0`). -/
noncomputable def shannonEnt3 (p : ℝ) (v_min L : ℕ) : ℝ :=
  - ∑ u : ZMod (3 ^ L), syrProb3 p v_min L u * Real.log (syrProb3 p v_min L u)

/-- Exact conditional fiber KL deficit `δ_L = log 3 - (H(μ_L) - H(μ_{L-1}))` (at index `L + 1`). -/
noncomputable def deltaL3 (p : ℝ) (v_min L : ℕ) : ℝ :=
  Real.log 3 - (shannonEnt3 p v_min (L + 1) - shannonEnt3 p v_min L)

/-- General conditional `f`-divergence `D_f(L + 1) = (1/3^{L+1}) ∑ u, h_L(π u) * f(R_{L+1}(u))`. -/
noncomputable def condFDiv3 (f : ℝ → ℝ) (p : ℝ) (v_min L : ℕ) : ℝ :=
  (1 / (3 ^ (L + 1) : ℝ)) * ∑ u : ZMod (3 ^ (L + 1)),
    syrDens3 p v_min L (proj3Step L u) * f (condRatio3 p v_min L u)

/-- Pure-algebra conditional chi-square divergence `χ²_cond(L + 1) = E[(R_{L+1} - 1)^2]` (ZERO logs!). -/
noncomputable def chiSqCond3 (p : ℝ) (v_min L : ℕ) : ℝ :=
  condFDiv3 (fun x => (x - 1) ^ 2) p v_min L

/-- Conditional squared Hellinger divergence `H²_cond(L + 1) = E[(√R_{L+1} - 1)^2]`. -/
noncomputable def hellSqCond3 (p : ℝ) (v_min L : ℕ) : ℝ :=
  condFDiv3 (fun x => (Real.sqrt x - 1) ^ 2) p v_min L

/-- Stratum `1` (`2^{v_min} u ≡ 1 (mod 3)`) share of `condFDiv3 f`. -/
noncomputable def condFDiv3Stratum1 (f : ℝ → ℝ) (p : ℝ) (v_min L : ℕ) : ℝ :=
  (1 / (3 ^ (L + 1) : ℝ)) * ∑ u : ZMod (3 ^ (L + 1)),
    if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 = 1 then
      syrDens3 p v_min L (proj3Step L u) * f (condRatio3 p v_min L u)
    else 0

/-- Stratum `2` (`2^{v_min} u ≡ 2 (mod 3)`) share of `condFDiv3 f`. -/
noncomputable def condFDiv3Stratum2 (f : ℝ → ℝ) (p : ℝ) (v_min L : ℕ) : ℝ :=
  (1 / (3 ^ (L + 1) : ℝ)) * ∑ u : ZMod (3 ^ (L + 1)),
    if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1 then
      syrDens3 p v_min L (proj3Step L u) * f (condRatio3 p v_min L u)
    else 0

/-- **3-Line Pure-Algebra KL–Chi-Square Upper Bound** (ZERO derivatives!):
`∀ x ≥ 0, x * log x - (x - 1) ≤ (x - 1)^2`. -/
private lemma mul_log_sub_le_sq {x : ℝ} (hx : 0 ≤ x) :
    x * Real.log x - (x - 1) ≤ (x - 1) ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hpos
    have hmul : x * Real.log x ≤ x * (x - 1) := mul_le_mul_of_nonneg_left hlog hx
    nlinarith

/-- **4-Line Elementary Hellinger–KL Lower Bound** (ZERO derivatives!):
`∀ x ≥ 0, (√x - 1)^2 ≤ x * log x - (x - 1)`. -/
private lemma hell_sq_le_mul_log_sub {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x - 1) ^ 2 ≤ x * Real.log x - (x - 1) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · set y := Real.sqrt x
    have hy : 0 < y := Real.sqrt_pos.mpr hpos
    have hy2 : y ^ 2 = x := Real.sq_sqrt hx
    have hlog_inv : Real.log y⁻¹ ≤ y⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
    rw [Real.log_inv] at hlog_inv
    have h1 : 1 - y⁻¹ ≤ Real.log y := by linarith
    have h2 : 2 * y ^ 2 * (1 - y⁻¹) ≤ 2 * y ^ 2 * Real.log y :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 2 * y ^ 2 * (1 - y⁻¹) = 2 * y ^ 2 - 2 * y := by field_simp
    have hlogx : Real.log x = 2 * Real.log y := by
      rw [← hy2, Real.log_pow]; push_cast; ring
    rw [hlogx, ← hy2]
    nlinarith

private lemma sum_condRatio3_weight {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    ∑ u : ZMod (3 ^ (L + 1)),
      syrDens3 p v_min L (proj3Step L u) * (condRatio3 p v_min L u - 1) = 0 := by
  rw [sum_zmod_fibers L]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  have hstep : ∀ s : Fin 3,
      syrDens3 p v_min L (proj3Step L (lift3 L x s)) * (condRatio3 p v_min L (lift3 L x s) - 1) =
        syrDens3 p v_min (L + 1) (lift3 L x s) - syrDens3 p v_min L x := fun s => by
    rw [proj3Step_lift3]
    unfold condRatio3
    rw [proj3Step_lift3]
    by_cases hx : syrDens3 p v_min L x = 0
    · have hsum0 : ∑ t : Fin 3, syrDens3 p v_min (L + 1) (lift3 L x t) = 0 := by
        have := syrDens3_projective hp0 hp1 v_min L x; linarith
      have hs0 : syrDens3 p v_min (L + 1) (lift3 L x s) = 0 := by
        have hle := Finset.single_le_sum (f := fun t : Fin 3 => syrDens3 p v_min (L + 1) (lift3 L x t))
          (fun t _ => syrDens3_nonneg hp0 hp1 v_min (L + 1) _) (Finset.mem_univ s)
        have hge := syrDens3_nonneg hp0 hp1 v_min (L + 1) (lift3 L x s)
        linarith
      simp only [hx, hs0, zero_mul, sub_self]
    · have hf : (syrDens3 p v_min L x = 0) ↔ False := iff_false_intro hx
      simp only [hf, ↓reduceIte]
      field_simp
  rw [Finset.sum_congr rfl (fun s _ => hstep s), Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have hp := syrDens3_projective hp0 hp1 v_min L x
  linarith

/-- **Exact `f`-Divergence Representation of `δ_L`**:
`deltaL3 p v_min L = condFDiv3 (fun x => x * log x - (x - 1)) p v_min L`. -/
private lemma deltaL3_eq_condFDiv3 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    deltaL3 p v_min L = condFDiv3 (fun x => x * Real.log x - (x - 1)) p v_min L := by
  -- First show condFDiv3 (x log x - (x - 1)) = condFDiv3 (x log x)
  have hlin : condFDiv3 (fun x => x * Real.log x - (x - 1)) p v_min L =
      condFDiv3 (fun x => x * Real.log x) p v_min L := by
    unfold condFDiv3
    congr 1
    have hsub : ∀ u : ZMod (3 ^ (L + 1)),
        syrDens3 p v_min L (proj3Step L u) *
          (condRatio3 p v_min L u * Real.log (condRatio3 p v_min L u) - (condRatio3 p v_min L u - 1)) =
        syrDens3 p v_min L (proj3Step L u) *
          (condRatio3 p v_min L u * Real.log (condRatio3 p v_min L u)) -
        syrDens3 p v_min L (proj3Step L u) * (condRatio3 p v_min L u - 1) := fun _ => by ring
    rw [Finset.sum_congr rfl (fun u _ => hsub u), Finset.sum_sub_distrib, sum_condRatio3_weight hp0 hp1, sub_zero]
  rw [hlin]
  unfold deltaL3 shannonEnt3 condFDiv3 syrProb3
  have h3pos : (0 : ℝ) < 3 ^ L := by positivity
  have h3p1 : (3 ^ (L + 1) : ℝ) = 3 * (3 ^ L : ℝ) := by rw [pow_succ']
  have hprob_sum : ∑ u : ZMod (3 ^ (L + 1)), syrDens3 p v_min (L + 1) u / (3 ^ (L + 1) : ℝ) = 1 := by
    rw [← Finset.sum_div, syrDens3_sum hp0 hp1, div_self (by positivity)]
  -- Expand log (h_{L+1} / 3^{L+1}) = log R_{L+1} + log (h_L / 3^L) - log 3 on support
  have hterm : ∀ u : ZMod (3 ^ (L + 1)),
      syrDens3 p v_min (L + 1) u / (3 ^ (L + 1) : ℝ) *
        Real.log (syrDens3 p v_min (L + 1) u / (3 ^ (L + 1) : ℝ)) =
      (1 / (3 ^ (L + 1) : ℝ)) * (syrDens3 p v_min L (proj3Step L u) *
        (condRatio3 p v_min L u * Real.log (condRatio3 p v_min L u))) +
      (syrDens3 p v_min (L + 1) u / (3 ^ (L + 1) : ℝ)) *
        Real.log (syrDens3 p v_min L (proj3Step L u) / (3 ^ L : ℝ)) -
      (syrDens3 p v_min (L + 1) u / (3 ^ (L + 1) : ℝ)) * Real.log 3 := fun u => by
    by_cases hu : syrDens3 p v_min (L + 1) u = 0
    · unfold condRatio3
      by_cases hx : syrDens3 p v_min L (proj3Step L u) = 0
      · simp [hu, hx]
      · simp [hu, hx]
    · have hu_pos : 0 < syrDens3 p v_min (L + 1) u :=
        lt_of_le_of_ne (syrDens3_nonneg hp0 hp1 v_min (L + 1) u) (Ne.symm hu)
      have hx_pos : 0 < syrDens3 p v_min L (proj3Step L u) := by
        have hx_nn := syrDens3_nonneg hp0 hp1 v_min L (proj3Step L u)
        refine lt_of_le_of_ne hx_nn (fun hx0 => ?_)
        set x := proj3Step L u
        set s0 : Fin 3 := ⟨u.val / 3 ^ L, val_div_three_pow_lt L u⟩
        have hu_eq : u = lift3 L x s0 := by
          apply ZMod.val_injective; rw [lift3_val, proj3Step_val]
          dsimp only [s0]; have hdm := Nat.div_add_mod u.val (3 ^ L); linarith
        have hsum0 : ∑ s : Fin 3, syrDens3 p v_min (L + 1) (lift3 L x s) = 0 := by
          have := syrDens3_projective hp0 hp1 v_min L x; linarith
        have hle := Finset.single_le_sum (f := fun s : Fin 3 => syrDens3 p v_min (L + 1) (lift3 L x s))
          (fun s _ => syrDens3_nonneg hp0 hp1 v_min (L + 1) _) (Finset.mem_univ s0)
        rw [← hu_eq] at hle; linarith
      have hR : condRatio3 p v_min L u = syrDens3 p v_min (L + 1) u / syrDens3 p v_min L (proj3Step L u) := by
        unfold condRatio3
        have hf : (syrDens3 p v_min L (proj3Step L u) = 0) ↔ False := iff_false_intro (ne_of_gt hx_pos)
        simp only [hf, ↓reduceIte]
      have hR_pos : 0 < condRatio3 p v_min L u := by rw [hR]; exact div_pos hu_pos hx_pos
      have hprod : syrDens3 p v_min (L + 1) u / (3 ^ (L + 1) : ℝ) =
          condRatio3 p v_min L u * (syrDens3 p v_min L (proj3Step L u) / (3 ^ L : ℝ)) / 3 := by
        rw [hR, h3p1]; field_simp
      rw [hprod, Real.log_div (by positivity) (by norm_num),
        Real.log_mul (ne_of_gt hR_pos) (by positivity)]
      rw [← hprod, hR]
      field_simp
  have hsum_proj : ∑ u : ZMod (3 ^ (L + 1)),
      (syrDens3 p v_min (L + 1) u / (3 ^ (L + 1) : ℝ)) *
        Real.log (syrDens3 p v_min L (proj3Step L u) / (3 ^ L : ℝ)) =
      ∑ x : ZMod (3 ^ L),
        (syrDens3 p v_min L x / (3 ^ L : ℝ)) * Real.log (syrDens3 p v_min L x / (3 ^ L : ℝ)) := by
    rw [sum_zmod_fibers L]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hpull : ∑ s : Fin 3,
        (syrDens3 p v_min (L + 1) (lift3 L x s) / (3 ^ (L + 1) : ℝ)) *
          Real.log (syrDens3 p v_min L (proj3Step L (lift3 L x s)) / (3 ^ L : ℝ)) =
        ((∑ s : Fin 3, syrDens3 p v_min (L + 1) (lift3 L x s)) / (3 ^ (L + 1) : ℝ)) *
          Real.log (syrDens3 p v_min L x / (3 ^ L : ℝ)) := by
      simp only [proj3Step_lift3, ← Finset.sum_mul, ← Finset.sum_div]
    rw [hpull, h3p1]
    have hproj := syrDens3_projective hp0 hp1 v_min L x
    have hdiv : (∑ s : Fin 3, syrDens3 p v_min (L + 1) (lift3 L x s)) / (3 * (3 ^ L : ℝ)) =
        syrDens3 p v_min L x / (3 ^ L : ℝ) := by
      rw [← hproj]; ring
    rw [hdiv]
  rw [Finset.sum_congr rfl (fun u _ => hterm u), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hprob_sum, one_mul, hsum_proj]
  ring

private lemma chiSqCond3_eq_ratio_sum_sub_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    chiSqCond3 p v_min L =
      (1 / (3 ^ (L + 1) : ℝ)) *
        (∑ u : ZMod (3 ^ (L + 1)),
          if syrDens3 p v_min L (proj3Step L u) = 0 then 0
          else (syrDens3 p v_min (L + 1) u) ^ 2 / syrDens3 p v_min L (proj3Step L u)) - 1 := by
  unfold chiSqCond3 condFDiv3
  have hsum_h : ∑ u : ZMod (3 ^ (L + 1)), syrDens3 p v_min L (proj3Step L u) = (3 ^ (L + 1) : ℝ) := by
    rw [sum_zmod_fibers L]
    simp only [proj3Step_lift3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, ← Finset.mul_sum, syrDens3_sum hp0 hp1, pow_succ']
  have hexp : ∀ u : ZMod (3 ^ (L + 1)),
      syrDens3 p v_min L (proj3Step L u) * (condRatio3 p v_min L u - 1) ^ 2 =
        (if syrDens3 p v_min L (proj3Step L u) = 0 then 0
         else (syrDens3 p v_min (L + 1) u) ^ 2 / syrDens3 p v_min L (proj3Step L u)) -
        2 * (syrDens3 p v_min L (proj3Step L u) * (condRatio3 p v_min L u - 1)) -
        syrDens3 p v_min L (proj3Step L u) := fun u => by
    unfold condRatio3
    by_cases hx : syrDens3 p v_min L (proj3Step L u) = 0
    · simp [hx]
    · have hf : (syrDens3 p v_min L (proj3Step L u) = 0) ↔ False := iff_false_intro hx
      simp only [hf, ↓reduceIte]
      field_simp; ring
  rw [Finset.sum_congr rfl (fun u _ => hexp u), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_condRatio3_weight hp0 hp1, hsum_h]
  have h3ne : (3 ^ (L + 1) : ℝ) ≠ 0 := by positivity
  field_simp; ring

private lemma hellSqCond3_eq_two_one_sub_sqrt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    hellSqCond3 p v_min L =
      2 * (1 - (1 / (3 ^ (L + 1) : ℝ)) *
        ∑ u : ZMod (3 ^ (L + 1)),
          Real.sqrt (syrDens3 p v_min (L + 1) u * syrDens3 p v_min L (proj3Step L u))) := by
  unfold hellSqCond3 condFDiv3
  have hsum_h : ∑ u : ZMod (3 ^ (L + 1)), syrDens3 p v_min L (proj3Step L u) = (3 ^ (L + 1) : ℝ) := by
    rw [sum_zmod_fibers L]
    simp only [proj3Step_lift3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, ← Finset.mul_sum, syrDens3_sum hp0 hp1, pow_succ']
  have hexp : ∀ u : ZMod (3 ^ (L + 1)),
      syrDens3 p v_min L (proj3Step L u) * (Real.sqrt (condRatio3 p v_min L u) - 1) ^ 2 =
        syrDens3 p v_min L (proj3Step L u) * (condRatio3 p v_min L u - 1) +
        2 * syrDens3 p v_min L (proj3Step L u) -
        2 * Real.sqrt (syrDens3 p v_min (L + 1) u * syrDens3 p v_min L (proj3Step L u)) := fun u => by
    have hR0 : 0 ≤ condRatio3 p v_min L u := (condRatio3_bounds hp0 hp1 v_min L u).1
    have hsq : (Real.sqrt (condRatio3 p v_min L u) - 1) ^ 2 =
        condRatio3 p v_min L u - 2 * Real.sqrt (condRatio3 p v_min L u) + 1 := by
      have := Real.sq_sqrt hR0; nlinarith
    rw [hsq]
    have hmul_sqrt : syrDens3 p v_min L (proj3Step L u) * Real.sqrt (condRatio3 p v_min L u) =
        Real.sqrt (syrDens3 p v_min (L + 1) u * syrDens3 p v_min L (proj3Step L u)) := by
      unfold condRatio3
      by_cases hx : syrDens3 p v_min L (proj3Step L u) = 0
      · simp [hx]
      · have hf : (syrDens3 p v_min L (proj3Step L u) = 0) ↔ False := iff_false_intro hx
        simp only [hf, ↓reduceIte]
        have hx_pos : 0 < syrDens3 p v_min L (proj3Step L u) :=
          lt_of_le_of_ne (syrDens3_nonneg hp0 hp1 v_min L _) (Ne.symm hx)
        have hu_nn : 0 ≤ syrDens3 p v_min (L + 1) u := syrDens3_nonneg hp0 hp1 v_min (L + 1) u
        rw [Real.sqrt_div hu_nn, Real.sqrt_mul hu_nn]
        have hsqx : Real.sqrt (syrDens3 p v_min L (proj3Step L u)) *
            Real.sqrt (syrDens3 p v_min L (proj3Step L u)) = syrDens3 p v_min L (proj3Step L u) :=
          Real.mul_self_sqrt (le_of_lt hx_pos)
        have hsr_ne : Real.sqrt (syrDens3 p v_min L (proj3Step L u)) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr hx_pos)
        calc syrDens3 p v_min L (proj3Step L u) *
              (Real.sqrt (syrDens3 p v_min (L + 1) u) / Real.sqrt (syrDens3 p v_min L (proj3Step L u)))
            = (Real.sqrt (syrDens3 p v_min L (proj3Step L u)) *
                Real.sqrt (syrDens3 p v_min L (proj3Step L u))) *
              (Real.sqrt (syrDens3 p v_min (L + 1) u) / Real.sqrt (syrDens3 p v_min L (proj3Step L u))) := by
                rw [hsqx]
          _ = Real.sqrt (syrDens3 p v_min (L + 1) u) * Real.sqrt (syrDens3 p v_min L (proj3Step L u)) := by
                field_simp
    calc syrDens3 p v_min L (proj3Step L u) *
            (condRatio3 p v_min L u - 2 * Real.sqrt (condRatio3 p v_min L u) + 1)
        = syrDens3 p v_min L (proj3Step L u) * (condRatio3 p v_min L u - 1) +
            2 * syrDens3 p v_min L (proj3Step L u) -
            2 * (syrDens3 p v_min L (proj3Step L u) * Real.sqrt (condRatio3 p v_min L u)) := by ring
      _ = _ := by rw [hmul_sqrt]
  rw [Finset.sum_congr rfl (fun u _ => hexp u), Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_condRatio3_weight hp0 hp1, zero_add, ← Finset.mul_sum, ← Finset.mul_sum, hsum_h]
  have h3ne : (3 ^ (L + 1) : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Exact `r : 1` Stratum Law for EVERY Conditional `f`-Divergence** (`∀ L ≥ 1, p ∈ (0, 1), v_min, f`):
`stratum2 = (1 - p) * stratum1`, `D_f = stratum1 + stratum2 = (2 - p) * stratum1`,
`stratum1 = (1 / (2 - p)) * D_f`, and `stratum2 = ((1 - p) / (2 - p)) * D_f`! -/
private lemma condFDiv3_stratum_law (f : ℝ → ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    condFDiv3Stratum2 f p v_min (L + 1) = (1 - p) * condFDiv3Stratum1 f p v_min (L + 1) ∧
    condFDiv3 f p v_min (L + 1) =
      condFDiv3Stratum1 f p v_min (L + 1) + condFDiv3Stratum2 f p v_min (L + 1) ∧
    condFDiv3Stratum1 f p v_min (L + 1) = (1 / (2 - p)) * condFDiv3 f p v_min (L + 1) ∧
    condFDiv3Stratum2 f p v_min (L + 1) = ((1 - p) / (2 - p)) * condFDiv3 f p v_min (L + 1) := by
  -- Bijection u ↦ 2 * u on ZMod (3^(L + 2)) maps stratum2 to stratum1
  have hbij2 : Function.Bijective (fun u : ZMod (3 ^ (L + 2)) => (2 : ZMod (3 ^ (L + 2))) * u) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun u => inv2_3 (L + 2) * u,
       fun u => by dsimp only; rw [← mul_assoc, inv2_3_mul_two, one_mul],
       fun u => by dsimp only; rw [← mul_assoc, two_mul_inv2_3, one_mul]⟩
  have h2u_mod : ∀ u : ZMod (3 ^ (L + 2)), (2 * u).val % 3 = (2 * u.val) % 3 := fun u => by
    have hc : (2 * u : ZMod (3 ^ (L + 2))) = ((2 * u.val : ℕ) : ZMod (3 ^ (L + 2))) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast]
    exact Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero (L + 1)))
  have h2v : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := two_pow_mod3 v_min
  have hiff : ∀ u : ZMod (3 ^ (L + 2)),
      (u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1) ↔
      ((2 * u).val % 3 ≠ 0 ∧ (2 ^ v_min * (2 * u).val) % 3 = 1) := fun u => by
    have hmul : (2 ^ v_min * (2 * u).val) % 3 = (2 * ((2 ^ v_min * u.val) % 3)) % 3 := by
      rw [Nat.mul_mod, h2u_mod u, ← Nat.mul_mod, ← mul_assoc, mul_comm (2 ^ v_min) 2, mul_assoc,
        Nat.mul_mod]
    rw [h2u_mod u, hmul]
    constructor
    · rintro ⟨hu0, hne1⟩
      refine ⟨by omega, ?_⟩
      have hne0 : (2 ^ v_min * u.val) % 3 ≠ 0 := by
        rw [Nat.mul_mod]; rcases h2v with h | h <;> rw [h] <;> omega
      have h2 : (2 ^ v_min * u.val) % 3 = 2 := by omega
      rw [h2]
    · rintro ⟨h20, h1⟩
      refine ⟨by omega, ?_⟩
      intro heq
      rw [heq] at h1; omega
  have hratio : condFDiv3Stratum2 f p v_min (L + 1) = (1 - p) * condFDiv3Stratum1 f p v_min (L + 1) := by
    unfold condFDiv3Stratum2 condFDiv3Stratum1
    conv_rhs => rw [← mul_assoc, mul_comm (1 - p), mul_assoc, Finset.mul_sum]
    congr 1
    let g1 : ZMod (3 ^ (L + 2)) → ℝ := fun u =>
      (1 - p) * if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 = 1 then
        syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) * f (condRatio3 p v_min (L + 1) u) else 0
    have hbij_sum : ∑ u : ZMod (3 ^ (L + 2)), g1 (2 * u) = ∑ u : ZMod (3 ^ (L + 2)), g1 u :=
      Fintype.sum_bijective (fun u : ZMod (3 ^ (L + 2)) => (2 : ZMod (3 ^ (L + 2))) * u) hbij2 _ _ (fun _ => rfl)
    change _ = ∑ u : ZMod (3 ^ (L + 2)), g1 u
    rw [← hbij_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    dsimp only [g1]
    by_cases hcond : u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1
    · have hcond2 := (hiff u).mp hcond
      have ht1 : (u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1) ↔ True := iff_true_intro hcond
      have ht2 : ((2 * u).val % 3 ≠ 0 ∧ (2 ^ v_min * (2 * u).val) % 3 = 1) ↔ True := iff_true_intro hcond2
      simp only [ht1, ht2, ↓reduceIte]
      have hπ0 : (proj3Step (L + 1) u).val % 3 ≠ 0 := by
        rw [proj3Step_mod3 (L + 1) (by omega)]; exact hcond.1
      have hπ2 : (2 ^ v_min * (proj3Step (L + 1) u).val) % 3 ≠ 1 := by
        rw [Nat.mul_mod, proj3Step_mod3 (L + 1) (by omega), ← Nat.mul_mod]; exact hcond.2
      rw [syrDens3_mod3_symmetry p v_min L (proj3Step (L + 1) u) hπ0 hπ2,
        ← condRatio3_mul_two hp0 hp1 v_min L u hcond.1 hcond.2,
        show proj3Step (L + 1) (2 * u) = 2 * proj3Step (L + 1) u by rw [map_mul, map_ofNat]]
      ring
    · have hcond2 : ¬ ((2 * u).val % 3 ≠ 0 ∧ (2 ^ v_min * (2 * u).val) % 3 = 1) :=
        fun h => hcond ((hiff u).mpr h)
      have hf1 : (u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1) ↔ False := iff_false_intro hcond
      have hf2 : ((2 * u).val % 3 ≠ 0 ∧ (2 ^ v_min * (2 * u).val) % 3 = 1) ↔ False := iff_false_intro hcond2
      simp only [hf1, hf2, ↓reduceIte, mul_zero]
  have hsum_eq : condFDiv3 f p v_min (L + 1) =
      condFDiv3Stratum1 f p v_min (L + 1) + condFDiv3Stratum2 f p v_min (L + 1) := by
    unfold condFDiv3 condFDiv3Stratum1 condFDiv3Stratum2
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases hu0 : u.val % 3 = 0
    · have hπ0 : (proj3Step (L + 1) u).val % 3 = 0 := by
        rw [proj3Step_mod3 (L + 1) (by omega)]; exact hu0
      have hd0 : syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) = 0 :=
        syrDens3_zero_of_mod3 v_min L _ hπ0
      simp [hu0, hd0]
    · by_cases hu1 : (2 ^ v_min * u.val) % 3 = 1
      · simp [hu0, hu1]
      · simp [hu0, hu1]
  have h2p_ne : (2 - p : ℝ) ≠ 0 := by linarith
  have h1 : condFDiv3Stratum1 f p v_min (L + 1) = (1 / (2 - p)) * condFDiv3 f p v_min (L + 1) := by
    rw [hsum_eq, hratio]; field_simp; ring
  have h2 : condFDiv3Stratum2 f p v_min (L + 1) = ((1 - p) / (2 - p)) * condFDiv3 f p v_min (L + 1) := by
    rw [hratio, h1]; field_simp
  exact ⟨hratio, hsum_eq, h1, h2⟩

private lemma sum_zmod3_pow1 (F : ZMod (3 ^ 1) → ℝ) :
    ∑ u : ZMod (3 ^ 1), F u = F 0 + F 1 + F 2 := by
  have hu : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- **Exact `L = 1` Closed-Form Evaluation** (`∀ p ∈ (0, 1), v_min`):
`χ²_cond(1) = 2 (1 - r + r^2) / (1 + r)^2` (`= 2 / 3` at `p = 1 / 2`) and
`δ_1 = log 3 - log (1 + r) + (r / (1 + r)) log r` (`= (2 / 3) log 2` at `p = 1 / 2`). -/
private lemma level1_exact_values {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min : ℕ) :
    let r := 1 - p
    chiSqCond3 p v_min 0 = 2 * (1 - r + r ^ 2) / (1 + r) ^ 2 ∧
    deltaL3 p v_min 0 = Real.log 3 - Real.log (1 + r) + (r / (1 + r)) * Real.log r := by
  intro r
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hres0 : res4 0 r (syrDens3 p v_min 0) 0 = (1 - r ^ 2)⁻¹ := by
    unfold res4
    simp [syrDens3]
  have hres0_any : ∀ y : ZMod (3 ^ 0), res4 0 r (syrDens3 p v_min 0) y = (1 - r ^ 2)⁻¹ := fun y => by
    rw [zmod_three_pow_zero_eq y]; exact hres0
  have h1r : 1 - r ^ 2 = p * (1 + r) := by dsimp only [r]; ring
  have hfac1 : 3 * p * (1 - r ^ 2)⁻¹ = 3 / (1 + r) := by
    rw [h1r]; have : p ≠ 0 := ne_of_gt hp0; have : 1 + r ≠ 0 := by linarith
    field_simp
  have hfac2 : 3 * p * r * (1 - r ^ 2)⁻¹ = 3 * r / (1 + r) := by
    rw [h1r]; have : p ≠ 0 := ne_of_gt hp0; have : 1 + r ≠ 0 := by linarith
    field_simp
  have h2v : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := two_pow_mod3 v_min
  have hsum3 : ∀ F : ZMod (3 ^ 1) → ℝ, ∑ u : ZMod (3 ^ 1), F u = F 0 + F 1 + F 2 :=
    sum_zmod3_pow1
  have hval0 : syrDens3 p v_min 1 (0 : ZMod (3 ^ 1)) = 0 :=
    syrDens3_zero_of_mod3 v_min 0 0 (by decide)
  have hvals12 :
      (syrDens3 p v_min 1 (1 : ZMod (3 ^ 1)) = 3 / (1 + r) ∧
       syrDens3 p v_min 1 (2 : ZMod (3 ^ 1)) = 3 * r / (1 + r)) ∨
      (syrDens3 p v_min 1 (1 : ZMod (3 ^ 1)) = 3 * r / (1 + r) ∧
       syrDens3 p v_min 1 (2 : ZMod (3 ^ 1)) = 3 / (1 + r)) := by
    have hv1 : ((1 : ZMod (3 ^ 1)).val) = 1 := by decide
    have hv2 : ((2 : ZMod (3 ^ 1)).val) = 2 := by decide
    rcases h2v with h | h
    · left
      constructor
      · simp only [syrDens3, hv1, Nat.one_mod, mul_one, h, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        change 3 * p * res4 0 r (syrDens3 p v_min 0) _ = _
        rw [hres0_any]; exact hfac1
      · simp only [syrDens3, hv2, show (2 : ℕ) % 3 = 2 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
        have hm2 : (2 ^ v_min * 2) % 3 = 2 := by rw [Nat.mul_mod, h]
        simp only [hm2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        change 3 * p * r * res4 0 r (syrDens3 p v_min 0) _ = _
        rw [hres0_any]; exact hfac2
    · right
      constructor
      · simp only [syrDens3, hv1, Nat.one_mod, mul_one, h, show (1 : ℕ) ≠ 0 by decide,
          show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        change 3 * p * r * res4 0 r (syrDens3 p v_min 0) _ = _
        rw [hres0_any]; exact hfac2
      · simp only [syrDens3, hv2, show (2 : ℕ) % 3 = 2 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
        have hm2 : (2 ^ v_min * 2) % 3 = 1 := by rw [Nat.mul_mod, h]
        simp only [hm2, ↓reduceIte]
        change 3 * p * res4 0 r (syrDens3 p v_min 0) _ = _
        rw [hres0_any]; exact hfac1
  have hchi : chiSqCond3 p v_min 0 = 2 * (1 - r + r ^ 2) / (1 + r) ^ 2 := by
    rw [chiSqCond3_eq_ratio_sum_sub_one hp0 hp1 v_min 0, hsum3]
    have hs0 : syrDens3 p v_min 0 (proj3Step 0 (0 : ZMod (3 ^ 1))) = 1 := rfl
    have hs1 : syrDens3 p v_min 0 (proj3Step 0 (1 : ZMod (3 ^ 1))) = 1 := rfl
    have hs2 : syrDens3 p v_min 0 (proj3Step 0 (2 : ZMod (3 ^ 1))) = 1 := rfl
    rw [hs0, hs1, hs2, hval0]
    simp only [one_ne_zero, ↓reduceIte, div_one, zero_pow (by decide : 2 ≠ 0), zero_add, pow_one]
    have h1r_ne : 1 + r ≠ 0 := by linarith
    rcases hvals12 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]; field_simp; ring
    · rw [ha, hb]; field_simp; ring
  have hdel : deltaL3 p v_min 0 = Real.log 3 - Real.log (1 + r) + (r / (1 + r)) * Real.log r := by
    rw [deltaL3_eq_condFDiv3 hp0 hp1 v_min 0]
    unfold condFDiv3 condRatio3
    rw [hsum3]
    have hs0 : syrDens3 p v_min 0 (proj3Step 0 (0 : ZMod (3 ^ 1))) = 1 := rfl
    have hs1 : syrDens3 p v_min 0 (proj3Step 0 (1 : ZMod (3 ^ 1))) = 1 := rfl
    have hs2 : syrDens3 p v_min 0 (proj3Step 0 (2 : ZMod (3 ^ 1))) = 1 := rfl
    rw [hs0, hs1, hs2, hval0]
    simp only [one_ne_zero, ↓reduceIte, div_one, one_mul, zero_mul, zero_sub, sub_neg_eq_add]
    have h1r_pos : 0 < 1 + r := by linarith
    have hlog1 : Real.log (3 / (1 + r)) = Real.log 3 - Real.log (1 + r) :=
      Real.log_div (by norm_num) (ne_of_gt h1r_pos)
    have hlog2 : Real.log (3 * r / (1 + r)) = Real.log 3 + Real.log r - Real.log (1 + r) := by
      rw [Real.log_div (by positivity) (ne_of_gt h1r_pos), Real.log_mul (by norm_num) (ne_of_gt hr0)]
    rcases hvals12 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb, hlog1, hlog2]; field_simp; ring
    · rw [ha, hb, hlog1, hlog2]; field_simp; ring
  exact ⟨hchi, hdel⟩

/-- **Flagship Theorem 1 (`[MW3A]` — Universal Pure-Algebra `f`-Divergence Sandwich, Finite-Horizon
Stage-647 Summability Reduction, Exact `r : 1` Stratum Law, Physical `[-1, +2]` Box, & Unconditional
Exponential Floor `χ²_cond(L) ≥ ((3p - 1)^2 / 3) · p^{L-1}`)**:
Holds unconditionally for EVERY `p ∈ (0, 1)`, EVERY `v_min : ℕ`, and EVERY scale `L : ℕ` (zero calculus!). -/
theorem pure_algebra_f_divergence_sandwich_stratum_law_and_stage647_reduction :
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ),
      0 ≤ hellSqCond3 p v_min L ∧
      hellSqCond3 p v_min L ≤ deltaL3 p v_min L ∧
      deltaL3 p v_min L ≤ chiSqCond3 p v_min L) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min N : ℕ),
      (∑ L ∈ Finset.range N, deltaL3 p v_min L) ≤ ∑ L ∈ Finset.range N, chiSqCond3 p v_min L ∧
      (N : ℝ) * Real.log 3 - (∑ L ∈ Finset.range N, chiSqCond3 p v_min L) ≤
        shannonEnt3 p v_min N) ∧
    (∀ (f : ℝ → ℝ) (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ),
      condFDiv3Stratum2 f p v_min (L + 1) = (1 - p) * condFDiv3Stratum1 f p v_min (L + 1) ∧
      condFDiv3Stratum1 f p v_min (L + 1) = (1 / (2 - p)) * condFDiv3 f p v_min (L + 1) ∧
      condFDiv3Stratum2 f p v_min (L + 1) = ((1 - p) / (2 - p)) * condFDiv3 f p v_min (L + 1)) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ) (u : ZMod (3 ^ (L + 1))),
      -1 ≤ physWavelet3 p v_min L u ∧ physWavelet3 p v_min L u ≤ 2) ∧
    (∀ (p : ℝ), 1 / 3 < p → p < 1 → ∀ (v_min L : ℕ),
      ((3 * p - 1) ^ 2 / 3) * p ^ L ≤ chiSqCond3 p v_min L) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ v_min : ℕ,
      chiSqCond3 p v_min 0 = 2 * (1 - (1 - p) + (1 - p) ^ 2) / (1 + (1 - p)) ^ 2 ∧
      deltaL3 p v_min 0 =
        Real.log 3 - Real.log (1 + (1 - p)) + ((1 - p) / (1 + (1 - p))) * Real.log (1 - p)) := by
  have hsand : ∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ),
      0 ≤ hellSqCond3 p v_min L ∧
      hellSqCond3 p v_min L ≤ deltaL3 p v_min L ∧
      deltaL3 p v_min L ≤ chiSqCond3 p v_min L := by
    intro p hp0 hp1 v_min L
    rw [deltaL3_eq_condFDiv3 hp0 hp1]
    unfold hellSqCond3 chiSqCond3 condFDiv3
    have h3 : (0 : ℝ) ≤ 1 / (3 ^ (L + 1) : ℝ) := by positivity
    refine ⟨mul_nonneg h3 (Finset.sum_nonneg (fun u _ =>
        mul_nonneg (syrDens3_nonneg hp0 hp1 v_min L _) (sq_nonneg _))),
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ =>
        mul_le_mul_of_nonneg_left
          (hell_sq_le_mul_log_sub (condRatio3_bounds hp0 hp1 v_min L u).1)
          (syrDens3_nonneg hp0 hp1 v_min L _))) h3,
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ =>
        mul_le_mul_of_nonneg_left
          (mul_log_sub_le_sq (condRatio3_bounds hp0 hp1 v_min L u).1)
          (syrDens3_nonneg hp0 hp1 v_min L _))) h3⟩
  refine ⟨hsand, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp0 hp1 v_min N
    have htele : ∑ L ∈ Finset.range N, deltaL3 p v_min L =
        (N : ℝ) * Real.log 3 - shannonEnt3 p v_min N := by
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, zero_sub]
        unfold shannonEnt3 syrProb3
        have h0 : ∑ u : ZMod (3 ^ 0),
            syrDens3 p v_min 0 u / (3 ^ 0 : ℝ) * Real.log (syrDens3 p v_min 0 u / (3 ^ 0 : ℝ)) = 0 := by
          rw [Fintype.sum_eq_single (0 : ZMod (3 ^ 0)) (fun z hz => absurd (zmod_three_pow_zero_eq z) hz)]
          simp [syrDens3, Real.log_one]
        rw [h0]; ring
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        unfold deltaL3
        push_cast; ring
    have hsum_le : ∑ L ∈ Finset.range N, deltaL3 p v_min L ≤
        ∑ L ∈ Finset.range N, chiSqCond3 p v_min L :=
      Finset.sum_le_sum (fun L _ => (hsand p hp0 hp1 v_min L).2.2)
    exact ⟨hsum_le, by linarith⟩
  · intro f p hp0 hp1 v_min L
    have h := condFDiv3_stratum_law f hp0 hp1 v_min L
    exact ⟨h.1, h.2.2.1, h.2.2.2⟩
  · intro p hp0 hp1 v_min L u
    exact ⟨(condRatio3_bounds hp0 hp1 v_min L u).2.2.1, (condRatio3_bounds hp0 hp1 v_min L u).2.2.2⟩
  · intro p hp13 hp1 v_min L
    have hp0 : 0 < p := by linarith
    unfold chiSqCond3 condFDiv3
    set x := syrFixedPt v_min (L + 1)
    have hterm_le : syrDens3 p v_min L (proj3Step L x) * (condRatio3 p v_min L x - 1) ^ 2 ≤
        ∑ u : ZMod (3 ^ (L + 1)), syrDens3 p v_min L (proj3Step L u) * (condRatio3 p v_min L u - 1) ^ 2 :=
      Finset.single_le_sum
        (f := fun u : ZMod (3 ^ (L + 1)) =>
          syrDens3 p v_min L (proj3Step L u) * (condRatio3 p v_min L u - 1) ^ 2)
        (fun u _ => mul_nonneg (syrDens3_nonneg hp0 hp1 v_min L _) (sq_nonneg _))
        (Finset.mem_univ x)
    have hdens : (3 * p) ^ L ≤ syrDens3 p v_min L (proj3Step L x) := by
      dsimp only [x]; rw [proj3Step_syrFixedPt]; exact syrDens3_syrFixedPt_lower hp0 hp1 v_min L
    have hR : 3 * p - 1 ≤ condRatio3 p v_min L x - 1 := by
      have := condRatio3_syrFixedPt_ge hp0 hp1 v_min L; linarith
    have hRsq : (3 * p - 1) ^ 2 ≤ (condRatio3 p v_min L x - 1) ^ 2 := by
      have hpos : 0 ≤ 3 * p - 1 := by linarith
      nlinarith
    have hprod : (3 * p) ^ L * (3 * p - 1) ^ 2 ≤
        syrDens3 p v_min L (proj3Step L x) * (condRatio3 p v_min L x - 1) ^ 2 :=
      mul_le_mul hdens hRsq (sq_nonneg _) (syrDens3_nonneg hp0 hp1 v_min L _)
    have hmul : (1 / (3 ^ (L + 1) : ℝ)) * ((3 * p) ^ L * (3 * p - 1) ^ 2) =
        ((3 * p - 1) ^ 2 / 3) * p ^ L := by
      rw [mul_pow, pow_succ']
      have h3ne : (3 ^ L : ℝ) ≠ 0 := by positivity
      field_simp
    calc ((3 * p - 1) ^ 2 / 3) * p ^ L
        = (1 / (3 ^ (L + 1) : ℝ)) * ((3 * p) ^ L * (3 * p - 1) ^ 2) := hmul.symm
      _ ≤ (1 / (3 ^ (L + 1) : ℝ)) *
            ∑ u : ZMod (3 ^ (L + 1)),
              syrDens3 p v_min L (proj3Step L u) * (condRatio3 p v_min L u - 1) ^ 2 :=
          mul_le_mul_of_nonneg_left (le_trans hprod hterm_le) (by positivity)
  · intro p hp0 hp1 v_min
    exact level1_exact_values hp0 hp1 v_min



/-!
## Section 2 (`[MW3A / MX3A]`): Scale-Shifting Doob-`h` Markov Operator `M_L`, Exact Adjoint `M_L^*`, Wavelet Subspace `W_L`, Unified `f`-Divergence DPI, & Exact Pure-Algebra Lagrange Variance-Drop Identity
-/

/-- Weighted `L^2(ν_L)` inner product `⟨f, g⟩_L = (1 / 3^{L+1}) ∑ u, h_L(π u) * f(u) * g(u)`. -/
noncomputable def innerL (p : ℝ) (v_min L : ℕ) (f g : ZMod (3 ^ (L + 1)) → ℝ) : ℝ :=
  (1 / (3 ^ (L + 1) : ℝ)) * ∑ u : ZMod (3 ^ (L + 1)),
    syrDens3 p v_min L (proj3Step L u) * (f u * g u)

/-- Weighted `L^2(ν_L)` squared norm `‖g‖_L^2 = ⟨g, g⟩_L`. -/
noncomputable def normSqL (p : ℝ) (v_min L : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ) : ℝ :=
  innerL p v_min L g g

/-- Pure-wavelet subspace `W_L`: functions on `ZMod (3^(L+1))` with zero sum on every `3`-element fiber. -/
def InWaveletSpace (L : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ) : Prop :=
  ∀ x : ZMod (3 ^ L), ∑ s : Fin 3, g (lift3 L x s) = 0

/-- Exact backward-resolvent `(I - r^2 A^{-1})^{-1} S` on `ZMod (3^L)` for the adjoint `M_L^*`. -/
noncomputable def res4Inv (L : ℕ) (r : ℝ) (S : ZMod (3 ^ L) → ℝ) (w : ZMod (3 ^ L)) : ℝ :=
  (1 - r ^ (2 * 3 ^ L))⁻¹ * ∑ t : Fin (3 ^ L), r ^ (2 * t.val) * S (aff4InvIter L t.val w)

/-- Exact scale-shifting Doob-`h` Markov operator `M_L : L^2(ν_L) → L^2(ν_{L+1})`. -/
noncomputable def applyML (p : ℝ) (v_min L : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ)
    (u : ZMod (3 ^ (L + 2))) : ℝ :=
  if u.val % 3 = 0 then 0
  else if (2 ^ v_min * u.val) % 3 = 1 then
    (3 * p * res4 (L + 1) (1 - p) (fun y => syrDens3 p v_min L (proj3Step L y) * g y)
      (phi3 (L + 1) v_min u)) / syrDens3 p v_min (L + 1) (proj3Step (L + 1) u)
  else
    (3 * p * (1 - p) * res4 (L + 1) (1 - p) (fun y => syrDens3 p v_min L (proj3Step L y) * g y)
      (phi3 (L + 1) (v_min + 1) u)) / syrDens3 p v_min (L + 1) (proj3Step (L + 1) u)

/-- Exact adjoint `M_L^* : L^2(ν_{L+1}) → L^2(ν_L)` satisfying `⟨M_L g, z⟩_{L+1} = ⟨g, M_L^* z⟩_L`. -/
noncomputable def applyMLAdj (p : ℝ) (v_min L : ℕ) (z : ZMod (3 ^ (L + 2)) → ℝ)
    (w : ZMod (3 ^ (L + 1))) : ℝ :=
  res4Inv (L + 1) (1 - p)
    (fun y =>
      p * z ((inv2_3 (L + 2)) ^ v_min * qLift3 (L + 1) y) +
      p * (1 - p) * z ((inv2_3 (L + 2)) ^ (v_min + 1) * qLift3 (L + 1) y)) w

/-- Exact Markov transition weight `w_L(u, t)` (`t : Fin (3^(L + 1))`) representing `(M_L g)(u)`. -/
noncomputable def mlWeight (p : ℝ) (v_min L : ℕ) (u : ZMod (3 ^ (L + 2)))
    (t : Fin (3 ^ (L + 1))) : ℝ :=
  if u.val % 3 = 0 then 0
  else
    let y := phi3 (L + 1) (v0Mod3 v_min u.val) u
    ((1 - (1 - p) ^ (2 * 3 ^ (L + 1)))⁻¹ *
      (1 - p) ^ (2 * t.val) * syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) t.val y))) /
      res4 L (1 - p) (syrDens3 p v_min L) (proj3Step L y)

/-- Exact conditional variance `Var_{w_L(u, ·)}(g(A^•(φ_{v_0}(u))))` appearing in the Lagrange drop. -/
noncomputable def mlVar (p : ℝ) (v_min L : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ)
    (u : ZMod (3 ^ (L + 2))) : ℝ :=
  ∑ t : Fin (3 ^ (L + 1)),
    mlWeight p v_min L u t *
      (g (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u)) -
        applyML p v_min L g u) ^ 2

/-- Iterated `k`-step scale-shifting operator `M_L^{(k)} = M_{L+k-1} ∘ ⋯ ∘ M_L`. -/
noncomputable def applyMLIter (p : ℝ) (v_min L : ℕ) :
    (k : ℕ) → (ZMod (3 ^ (L + 1)) → ℝ) → (ZMod (3 ^ (L + k + 1)) → ℝ)
  | 0, g => g
  | k + 1, g => applyML p v_min (L + k) (applyMLIter p v_min L k g)

private lemma v0Mod3_cond (v_min : ℕ) (u_val : ℕ) (hu0 : u_val % 3 ≠ 0) :
    (2 ^ (v0Mod3 v_min u_val) * u_val) % 3 = 1 := by
  unfold v0Mod3
  by_cases h1 : (2 ^ v_min * u_val) % 3 = 1
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    have h2v : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := two_pow_mod3 v_min
    have hne0 : (2 ^ v_min * u_val) % 3 ≠ 0 := by
      rw [Nat.mul_mod]; rcases h2v with h | h <;> rw [h] <;> omega
    have h2 : (2 ^ v_min * u_val) % 3 = 2 := by omega
    rw [pow_succ', mul_assoc, Nat.mul_mod, h2]

private lemma syrDens3_proj_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (u : ZMod (3 ^ (L + 2))) (hu0 : u.val % 3 ≠ 0) :
    0 < syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) := by
  apply syrDens3_pos_of_ne_mod3 hp0 hp1 v_min L
  rw [proj3Step_mod3 (L + 1) (by omega)]; exact hu0

private lemma res4_syrDens3_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (y : ZMod (3 ^ L)) :
    0 < res4 L (1 - p) (syrDens3 p v_min L) y := by
  cases L with
  | zero =>
    exact res4_pos_of_exists_pos 0 (by linarith) (by linarith)
      (syrDens3_nonneg hp0 hp1 v_min 0) (y0 := 0) (by simp [syrDens3]) y
  | succ k =>
    have h1_ne : ((1 : ZMod (3 ^ (k + 1))).val % 3) ≠ 0 := by
      have hgt : 1 < 3 ^ (k + 1) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (Nat.succ_le_succ (Nat.zero_le k))
        omega
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hgt]; decide
    exact res4_pos_of_exists_pos (k + 1) (by linarith) (by linarith)
      (syrDens3_nonneg hp0 hp1 v_min (k + 1)) (syrDens3_pos_of_ne_mod3 hp0 hp1 v_min k 1 h1_ne) y

private lemma mlWeight_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (u : ZMod (3 ^ (L + 2))) (t : Fin (3 ^ (L + 1))) :
    0 ≤ mlWeight p v_min L u t := by
  unfold mlWeight
  split_ifs
  · exact le_refl 0
  · have hden1 : 0 < 1 - (1 - p) ^ (2 * 3 ^ (L + 1)) :=
      one_sub_pow_pos (by linarith) (by linarith) (by have := Nat.pow_pos (a := 3) (n := L + 1) (by decide); omega)
    have hden2 : 0 < res4 L (1 - p) (syrDens3 p v_min L) (proj3Step L (phi3 (L + 1) (v0Mod3 v_min u.val) u)) :=
      res4_syrDens3_pos hp0 hp1 v_min L _
    exact div_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hden1)) (pow_nonneg (by linarith) _))
      (syrDens3_nonneg hp0 hp1 v_min L _)) (le_of_lt hden2)

private lemma mlWeight_sum_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (u : ZMod (3 ^ (L + 2))) (hu0 : u.val % 3 ≠ 0) :
    ∑ t : Fin (3 ^ (L + 1)), mlWeight p v_min L u t = 1 := by
  unfold mlWeight
  have hf : (u.val % 3 = 0) ↔ False := iff_false_intro hu0
  simp only [hf, ↓reduceIte]
  set y := phi3 (L + 1) (v0Mod3 v_min u.val) u
  have hden_pos : 0 < res4 L (1 - p) (syrDens3 p v_min L) (proj3Step L y) :=
    res4_syrDens3_pos hp0 hp1 v_min L _
  rw [← Finset.sum_div]
  have hnum : ∑ t : Fin (3 ^ (L + 1)),
      (1 - (1 - p) ^ (2 * 3 ^ (L + 1)))⁻¹ * (1 - p) ^ (2 * t.val) *
        syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) t.val y)) =
      res4 (L + 1) (1 - p) (fun z => syrDens3 p v_min L (proj3Step L z)) y := by
    unfold res4
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => by ring)
  rw [hnum, res4_pullback_proj L (by linarith) (by linarith), div_self (ne_of_gt hden_pos)]

/-- **Exact Markov Representation**: `(M_L g)(u) = ∑ t, w_L(u, t) * g(A^t(φ_{v_0}(u)))` for ALL `u, g`. -/
private lemma applyML_eq_weighted_sum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (g : ZMod (3 ^ (L + 1)) → ℝ) (u : ZMod (3 ^ (L + 2))) :
    applyML p v_min L g u =
      ∑ t : Fin (3 ^ (L + 1)),
        mlWeight p v_min L u t * g (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u)) := by
  by_cases hu0 : u.val % 3 = 0
  · simp [applyML, mlWeight, hu0]
  · have hπ0 : (proj3Step (L + 1) u).val % 3 ≠ 0 := by
      rw [proj3Step_mod3 (L + 1) (by omega)]; exact hu0
    have hπ_mod : (2 ^ v_min * (proj3Step (L + 1) u).val) % 3 = (2 ^ v_min * u.val) % 3 := by
      rw [Nat.mul_mod, proj3Step_mod3 (L + 1) (by omega), ← Nat.mul_mod]
    have hf0 : (u.val % 3 = 0) ↔ False := iff_false_intro hu0
    have hfπ : ((proj3Step (L + 1) u).val % 3 = 0) ↔ False := iff_false_intro hπ0
    have hden_pos : 0 < res4 L (1 - p) (syrDens3 p v_min L) (proj3Step L (phi3 (L + 1) (v0Mod3 v_min u.val) u)) :=
      res4_syrDens3_pos hp0 hp1 v_min L _
    have hrhs : ∑ t : Fin (3 ^ (L + 1)),
        mlWeight p v_min L u t * g (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u)) =
        res4 (L + 1) (1 - p) (fun z => syrDens3 p v_min L (proj3Step L z) * g z)
          (phi3 (L + 1) (v0Mod3 v_min u.val) u) /
        res4 L (1 - p) (syrDens3 p v_min L) (proj3Step L (phi3 (L + 1) (v0Mod3 v_min u.val) u)) := by
      unfold mlWeight res4
      simp only [hf0, ↓reduceIte, div_mul_eq_mul_div, ← Finset.sum_div]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => by ring)
    rw [hrhs]
    have hproj_phi : proj3Step L (phi3 (L + 1) (v0Mod3 v_min u.val) u) =
        phi3 L (v0Mod3 v_min u.val) (proj3Step (L + 1) u) :=
      proj3Step_phi3 L (v0Mod3 v_min u.val) u (v0Mod3_cond v_min u.val hu0)
    rw [hproj_phi]
    unfold applyML v0Mod3
    by_cases h1 : (2 ^ v_min * u.val) % 3 = 1
    · have ht1 : ((2 ^ v_min * u.val) % 3 = 1) ↔ True := iff_true_intro h1
      have ht1π : ((2 ^ v_min * (proj3Step (L + 1) u).val) % 3 = 1) ↔ True :=
        iff_true_intro (by rw [hπ_mod]; exact h1)
      simp only [hf0, ht1, ↓reduceIte]
      have hd : syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) =
          3 * p * res4 L (1 - p) (syrDens3 p v_min L) (phi3 L v_min (proj3Step (L + 1) u)) := by
        simp only [syrDens3, hfπ, ht1π, ↓reduceIte]
      rw [hd]
      have h3p : (3 * p : ℝ) ≠ 0 := by positivity
      rw [mul_div_mul_left _ _ h3p]
    · have hf1 : ((2 ^ v_min * u.val) % 3 = 1) ↔ False := iff_false_intro h1
      have hf1π : ((2 ^ v_min * (proj3Step (L + 1) u).val) % 3 = 1) ↔ False :=
        iff_false_intro (by rw [hπ_mod]; exact h1)
      simp only [hf0, hf1, ↓reduceIte]
      have hd : syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) =
          3 * p * (1 - p) * res4 L (1 - p) (syrDens3 p v_min L) (phi3 L (v_min + 1) (proj3Step (L + 1) u)) := by
        simp only [syrDens3, hfπ, hf1π, ↓reduceIte]
      rw [hd]
      have h3pr : (3 * p * (1 - p) : ℝ) ≠ 0 := mul_ne_zero (by positivity) (by linarith)
      rw [mul_div_mul_left _ _ h3pr]

/-- **Exact Action `M_L(R_L) = R_{L+1}` and `M_L(R_L - 1) = R_{L+1} - 1`**. -/
private lemma applyML_condRatio3 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (u : ZMod (3 ^ (L + 2))) :
    applyML p v_min L (condRatio3 p v_min L) u = condRatio3 p v_min (L + 1) u := by
  have hfg : (fun y : ZMod (3 ^ (L + 1)) =>
      syrDens3 p v_min L (proj3Step L y) * condRatio3 p v_min L y) =
      syrDens3 p v_min (L + 1) := by
    funext y
    unfold condRatio3
    by_cases hx : syrDens3 p v_min L (proj3Step L y) = 0
    · simp only [hx, ↓reduceIte, mul_zero]
      -- If h_L(π y) = 0 then h_{L+1}(y) = 0
      set x := proj3Step L y
      set s0 : Fin 3 := ⟨y.val / 3 ^ L, val_div_three_pow_lt L y⟩
      have hy_eq : y = lift3 L x s0 := by
        apply ZMod.val_injective; rw [lift3_val, proj3Step_val]; dsimp only [s0]
        have hdm := Nat.div_add_mod y.val (3 ^ L); linarith
      have hsum0 : ∑ s : Fin 3, syrDens3 p v_min (L + 1) (lift3 L x s) = 0 := by
        have := syrDens3_projective hp0 hp1 v_min L x; linarith
      have hle := Finset.single_le_sum (f := fun s : Fin 3 => syrDens3 p v_min (L + 1) (lift3 L x s))
        (fun s _ => syrDens3_nonneg hp0 hp1 v_min (L + 1) _) (Finset.mem_univ s0)
      have hge := syrDens3_nonneg hp0 hp1 v_min (L + 1) y
      rw [← hy_eq] at hle; linarith
    · have hf : (syrDens3 p v_min L (proj3Step L y) = 0) ↔ False := iff_false_intro hx
      simp only [hf, ↓reduceIte, mul_div_cancel₀ _ hx]
  unfold applyML
  rw [hfg]
  unfold condRatio3
  by_cases hu0 : u.val % 3 = 0
  · have hπ0 : (proj3Step (L + 1) u).val % 3 = 0 := by
      rw [proj3Step_mod3 (L + 1) (by omega)]; exact hu0
    have hd0 : syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) = 0 :=
      syrDens3_zero_of_mod3 v_min L _ hπ0
    simp [hu0, hd0]
  · have hpos : 0 < syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) :=
      syrDens3_proj_pos hp0 hp1 v_min L u hu0
    have hf0 : (u.val % 3 = 0) ↔ False := iff_false_intro hu0
    have hfd : (syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) = 0) ↔ False :=
      iff_false_intro (ne_of_gt hpos)
    simp only [hf0, hfd, ↓reduceIte]
    by_cases h1 : (2 ^ v_min * u.val) % 3 = 1
    · have ht1 : ((2 ^ v_min * u.val) % 3 = 1) ↔ True := iff_true_intro h1
      simp only [ht1, ↓reduceIte, syrDens3, hf0]
    · have hf1 : ((2 ^ v_min * u.val) % 3 = 1) ↔ False := iff_false_intro h1
      simp only [hf1, ↓reduceIte, syrDens3, hf0]

private lemma applyML_physWavelet3 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (u : ZMod (3 ^ (L + 2))) :
    applyML p v_min L (physWavelet3 p v_min L) u = physWavelet3 p v_min (L + 1) u := by
  have hfg : (fun y : ZMod (3 ^ (L + 1)) =>
      syrDens3 p v_min L (proj3Step L y) * physWavelet3 p v_min L y) =
      (fun y => syrDens3 p v_min L (proj3Step L y) * (condRatio3 p v_min L y - 1)) := by
    funext y; unfold physWavelet3
    by_cases hx : syrDens3 p v_min L (proj3Step L y) = 0
    · simp [hx]
    · have hf : (syrDens3 p v_min L (proj3Step L y) = 0) ↔ False := iff_false_intro hx
      simp only [hf, ↓reduceIte]
  rw [applyML_eq_weighted_sum hp0 hp1]
  by_cases hu0 : u.val % 3 = 0
  · have hπ0 : (proj3Step (L + 1) u).val % 3 = 0 := by
      rw [proj3Step_mod3 (L + 1) (by omega)]; exact hu0
    have hd0 : syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) = 0 :=
      syrDens3_zero_of_mod3 v_min L _ hπ0
    simp [mlWeight, physWavelet3, hu0, hd0]
  · have hpos : 0 < syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) :=
      syrDens3_proj_pos hp0 hp1 v_min L u hu0
    have hfd : (syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) = 0) ↔ False :=
      iff_false_intro (ne_of_gt hpos)
    have hsub : ∀ t : Fin (3 ^ (L + 1)),
        mlWeight p v_min L u t * physWavelet3 p v_min L (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u)) =
        mlWeight p v_min L u t * condRatio3 p v_min L (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u)) -
        mlWeight p v_min L u t := fun t => by
      unfold mlWeight physWavelet3
      have hf0 : (u.val % 3 = 0) ↔ False := iff_false_intro hu0
      simp only [hf0, ↓reduceIte]
      by_cases hx : syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u))) = 0
      · simp [hx]
      · have hfx : (syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u))) = 0) ↔ False :=
          iff_false_intro hx
        simp only [hfx, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl (fun t _ => hsub t), Finset.sum_sub_distrib,
      ← applyML_eq_weighted_sum hp0 hp1, applyML_condRatio3 hp0 hp1,
      mlWeight_sum_one hp0 hp1 v_min L u hu0]
    unfold physWavelet3
    simp only [hfd, ↓reduceIte]

/-- **Exact Measure Preservation `E_{ν_{L+1}}[M_L g] = E_{ν_L}[g]`**. -/
private lemma applyML_expectation {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (g : ZMod (3 ^ (L + 1)) → ℝ) :
    (1 / (3 ^ (L + 2) : ℝ)) * ∑ u : ZMod (3 ^ (L + 2)),
      syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) * applyML p v_min L g u =
    (1 / (3 ^ (L + 1) : ℝ)) * ∑ y : ZMod (3 ^ (L + 1)),
      syrDens3 p v_min L (proj3Step L y) * g y := by
  have hsplit : ∀ u : ZMod (3 ^ (L + 2)),
      syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) * applyML p v_min L g u =
        (if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 = 1 then
          3 * p * res4 (L + 1) (1 - p) (fun y => syrDens3 p v_min L (proj3Step L y) * g y)
            (phi3 (L + 1) v_min u) else 0) +
        (if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1 then
          3 * p * (1 - p) * res4 (L + 1) (1 - p) (fun y => syrDens3 p v_min L (proj3Step L y) * g y)
            (phi3 (L + 1) (v_min + 1) u) else 0) := fun u => by
    unfold applyML
    by_cases hu0 : u.val % 3 = 0
    · simp [hu0]
    · have hne : syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) ≠ 0 :=
        ne_of_gt (syrDens3_proj_pos hp0 hp1 v_min L u hu0)
      by_cases h1 : (2 ^ v_min * u.val) % 3 = 1
      · simp [hu0, h1, mul_div_cancel₀ _ hne]
      · simp [hu0, h1, mul_div_cancel₀ _ hne]
  rw [Finset.sum_congr rfl (fun u _ => hsplit u), Finset.sum_add_distrib,
    stratum_sum_eq (L + 1) v_min (fun y => 3 * p * res4 (L + 1) (1 - p) (fun z => syrDens3 p v_min L (proj3Step L z) * g z) y),
    stratum2_sum_eq (L + 1) v_min (fun y => 3 * p * (1 - p) * res4 (L + 1) (1 - p) (fun z => syrDens3 p v_min L (proj3Step L z) * g z) y),
    ← Finset.mul_sum, ← Finset.mul_sum, res4_sum (L + 1) (by linarith) (by linarith)]
  have hden : 1 - (1 - p) ^ 2 = p * (2 - p) := by ring
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have h2p_ne : 2 - p ≠ 0 := by linarith
  have h3_ne : (3 ^ (L + 1) : ℝ) ≠ 0 := by positivity
  rw [hden, pow_succ' (3 : ℝ) (L + 1)]
  field_simp; ring

/-- **Exact Adjointness `⟨M_L g, z⟩_{L+1} = ⟨g, M_L^* z⟩_L`** (`∀ p ∈ (0, 1), v_min, L, g, z`). -/
private lemma applyML_adjoint {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (g : ZMod (3 ^ (L + 1)) → ℝ) (z : ZMod (3 ^ (L + 2)) → ℝ) :
    innerL p v_min (L + 1) (applyML p v_min L g) z = innerL p v_min L g (applyMLAdj p v_min L z) := by
  unfold innerL
  set F := res4 (L + 1) (1 - p) (fun y => syrDens3 p v_min L (proj3Step L y) * g y)
  have hsplit : ∀ u : ZMod (3 ^ (L + 2)),
      syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) * (applyML p v_min L g u * z u) =
        (if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 = 1 then
          3 * p * F (phi3 (L + 1) v_min u) * z ((inv2_3 (L + 2)) ^ v_min * qLift3 (L + 1) (phi3 (L + 1) v_min u))
         else 0) +
        (if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1 then
          3 * p * (1 - p) * F (phi3 (L + 1) (v_min + 1) u) *
            z ((inv2_3 (L + 2)) ^ (v_min + 1) * qLift3 (L + 1) (phi3 (L + 1) (v_min + 1) u))
         else 0) := fun u => by
    unfold applyML
    by_cases hu0 : u.val % 3 = 0
    · simp [hu0]
    · have hne : syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) ≠ 0 :=
        ne_of_gt (syrDens3_proj_pos hp0 hp1 v_min L u hu0)
      by_cases h1 : (2 ^ v_min * u.val) % 3 = 1
      · have hu_back : (inv2_3 (L + 2)) ^ v_min * qLift3 (L + 1) (phi3 (L + 1) v_min u) = u := by
          rw [qLift3_phi3 (L + 1) v_min u h1, ← mul_assoc, inv2_3_pow_mul_two_pow, one_mul]
        simp only [hu0, h1, ne_eq, not_false_eq_true, and_self, ↓reduceIte, not_true_eq_false,
          and_false, add_zero, hu_back]
        calc syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) *
              (3 * p * F (phi3 (L + 1) v_min u) / syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) * z u)
            = (syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) *
                (3 * p * F (phi3 (L + 1) v_min u) / syrDens3 p v_min (L + 1) (proj3Step (L + 1) u))) * z u := by ring
          _ = 3 * p * F (phi3 (L + 1) v_min u) * z u := by rw [mul_div_cancel₀ _ hne]
      · have h1' : (2 ^ (v_min + 1) * u.val) % 3 = 1 := by
          have := v0Mod3_cond v_min u.val hu0
          unfold v0Mod3 at this
          have hf1 : ((2 ^ v_min * u.val) % 3 = 1) ↔ False := iff_false_intro h1
          simpa [hf1] using this
        have hu_back : (inv2_3 (L + 2)) ^ (v_min + 1) * qLift3 (L + 1) (phi3 (L + 1) (v_min + 1) u) = u := by
          rw [qLift3_phi3 (L + 1) (v_min + 1) u h1', ← mul_assoc, inv2_3_pow_mul_two_pow, one_mul]
        simp only [hu0, h1, ne_eq, not_false_eq_true, and_false, ↓reduceIte, and_self, zero_add, hu_back]
        calc syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) *
              (3 * p * (1 - p) * F (phi3 (L + 1) (v_min + 1) u) /
                syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) * z u)
            = (syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) *
                (3 * p * (1 - p) * F (phi3 (L + 1) (v_min + 1) u) /
                  syrDens3 p v_min (L + 1) (proj3Step (L + 1) u))) * z u := by ring
          _ = 3 * p * (1 - p) * F (phi3 (L + 1) (v_min + 1) u) * z u := by rw [mul_div_cancel₀ _ hne]
  rw [Finset.sum_congr rfl (fun u _ => hsplit u), Finset.sum_add_distrib,
    stratum_sum_eq (L + 1) v_min (fun y => 3 * p * F y * z ((inv2_3 (L + 2)) ^ v_min * qLift3 (L + 1) y)),
    stratum2_sum_eq (L + 1) v_min (fun y => 3 * p * (1 - p) * F y * z ((inv2_3 (L + 2)) ^ (v_min + 1) * qLift3 (L + 1) y)),
    ← Finset.sum_add_distrib]
  set S : ZMod (3 ^ (L + 1)) → ℝ := fun y =>
    p * z ((inv2_3 (L + 2)) ^ v_min * qLift3 (L + 1) y) +
    p * (1 - p) * z ((inv2_3 (L + 2)) ^ (v_min + 1) * qLift3 (L + 1) y)
  have hcombine : ∑ y : ZMod (3 ^ (L + 1)),
      (3 * p * F y * z ((inv2_3 (L + 2)) ^ v_min * qLift3 (L + 1) y) +
       3 * p * (1 - p) * F y * z ((inv2_3 (L + 2)) ^ (v_min + 1) * qLift3 (L + 1) y)) =
      3 * ∑ y : ZMod (3 ^ (L + 1)), F y * S y := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by dsimp only [S]; ring)
  rw [hcombine]
  have h3pow : (1 / (3 ^ (L + 2) : ℝ)) * (3 * ∑ y : ZMod (3 ^ (L + 1)), F y * S y) =
      (1 / (3 ^ (L + 1) : ℝ)) * ∑ y : ZMod (3 ^ (L + 1)), F y * S y := by
    rw [pow_succ' (3 : ℝ) (L + 1)]
    have h3ne : (3 ^ (L + 1) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [h3pow]
  congr 1
  -- Swap sums between res4 and res4Inv using aff4Iter / aff4InvIter bijection
  dsimp only [F]; unfold res4 applyMLAdj res4Inv
  set c := (1 - (1 - p) ^ (2 * 3 ^ (L + 1)))⁻¹
  have hlhs : ∑ y : ZMod (3 ^ (L + 1)),
      (c * ∑ t : Fin (3 ^ (L + 1)), (1 - p) ^ (2 * t.val) *
        (syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) t.val y)) * g (aff4Iter (L + 1) t.val y))) * S y =
      c * ∑ t : Fin (3 ^ (L + 1)), ∑ y : ZMod (3 ^ (L + 1)),
        (1 - p) ^ (2 * t.val) *
          (syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) t.val y)) * g (aff4Iter (L + 1) t.val y)) * S y := by
    conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [mul_assoc, Finset.sum_mul]
  have hrhs : ∑ w : ZMod (3 ^ (L + 1)),
      syrDens3 p v_min L (proj3Step L w) *
        (g w * (c * ∑ t : Fin (3 ^ (L + 1)), (1 - p) ^ (2 * t.val) * S (aff4InvIter (L + 1) t.val w))) =
      c * ∑ t : Fin (3 ^ (L + 1)), ∑ w : ZMod (3 ^ (L + 1)),
        (1 - p) ^ (2 * t.val) * (syrDens3 p v_min L (proj3Step L w) * g w) * S (aff4InvIter (L + 1) t.val w) := by
    conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    conv_lhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => by ring)
  rw [hlhs, hrhs]
  congr 1
  refine Finset.sum_congr rfl (fun t _ => ?_)
  exact Fintype.sum_bijective (aff4Iter (L + 1) t.val) (aff4Iter_bijective (L + 1) t.val) _ _
    (fun y => by rw [aff4InvIter_left])

/-- **Exact Wavelet Subspace Preservation**: `g ∈ W_L ⟹ M_L g ∈ W_{L+1}`, and `physWavelet3 ∈ W_L`. -/
private lemma physWavelet3_inWaveletSpace {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    InWaveletSpace L (physWavelet3 p v_min L) := by
  intro x
  unfold physWavelet3 condRatio3
  by_cases hx : syrDens3 p v_min L x = 0
  · simp only [proj3Step_lift3, hx, ↓reduceIte, Finset.sum_const_zero]
  · have hf : (syrDens3 p v_min L x = 0) ↔ False := iff_false_intro hx
    simp only [proj3Step_lift3, hf, ↓reduceIte]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
    have hproj := syrDens3_projective hp0 hp1 v_min L x
    have hsum : ∑ s : Fin 3, syrDens3 p v_min (L + 1) (lift3 L x s) = 3 * syrDens3 p v_min L x := by linarith
    rw [hsum, mul_div_cancel_right₀ _ hx, sub_self]

private lemma applyML_inWaveletSpace {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    {g : ZMod (3 ^ (L + 1)) → ℝ} (hg : InWaveletSpace L g) :
    InWaveletSpace (L + 1) (applyML p v_min L g) := by
  intro x
  have hmod_s : ∀ s : Fin 3, (lift3 (L + 1) x s).val % 3 = x.val % 3 := fun s => by
    rw [lift3_val, Nat.add_mod,
      show (s.val * 3 ^ (L + 1)) % 3 = 0 by
        exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (dvd_pow_self 3 (Nat.succ_ne_zero L)) _),
      add_zero, Nat.mod_mod]
  by_cases hx0 : x.val % 3 = 0
  · refine Finset.sum_eq_zero (fun s _ => ?_)
    unfold applyML; rw [hmod_s s]; simp [hx0]
  · have hv0 : ∀ s : Fin 3, v0Mod3 v_min (lift3 (L + 1) x s).val = v0Mod3 v_min x.val := fun s => by
      unfold v0Mod3; rw [Nat.mul_mod, hmod_s s, ← Nat.mul_mod]
    have hres_zero : ∀ z : ZMod (3 ^ L),
        (∑ t : Fin 3, res4 (L + 1) (1 - p) (fun y => syrDens3 p v_min L (proj3Step L y) * g y)
          (lift3 L z t)) / 3 = 0 := fun z => by
      have havg : ∀ w : ZMod (3 ^ L),
          (∑ t : Fin 3, syrDens3 p v_min L (proj3Step L (lift3 L w t)) * g (lift3 L w t)) / 3 = 0 := fun w => by
        simp only [proj3Step_lift3, ← Finset.mul_sum, hg w, mul_zero, zero_div]
      rw [res4_fiber_avg L (by linarith) (by linarith) _ (fun _ => 0) havg z]
      unfold res4; simp
    have hsum_res_zero : ∀ z : ZMod (3 ^ L),
        ∑ t : Fin 3, res4 (L + 1) (1 - p) (fun y => syrDens3 p v_min L (proj3Step L y) * g y)
          (lift3 L z t) = 0 := fun z => by
      have := hres_zero z; linarith
    have hf0 : ∀ s : Fin 3, ((lift3 (L + 1) x s).val % 3 = 0) ↔ False := fun s =>
      iff_false_intro (by rw [hmod_s s]; exact hx0)
    by_cases h1 : (2 ^ v_min * x.val) % 3 = 1
    · have ht1 : ∀ s : Fin 3, ((2 ^ v_min * (lift3 (L + 1) x s).val) % 3 = 1) ↔ True := fun s =>
        iff_true_intro (by rw [Nat.mul_mod, hmod_s s, ← Nat.mul_mod]; exact h1)
      have hterm : ∀ s : Fin 3, applyML p v_min L g (lift3 (L + 1) x s) =
          (3 * p / syrDens3 p v_min (L + 1) x) *
            res4 (L + 1) (1 - p) (fun y => syrDens3 p v_min L (proj3Step L y) * g y)
              (phi3 (L + 1) v_min (lift3 (L + 1) x s)) := fun s => by
        unfold applyML; simp only [hf0 s, ht1 s, ↓reduceIte, proj3Step_lift3]; ring
      rw [Finset.sum_congr rfl (fun s _ => hterm s), ← Finset.mul_sum,
        sum_fiber_phi3 L v_min x h1, hsum_res_zero, mul_zero]
    · have h1' : (2 ^ (v_min + 1) * x.val) % 3 = 1 := by
        have := v0Mod3_cond v_min x.val hx0
        unfold v0Mod3 at this
        have hf1 : ((2 ^ v_min * x.val) % 3 = 1) ↔ False := iff_false_intro h1
        simpa [hf1] using this
      have hf1 : ∀ s : Fin 3, ((2 ^ v_min * (lift3 (L + 1) x s).val) % 3 = 1) ↔ False := fun s =>
        iff_false_intro (by rw [Nat.mul_mod, hmod_s s, ← Nat.mul_mod]; exact h1)
      have hterm : ∀ s : Fin 3, applyML p v_min L g (lift3 (L + 1) x s) =
          (3 * p * (1 - p) / syrDens3 p v_min (L + 1) x) *
            res4 (L + 1) (1 - p) (fun y => syrDens3 p v_min L (proj3Step L y) * g y)
              (phi3 (L + 1) (v_min + 1) (lift3 (L + 1) x s)) := fun s => by
        unfold applyML; simp only [hf0 s, hf1 s, ↓reduceIte, proj3Step_lift3]; ring
      rw [Finset.sum_congr rfl (fun s _ => hterm s), ← Finset.mul_sum,
        sum_fiber_phi3 L (v_min + 1) x h1', hsum_res_zero, mul_zero]

/-- **Unified `f`-Divergence Data-Processing Inequality**:
For EVERY `f : ℝ → ℝ` convex on `[0, ∞)`, `D_f(L + 1) ≤ D_f(L)` unconditionally! -/
private lemma condFDiv3_dpi {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    condFDiv3 f p v_min (L + 1) ≤ condFDiv3 f p v_min L := by
  have hstep : ∀ u : ZMod (3 ^ (L + 2)),
      syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) * f (condRatio3 p v_min (L + 1) u) ≤
      syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) *
        applyML p v_min L (fun y => f (condRatio3 p v_min L y)) u := fun u => by
    by_cases hu0 : u.val % 3 = 0
    · have hπ0 : (proj3Step (L + 1) u).val % 3 = 0 := by
        rw [proj3Step_mod3 (L + 1) (by omega)]; exact hu0
      have hd0 : syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) = 0 :=
        syrDens3_zero_of_mod3 v_min L _ hπ0
      simp [hd0]
    · apply mul_le_mul_of_nonneg_left _ (syrDens3_nonneg hp0 hp1 v_min (L + 1) _)
      rw [← applyML_condRatio3 hp0 hp1, applyML_eq_weighted_sum hp0 hp1, applyML_eq_weighted_sum hp0 hp1]
      exact hf.map_sum_le
        (fun t _ => mlWeight_nonneg hp0 hp1 v_min L u t)
        (mlWeight_sum_one hp0 hp1 v_min L u hu0)
        (fun t _ => Set.mem_Ici.mpr (condRatio3_bounds hp0 hp1 v_min L _).1)
  calc condFDiv3 f p v_min (L + 1)
      ≤ (1 / (3 ^ (L + 2) : ℝ)) * ∑ u : ZMod (3 ^ (L + 2)),
          syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) *
            applyML p v_min L (fun y => f (condRatio3 p v_min L y)) u := by
        unfold condFDiv3
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ => hstep u)) (by positivity)
    _ = condFDiv3 f p v_min L := applyML_expectation hp0 hp1 v_min L (fun y => f (condRatio3 p v_min L y))

private lemma convexOn_sq_sub_one : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => (x - 1) ^ 2) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hdiff : a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - 1) ^ 2 =
      a * b * (x - y) ^ 2 := by
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]; ring
  have hnn : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

private lemma convexOn_hell_sq : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => (Real.sqrt x - 1) ^ 2) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
  have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
  have hxy0 : 0 ≤ a * x + b * y := by nlinarith
  have hsq_le : a * Real.sqrt x + b * Real.sqrt y ≤ Real.sqrt (a * x + b * y) := by
    have hlhs : 0 ≤ a * Real.sqrt x + b * Real.sqrt y := by positivity
    rw [← Real.sqrt_sq hlhs]
    apply Real.sqrt_le_sqrt
    have hprod : 2 * Real.sqrt x * Real.sqrt y ≤ x + y := by
      have := sq_nonneg (Real.sqrt x - Real.sqrt y)
      have hx2 := Real.sq_sqrt hx0
      have hy2 := Real.sq_sqrt hy0
      nlinarith
    have h1 : (a * Real.sqrt x + b * Real.sqrt y) ^ 2 =
        a ^ 2 * x + b ^ 2 * y + a * b * (2 * Real.sqrt x * Real.sqrt y) := by
      have hx2 := Real.sq_sqrt hx0; have hy2 := Real.sq_sqrt hy0; nlinarith
    have h2 : a * x + b * y = a ^ 2 * x + b ^ 2 * y + a * b * (x + y) := by nlinarith
    have hab_nn : 0 ≤ a * b := mul_nonneg ha hb
    nlinarith
  have hLHS : (Real.sqrt (a * x + b * y) - 1) ^ 2 = a * x + b * y - 2 * Real.sqrt (a * x + b * y) + 1 := by
    have := Real.sq_sqrt hxy0; nlinarith
  have hRHS : a * (Real.sqrt x - 1) ^ 2 + b * (Real.sqrt y - 1) ^ 2 =
      a * x + b * y - 2 * (a * Real.sqrt x + b * Real.sqrt y) + 1 := by
    have hx2 := Real.sq_sqrt hx0; have hy2 := Real.sq_sqrt hy0; nlinarith
  linarith

private lemma convexOn_kl_f : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => x * Real.log x - (x - 1)) := by
  have h1 : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => x * Real.log x) := Real.convexOn_mul_log
  have h2 : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => -(x - 1)) := by
    refine ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]; nlinarith
  have hsum := h1.add h2
  convert hsum using 1

/-- **Exact Pure-Algebra Lagrange Variance-Drop Identity (General Operator Form)**:
`‖g‖_L^2 - ‖M_L g‖_{L+1}^2 = E_{ν_{L+1}}[mlVar g] ≥ 0` (`∀ p ∈ (0, 1), v_min, L, g`). -/
private lemma applyML_lagrange_drop {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (g : ZMod (3 ^ (L + 1)) → ℝ) :
    0 ≤ (1 / (3 ^ (L + 2) : ℝ)) * ∑ u : ZMod (3 ^ (L + 2)),
          syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) * mlVar p v_min L g u ∧
    normSqL p v_min L g - normSqL p v_min (L + 1) (applyML p v_min L g) =
      (1 / (3 ^ (L + 2) : ℝ)) * ∑ u : ZMod (3 ^ (L + 2)),
        syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) * mlVar p v_min L g u := by
  have hvar_nn : ∀ u : ZMod (3 ^ (L + 2)), 0 ≤ mlVar p v_min L g u := fun u =>
    Finset.sum_nonneg (fun t _ => mul_nonneg (mlWeight_nonneg hp0 hp1 v_min L u t) (sq_nonneg _))
  have hvar_id : ∀ u : ZMod (3 ^ (L + 2)),
      mlVar p v_min L g u = applyML p v_min L (fun y => (g y) ^ 2) u - (applyML p v_min L g u) ^ 2 := fun u => by
    by_cases hu0 : u.val % 3 = 0
    · simp [mlVar, mlWeight, applyML, hu0]
    · unfold mlVar
      set m := applyML p v_min L g u
      have hexp : ∀ t : Fin (3 ^ (L + 1)),
          mlWeight p v_min L u t *
            (g (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u)) - m) ^ 2 =
          mlWeight p v_min L u t * (g (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u))) ^ 2 -
          2 * m * (mlWeight p v_min L u t * g (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u))) +
          m ^ 2 * mlWeight p v_min L u t := fun t => by ring
      rw [Finset.sum_congr rfl (fun t _ => hexp t), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum,
        ← applyML_eq_weighted_sum hp0 hp1 v_min L (fun y => (g y) ^ 2) u,
        ← applyML_eq_weighted_sum hp0 hp1 v_min L g u,
        mlWeight_sum_one hp0 hp1 v_min L u hu0]
      dsimp only [m]; ring
  have hnormL : normSqL p v_min L g =
      (1 / (3 ^ (L + 2) : ℝ)) * ∑ u : ZMod (3 ^ (L + 2)),
        syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) * applyML p v_min L (fun y => (g y) ^ 2) u := by
    rw [applyML_expectation hp0 hp1]
    unfold normSqL innerL
    congr 1
    refine Finset.sum_congr rfl (fun y _ => by ring)
  have hnormLp1 : normSqL p v_min (L + 1) (applyML p v_min L g) =
      (1 / (3 ^ (L + 2) : ℝ)) * ∑ u : ZMod (3 ^ (L + 2)),
        syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) * (applyML p v_min L g u) ^ 2 := by
    unfold normSqL innerL
    congr 1
    refine Finset.sum_congr rfl (fun u _ => by ring)
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg (fun u _ =>
      mul_nonneg (syrDens3_nonneg hp0 hp1 v_min (L + 1) _) (hvar_nn u))), ?_⟩
  rw [hnormL, hnormLp1, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [hvar_id u]; ring

/-- **Exact Pure-Algebra Lagrange Variance-Drop Identity for `χ²_cond`**:
`χ²_cond(L) - χ²_cond(L + 1) = E_{u_L ~ μ_L}[(1/3) ∑_{s : Fin 3} Var_{w_L}(R_L ∘ A^• ∘ φ_{v_0})] ≥ 0`. -/
private lemma chiSqCond3_lagrange_drop {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    chiSqCond3 p v_min L - chiSqCond3 p v_min (L + 1) =
      (1 / (3 ^ (L + 1) : ℝ)) * ∑ x : ZMod (3 ^ (L + 1)),
        syrDens3 p v_min (L + 1) x *
          ((1 / 3 : ℝ) * ∑ s : Fin 3, mlVar p v_min L (condRatio3 p v_min L) (lift3 (L + 1) x s)) := by
  have hnorm_eq : ∀ n : ℕ, normSqL p v_min n (physWavelet3 p v_min n) = chiSqCond3 p v_min n := fun n => by
    unfold normSqL innerL chiSqCond3 condFDiv3 physWavelet3
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases hx : syrDens3 p v_min n (proj3Step n u) = 0
    · simp [hx]
    · have hf : (syrDens3 p v_min n (proj3Step n u) = 0) ↔ False := iff_false_intro hx
      simp only [hf, ↓reduceIte]; ring
  have hdrop := (applyML_lagrange_drop hp0 hp1 v_min L (physWavelet3 p v_min L)).2
  have hact : applyML p v_min L (physWavelet3 p v_min L) = physWavelet3 p v_min (L + 1) :=
    funext (applyML_physWavelet3 hp0 hp1 v_min L)
  rw [hact, hnorm_eq L, hnorm_eq (L + 1)] at hdrop
  -- Show mlVar (physWavelet3 L) u = mlVar (condRatio3 L) u
  have hvar_shift : ∀ u : ZMod (3 ^ (L + 2)),
      mlVar p v_min L (physWavelet3 p v_min L) u = mlVar p v_min L (condRatio3 p v_min L) u := fun u => by
    unfold mlVar
    by_cases hu0 : u.val % 3 = 0
    · simp [mlWeight, hu0]
    · refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [applyML_physWavelet3 hp0 hp1, applyML_condRatio3 hp0 hp1]
      have hpos_u : 0 < syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) :=
        syrDens3_proj_pos hp0 hp1 v_min L u hu0
      have hfu : (syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) = 0) ↔ False :=
        iff_false_intro (ne_of_gt hpos_u)
      by_cases hx : syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u))) = 0
      · unfold mlWeight; simp [hu0, hx]
      · have hfx : (syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u))) = 0) ↔ False :=
          iff_false_intro hx
        unfold physWavelet3
        simp only [hfu, hfx, ↓reduceIte]
        congr 1; ring
  rw [hdrop, Finset.sum_congr rfl (fun u _ => by rw [hvar_shift u]), sum_zmod_fibers (L + 1)]
  have h3p : (1 / (3 ^ (L + 2) : ℝ)) = (1 / (3 ^ (L + 1) : ℝ)) * (1 / 3 : ℝ) := by
    rw [pow_succ' (3 : ℝ) (L + 1)]; field_simp
  rw [h3p, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [proj3Step_lift3, ← Finset.mul_sum]; ring

private lemma applyMLIter_inWaveletSpace {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    ∀ (k : ℕ) {g : ZMod (3 ^ (L + 1)) → ℝ}, InWaveletSpace L g →
      InWaveletSpace (L + k) (applyMLIter p v_min L k g) := by
  intro k
  induction k with
  | zero => intro g hg; simpa [applyMLIter] using hg
  | succ m ih =>
    intro g hg
    exact applyML_inWaveletSpace hp0 hp1 v_min (L + m) (ih hg)

private lemma applyMLIter_physWavelet3 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    ∀ k : ℕ, applyMLIter p v_min L k (physWavelet3 p v_min L) = physWavelet3 p v_min (L + k) := by
  intro k
  induction k with
  | zero => simp [applyMLIter]
  | succ m ih =>
    funext u
    change applyML p v_min (L + m) (applyMLIter p v_min L m (physWavelet3 p v_min L)) u =
      physWavelet3 p v_min (L + m + 1) u
    rw [ih]
    exact applyML_physWavelet3 hp0 hp1 v_min (L + m) u

private lemma applyMLIter_normSq_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (g : ZMod (3 ^ (L + 1)) → ℝ) :
    ∀ k : ℕ, normSqL p v_min (L + k) (applyMLIter p v_min L k g) ≤ normSqL p v_min L g := by
  intro k
  induction k with
  | zero => simp [applyMLIter]
  | succ m ih =>
    have hstep := applyML_lagrange_drop hp0 hp1 v_min (L + m) (applyMLIter p v_min L m g)
    have hle : normSqL p v_min (L + m + 1) (applyML p v_min (L + m) (applyMLIter p v_min L m g)) ≤
        normSqL p v_min (L + m) (applyMLIter p v_min L m g) := by linarith
    exact le_trans hle ih

/-- **Flagship Theorem 2 (`[MW3A / MX3A]` — Exact Scale-Shifting Doob-`h` Operator `M_L`,
Exact Adjoint `M_L^*`, Wavelet Invariance `W_L → W_{L+1}`, Unified Convex `f`-Divergence DPI,
Exact Pure-Algebra Lagrange Variance-Drop Identity, & `k`-Step Contraction ↔ Exponential Floor)**:
Unifies ALL operator-theoretic identities of `[MW3A]` and `[MX3A]` with zero approximations. -/
theorem scale_shifting_doob_h_operator_adjoint_unified_dpi_and_lagrange_drop :
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ)
        (z : ZMod (3 ^ (L + 2)) → ℝ),
      innerL p v_min (L + 1) (applyML p v_min L g) z = innerL p v_min L g (applyMLAdj p v_min L z) ∧
      (InWaveletSpace L g → InWaveletSpace (L + 1) (applyML p v_min L g)) ∧
      normSqL p v_min L g - normSqL p v_min (L + 1) (applyML p v_min L g) =
        (1 / (3 ^ (L + 2) : ℝ)) * ∑ u : ZMod (3 ^ (L + 2)),
          syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) * mlVar p v_min L g u ∧
      normSqL p v_min (L + 1) (applyML p v_min L g) ≤ normSqL p v_min L g) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L k : ℕ),
      InWaveletSpace L (physWavelet3 p v_min L) ∧
      applyMLIter p v_min L k (physWavelet3 p v_min L) = physWavelet3 p v_min (L + k)) ∧
    (∀ (f : ℝ → ℝ), ConvexOn ℝ (Set.Ici 0) f →
      ∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ),
        condFDiv3 f p v_min (L + 1) ≤ condFDiv3 f p v_min L) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ),
      deltaL3 p v_min (L + 1) ≤ deltaL3 p v_min L ∧
      chiSqCond3 p v_min (L + 1) ≤ chiSqCond3 p v_min L ∧
      hellSqCond3 p v_min (L + 1) ≤ hellSqCond3 p v_min L ∧
      chiSqCond3 p v_min L - chiSqCond3 p v_min (L + 1) =
        (1 / (3 ^ (L + 1) : ℝ)) * ∑ x : ZMod (3 ^ (L + 1)),
          syrDens3 p v_min (L + 1) x *
            ((1 / 3 : ℝ) * ∑ s : Fin 3, mlVar p v_min L (condRatio3 p v_min L) (lift3 (L + 1) x s))) ∧
    (∀ (p : ℝ), 1 / 3 < p → p < 1 → ∀ (v_min L0 k : ℕ) (θ : ℝ),
      1 ≤ k → 0 ≤ θ →
      (∀ (L : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ),
        L0 ≤ L → InWaveletSpace L g →
        normSqL p v_min (L + k) (applyMLIter p v_min L k g) ≤ θ ^ 2 * normSqL p v_min L g) →
      (∀ m : ℕ, chiSqCond3 p v_min (L0 + m * k) ≤ (θ ^ 2) ^ m * chiSqCond3 p v_min L0) ∧
      p ^ k ≤ θ ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp0 hp1 v_min L g z
    have hdrop := applyML_lagrange_drop hp0 hp1 v_min L g
    exact ⟨applyML_adjoint hp0 hp1 v_min L g z,
      applyML_inWaveletSpace hp0 hp1 v_min L,
      hdrop.2, by linarith⟩
  · intro p hp0 hp1 v_min L k
    exact ⟨physWavelet3_inWaveletSpace hp0 hp1 v_min L, applyMLIter_physWavelet3 hp0 hp1 v_min L k⟩
  · intro f hf p hp0 hp1 v_min L
    exact condFDiv3_dpi hf hp0 hp1 v_min L
  · intro p hp0 hp1 v_min L
    have hd : deltaL3 p v_min (L + 1) ≤ deltaL3 p v_min L := by
      rw [deltaL3_eq_condFDiv3 hp0 hp1, deltaL3_eq_condFDiv3 hp0 hp1]
      exact condFDiv3_dpi convexOn_kl_f hp0 hp1 v_min L
    have hc : chiSqCond3 p v_min (L + 1) ≤ chiSqCond3 p v_min L :=
      condFDiv3_dpi convexOn_sq_sub_one hp0 hp1 v_min L
    have hh : hellSqCond3 p v_min (L + 1) ≤ hellSqCond3 p v_min L :=
      condFDiv3_dpi convexOn_hell_sq hp0 hp1 v_min L
    exact ⟨hd, hc, hh, chiSqCond3_lagrange_drop hp0 hp1 v_min L⟩
  · intro p hp13 hp1 v_min L0 k θ hk hθ hcontr
    have hp0 : 0 < p := by linarith
    have hnorm_eq : ∀ n : ℕ, normSqL p v_min n (physWavelet3 p v_min n) = chiSqCond3 p v_min n := fun n => by
      unfold normSqL innerL chiSqCond3 condFDiv3 physWavelet3
      congr 1; refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hx : syrDens3 p v_min n (proj3Step n u) = 0
      · simp [hx]
      · have hf : (syrDens3 p v_min n (proj3Step n u) = 0) ↔ False := iff_false_intro hx
        simp only [hf, ↓reduceIte]; ring
    have hdec : ∀ m : ℕ, chiSqCond3 p v_min (L0 + m * k) ≤ (θ ^ 2) ^ m * chiSqCond3 p v_min L0 := by
      intro m
      induction m with
      | zero => simp
      | succ j ih =>
        have hstep := hcontr (L0 + j * k) (physWavelet3 p v_min (L0 + j * k))
          (Nat.le_add_right L0 (j * k)) (physWavelet3_inWaveletSpace hp0 hp1 v_min (L0 + j * k))
        rw [applyMLIter_physWavelet3 hp0 hp1, hnorm_eq, hnorm_eq] at hstep
        have heq : L0 + (j + 1) * k = L0 + j * k + k := by ring
        rw [heq, pow_succ']
        calc chiSqCond3 p v_min (L0 + j * k + k)
            ≤ θ ^ 2 * chiSqCond3 p v_min (L0 + j * k) := hstep
          _ ≤ θ ^ 2 * ((θ ^ 2) ^ j * chiSqCond3 p v_min L0) :=
              mul_le_mul_of_nonneg_left ih (sq_nonneg θ)
          _ = θ ^ 2 * (θ ^ 2) ^ j * chiSqCond3 p v_min L0 := by ring
    refine ⟨hdec, ?_⟩
    -- Prove p^k ≤ θ^2 by comparing against the unconditional exponential floor ((3p-1)^2/3) * p^L
    by_contra hlt
    have hθlt : θ ^ 2 < p ^ k := lt_of_not_ge hlt
    have hpk_pos : 0 < p ^ k := pow_pos hp0 k
    have hq_lt : θ ^ 2 / p ^ k < 1 := (div_lt_one hpk_pos).mpr hθlt
    have hq_nn : 0 ≤ θ ^ 2 / p ^ k := div_nonneg (sq_nonneg θ) (le_of_lt hpk_pos)
    have hfloor_pos : 0 < ((3 * p - 1) ^ 2 / 3) * p ^ L0 := by
      have : 0 < 3 * p - 1 := by linarith
      positivity
    -- Choose m such that (θ^2 / p^k)^m * chiSqCond3(L0) < ((3p-1)^2 / 3) * p^{L0}
    have hchi0_nn : 0 ≤ chiSqCond3 p v_min L0 := by
      rw [← hnorm_eq]; unfold normSqL innerL
      exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun u _ =>
        mul_nonneg (syrDens3_nonneg hp0 hp1 v_min L0 _) (mul_self_nonneg _)))
    -- Use Archimedean property on (1 - q) * m vs C / eps via (1 + δ)^m ≥ 1 + m δ
    set q := θ ^ 2 / p ^ k
    have h1mq : 0 < 1 - q := by linarith
    have hex_m : ∃ m : ℕ, q ^ m * chiSqCond3 p v_min L0 < ((3 * p - 1) ^ 2 / 3) * p ^ L0 := by
      by_cases hq0 : q = 0
      · refine ⟨1, ?_⟩; simp [hq0, hfloor_pos]
      · have hqpos : 0 < q := lt_of_le_of_ne hq_nn (Ne.symm hq0)
        set δ := q⁻¹ - 1
        have hδ : 0 < δ := by
          dsimp only [δ]
          have : 1 < q⁻¹ := (one_lt_inv₀ hqpos).mpr hq_lt
          linarith
        obtain ⟨m, hm⟩ := exists_nat_gt (chiSqCond3 p v_min L0 / (((3 * p - 1) ^ 2 / 3) * p ^ L0 * δ))
        refine ⟨m, ?_⟩
        have hbern : 1 + (m : ℝ) * δ ≤ (1 + δ) ^ m := one_add_mul_le_pow (by linarith) m
        have h1d : 1 + δ = q⁻¹ := by dsimp only [δ]; ring
        rw [h1d, inv_pow] at hbern
        have hqm_pos : 0 < q ^ m := pow_pos hqpos m
        have hqm_le : q ^ m ≤ (1 + (m : ℝ) * δ)⁻¹ := by
          rw [le_inv_comm₀ hqm_pos (by positivity)]
          exact hbern
        have hlt_inv : (1 + (m : ℝ) * δ)⁻¹ * chiSqCond3 p v_min L0 < ((3 * p - 1) ^ 2 / 3) * p ^ L0 := by
          have hden_pos : 0 < 1 + (m : ℝ) * δ := by positivity
          rw [inv_mul_eq_div, div_lt_iff₀ hden_pos]
          have hmul : chiSqCond3 p v_min L0 < ((3 * p - 1) ^ 2 / 3) * p ^ L0 * ((m : ℝ) * δ) := by
            have := (div_lt_iff₀ (mul_pos hfloor_pos hδ)).mp hm
            linarith
          nlinarith
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hqm_le hchi0_nn) hlt_inv
    rcases hex_m with ⟨m, hm⟩
    have hfl := (pure_algebra_f_divergence_sandwich_stratum_law_and_stage647_reduction.2.2.2.2.1
      p hp13 hp1 v_min (L0 + m * k))
    have hup := hdec m
    have hpow_eq : p ^ (L0 + m * k) = p ^ L0 * (p ^ k) ^ m := by
      rw [pow_add, mul_comm m k, pow_mul]
    rw [hpow_eq] at hfl
    have hpkm_pos : 0 < (p ^ k) ^ m := pow_pos hpk_pos m
    have hdiv_le : ((3 * p - 1) ^ 2 / 3) * p ^ L0 ≤ q ^ m * chiSqCond3 p v_min L0 := by
      have h1 : ((3 * p - 1) ^ 2 / 3) * p ^ L0 * (p ^ k) ^ m ≤ (θ ^ 2) ^ m * chiSqCond3 p v_min L0 := by
        linarith
      have h2 : (θ ^ 2) ^ m = q ^ m * (p ^ k) ^ m := by
        dsimp only [q]; rw [div_pow, div_mul_cancel₀ _ (ne_of_gt hpkm_pos)]
      rw [h2] at h1
      nlinarith
    linarith


/-!
## Section 3 (`[MX3A / MY3A / NA3A]`): Formal Barrier `#63` (`#63A` `O(9^{-L})` Spectral-Gap Collapse & `#63B` `1`-Fiber Delta / `2`-Ray Even-Wavelet Non-Contraction + Spike Blowup), Formal Barrier `#64`, & Exact Invariant Doubling Subspace `W_L^{dbl}`
-/

/-- Explicit bounded `(4x + 1)`-cycle cosine wavelet `g_cyc(y) = cos(2π τ_{L+1}(y) / 3^{L+1})`. -/
noncomputable def cycWave (L : ℕ) (y : ZMod (3 ^ (L + 1))) : ℝ :=
  Real.cos (2 * Real.pi * ((cycleIdx (L + 1) y).val : ℝ) / (3 ^ (L + 1) : ℝ))

/-- Explicit `1`-fiber `[+2, -1, -1]` delta wavelet centered at `x0 : ZMod (3^(L + 1))`. -/
def deltaWavelet (L : ℕ) (x0 : ZMod (3 ^ (L + 1))) (y : ZMod (3 ^ (L + 1))) : ℝ :=
  if proj3Step L y = proj3Step L x0 then (if y = x0 then 2 else -1) else 0

/-- Canonical `[+2, -1, -1]` even-wavelet profile on `ZMod 3`. -/
def evenWaveletMod3 (s : ZMod 3) : ℝ :=
  if s = 0 then 2 else -1

/-- Exact doubling-symmetry subspace `g(2 u) = g(u)` on `u ≢ 0 (mod 3), 2^{v_min} u ≢ 1 (mod 3)` (`[NA3A]`). -/
def InDoublingSpace (v_min L : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ) : Prop :=
  ∀ u : ZMod (3 ^ (L + 1)), u.val % 3 ≠ 0 → (2 ^ v_min * u.val) % 3 ≠ 1 → g (2 * u) = g u

/-- Exact invariant doubling-wavelet subspace `W_L^{dbl} = W_L ∩ InDoublingSpace` (`[NA3A]`). -/
def InDoublingWaveletSpace (v_min L : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ) : Prop :=
  InWaveletSpace L g ∧ InDoublingSpace v_min L g

/-- Peak-isolation condition at `x_*` (`h_L(x_*)` dominates globally and `h_L(A^s(x_*)) / h_L(x_*) → 0`
along backward/forward cycle shifts `s ≠ 0`), capturing the regime of Barrier `#63B`. -/
def PeakIsolatedAtFixedPt (p : ℝ) (v_min : ℕ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (y : ZMod (3 ^ L)),
    syrDens3 p v_min L y ≤ C * syrDens3 p v_min L (syrFixedPt v_min L)) ∧
  (∀ (s : ℕ), 1 ≤ s → ∀ ε : ℝ, 0 < ε → ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L →
    syrDens3 p v_min L (aff4Iter L s (syrFixedPt v_min L)) ≤
      ε * syrDens3 p v_min L (syrFixedPt v_min L) ∧
    syrDens3 p v_min L (aff4InvIter L s (syrFixedPt v_min L)) ≤
      ε * syrDens3 p v_min L (syrFixedPt v_min L))

/-! ### Elementary Trigonometric & Finite Second-Moment Lemmas for Barrier `#63A` -/

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]; ring

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  have h : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
  rw [h, Real.cos_add_pi, Real.cos_pi_div_three]; ring

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  have h : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
  rw [h, Real.sin_add_pi, Real.sin_pi_div_three]

private lemma cos_sum_three_thirds (θ : ℝ) :
    Real.cos θ + Real.cos (θ + 2 * Real.pi / 3) + Real.cos (θ + 4 * Real.pi / 3) = 0 := by
  rw [Real.cos_add, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three,
    cos_four_pi_div_three, sin_four_pi_div_three]
  ring

private lemma cos_sq_sum_three_thirds (θ : ℝ) :
    (Real.cos θ) ^ 2 + (Real.cos (θ + 2 * Real.pi / 3)) ^ 2 +
      (Real.cos (θ + 4 * Real.pi / 3)) ^ 2 = 3 / 2 := by
  rw [Real.cos_add, Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three,
    cos_four_pi_div_three, sin_four_pi_div_three]
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpyth : (Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  nlinarith

private lemma abs_sin_le_abs_self (x : ℝ) : |Real.sin x| ≤ |x| := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → |Real.sin y| ≤ y := fun y hy => by
    rw [abs_le]
    refine ⟨?_, Real.sin_le hy⟩
    by_cases hy1 : y ≤ 1
    · have hpi : y ≤ Real.pi := le_trans hy1 (by linarith [Real.two_le_pi])
      have h0 : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy hpi
      linarith
    · have hgt : 1 < y := lt_of_not_ge hy1
      linarith [Real.neg_one_le_sin y]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact hnonneg x hx
  · have hnx : 0 ≤ -x := by linarith
    rw [abs_of_neg hx, ← abs_neg (Real.sin x), ← Real.sin_neg]
    exact hnonneg (-x) hnx

private lemma abs_cos_sub_cos_le_abs (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  rw [Real.cos_sub_cos]
  have h1 : |(-2 : ℝ) * Real.sin ((a + b) / 2) * Real.sin ((a - b) / 2)| =
      2 * |Real.sin ((a + b) / 2)| * |Real.sin ((a - b) / 2)| := by
    rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  rw [h1]
  have hs1 : |Real.sin ((a + b) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have hs2 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := abs_sin_le_abs_self _
  have hhalf : |(a - b) / 2| = |a - b| / 2 := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
  rw [hhalf] at hs2
  have hnn : 0 ≤ |Real.sin ((a - b) / 2)| := abs_nonneg _
  nlinarith

private lemma cos_two_pi_mod (n M : ℕ) (hM : 0 < M) :
    Real.cos (2 * Real.pi * ((n % M : ℕ) : ℝ) / (M : ℝ)) =
      Real.cos (2 * Real.pi * (n : ℝ) / (M : ℝ)) := by
  have hdm : (n : ℝ) = (M : ℝ) * ((n / M : ℕ) : ℝ) + ((n % M : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n M).symm
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have harg : 2 * Real.pi * (n : ℝ) / (M : ℝ) =
      2 * Real.pi * ((n % M : ℕ) : ℝ) / (M : ℝ) + ((n / M : ℕ) : ℤ) * (2 * Real.pi) := by
    rw [hdm]; simp only [Int.cast_natCast]; field_simp; ring
  rw [harg, Real.cos_add_int_mul_two_pi]

/-- Exact finite geometric second-moment bound (pure algebra, zero topology):
`∀ x ∈ [0, 1), M ≥ 1, ∑ k < M, k^2 x^k ≤ x (1 + x) / (1 - x)^3`. -/
private lemma finite_geom_second_moment_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (M : ℕ) :
    ∑ k ∈ Finset.range M, ((k : ℝ) ^ 2) * x ^ k ≤ x * (1 + x) / (1 - x) ^ 3 := by
  have h1x : 0 < 1 - x := by linarith
  have hS0 : ∑ k ∈ Finset.range M, x ^ k ≤ 1 / (1 - x) := by
    have hgeom : (1 - x) * ∑ k ∈ Finset.range M, x ^ k = 1 - x ^ M := by
      have := mul_geom_sum x M
      linarith
    have hxn : 0 ≤ x ^ M := pow_nonneg hx0 M
    have hle : (1 - x) * ∑ k ∈ Finset.range M, x ^ k ≤ 1 := by linarith
    rw [le_div_iff₀ h1x]; linarith
  have hS1 : ∑ k ∈ Finset.range M, (k : ℝ) * x ^ k ≤ x / (1 - x) ^ 2 := by
    cases M with
    | zero => simp; positivity
    | succ m =>
      have htele : (1 - x) * ∑ k ∈ Finset.range (m + 1), (k : ℝ) * x ^ k =
          (∑ k ∈ Finset.range m, x ^ (k + 1)) - (m : ℝ) * x ^ (m + 1) := by
        have h1 : ∑ k ∈ Finset.range (m + 1), (k : ℝ) * x ^ k =
            ∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * x ^ (k + 1) := by
          rw [Finset.sum_range_succ']; simp
        have h2 : x * ∑ k ∈ Finset.range (m + 1), (k : ℝ) * x ^ k =
            (∑ k ∈ Finset.range m, (k : ℝ) * x ^ (k + 1)) + (m : ℝ) * x ^ (m + 1) := by
          rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl (fun k _ => by rw [pow_succ']; ring)
          · rw [pow_succ']; ring
        have hdiff : (∑ k ∈ Finset.range m, ((k + 1 : ℕ) : ℝ) * x ^ (k + 1)) -
            (∑ k ∈ Finset.range m, (k : ℝ) * x ^ (k + 1)) =
            ∑ k ∈ Finset.range m, x ^ (k + 1) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun k _ => by push_cast; ring)
        linarith
      have hpull : ∑ k ∈ Finset.range m, x ^ (k + 1) = x * ∑ k ∈ Finset.range m, x ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => by rw [pow_succ'])
      have hsub_le : (1 - x) * ∑ k ∈ Finset.range (m + 1), (k : ℝ) * x ^ k ≤
          x * ∑ k ∈ Finset.range m, x ^ k := by
        have hnn : 0 ≤ (m : ℝ) * x ^ (m + 1) := by positivity
        linarith
      have hS0m : ∑ k ∈ Finset.range m, x ^ k ≤ 1 / (1 - x) := by
        have hgeom : (1 - x) * ∑ k ∈ Finset.range m, x ^ k = 1 - x ^ m := by
          have := mul_geom_sum x m; linarith
        have hle : (1 - x) * ∑ k ∈ Finset.range m, x ^ k ≤ 1 := by linarith [pow_nonneg hx0 m]
        rw [le_div_iff₀ h1x]; linarith
      have hbound : (1 - x) * ∑ k ∈ Finset.range (m + 1), (k : ℝ) * x ^ k ≤ x / (1 - x) := by
        calc (1 - x) * ∑ k ∈ Finset.range (m + 1), (k : ℝ) * x ^ k
            ≤ x * ∑ k ∈ Finset.range m, x ^ k := hsub_le
          _ ≤ x * (1 / (1 - x)) := mul_le_mul_of_nonneg_left hS0m hx0
          _ = x / (1 - x) := by ring
      rw [le_div_iff₀ (pow_pos h1x 2)]
      have : (∑ k ∈ Finset.range (m + 1), (k : ℝ) * x ^ k) * (1 - x) ^ 2 =
          ((1 - x) * ∑ k ∈ Finset.range (m + 1), (k : ℝ) * x ^ k) * (1 - x) := by ring
      rw [this]
      exact (le_div_iff₀ h1x).mp hbound
  cases M with
  | zero => simp; positivity
  | succ m =>
    have htele2 : (1 - x) * ∑ k ∈ Finset.range (m + 1), ((k : ℝ) ^ 2) * x ^ k =
        (∑ k ∈ Finset.range m, (2 * (k : ℝ) + 1) * x ^ (k + 1)) - ((m : ℝ) ^ 2) * x ^ (m + 1) := by
      have h1 : ∑ k ∈ Finset.range (m + 1), ((k : ℝ) ^ 2) * x ^ k =
          ∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) ^ 2) * x ^ (k + 1) := by
        rw [Finset.sum_range_succ']; simp
      have h2 : x * ∑ k ∈ Finset.range (m + 1), ((k : ℝ) ^ 2) * x ^ k =
          (∑ k ∈ Finset.range m, ((k : ℝ) ^ 2) * x ^ (k + 1)) + ((m : ℝ) ^ 2) * x ^ (m + 1) := by
        rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl (fun k _ => by rw [pow_succ']; ring)
        · rw [pow_succ']; ring
      have hdiff : (∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) ^ 2) * x ^ (k + 1)) -
          (∑ k ∈ Finset.range m, ((k : ℝ) ^ 2) * x ^ (k + 1)) =
          ∑ k ∈ Finset.range m, (2 * (k : ℝ) + 1) * x ^ (k + 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun k _ => by push_cast; ring)
      linarith
    have hsplit : ∑ k ∈ Finset.range m, (2 * (k : ℝ) + 1) * x ^ (k + 1) =
        2 * x * (∑ k ∈ Finset.range m, (k : ℝ) * x ^ k) + x * (∑ k ∈ Finset.range m, x ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => by rw [pow_succ']; ring)
    have hS0m : ∑ k ∈ Finset.range m, x ^ k ≤ 1 / (1 - x) := by
      have hgeom : (1 - x) * ∑ k ∈ Finset.range m, x ^ k = 1 - x ^ m := by
        have := mul_geom_sum x m; linarith
      rw [le_div_iff₀ h1x]; linarith [pow_nonneg hx0 m]
    have hS1m : ∑ k ∈ Finset.range m, (k : ℝ) * x ^ k ≤ x / (1 - x) ^ 2 := by
      have hle_sub : ∑ k ∈ Finset.range m, (k : ℝ) * x ^ k ≤
          ∑ k ∈ Finset.range (m + 1), (k : ℝ) * x ^ k := by
        rw [Finset.sum_range_succ]; linarith [show 0 ≤ (m : ℝ) * x ^ m by positivity]
      exact le_trans hle_sub hS1
    have hbound2 : (1 - x) * ∑ k ∈ Finset.range (m + 1), ((k : ℝ) ^ 2) * x ^ k ≤
        x * (1 + x) / (1 - x) ^ 2 := by
      have hnn : 0 ≤ ((m : ℝ) ^ 2) * x ^ (m + 1) := by positivity
      calc (1 - x) * ∑ k ∈ Finset.range (m + 1), ((k : ℝ) ^ 2) * x ^ k
          ≤ ∑ k ∈ Finset.range m, (2 * (k : ℝ) + 1) * x ^ (k + 1) := by linarith
        _ = 2 * x * (∑ k ∈ Finset.range m, (k : ℝ) * x ^ k) + x * (∑ k ∈ Finset.range m, x ^ k) := hsplit
        _ ≤ 2 * x * (x / (1 - x) ^ 2) + x * (1 / (1 - x)) :=
            add_le_add (mul_le_mul_of_nonneg_left hS1m (by positivity))
              (mul_le_mul_of_nonneg_left hS0m hx0)
        _ = x * (1 + x) / (1 - x) ^ 2 := by field_simp; ring
    rw [le_div_iff₀ (pow_pos h1x 3)]
    have hfac : (∑ k ∈ Finset.range (m + 1), ((k : ℝ) ^ 2) * x ^ k) * (1 - x) ^ 3 =
        ((1 - x) * ∑ k ∈ Finset.range (m + 1), ((k : ℝ) ^ 2) * x ^ k) * (1 - x) ^ 2 := by ring
    rw [hfac]
    exact (le_div_iff₀ (pow_pos h1x 2)).mp hbound2

private lemma cycWave_props {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    InWaveletSpace L (cycWave L) ∧
    (∀ y : ZMod (3 ^ (L + 1)), |cycWave L y| ≤ 1) ∧
    normSqL p v_min L (cycWave L) = 1 / 2 := by
  have hlift_cos : ∀ (x : ZMod (3 ^ L)) (s : Fin 3),
      cycWave L (lift3 L x s) =
        Real.cos (2 * Real.pi * ((cycleIdx (L + 1) (lift3 L x 0)).val : ℝ) / (3 ^ (L + 1) : ℝ) +
          (s.val : ℝ) * (2 * Real.pi / 3)) := fun x s => by
    unfold cycWave
    have hl : lift3 L x s = lift3 L x 0 + ((s.val * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) := by
      apply ZMod.val_injective
      rw [lift3_val]
      have hc : lift3 L x 0 + ((s.val * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) =
          ((x.val + s.val * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) := by
        unfold lift3; simp only [Fin.val_zero, zero_mul, add_zero, Nat.cast_add]
      rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt]
      have hx := x.val_lt; have hs := s.isLt; rw [pow_succ']; nlinarith
    have h3c : (3 ^ (L + 1) : ℝ) = ((3 ^ (L + 1) : ℕ) : ℝ) := by push_cast; rfl
    rw [hl, cycleIdx_fiber_shift_val, h3c, cos_two_pi_mod _ (3 ^ (L + 1)) (Nat.pow_pos (by decide))]
    congr 1
    have h3ne : (3 ^ L : ℝ) ≠ 0 := by positivity
    push_cast; rw [pow_succ' (3 : ℝ) L]; field_simp; ring
  have hW : InWaveletSpace L (cycWave L) := by
    intro x
    rw [Fin.sum_univ_three, hlift_cos x 0, hlift_cos x 1, hlift_cos x 2]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      zero_mul, add_zero, one_mul]
    have h4 : (2 : ℝ) * (2 * Real.pi / 3) = 4 * Real.pi / 3 := by ring
    rw [h4]
    exact cos_sum_three_thirds _
  have hbd : ∀ y : ZMod (3 ^ (L + 1)), |cycWave L y| ≤ 1 := fun y => Real.abs_cos_le_one _
  have hnorm : normSqL p v_min L (cycWave L) = 1 / 2 := by
    unfold normSqL innerL
    rw [sum_zmod_fibers L]
    have hfib : ∀ x : ZMod (3 ^ L),
        ∑ s : Fin 3, syrDens3 p v_min L (proj3Step L (lift3 L x s)) *
          (cycWave L (lift3 L x s) * cycWave L (lift3 L x s)) =
        (3 / 2 : ℝ) * syrDens3 p v_min L x := fun x => by
      simp only [proj3Step_lift3, ← Finset.mul_sum]
      rw [Fin.sum_univ_three, hlift_cos x 0, hlift_cos x 1, hlift_cos x 2]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
        zero_mul, add_zero, one_mul, ← sq]
      have h4 : (2 : ℝ) * (2 * Real.pi / 3) = 4 * Real.pi / 3 := by ring
      rw [h4, cos_sq_sum_three_thirds]; ring
    rw [Finset.sum_congr rfl (fun x _ => hfib x), ← Finset.mul_sum, syrDens3_sum hp0 hp1, pow_succ']
    have h3ne : (3 ^ L : ℝ) ≠ 0 := by positivity
    field_simp
  exact ⟨hW, hbd, hnorm⟩

/-- **Barrier `#63A` Exact `O(9^{-L})` Spectral-Gap Collapse (100% Unconditional!)**:
`∀ p ∈ (0, 1), v_min, L`, `1 - ‖M_L g_cyc‖_{L+1}^2 / ‖g_cyc‖_L^2 ≤ (8 π^2 / 9^{L+1}) · r^2(1+r^2)/(1-r^2)^3`. -/
private lemma barrier63A_cycWave_drop {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    let r := 1 - p
    1 - normSqL p v_min (L + 1) (applyML p v_min L (cycWave L)) / normSqL p v_min L (cycWave L) ≤
      (8 * Real.pi ^ 2 / (9 ^ (L + 1) : ℝ)) * (r ^ 2 * (1 + r ^ 2) / (1 - r ^ 2) ^ 3) := by
  intro r
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hnorm : normSqL p v_min L (cycWave L) = 1 / 2 := (cycWave_props hp0 hp1 v_min L).2.2
  have hdrop := (applyML_lagrange_drop hp0 hp1 v_min L (cycWave L)).2
  have h1sub : 1 - normSqL p v_min (L + 1) (applyML p v_min L (cycWave L)) /
      normSqL p v_min L (cycWave L) =
      2 * ((1 / (3 ^ (L + 2) : ℝ)) * ∑ u : ZMod (3 ^ (L + 2)),
        syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) * mlVar p v_min L (cycWave L) u) := by
    rw [← hdrop, hnorm]; ring
  rw [h1sub]
  -- Bound mlVar u ≤ (4 π^2 / 9^{L+1}) * ∑ t, mlWeight u t * t^2
  have hvar_le : ∀ u : ZMod (3 ^ (L + 2)),
      mlVar p v_min L (cycWave L) u ≤
        (4 * Real.pi ^ 2 / (9 ^ (L + 1) : ℝ)) *
          ∑ t : Fin (3 ^ (L + 1)), mlWeight p v_min L u t * ((t.val : ℝ) ^ 2) := fun u => by
    by_cases hu0 : u.val % 3 = 0
    · simp [mlVar, mlWeight, hu0]
    · set y := phi3 (L + 1) (v0Mod3 v_min u.val) u
      set c := cycWave L y
      set m := applyML p v_min L (cycWave L) u
      have hvar_min : mlVar p v_min L (cycWave L) u ≤
          ∑ t : Fin (3 ^ (L + 1)), mlWeight p v_min L u t * (cycWave L (aff4Iter (L + 1) t.val y) - c) ^ 2 := by
        have hdiff : (∑ t : Fin (3 ^ (L + 1)), mlWeight p v_min L u t *
              (cycWave L (aff4Iter (L + 1) t.val y) - c) ^ 2) -
            mlVar p v_min L (cycWave L) u = (m - c) ^ 2 := by
          unfold mlVar
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ t : Fin (3 ^ (L + 1)),
              mlWeight p v_min L u t * (cycWave L (aff4Iter (L + 1) t.val y) - c) ^ 2 -
              mlWeight p v_min L u t * (cycWave L (aff4Iter (L + 1) t.val y) - m) ^ 2 =
              2 * (m - c) * (mlWeight p v_min L u t * cycWave L (aff4Iter (L + 1) t.val y)) +
              (c ^ 2 - m ^ 2) * mlWeight p v_min L u t := fun t => by ring
          rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum,
            ← applyML_eq_weighted_sum hp0 hp1 v_min L (cycWave L) u,
            mlWeight_sum_one hp0 hp1 v_min L u hu0]
          dsimp only [m]; ring
        linarith [sq_nonneg (m - c)]
      have hlip : ∀ t : Fin (3 ^ (L + 1)),
          (cycWave L (aff4Iter (L + 1) t.val y) - c) ^ 2 ≤
            (4 * Real.pi ^ 2 / (9 ^ (L + 1) : ℝ)) * ((t.val : ℝ) ^ 2) := fun t => by
        have habs : |cycWave L (aff4Iter (L + 1) t.val y) - c| ≤
            2 * Real.pi * (t.val : ℝ) / (3 ^ (L + 1) : ℝ) := by
          unfold cycWave; dsimp only [c]; unfold cycWave
          have h3c : (3 ^ (L + 1) : ℝ) = ((3 ^ (L + 1) : ℕ) : ℝ) := by push_cast; rfl
          rw [cycleIdx_aff4Iter_val, h3c, cos_two_pi_mod _ (3 ^ (L + 1)) (Nat.pow_pos (by decide)), ← h3c]
          have hle := abs_cos_sub_cos_le_abs
            (2 * Real.pi * (((t.val + (cycleIdx (L + 1) y).val : ℕ) : ℝ)) / (3 ^ (L + 1) : ℝ))
            (2 * Real.pi * ((cycleIdx (L + 1) y).val : ℝ) / (3 ^ (L + 1) : ℝ))
          have hsub : 2 * Real.pi * (((t.val + (cycleIdx (L + 1) y).val : ℕ) : ℝ)) / (3 ^ (L + 1) : ℝ) -
              2 * Real.pi * ((cycleIdx (L + 1) y).val : ℝ) / (3 ^ (L + 1) : ℝ) =
              2 * Real.pi * (t.val : ℝ) / (3 ^ (L + 1) : ℝ) := by push_cast; ring
          have hpi : 0 < Real.pi := Real.pi_pos
          have hnn : 0 ≤ 2 * Real.pi * (t.val : ℝ) / (3 ^ (L + 1) : ℝ) := by positivity
          rw [hsub, abs_of_nonneg hnn] at hle
          exact hle
        have hsq : (cycWave L (aff4Iter (L + 1) t.val y) - c) ^ 2 ≤
            (2 * Real.pi * (t.val : ℝ) / (3 ^ (L + 1) : ℝ)) ^ 2 := by
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (cycWave L (aff4Iter (L + 1) t.val y) - c)]) habs
        have h9 : ((3 ^ (L + 1) : ℝ)) ^ 2 = (9 ^ (L + 1) : ℝ) := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hrw : (2 * Real.pi * (t.val : ℝ) / (3 ^ (L + 1) : ℝ)) ^ 2 =
            (4 * Real.pi ^ 2 / (9 ^ (L + 1) : ℝ)) * ((t.val : ℝ) ^ 2) := by
          rw [div_pow, h9]; ring
        linarith
      calc mlVar p v_min L (cycWave L) u
          ≤ ∑ t : Fin (3 ^ (L + 1)), mlWeight p v_min L u t * (cycWave L (aff4Iter (L + 1) t.val y) - c) ^ 2 := hvar_min
        _ ≤ ∑ t : Fin (3 ^ (L + 1)),
              mlWeight p v_min L u t * ((4 * Real.pi ^ 2 / (9 ^ (L + 1) : ℝ)) * ((t.val : ℝ) ^ 2)) :=
            Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hlip t) (mlWeight_nonneg hp0 hp1 v_min L u t))
        _ = (4 * Real.pi ^ 2 / (9 ^ (L + 1) : ℝ)) *
              ∑ t : Fin (3 ^ (L + 1)), mlWeight p v_min L u t * ((t.val : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun t _ => by ring)
  -- Compute exact expectation E_{ν_{L+1}}[∑ t, mlWeight u t * t^2] = ((1-r^2)/(1-r^{2*3^{L+1}})) ∑ t^2 r^{2t}
  have hexp_t2 : (1 / (3 ^ (L + 2) : ℝ)) * ∑ u : ZMod (3 ^ (L + 2)),
      syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) *
        (∑ t : Fin (3 ^ (L + 1)), mlWeight p v_min L u t * ((t.val : ℝ) ^ 2)) =
      ((1 - r ^ 2) / (1 - r ^ (2 * 3 ^ (L + 1)))) *
        ∑ t : Fin (3 ^ (L + 1)), ((t.val : ℝ) ^ 2) * (r ^ 2) ^ t.val := by
    set F : ZMod (3 ^ (L + 1)) → ℝ := fun y =>
      (1 - r ^ (2 * 3 ^ (L + 1)))⁻¹ * ∑ t : Fin (3 ^ (L + 1)),
        r ^ (2 * t.val) * syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) t.val y)) * ((t.val : ℝ) ^ 2)
    have hsplit : ∀ u : ZMod (3 ^ (L + 2)),
        syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) *
          (∑ t : Fin (3 ^ (L + 1)), mlWeight p v_min L u t * ((t.val : ℝ) ^ 2)) =
        (if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 = 1 then 3 * p * F (phi3 (L + 1) v_min u) else 0) +
        (if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1 then 3 * p * r * F (phi3 (L + 1) (v_min + 1) u) else 0) := fun u => by
      by_cases hu0 : u.val % 3 = 0
      · simp [mlWeight, hu0]
      · have hπ0 : (proj3Step (L + 1) u).val % 3 ≠ 0 := by
          rw [proj3Step_mod3 (L + 1) (by omega)]; exact hu0
        have hπ_mod : (2 ^ v_min * (proj3Step (L + 1) u).val) % 3 = (2 ^ v_min * u.val) % 3 := by
          rw [Nat.mul_mod, proj3Step_mod3 (L + 1) (by omega), ← Nat.mul_mod]
        have hf0 : (u.val % 3 = 0) ↔ False := iff_false_intro hu0
        have hfπ : ((proj3Step (L + 1) u).val % 3 = 0) ↔ False := iff_false_intro hπ0
        have hsum_F : ∑ t : Fin (3 ^ (L + 1)), mlWeight p v_min L u t * ((t.val : ℝ) ^ 2) =
            F (phi3 (L + 1) (v0Mod3 v_min u.val) u) /
            res4 L r (syrDens3 p v_min L) (phi3 L (v0Mod3 v_min u.val) (proj3Step (L + 1) u)) := by
          unfold mlWeight; dsimp only [F]
          rw [← proj3Step_phi3 L (v0Mod3 v_min u.val) u (v0Mod3_cond v_min u.val hu0)]
          simp only [hf0, ↓reduceIte, div_mul_eq_mul_div, ← Finset.sum_div, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl (fun t _ => by dsimp only [r]; ring)
        rw [hsum_F]
        have hres_ne : res4 L r (syrDens3 p v_min L) (phi3 L (v0Mod3 v_min u.val) (proj3Step (L + 1) u)) ≠ 0 :=
          ne_of_gt (res4_syrDens3_pos hp0 hp1 v_min L _)
        by_cases h1 : (2 ^ v_min * u.val) % 3 = 1
        · have ht1 : ((2 ^ v_min * u.val) % 3 = 1) ↔ True := iff_true_intro h1
          have ht1π : ((2 ^ v_min * (proj3Step (L + 1) u).val) % 3 = 1) ↔ True :=
            iff_true_intro (by rw [hπ_mod]; exact h1)
          have hv0 : v0Mod3 v_min u.val = v_min := by unfold v0Mod3; simp only [ht1, ↓reduceIte]
          rw [hv0] at hres_ne ⊢
          have hd : syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) =
              3 * p * res4 L r (syrDens3 p v_min L) (phi3 L v_min (proj3Step (L + 1) u)) := by
            simp only [syrDens3, hfπ, ht1π, ↓reduceIte]; rfl
          simp only [hu0, h1, ne_eq, not_false_eq_true, and_self, ↓reduceIte, not_true_eq_false, and_false, add_zero]
          rw [hd]; field_simp
        · have hf1 : ((2 ^ v_min * u.val) % 3 = 1) ↔ False := iff_false_intro h1
          have hf1π : ((2 ^ v_min * (proj3Step (L + 1) u).val) % 3 = 1) ↔ False :=
            iff_false_intro (by rw [hπ_mod]; exact h1)
          have hv0 : v0Mod3 v_min u.val = v_min + 1 := by unfold v0Mod3; simp only [hf1, ↓reduceIte]
          rw [hv0] at hres_ne ⊢
          have hd : syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) =
              3 * p * r * res4 L r (syrDens3 p v_min L) (phi3 L (v_min + 1) (proj3Step (L + 1) u)) := by
            simp only [syrDens3, hfπ, hf1π, ↓reduceIte]; rfl
          simp only [hu0, h1, ne_eq, not_false_eq_true, and_false, ↓reduceIte, and_self, zero_add]
          rw [hd]; field_simp
    rw [Finset.sum_congr rfl (fun u _ => hsplit u), Finset.sum_add_distrib,
      stratum_sum_eq (L + 1) v_min (fun y => 3 * p * F y),
      stratum2_sum_eq (L + 1) v_min (fun y => 3 * p * r * F y)]
    have hpull1 : ∑ y : ZMod (3 ^ (L + 1)), 3 * p * F y = 3 * p * ∑ y : ZMod (3 ^ (L + 1)), F y :=
      (Finset.mul_sum ..).symm
    have hpull2 : ∑ y : ZMod (3 ^ (L + 1)), 3 * p * r * F y = 3 * p * r * ∑ y : ZMod (3 ^ (L + 1)), F y :=
      (Finset.mul_sum ..).symm
    rw [hpull1, hpull2]
    have hsumF : ∑ y : ZMod (3 ^ (L + 1)), F y =
        (1 - r ^ (2 * 3 ^ (L + 1)))⁻¹ * (3 ^ (L + 1) : ℝ) *
          ∑ t : Fin (3 ^ (L + 1)), ((t.val : ℝ) ^ 2) * (r ^ 2) ^ t.val := by
      dsimp only [F]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hinner : ∀ t : Fin (3 ^ (L + 1)),
          ∑ y : ZMod (3 ^ (L + 1)),
            r ^ (2 * t.val) * syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) t.val y)) * ((t.val : ℝ) ^ 2) =
          (3 ^ (L + 1) : ℝ) * (((t.val : ℝ) ^ 2) * (r ^ 2) ^ t.val) := fun t => by
        have hpull : ∑ y : ZMod (3 ^ (L + 1)),
            r ^ (2 * t.val) * syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) t.val y)) * ((t.val : ℝ) ^ 2) =
            (((t.val : ℝ) ^ 2) * (r ^ 2) ^ t.val) *
              ∑ y : ZMod (3 ^ (L + 1)), syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) t.val y)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by rw [pow_mul]; ring)
        rw [hpull, Fintype.sum_bijective (aff4Iter (L + 1) t.val) (aff4Iter_bijective (L + 1) t.val)
          _ (fun z => syrDens3 p v_min L (proj3Step L z)) (fun _ => rfl)]
        have hsum_h : ∑ z : ZMod (3 ^ (L + 1)), syrDens3 p v_min L (proj3Step L z) = (3 ^ (L + 1) : ℝ) := by
          rw [sum_zmod_fibers L]
          simp only [proj3Step_lift3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat, ← Finset.mul_sum, syrDens3_sum hp0 hp1, pow_succ']
        rw [hsum_h, mul_comm]
      rw [Finset.sum_congr rfl (fun t _ => hinner t), ← Finset.mul_sum, mul_assoc]
    rw [hsumF]
    have hpr : 3 * p + 3 * p * r = 3 * (1 - r ^ 2) := by dsimp only [r]; ring
    have h3pow : (3 ^ (L + 2) : ℝ) = 3 * (3 ^ (L + 1) : ℝ) := by rw [pow_succ']
    have h3ne : (3 ^ (L + 1) : ℝ) ≠ 0 := by positivity
    have hden_ne : 1 - r ^ (2 * 3 ^ (L + 1)) ≠ 0 :=
      ne_of_gt (one_sub_pow_pos (le_of_lt hr0) hr1 (by have := Nat.pow_pos (a := 3) (n := L + 1) (by decide); omega))
    calc (1 / (3 ^ (L + 2) : ℝ)) *
          (3 * p * ((1 - r ^ (2 * 3 ^ (L + 1)))⁻¹ * (3 ^ (L + 1) : ℝ) *
              ∑ t : Fin (3 ^ (L + 1)), ((t.val : ℝ) ^ 2) * (r ^ 2) ^ t.val) +
           3 * p * r * ((1 - r ^ (2 * 3 ^ (L + 1)))⁻¹ * (3 ^ (L + 1) : ℝ) *
              ∑ t : Fin (3 ^ (L + 1)), ((t.val : ℝ) ^ 2) * (r ^ 2) ^ t.val))
        = (1 / (3 * (3 ^ (L + 1) : ℝ))) * (3 * (1 - r ^ 2)) *
            (1 - r ^ (2 * 3 ^ (L + 1)))⁻¹ * (3 ^ (L + 1) : ℝ) *
            ∑ t : Fin (3 ^ (L + 1)), ((t.val : ℝ) ^ 2) * (r ^ 2) ^ t.val := by rw [h3pow, ← hpr]; ring
      _ = ((1 - r ^ 2) / (1 - r ^ (2 * 3 ^ (L + 1)))) *
            ∑ t : Fin (3 ^ (L + 1)), ((t.val : ℝ) ^ 2) * (r ^ 2) ^ t.val := by field_simp
  -- Combine variance bound + finite second-moment bound + (1 - r^2) / (1 - r^{2 * 3^{L+1}}) ≤ 1
  have hsum_le : 2 * ((1 / (3 ^ (L + 2) : ℝ)) * ∑ u : ZMod (3 ^ (L + 2)),
      syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) * mlVar p v_min L (cycWave L) u) ≤
      (8 * Real.pi ^ 2 / (9 ^ (L + 1) : ℝ)) *
        (((1 - r ^ 2) / (1 - r ^ (2 * 3 ^ (L + 1)))) *
          ∑ t : Fin (3 ^ (L + 1)), ((t.val : ℝ) ^ 2) * (r ^ 2) ^ t.val) := by
    rw [← hexp_t2]
    have hfac : (8 * Real.pi ^ 2 / (9 ^ (L + 1) : ℝ)) *
        ((1 / (3 ^ (L + 2) : ℝ)) * ∑ u : ZMod (3 ^ (L + 2)),
          syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) *
            ∑ t : Fin (3 ^ (L + 1)), mlWeight p v_min L u t * ((t.val : ℝ) ^ 2)) =
        2 * ((1 / (3 ^ (L + 2) : ℝ)) * ∑ u : ZMod (3 ^ (L + 2)),
          syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) *
            ((4 * Real.pi ^ 2 / (9 ^ (L + 1) : ℝ)) *
              ∑ t : Fin (3 ^ (L + 1)), mlWeight p v_min L u t * ((t.val : ℝ) ^ 2))) := by
      have hpull : ∑ u : ZMod (3 ^ (L + 2)),
          syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) *
            ((4 * Real.pi ^ 2 / (9 ^ (L + 1) : ℝ)) *
              ∑ t : Fin (3 ^ (L + 1)), mlWeight p v_min L u t * ((t.val : ℝ) ^ 2)) =
          (4 * Real.pi ^ 2 / (9 ^ (L + 1) : ℝ)) *
            ∑ u : ZMod (3 ^ (L + 2)),
              syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) *
                ∑ t : Fin (3 ^ (L + 1)), mlWeight p v_min L u t * ((t.val : ℝ) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun u _ => by ring)
      rw [hpull]; ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left (hvar_le u)
          (syrDens3_nonneg hp0 hp1 v_min (L + 1) _))) (by positivity)) (by norm_num)
  have hfrac_le1 : (1 - r ^ 2) / (1 - r ^ (2 * 3 ^ (L + 1))) ≤ 1 := by
    have hden_pos : 0 < 1 - r ^ (2 * 3 ^ (L + 1)) :=
      one_sub_pow_pos (le_of_lt hr0) hr1 (by have := Nat.pow_pos (a := 3) (n := L + 1) (by decide); omega)
    rw [div_le_one hden_pos]
    have hpow_le : r ^ (2 * 3 ^ (L + 1)) ≤ r ^ 2 :=
      pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1)
        (by have := Nat.pow_pos (a := 3) (n := L + 1) (by decide); omega)
    linarith
  have hm2 : ∑ t : Fin (3 ^ (L + 1)), ((t.val : ℝ) ^ 2) * (r ^ 2) ^ t.val ≤
      r ^ 2 * (1 + r ^ 2) / (1 - r ^ 2) ^ 3 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => ((k : ℝ) ^ 2) * (r ^ 2) ^ k) (3 ^ (L + 1))]
    exact finite_geom_second_moment_le (sq_nonneg r) (by nlinarith) (3 ^ (L + 1))
  have hsum_nn : 0 ≤ ∑ t : Fin (3 ^ (L + 1)), ((t.val : ℝ) ^ 2) * (r ^ 2) ^ t.val :=
    Finset.sum_nonneg (fun t _ => by positivity)
  have hprod_le : ((1 - r ^ 2) / (1 - r ^ (2 * 3 ^ (L + 1)))) *
      ∑ t : Fin (3 ^ (L + 1)), ((t.val : ℝ) ^ 2) * (r ^ 2) ^ t.val ≤
      r ^ 2 * (1 + r ^ 2) / (1 - r ^ 2) ^ 3 :=
    le_trans (mul_le_of_le_one_left hsum_nn hfrac_le1) hm2
  exact le_trans hsum_le (mul_le_mul_of_nonneg_left hprod_le (by positivity))

/-! ### Barrier `#63B`: Exact `1`-Fiber Delta Formula, `[+2, -1, -1]` Parity Invariance, Peak Isolation, & Exponential `L^∞` Spike Blowup -/

private lemma deltaWavelet_props (p : ℝ) (v_min L : ℕ)
    (x0 : ZMod (3 ^ (L + 1))) :
    InWaveletSpace L (deltaWavelet L x0) ∧
    normSqL p v_min L (deltaWavelet L x0) =
      (6 / (3 ^ (L + 1) : ℝ)) * syrDens3 p v_min L (proj3Step L x0) := by
  set b0 := proj3Step L x0
  set s0 : Fin 3 := ⟨x0.val / 3 ^ L, val_div_three_pow_lt L x0⟩
  have hx0_eq : x0 = lift3 L b0 s0 := by
    apply ZMod.val_injective; rw [lift3_val, proj3Step_val]; dsimp only [s0]
    have hdm := Nat.div_add_mod x0.val (3 ^ L); linarith
  have hlift_inj : ∀ s : Fin 3, lift3 L b0 s = x0 ↔ s = s0 := fun s => by
    rw [hx0_eq]; constructor
    · intro h
      have hv := congrArg ZMod.val h; rw [lift3_val, lift3_val] at hv
      have hm : s.val * 3 ^ L = s0.val * 3 ^ L := by omega
      ext; exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) hm
    · rintro rfl; rfl
  have hW : InWaveletSpace L (deltaWavelet L x0) := by
    intro x
    unfold deltaWavelet
    by_cases hx : x = b0
    · subst hx
      dsimp only [b0]
      simp only [proj3Step_lift3, ↓reduceIte]
      have hlift' : ∀ s : Fin 3, (lift3 L (proj3Step L x0) s = x0) ↔ s = s0 := hlift_inj
      simp only [hlift']
      rw [Fin.sum_univ_three]
      rcases Fin.eq_zero_or_eq_succ s0 with hs | ⟨s1, hs⟩
      · rw [hs]; norm_num
      · rcases Fin.eq_zero_or_eq_succ s1 with hs1 | ⟨s2, hs1⟩
        · rw [hs, hs1]; simp only [Fin.succ_zero_eq_one]; norm_num
        · have hs2 : s2 = 0 := Fin.eq_zero s2
          rw [hs, hs1, hs2]; simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]; norm_num
    · have hf : ∀ s : Fin 3, (proj3Step L (lift3 L x s) = proj3Step L x0) ↔ False := fun s => by
        rw [proj3Step_lift3]; exact iff_false_intro hx
      simp only [hf, ↓reduceIte, Finset.sum_const_zero]
  have hnorm : normSqL p v_min L (deltaWavelet L x0) =
      (6 / (3 ^ (L + 1) : ℝ)) * syrDens3 p v_min L b0 := by
    unfold normSqL innerL
    rw [sum_zmod_fibers L]
    have hzero : ∀ x : ZMod (3 ^ L), x ≠ b0 →
        ∑ s : Fin 3, syrDens3 p v_min L (proj3Step L (lift3 L x s)) *
          (deltaWavelet L x0 (lift3 L x s) * deltaWavelet L x0 (lift3 L x s)) = 0 := fun x hx => by
      refine Finset.sum_eq_zero (fun s _ => ?_)
      unfold deltaWavelet
      have hf : (proj3Step L (lift3 L x s) = proj3Step L x0) ↔ False := by
        rw [proj3Step_lift3]; exact iff_false_intro hx
      simp only [hf, ↓reduceIte, mul_zero]
    rw [Fintype.sum_eq_single b0 hzero]
    simp only [proj3Step_lift3, ← Finset.mul_sum]
    have hsum6 : ∑ s : Fin 3, deltaWavelet L x0 (lift3 L b0 s) * deltaWavelet L x0 (lift3 L b0 s) = 6 := by
      unfold deltaWavelet
      dsimp only [b0]
      simp only [proj3Step_lift3, ↓reduceIte]
      have hlift' : ∀ s : Fin 3, (lift3 L (proj3Step L x0) s = x0) ↔ s = s0 := hlift_inj
      simp only [hlift']
      rw [Fin.sum_univ_three]
      rcases Fin.eq_zero_or_eq_succ s0 with hs | ⟨s1, hs⟩
      · rw [hs]; norm_num
      · rcases Fin.eq_zero_or_eq_succ s1 with hs1 | ⟨s2, hs1⟩
        · rw [hs, hs1]; simp only [Fin.succ_zero_eq_one]; norm_num
        · have hs2 : s2 = 0 := Fin.eq_zero s2
          rw [hs, hs1, hs2]; simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]; norm_num
    rw [hsum6]; ring
  exact ⟨hW, hnorm⟩

/-- **Exact Closed-Form `1`-Step Ratio Formula for the `1`-Fiber Delta Wavelet `δ_L^{(x0)}`**
(`100%` unconditional, `∀ p ∈ (0, 1), v_min, L, x0` with `h_L(π x0) > 0`):
`‖M_L δ‖_{L+1}^2 / ‖δ‖_L^2 = ((1 - r^2) / (1 + ρ + ρ^2)) * ∑_{t : Fin (3^L)} r^{4t} h_L(π x0) / res4_L(r, h_L)(A^{-t}(π x0))`,
where `ρ = r^{2 · 3^L}`! -/
private lemma barrier63B_delta_exact_ratio {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (x0 : ZMod (3 ^ (L + 1))) (hx0 : 0 < syrDens3 p v_min L (proj3Step L x0)) :
    let r := 1 - p
    let ρ := r ^ (2 * 3 ^ L)
    normSqL p v_min (L + 1) (applyML p v_min L (deltaWavelet L x0)) /
      normSqL p v_min L (deltaWavelet L x0) =
      ((1 - r ^ 2) / (1 + ρ + ρ ^ 2)) *
        ∑ t : Fin (3 ^ L),
          r ^ (4 * t.val) * syrDens3 p v_min L (proj3Step L x0) /
            res4 L r (syrDens3 p v_min L) (aff4InvIter L t.val (proj3Step L x0)) := by
  intro r ρ
  set b0 := proj3Step L x0
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hρ0 : 0 < ρ := pow_pos hr0 _
  have hρ1 : ρ < 1 := by
    have h1 : 0 < 1 - ρ := one_sub_pow_pos (le_of_lt hr0) hr1
      (by have := Nat.pow_pos (a := 3) (n := L) (by decide); omega)
    linarith
  have h1ρ3 : 1 - r ^ (2 * 3 ^ (L + 1)) = (1 - ρ) * (1 + ρ + ρ ^ 2) := by
    have hpow : r ^ (2 * 3 ^ (L + 1)) = ρ ^ 3 := by
      dsimp only [ρ]; rw [← pow_mul, pow_succ']; ring
    rw [hpow]; ring
  -- Evaluate res4 (L + 1) r (h_L ∘ π * deltaWavelet L x0) on any fiber of z = A^{-t}(b0)
  set F : ZMod (3 ^ (L + 1)) → ℝ :=
    res4 (L + 1) r (fun y => syrDens3 p v_min L (proj3Step L y) * deltaWavelet L x0 y)
  have hF_fiber_sq : ∀ t : Fin (3 ^ L),
      ∑ s : Fin 3, (F (lift3 L (aff4InvIter L t.val b0) s)) ^ 2 =
        6 * (r ^ (2 * t.val) * syrDens3 p v_min L b0) ^ 2 / (1 + ρ + ρ ^ 2) := fun t => by
    set z := aff4InvIter L t.val b0
    have hz_hit : aff4Iter L t.val z = b0 := aff4InvIter_right L t.val b0
    -- For any y with proj3Step L y = z, only indices t + j * 3^L (j : Fin 3) hit fiber b0!
    have hhit_iff : ∀ (y : ZMod (3 ^ (L + 1))) (k : Fin (3 ^ (L + 1))),
        proj3Step L y = z →
        (proj3Step L (aff4Iter (L + 1) k.val y) = b0 ↔ k.val % 3 ^ L = t.val) := fun y k hyz => by
      rw [proj3Step_aff4Iter, hyz, aff4Iter_mod_period L k.val z]
      have hbi := aff4Iter_zero_bijective L
      constructor
      · intro h
        have h1 : aff4Iter L (k.val % 3 ^ L) z = aff4Iter L t.val z := h.trans hz_hit.symm
        -- Use cycleIdx_aff4Iter_val on z
        have hc := congrArg (fun w => (cycleIdx L w).val) h1
        rw [cycleIdx_aff4Iter_val, cycleIdx_aff4Iter_val] at hc
        have hlt1 : k.val % 3 ^ L < 3 ^ L := Nat.mod_lt _ (Nat.pow_pos (by decide))
        have hlt2 : t.val < 3 ^ L := t.isLt
        have hltz : (cycleIdx L z).val < 3 ^ L := (cycleIdx L z).isLt
        -- Both (k%M + c) % M and (t + c) % M equal ⇒ k%M = t
        by_contra hne
        have h1' : k.val % 3 ^ L < t.val ∨ t.val < k.val % 3 ^ L := lt_or_gt_of_ne hne
        rcases h1' with hlt | hgt
        · have : (k.val % 3 ^ L + (cycleIdx L z).val) % 3 ^ L ≠ (t.val + (cycleIdx L z).val) % 3 ^ L := by
            intro heq
            have hmod := Nat.ModEq.add_right_cancel' (cycleIdx L z).val heq
            rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
            omega
          exact this hc
        · have : (k.val % 3 ^ L + (cycleIdx L z).val) % 3 ^ L ≠ (t.val + (cycleIdx L z).val) % 3 ^ L := by
            intro heq
            have hmod := Nat.ModEq.add_right_cancel' (cycleIdx L z).val heq
            rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
            omega
          exact this hc
      · intro hmod; rw [hmod, hz_hit]
    -- Collapse Fin (3^(L+1)) sum in F y to 3 terms j = 0, 1, 2
    have hF_eval : ∀ y : ZMod (3 ^ (L + 1)), proj3Step L y = z →
        F y = (1 - r ^ (2 * 3 ^ (L + 1)))⁻¹ * (r ^ (2 * t.val) * syrDens3 p v_min L b0) *
          (deltaWavelet L x0 (aff4Iter (L + 1) t.val y) +
           ρ * deltaWavelet L x0 (aff4Iter (L + 1) t.val y + ((3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) +
           ρ ^ 2 * deltaWavelet L x0 (aff4Iter (L + 1) t.val y + ((2 * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))))) := fun y hyz => by
      dsimp only [F]; unfold res4
      -- Reindex Fin (3^(L+1)) as Fin 3 × Fin (3^L) via (j, k) ↦ j * 3^L + k
      let e : Fin 3 × Fin (3 ^ L) → Fin (3 ^ (L + 1)) := fun p =>
        ⟨p.1.val * 3 ^ L + p.2.val, by
          have := p.1.isLt; have := p.2.isLt; rw [pow_succ']; nlinarith⟩
      have he_inj : Function.Injective e := by
        intro a b hab
        have hv := congrArg Fin.val hab; dsimp only [e] at hv
        have hk : a.2.val = b.2.val := by
          have h1 := congrArg (· % 3 ^ L) hv
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt a.2.isLt, Nat.mod_eq_of_lt b.2.isLt] at h1
          exact h1
        have hj : a.1.val = b.1.val := by
          have hm : a.1.val * 3 ^ L = b.1.val * 3 ^ L := by omega
          exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) hm
        ext <;> assumption
      have he_bij : Function.Bijective e :=
        (Fintype.bijective_iff_injective_and_card e).mpr
          ⟨he_inj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, pow_succ']⟩
      rw [← Fintype.sum_bijective e he_bij _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hinner : ∀ j : Fin 3,
          ∑ k : Fin (3 ^ L),
            r ^ (2 * (e (j, k)).val) *
              (syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) (e (j, k)).val y)) *
                deltaWavelet L x0 (aff4Iter (L + 1) (e (j, k)).val y)) =
          r ^ (2 * t.val) * syrDens3 p v_min L b0 *
            (ρ ^ j.val * deltaWavelet L x0 (aff4Iter (L + 1) t.val y + ((j.val * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))))) := fun j => by
        have hzero : ∀ k : Fin (3 ^ L), k ≠ t →
            r ^ (2 * (e (j, k)).val) *
              (syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) (e (j, k)).val y)) *
                deltaWavelet L x0 (aff4Iter (L + 1) (e (j, k)).val y)) = 0 := fun k hk => by
          have hmod : (e (j, k)).val % 3 ^ L ≠ t.val := by
            dsimp only [e]
            rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
            exact fun h => hk (Fin.ext h)
          have hne : proj3Step L (aff4Iter (L + 1) (e (j, k)).val y) ≠ b0 :=
            fun h => hmod ((hhit_iff y (e (j, k)) hyz).mp h)
          unfold deltaWavelet
          have hf : (proj3Step L (aff4Iter (L + 1) (e (j, k)).val y) = proj3Step L x0) ↔ False :=
            iff_false_intro hne
          simp only [hf, ↓reduceIte, mul_zero]
        rw [Fintype.sum_eq_single t hzero]
        have heval : aff4Iter (L + 1) (e (j, t)).val y =
            aff4Iter (L + 1) t.val y + ((j.val * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) := by
          dsimp only [e]
          rw [aff4Iter_add, aff4Iter_fiber_shift_mul]
        have hproj : proj3Step L (aff4Iter (L + 1) (e (j, t)).val y) = b0 := by
          rw [hhit_iff y (e (j, t)) hyz]; dsimp only [e]
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.isLt]
        have hpow : r ^ (2 * (e (j, t)).val) = r ^ (2 * t.val) * ρ ^ j.val := by
          dsimp only [e, ρ]
          rw [show 2 * (j.val * 3 ^ L + t.val) = 2 * t.val + (2 * 3 ^ L) * j.val by ring,
            pow_add, pow_mul r (2 * 3 ^ L) j.val]
        rw [hproj, heval, hpow]; ring
      rw [Finset.sum_congr rfl (fun j _ => hinner j), Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, Nat.cast_zero, add_zero,
        pow_zero, one_mul, one_mul, pow_one]
      ring
    -- As s runs over Fin 3, aff4Iter (L+1) t.val (lift3 L z s) runs bijectively over the 3 lifts of b0
    let w0 := aff4Iter (L + 1) t.val (lift3 L z 0)
    have hshift_s : ∀ s : Fin 3,
        aff4Iter (L + 1) t.val (lift3 L z s) = w0 + ((s.val * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) := fun s => by
      have hl : lift3 L z s = lift3 L z 0 + ((s.val * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) := by
        apply ZMod.val_injective; rw [lift3_val]
        have hc : lift3 L z 0 + ((s.val * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) =
            ((z.val + s.val * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) := by
          unfold lift3; simp only [Fin.val_zero, zero_mul, add_zero, Nat.cast_add]
        rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt]
        have hz' := z.val_lt; have hs' := s.isLt; rw [pow_succ']; nlinarith
      rw [hl, ← aff4Iter_fiber_shift_mul, ← aff4Iter_add, add_comm t.val, aff4Iter_add,
        aff4Iter_fiber_shift_mul]
    -- Since proj3Step L w0 = b0, x0 = w0 + c0 * 3^L for a unique c0 : Fin 3!
    have hw0_proj : proj3Step L w0 = b0 := by
      dsimp only [w0]; rw [proj3Step_aff4Iter, proj3Step_lift3, hz_hit]
    set diff0 : ZMod (3 ^ (L + 1)) := x0 - w0
    have hdiff_mod : diff0.val % 3 ^ L = 0 := by
      have hπ : proj3Step L diff0 = 0 := by
        dsimp only [diff0]; rw [map_sub, hw0_proj, sub_self]
      have hv := congrArg ZMod.val hπ
      rw [proj3Step_val, ZMod.val_zero] at hv; exact hv
    set c0 : Fin 3 := ⟨diff0.val / 3 ^ L, val_div_three_pow_lt L diff0⟩
    have hx0_w0 : x0 = w0 + ((c0.val * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) := by
      have hdc : diff0 = ((c0.val * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) := by
        apply ZMod.val_injective
        have hlt_c0 : c0.val * 3 ^ L < 3 ^ (L + 1) := by
          rw [pow_succ']
          exact Nat.mul_lt_mul_of_pos_right c0.isLt (Nat.pow_pos (by decide))
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_c0]
        have hdm := Nat.div_add_mod diff0.val (3 ^ L)
        rw [hdiff_mod, add_zero, mul_comm] at hdm
        dsimp only [c0]; exact hdm.symm
      rw [← hdc]; dsimp only [diff0]; ring
    have hδ_eval : ∀ k : ℕ,
        deltaWavelet L x0 (w0 + ((k * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) =
        if k % 3 = c0.val then 2 else -1 := fun k => by
      unfold deltaWavelet
      have hpk : proj3Step L (w0 + ((k * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))) = proj3Step L x0 := by
        rw [map_add, hw0_proj, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      simp only [hpk, ↓reduceIte]
      have heq_iff : (w0 + ((k * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) = x0) ↔ k % 3 = c0.val := by
        rw [hx0_w0]
        constructor
        · intro h
          have hc := add_left_cancel h
          have hred : ((k * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) = (((k % 3) * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) := by
            have hdm : k * 3 ^ L = 3 ^ (L + 1) * (k / 3) + (k % 3) * 3 ^ L := by
              have hp : 3 ^ (L + 1) = 3 * 3 ^ L := pow_succ' 3 L
              calc k * 3 ^ L = (3 * (k / 3) + k % 3) * 3 ^ L := by rw [Nat.div_add_mod k 3]
                _ = 3 * 3 ^ L * (k / 3) + (k % 3) * 3 ^ L := by ring
                _ = 3 ^ (L + 1) * (k / 3) + (k % 3) * 3 ^ L := by rw [← hp]
            have hz : ((3 ^ (L + 1) : ℕ) : ZMod (3 ^ (L + 1))) = 0 := ZMod.natCast_self (3 ^ (L + 1))
            rw [hdm, Nat.cast_add, Nat.cast_mul, hz, zero_mul, zero_add]
          rw [hred] at hc
          have hv := congrArg ZMod.val hc
          have hlt1 : (k % 3) * 3 ^ L < 3 ^ (L + 1) := by
            rw [pow_succ']
            exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt k (by decide : 0 < 3)) (Nat.pow_pos (by decide))
          have hlt2 : c0.val * 3 ^ L < 3 ^ (L + 1) := by
            rw [pow_succ']
            exact Nat.mul_lt_mul_of_pos_right c0.isLt (Nat.pow_pos (by decide))
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
          exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) hv
        · intro h
          have hdm : k * 3 ^ L = 3 ^ (L + 1) * (k / 3) + c0.val * 3 ^ L := by
            have hp : 3 ^ (L + 1) = 3 * 3 ^ L := pow_succ' 3 L
            calc k * 3 ^ L = (3 * (k / 3) + k % 3) * 3 ^ L := by rw [Nat.div_add_mod k 3]
              _ = 3 * 3 ^ L * (k / 3) + c0.val * 3 ^ L := by rw [h]; ring
              _ = 3 ^ (L + 1) * (k / 3) + c0.val * 3 ^ L := by rw [← hp]
          have hz : ((3 ^ (L + 1) : ℕ) : ZMod (3 ^ (L + 1))) = 0 := ZMod.natCast_self (3 ^ (L + 1))
          rw [hdm, Nat.cast_add, Nat.cast_mul, hz, zero_mul, zero_add]
      simp only [heq_iff]
    have hstep_sq : ∀ s : Fin 3,
        (F (lift3 L z s)) ^ 2 =
          ((1 - r ^ (2 * 3 ^ (L + 1)))⁻¹ * (r ^ (2 * t.val) * syrDens3 p v_min L b0)) ^ 2 *
            ((if s.val % 3 = c0.val then (2 : ℝ) else -1) +
             ρ * (if (s.val + 1) % 3 = c0.val then (2 : ℝ) else -1) +
             ρ ^ 2 * (if (s.val + 2) % 3 = c0.val then (2 : ℝ) else -1)) ^ 2 := fun s => by
      rw [hF_eval (lift3 L z s) (proj3Step_lift3 L z s), hshift_s s]
      have ha1 : w0 + ((s.val * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) + ((3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) =
          w0 + (((s.val + 1) * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) := by push_cast; ring
      have ha2 : w0 + ((s.val * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) + ((2 * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) =
          w0 + (((s.val + 2) * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) := by push_cast; ring
      rw [ha1, ha2, hδ_eval s.val, hδ_eval (s.val + 1), hδ_eval (s.val + 2), mul_pow]
    rw [Finset.sum_congr rfl (fun s _ => hstep_sq s), ← Finset.mul_sum, Fin.sum_univ_three]
    have hD6 :
        ((if (0 : Fin 3).val % 3 = c0.val then (2 : ℝ) else -1) +
         ρ * (if ((0 : Fin 3).val + 1) % 3 = c0.val then (2 : ℝ) else -1) +
         ρ ^ 2 * (if ((0 : Fin 3).val + 2) % 3 = c0.val then (2 : ℝ) else -1)) ^ 2 +
        ((if (1 : Fin 3).val % 3 = c0.val then (2 : ℝ) else -1) +
         ρ * (if ((1 : Fin 3).val + 1) % 3 = c0.val then (2 : ℝ) else -1) +
         ρ ^ 2 * (if ((1 : Fin 3).val + 2) % 3 = c0.val then (2 : ℝ) else -1)) ^ 2 +
        ((if (2 : Fin 3).val % 3 = c0.val then (2 : ℝ) else -1) +
         ρ * (if ((2 : Fin 3).val + 1) % 3 = c0.val then (2 : ℝ) else -1) +
         ρ ^ 2 * (if ((2 : Fin 3).val + 2) % 3 = c0.val then (2 : ℝ) else -1)) ^ 2 =
        6 * (1 - ρ) ^ 2 * (1 + ρ + ρ ^ 2) := by
      rcases Fin.eq_zero_or_eq_succ c0 with hc0 | ⟨c1, hc0⟩
      · rw [hc0]; norm_num; ring
      · rcases Fin.eq_zero_or_eq_succ c1 with hc1 | ⟨c2, hc1⟩
        · rw [hc0, hc1]; simp only [Fin.succ_zero_eq_one]; norm_num; ring
        · have hc2 : c2 = 0 := Fin.eq_zero c2
          rw [hc0, hc1, hc2]; simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]; norm_num; ring
    rw [hD6, h1ρ3]
    have h1mρ : 1 - ρ ≠ 0 := by linarith
    have h1pρ : 1 + ρ + ρ ^ 2 ≠ 0 := by positivity
    field_simp
  -- Now compute normSqL (L + 1) (applyML δ) via stratum bijections + fiber sum
  have hnorm_num : normSqL p v_min (L + 1) (applyML p v_min L (deltaWavelet L x0)) =
      (1 / (3 ^ (L + 2) : ℝ)) * (3 * (1 - r ^ 2)) *
        ∑ y : ZMod (3 ^ (L + 1)), (F y) ^ 2 / res4 L r (syrDens3 p v_min L) (proj3Step L y) := by
    unfold normSqL innerL
    have hsplit : ∀ u : ZMod (3 ^ (L + 2)),
        syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) *
          (applyML p v_min L (deltaWavelet L x0) u * applyML p v_min L (deltaWavelet L x0) u) =
        (if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 = 1 then
          3 * p * ((F (phi3 (L + 1) v_min u)) ^ 2 / res4 L r (syrDens3 p v_min L) (proj3Step L (phi3 (L + 1) v_min u)))
         else 0) +
        (if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1 then
          3 * p * r * ((F (phi3 (L + 1) (v_min + 1) u)) ^ 2 / res4 L r (syrDens3 p v_min L) (proj3Step L (phi3 (L + 1) (v_min + 1) u)))
         else 0) := fun u => by
      by_cases hu0 : u.val % 3 = 0
      · simp [applyML, hu0]
      · have hπ0 : (proj3Step (L + 1) u).val % 3 ≠ 0 := by
          rw [proj3Step_mod3 (L + 1) (by omega)]; exact hu0
        have hπ_mod : (2 ^ v_min * (proj3Step (L + 1) u).val) % 3 = (2 ^ v_min * u.val) % 3 := by
          rw [Nat.mul_mod, proj3Step_mod3 (L + 1) (by omega), ← Nat.mul_mod]
        have hf0 : (u.val % 3 = 0) ↔ False := iff_false_intro hu0
        have hfπ : ((proj3Step (L + 1) u).val % 3 = 0) ↔ False := iff_false_intro hπ0
        by_cases h1 : (2 ^ v_min * u.val) % 3 = 1
        · have ht1 : ((2 ^ v_min * u.val) % 3 = 1) ↔ True := iff_true_intro h1
          have ht1π : ((2 ^ v_min * (proj3Step (L + 1) u).val) % 3 = 1) ↔ True :=
            iff_true_intro (by rw [hπ_mod]; exact h1)
          have hd : syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) =
              3 * p * res4 L r (syrDens3 p v_min L) (phi3 L v_min (proj3Step (L + 1) u)) := by
            simp only [syrDens3, hfπ, ht1π, ↓reduceIte]; rfl
          have hres_ne : res4 L r (syrDens3 p v_min L) (phi3 L v_min (proj3Step (L + 1) u)) ≠ 0 :=
            ne_of_gt (res4_syrDens3_pos hp0 hp1 v_min L _)
          have h3p_ne : (3 * p : ℝ) ≠ 0 := by positivity
          have hcond1 : (u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 = 1) ↔ True := iff_true_intro ⟨hu0, h1⟩
          have hcond2 : (u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1) ↔ False :=
            iff_false_intro (fun h => h.2 h1)
          simp only [hcond1, hcond2, ↓reduceIte, add_zero]
          simp only [applyML, hf0, ht1, ↓reduceIte]
          rw [proj3Step_phi3 L v_min u h1, hd]
          dsimp only [r] at hres_ne
          dsimp only [F, r]; field_simp
        · have hf1 : ((2 ^ v_min * u.val) % 3 = 1) ↔ False := iff_false_intro h1
          have hf1π : ((2 ^ v_min * (proj3Step (L + 1) u).val) % 3 = 1) ↔ False :=
            iff_false_intro (by rw [hπ_mod]; exact h1)
          have h1' : (2 ^ (v_min + 1) * u.val) % 3 = 1 := by
            have := v0Mod3_cond v_min u.val hu0; unfold v0Mod3 at this; simpa [hf1] using this
          have hd : syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) =
              3 * p * r * res4 L r (syrDens3 p v_min L) (phi3 L (v_min + 1) (proj3Step (L + 1) u)) := by
            simp only [syrDens3, hfπ, hf1π, ↓reduceIte]; rfl
          have hres_ne : res4 L r (syrDens3 p v_min L) (phi3 L (v_min + 1) (proj3Step (L + 1) u)) ≠ 0 :=
            ne_of_gt (res4_syrDens3_pos hp0 hp1 v_min L _)
          have h3pr_ne : (3 * p * r : ℝ) ≠ 0 := mul_ne_zero (by positivity) (ne_of_gt hr0)
          have hcond1 : (u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 = 1) ↔ False :=
            iff_false_intro (fun h => h1 h.2)
          have hcond2 : (u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1) ↔ True := iff_true_intro ⟨hu0, h1⟩
          simp only [hcond1, hcond2, ↓reduceIte, zero_add]
          simp only [applyML, hf0, hf1, ↓reduceIte]
          rw [proj3Step_phi3 L (v_min + 1) u h1', hd]
          dsimp only [r] at hres_ne h3pr_ne
          dsimp only [F, r]; field_simp
    rw [Finset.sum_congr rfl (fun u _ => hsplit u), Finset.sum_add_distrib,
      stratum_sum_eq (L + 1) v_min
        (fun y => 3 * p * ((F y) ^ 2 / res4 L r (syrDens3 p v_min L) (proj3Step L y))),
      stratum2_sum_eq (L + 1) v_min
        (fun y => 3 * p * r * ((F y) ^ 2 / res4 L r (syrDens3 p v_min L) (proj3Step L y)))]
    have hpull1 : ∑ y : ZMod (3 ^ (L + 1)),
          3 * p * ((F y) ^ 2 / res4 L r (syrDens3 p v_min L) (proj3Step L y)) =
        3 * p * ∑ y : ZMod (3 ^ (L + 1)),
          (F y) ^ 2 / res4 L r (syrDens3 p v_min L) (proj3Step L y) := (Finset.mul_sum ..).symm
    have hpull2 : ∑ y : ZMod (3 ^ (L + 1)),
          3 * p * r * ((F y) ^ 2 / res4 L r (syrDens3 p v_min L) (proj3Step L y)) =
        3 * p * r * ∑ y : ZMod (3 ^ (L + 1)),
          (F y) ^ 2 / res4 L r (syrDens3 p v_min L) (proj3Step L y) := (Finset.mul_sum ..).symm
    rw [hpull1, hpull2]
    have hpr : 3 * p + 3 * p * r = 3 * (1 - r ^ 2) := by dsimp only [r]; ring
    rw [← add_mul, hpr, ← mul_assoc]
  rw [hnorm_num, (deltaWavelet_props p v_min L x0).2, sum_zmod_fibers L]
  -- Reindex x : ZMod (3^L) by t : Fin (3^L) via t ↦ aff4InvIter L t.val b0
  have hbij_inv : Function.Bijective (fun t : Fin (3 ^ L) => aff4InvIter L t.val b0) := by
    have hinj : Function.Injective (fun t : Fin (3 ^ L) => aff4InvIter L t.val b0) := by
      intro a b hab
      dsimp only at hab
      have hcyc := congrArg (fun w => (cycleIdx L w).val) (aff4InvIter_right L a.val b0)
      have hcyc' : (cycleIdx L (aff4Iter L b.val (aff4InvIter L a.val b0))).val = (cycleIdx L b0).val := by
        rw [hab, aff4InvIter_right]
      rw [cycleIdx_aff4Iter_val] at hcyc hcyc'
      have hmod : (a.val + (cycleIdx L (aff4InvIter L a.val b0)).val) % 3 ^ L =
          (b.val + (cycleIdx L (aff4InvIter L a.val b0)).val) % 3 ^ L := hcyc.trans hcyc'.symm
      have heq := Nat.ModEq.add_right_cancel' (cycleIdx L (aff4InvIter L a.val b0)).val hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at heq
      exact Fin.ext heq
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, ZMod.card]⟩
  rw [← Fintype.sum_bijective (fun t : Fin (3 ^ L) => aff4InvIter L t.val b0) hbij_inv _ _ (fun _ => rfl)]
  have hsum_t : ∑ t : Fin (3 ^ L),
      ∑ s : Fin 3, (F (lift3 L (aff4InvIter L t.val b0) s)) ^ 2 /
        res4 L r (syrDens3 p v_min L) (proj3Step L (lift3 L (aff4InvIter L t.val b0) s)) =
      (6 * syrDens3 p v_min L b0 / (1 + ρ + ρ ^ 2)) *
        ∑ t : Fin (3 ^ L), r ^ (4 * t.val) * syrDens3 p v_min L b0 /
          res4 L r (syrDens3 p v_min L) (aff4InvIter L t.val b0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [proj3Step_lift3, ← Finset.sum_div, hF_fiber_sq t]
    have hpow4 : (r ^ (2 * t.val)) ^ 2 = r ^ (4 * t.val) := by rw [← pow_mul]; ring_nf
    rw [mul_pow, hpow4]; ring
  rw [hsum_t]
  have h3ne : (3 ^ (L + 1) : ℝ) ≠ 0 := by positivity
  have h3p : (3 ^ (L + 2) : ℝ) = 3 * (3 ^ (L + 1) : ℝ) := by rw [pow_succ']
  have hbx : syrDens3 p v_min L b0 ≠ 0 := ne_of_gt hx0
  have h1pρ : 1 + ρ + ρ ^ 2 ≠ 0 := by positivity
  dsimp only [b0] at hbx ⊢
  rw [h3p]; field_simp

/-- Helper 1 for Barrier `#63B`: chooses cutoffs `(T, M, L1, L2)` for peak-isolated limit. -/
private lemma peak_isolated_choose_cutoffs {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min : ℕ)
    {C : ℝ} (hC0 : 0 < C)
    (hdecay : ∀ (s : ℕ), 1 ≤ s → ∀ ε : ℝ, 0 < ε → ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L →
      syrDens3 p v_min L (aff4Iter L s (syrFixedPt v_min L)) ≤
        ε * syrDens3 p v_min L (syrFixedPt v_min L) ∧
      syrDens3 p v_min L (aff4InvIter L s (syrFixedPt v_min L)) ≤
        ε * syrDens3 p v_min L (syrFixedPt v_min L))
    {ε : ℝ} (hε : 0 < ε) :
    let r := 1 - p
    ∃ (T M L1 L2 : ℕ),
      1 ≤ M ∧
      r ^ (2 * (T + 1)) < ε / 4 ∧
      C * r ^ (2 * M) / (1 - r ^ 2) < ε / 8 ∧
      T + M + 1 < 3 ^ L2 ∧
      r ^ (2 * 3 ^ L2) < ε / 8 ∧
      (∀ s : ℕ, 1 ≤ s → s ≤ T + M → ∀ L : ℕ, L1 ≤ L →
        syrDens3 p v_min L (aff4Iter L s (syrFixedPt v_min L)) ≤
          (ε * r ^ (2 * T) / (8 * ((T + M : ℕ) : ℝ))) * syrDens3 p v_min L (syrFixedPt v_min L) ∧
        syrDens3 p v_min L (aff4InvIter L s (syrFixedPt v_min L)) ≤
          (ε * r ^ (2 * T) / (8 * ((T + M : ℕ) : ℝ))) * syrDens3 p v_min L (syrFixedPt v_min L)) := by
  intro r
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hr2pos : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hr2lt1 : r ^ 2 < 1 := by nlinarith
  set δ := (r ^ 2)⁻¹ - 1
  have hδ : 0 < δ := by
    dsimp only [δ]; have : 1 < (r ^ 2)⁻¹ := (one_lt_inv₀ hr2pos).mpr hr2lt1; linarith
  have hpow_le_inv : ∀ n : ℕ, r ^ (2 * n) ≤ (1 + (n : ℝ) * δ)⁻¹ := fun n => by
    have hpow : r ^ (2 * n) = (r ^ 2) ^ n := by rw [pow_mul]
    rw [hpow]
    have hbern : 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := one_add_mul_le_pow (by linarith) n
    have h1d : 1 + δ = (r ^ 2)⁻¹ := by dsimp only [δ]; ring
    rw [h1d, inv_pow] at hbern
    exact (le_inv_comm₀ (pow_pos hr2pos _) (by positivity)).mpr hbern
  obtain ⟨T, hT0⟩ := exists_nat_gt (4 / (ε * δ))
  have hT : r ^ (2 * (T + 1)) < ε / 4 := by
    have hle := hpow_le_inv (T + 1)
    have hlt : (1 + ((T + 1 : ℕ) : ℝ) * δ)⁻¹ < ε / 4 := by
      rw [inv_lt_comm₀ (by positivity) (by positivity)]
      have hinv : (ε / 4)⁻¹ = 4 / ε := by field_simp
      rw [hinv]
      have hmul : 4 / ε < (T : ℝ) * δ := by
        have := (div_lt_iff₀ (mul_pos hε hδ)).mp hT0
        rw [div_lt_iff₀ hε]; linarith
      push_cast; nlinarith
    exact lt_of_le_of_lt hle hlt
  have hden_pos : 0 < 1 - r ^ 2 := by nlinarith
  obtain ⟨M0, hM0⟩ := exists_nat_gt (8 * C / ((1 - r ^ 2) * ε * δ))
  set M := M0 + 1
  have hM1 : 1 ≤ M := by omega
  have hM : C * r ^ (2 * M) / (1 - r ^ 2) < ε / 8 := by
    have hle := hpow_le_inv M
    have hlt : C * (1 + (M : ℝ) * δ)⁻¹ / (1 - r ^ 2) < ε / 8 := by
      rw [div_lt_iff₀ hden_pos]
      have hmul : 8 * C / (1 - r ^ 2) < ε * ((M0 : ℝ) * δ) := by
        have := (div_lt_iff₀ (mul_pos (mul_pos hden_pos hε) hδ)).mp hM0
        rw [div_lt_iff₀ hden_pos]; linarith
      have h1pos : 0 < 1 + (M : ℝ) * δ := by positivity
      rw [mul_inv_lt_iff₀ h1pos]
      have hstep2 : 8 * C < ε * ((M0 : ℝ) * δ) * (1 - r ^ 2) := (div_lt_iff₀ hden_pos).mp hmul
      have hgt : (M0 : ℝ) * δ < 1 + (M : ℝ) * δ := by dsimp only [M]; push_cast; nlinarith
      have hpos_f : 0 < ε / 8 * (1 - r ^ 2) := by positivity
      nlinarith
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (le_of_lt hC0)) (le_of_lt hden_pos)) hlt
  set η := ε * r ^ (2 * T) / (8 * ((T + M : ℕ) : ℝ))
  have hTM_pos : (0 : ℝ) < ((T + M : ℕ) : ℝ) := by positivity
  have hη : 0 < η := by dsimp only [η]; positivity
  have hexL1 : ∃ L1 : ℕ, ∀ s : ℕ, 1 ≤ s → s ≤ T + M → ∀ L : ℕ, L1 ≤ L →
      syrDens3 p v_min L (aff4Iter L s (syrFixedPt v_min L)) ≤
        η * syrDens3 p v_min L (syrFixedPt v_min L) ∧
      syrDens3 p v_min L (aff4InvIter L s (syrFixedPt v_min L)) ≤
        η * syrDens3 p v_min L (syrFixedPt v_min L) := by
    have hrec : ∀ K : ℕ, ∃ L1 : ℕ, ∀ s : ℕ, 1 ≤ s → s ≤ K → ∀ L : ℕ, L1 ≤ L →
        syrDens3 p v_min L (aff4Iter L s (syrFixedPt v_min L)) ≤
          η * syrDens3 p v_min L (syrFixedPt v_min L) ∧
        syrDens3 p v_min L (aff4InvIter L s (syrFixedPt v_min L)) ≤
          η * syrDens3 p v_min L (syrFixedPt v_min L) := by
      intro K
      induction K with
      | zero => exact ⟨0, fun s hs1 hs0 => by omega⟩
      | succ n ih =>
        rcases ih with ⟨La, hLa⟩
        rcases hdecay (n + 1) (by omega) η hη with ⟨Lb, hLb⟩
        refine ⟨max La Lb, fun s hs1 hsn L hL => ?_⟩
        by_cases hsn' : s ≤ n
        · exact hLa s hs1 hsn' L (le_trans (le_max_left _ _) hL)
        · have heq : s = n + 1 := by omega
          subst heq; exact hLb L (le_trans (le_max_right _ _) hL)
    exact hrec (T + M)
  rcases hexL1 with ⟨L1, hL1⟩
  obtain ⟨N0, hN0⟩ := exists_nat_gt (8 / (ε * δ))
  set L2 := max (T + M + 2) (N0 + 1)
  have h3ge : ∀ n : ℕ, n < 3 ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ k ih => rw [pow_succ']; omega
  have hL2_pow : T + M + 1 < 3 ^ L2 := lt_of_le_of_lt (by omega : T + M + 1 ≤ L2) (h3ge L2)
  have hL2_rho : r ^ (2 * 3 ^ L2) < ε / 8 := by
    have hle := hpow_le_inv (3 ^ L2)
    have h3gtN0 : (N0 : ℝ) < ((3 ^ L2 : ℕ) : ℝ) := by
      exact_mod_cast lt_of_le_of_lt (by omega : N0 ≤ L2) (h3ge L2)
    have hlt : (1 + ((3 ^ L2 : ℕ) : ℝ) * δ)⁻¹ < ε / 8 := by
      rw [inv_lt_comm₀ (by positivity) (by positivity)]
      have hinv : (ε / 8)⁻¹ = 8 / ε := by field_simp
      rw [hinv]
      have hmul : 8 / ε < (N0 : ℝ) * δ := by
        have := (div_lt_iff₀ (mul_pos hε hδ)).mp hN0
        rw [div_lt_iff₀ hε]; linarith
      nlinarith
    exact lt_of_le_of_lt hle hlt
  exact ⟨T, M, L1, L2, hM1, hT, hM, hL2_pow, hL2_rho, hL1⟩

/-- Helper 2 for Barrier `#63B`: upper bound on `res4 L r h_L (A^{-t}(x_*))` for `t ≤ T`. -/
private lemma peak_isolated_res4_upper {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L T M : ℕ)
    {C ε : ℝ} (hC0 : 0 < C) (hε : 0 < ε) (hM1 : 1 ≤ M) (h3L_gt : T + M + 1 < 3 ^ L)
    (hC : ∀ y : ZMod (3 ^ L), syrDens3 p v_min L y ≤ C * syrDens3 p v_min L (syrFixedPt v_min L))
    (hM : C * (1 - p) ^ (2 * M) / (1 - (1 - p) ^ 2) < ε / 8)
    (hL1 : ∀ s : ℕ, 1 ≤ s → s ≤ T + M →
      syrDens3 p v_min L (aff4Iter L s (syrFixedPt v_min L)) ≤
        (ε * (1 - p) ^ (2 * T) / (8 * ((T + M : ℕ) : ℝ))) * syrDens3 p v_min L (syrFixedPt v_min L) ∧
      syrDens3 p v_min L (aff4InvIter L s (syrFixedPt v_min L)) ≤
        (ε * (1 - p) ^ (2 * T) / (8 * ((T + M : ℕ) : ℝ))) * syrDens3 p v_min L (syrFixedPt v_min L))
    (t : Fin (3 ^ L)) (ht : t.val ≤ T) :
    let r := 1 - p
    let ρ := r ^ (2 * 3 ^ L)
    res4 L r (syrDens3 p v_min L) (aff4InvIter L t.val (syrFixedPt v_min L)) ≤
      (1 - ρ)⁻¹ * r ^ (2 * t.val) * syrDens3 p v_min L (syrFixedPt v_min L) * (1 + ε / 4) := by
  intro r ρ
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  set xL := syrFixedPt v_min L
  set η := ε * r ^ (2 * T) / (8 * ((T + M : ℕ) : ℝ))
  have hTM_pos : (0 : ℝ) < ((T + M : ℕ) : ℝ) := by positivity
  have hη : 0 < η := by dsimp only [η]; positivity
  have hxL_pos : 0 < syrDens3 p v_min L xL :=
    lt_of_lt_of_le (pow_pos (by positivity) L) (syrDens3_syrFixedPt_lower hp0 hp1 v_min L)
  have hden_pos : 0 < 1 - ρ :=
    one_sub_pow_pos (le_of_lt hr0) hr1 (by have := Nat.pow_pos (a := 3) (n := L) (by decide); omega)
  unfold res4
  have hsum_le : ∑ j : Fin (3 ^ L), r ^ (2 * j.val) * syrDens3 p v_min L (aff4Iter L j.val (aff4InvIter L t.val xL)) ≤
      r ^ (2 * t.val) * syrDens3 p v_min L xL * (1 + ε / 4) := by
    have hterm_le : ∀ j : Fin (3 ^ L),
        r ^ (2 * j.val) * syrDens3 p v_min L (aff4Iter L j.val (aff4InvIter L t.val xL)) ≤
          (if j = t then r ^ (2 * t.val) * syrDens3 p v_min L xL else 0) +
          (if j ≠ t ∧ j.val < t.val + M then η * syrDens3 p v_min L xL else 0) +
          (if t.val + M ≤ j.val then r ^ (2 * j.val) * (C * syrDens3 p v_min L xL) else 0) := fun j => by
      by_cases hjt : j = t
      · rw [hjt, aff4InvIter_right]
        simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, add_zero]
        have hnn : 0 ≤ (if t.val + M ≤ t.val then r ^ (2 * t.val) * (C * syrDens3 p v_min L xL) else 0) := by
          split_ifs <;> positivity
        linarith
      · by_cases hlt : j.val < t.val + M
        · have h1 : (j = t) ↔ False := iff_false_intro hjt
          have h2 : (j ≠ t ∧ j.val < t.val + M) ↔ True := iff_true_intro ⟨hjt, hlt⟩
          have h3 : (t.val + M ≤ j.val) ↔ False := iff_false_intro (by omega)
          simp only [h1, h2, h3, ↓reduceIte, zero_add, add_zero]
          have hr_le1 : r ^ (2 * j.val) ≤ 1 := pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1)
          have hd_le : syrDens3 p v_min L (aff4Iter L j.val (aff4InvIter L t.val xL)) ≤
              η * syrDens3 p v_min L xL := by
            rcases lt_or_gt_of_ne (fun h => hjt (Fin.ext h)) with hj_lt | hj_gt
            · set s := t.val - j.val
              have hs1 : 1 ≤ s := by omega
              have hs2 : s ≤ T + M := by omega
              have heq : aff4Iter L j.val (aff4InvIter L t.val xL) = aff4InvIter L s xL := by
                have htm : t.val = s + j.val := by omega
                have hinv_add : ∀ a b (w : ZMod (3 ^ L)), aff4InvIter L (a + b) w = aff4InvIter L b (aff4InvIter L a w) := by
                  intro a b; induction b with
                  | zero => intro w; simp [aff4InvIter]
                  | succ k ihk => intro w; rw [Nat.add_succ]; simp only [aff4InvIter, ihk]
                rw [htm, hinv_add, aff4InvIter_right]
              rw [heq]; exact (hL1 s hs1 hs2).2
            · set s := j.val - t.val
              have hs1 : 1 ≤ s := by omega
              have hs2 : s ≤ T + M := by omega
              have heq : aff4Iter L j.val (aff4InvIter L t.val xL) = aff4Iter L s xL := by
                have hjm : j.val = s + t.val := by omega
                rw [hjm, aff4Iter_add, aff4InvIter_right]
              rw [heq]; exact (hL1 s hs1 hs2).1
          calc r ^ (2 * j.val) * syrDens3 p v_min L (aff4Iter L j.val (aff4InvIter L t.val xL))
              ≤ 1 * (η * syrDens3 p v_min L xL) :=
                mul_le_mul hr_le1 hd_le (syrDens3_nonneg hp0 hp1 v_min L _) zero_le_one
            _ = η * syrDens3 p v_min L xL := one_mul _
        · have hge : t.val + M ≤ j.val := by omega
          have h1 : (j = t) ↔ False := iff_false_intro hjt
          have h2 : (j ≠ t ∧ j.val < t.val + M) ↔ False := iff_false_intro (fun h => hlt h.2)
          have h3 : (t.val + M ≤ j.val) ↔ True := iff_true_intro hge
          simp only [h1, h2, h3, ↓reduceIte, zero_add]
          exact mul_le_mul_of_nonneg_left (hC _) (pow_nonneg (le_of_lt hr0) _)
    have htot := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm_le j)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at htot
    have hs1 : ∑ j : Fin (3 ^ L), (if j = t then r ^ (2 * t.val) * syrDens3 p v_min L xL else 0) =
        r ^ (2 * t.val) * syrDens3 p v_min L xL := by simp
    have hs2 : ∑ j : Fin (3 ^ L), (if j ≠ t ∧ j.val < t.val + M then η * syrDens3 p v_min L xL else 0) ≤
        r ^ (2 * t.val) * syrDens3 p v_min L xL * (ε / 8) := by
      have hcard : (Finset.univ.filter (fun j : Fin (3 ^ L) => j ≠ t ∧ j.val < t.val + M)).card ≤ T + M := by
        have hsub : Finset.univ.filter (fun j : Fin (3 ^ L) => j ≠ t ∧ j.val < t.val + M) ⊆
            (Finset.range (T + M)).attach.image (fun k => ⟨k.1, by have := k.2; rw [Finset.mem_range] at this; omega⟩) := by
          intro j hj
          rw [Finset.mem_filter] at hj
          rw [Finset.mem_image]
          refine ⟨⟨j.val, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, rfl⟩
        calc (Finset.univ.filter (fun j : Fin (3 ^ L) => j ≠ t ∧ j.val < t.val + M)).card
            ≤ ((Finset.range (T + M)).attach.image _).card := Finset.card_le_card hsub
          _ ≤ (Finset.range (T + M)).attach.card := Finset.card_image_le
          _ = T + M := by rw [Finset.card_attach, Finset.card_range]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hle1 : ((Finset.univ.filter (fun j : Fin (3 ^ L) => j ≠ t ∧ j.val < t.val + M)).card : ℝ) *
          (η * syrDens3 p v_min L xL) ≤ ((T + M : ℕ) : ℝ) * (η * syrDens3 p v_min L xL) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
      have hpow_le : r ^ (2 * T) ≤ r ^ (2 * t.val) :=
        pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) (by omega)
      have hcalc : ((T + M : ℕ) : ℝ) * (η * syrDens3 p v_min L xL) =
          r ^ (2 * T) * syrDens3 p v_min L xL * (ε / 8) := by
        dsimp only [η]; field_simp
      calc ((Finset.univ.filter (fun j : Fin (3 ^ L) => j ≠ t ∧ j.val < t.val + M)).card : ℝ) *
            (η * syrDens3 p v_min L xL)
          ≤ r ^ (2 * T) * syrDens3 p v_min L xL * (ε / 8) := by linarith
        _ ≤ r ^ (2 * t.val) * syrDens3 p v_min L xL * (ε / 8) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le (le_of_lt hxL_pos)) (by positivity)
    have hs3 : ∑ j : Fin (3 ^ L),
        (if t.val + M ≤ j.val then r ^ (2 * j.val) * (C * syrDens3 p v_min L xL) else 0) ≤
        r ^ (2 * t.val) * syrDens3 p v_min L xL * (ε / 8) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => if t.val + M ≤ k then r ^ (2 * k) * (C * syrDens3 p v_min L xL) else 0)]
      have htail_le : ∑ k ∈ Finset.range (3 ^ L), (if t.val + M ≤ k then r ^ (2 * k) else 0) ≤
          r ^ (2 * (t.val + M)) / (1 - r ^ 2) := by
        have hsub : ∑ k ∈ Finset.range (3 ^ L), (if t.val + M ≤ k then r ^ (2 * k) else 0) =
            ∑ k ∈ Finset.range (3 ^ L - (t.val + M)), r ^ (2 * (t.val + M + k)) := by
          rw [show Finset.range (3 ^ L) = Finset.range ((t.val + M) + (3 ^ L - (t.val + M))) by congr 1; omega,
            Finset.sum_range_add]
          have h0 : ∑ k ∈ Finset.range (t.val + M), (if t.val + M ≤ k then r ^ (2 * k) else 0) = 0 := by
            refine Finset.sum_eq_zero (fun k hk => ?_)
            rw [Finset.mem_range] at hk
            have hf : (t.val + M ≤ k) ↔ False := iff_false_intro (by omega)
            simp only [hf, ↓reduceIte]
          rw [h0, zero_add]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          have ht' : (t.val + M ≤ t.val + M + k) ↔ True := iff_true_intro (by omega)
          simp only [ht', ↓reduceIte]
        rw [hsub]
        have hpull : ∑ k ∈ Finset.range (3 ^ L - (t.val + M)), r ^ (2 * (t.val + M + k)) =
            r ^ (2 * (t.val + M)) * ∑ k ∈ Finset.range (3 ^ L - (t.val + M)), (r ^ 2) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => by
            rw [show 2 * (t.val + M + k) = 2 * (t.val + M) + 2 * k by ring, pow_add, pow_mul r 2 k])
        rw [hpull]
        have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
        have hgeom : ∑ k ∈ Finset.range (3 ^ L - (t.val + M)), (r ^ 2) ^ k ≤ 1 / (1 - r ^ 2) := by
          have hg := mul_geom_sum (r ^ 2) (3 ^ L - (t.val + M))
          rw [le_div_iff₀ h1r2]
          linarith [pow_nonneg (sq_nonneg r) (3 ^ L - (t.val + M))]
        calc r ^ (2 * (t.val + M)) * ∑ k ∈ Finset.range (3 ^ L - (t.val + M)), (r ^ 2) ^ k
            ≤ r ^ (2 * (t.val + M)) * (1 / (1 - r ^ 2)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = r ^ (2 * (t.val + M)) / (1 - r ^ 2) := by ring
      have hpullC : ∑ k ∈ Finset.range (3 ^ L),
          (if t.val + M ≤ k then r ^ (2 * k) * (C * syrDens3 p v_min L xL) else 0) =
          (C * syrDens3 p v_min L xL) * ∑ k ∈ Finset.range (3 ^ L), (if t.val + M ≤ k then r ^ (2 * k) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => by split_ifs <;> ring)
      rw [hpullC]
      calc (C * syrDens3 p v_min L xL) * ∑ k ∈ Finset.range (3 ^ L), (if t.val + M ≤ k then r ^ (2 * k) else 0)
          ≤ (C * syrDens3 p v_min L xL) * (r ^ (2 * (t.val + M)) / (1 - r ^ 2)) :=
            mul_le_mul_of_nonneg_left htail_le (by positivity)
        _ = r ^ (2 * t.val) * syrDens3 p v_min L xL * (C * r ^ (2 * M) / (1 - r ^ 2)) := by
            rw [show 2 * (t.val + M) = 2 * t.val + 2 * M by ring, pow_add]; ring
        _ ≤ r ^ (2 * t.val) * syrDens3 p v_min L xL * (ε / 8) :=
            mul_le_mul_of_nonneg_left (le_of_lt hM) (by positivity)
    linarith
  calc (1 - ρ)⁻¹ * ∑ j : Fin (3 ^ L), r ^ (2 * j.val) * syrDens3 p v_min L (aff4Iter L j.val (aff4InvIter L t.val xL))
      ≤ (1 - ρ)⁻¹ * (r ^ (2 * t.val) * syrDens3 p v_min L xL * (1 + ε / 4)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hden_pos))
    _ = (1 - ρ)⁻¹ * r ^ (2 * t.val) * syrDens3 p v_min L xL * (1 + ε / 4) := by ring

/-- **Barrier `#63B` Peak-Isolation ⇒ `1`-Fiber Delta Non-Contraction Limit `→ 1`** (`∀ p ∈ (0, 1), v_min`). -/
private lemma barrier63B_peak_isolated_limit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min : ℕ)
    (hiso : PeakIsolatedAtFixedPt p v_min) :
    ∀ ε : ℝ, 0 < ε → ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L →
      1 - ε ≤ normSqL p v_min (L + 1) (applyML p v_min L (deltaWavelet L (syrFixedPt v_min (L + 1)))) /
        normSqL p v_min L (deltaWavelet L (syrFixedPt v_min (L + 1))) := by
  intro ε hε
  set r := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  rcases hiso with ⟨⟨C, hC0, hC⟩, hdecay⟩
  by_cases hε1 : 1 ≤ ε
  · refine ⟨0, fun L _ => ?_⟩
    have hnn : 0 ≤ normSqL p v_min (L + 1) (applyML p v_min L (deltaWavelet L (syrFixedPt v_min (L + 1)))) /
        normSqL p v_min L (deltaWavelet L (syrFixedPt v_min (L + 1))) := by
      have hnum : 0 ≤ normSqL p v_min (L + 1) (applyML p v_min L (deltaWavelet L (syrFixedPt v_min (L + 1)))) := by
        unfold normSqL innerL
        exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun u _ =>
          mul_nonneg (syrDens3_nonneg hp0 hp1 v_min (L + 1) _) (mul_self_nonneg _)))
      have hden : 0 ≤ normSqL p v_min L (deltaWavelet L (syrFixedPt v_min (L + 1))) := by
        unfold normSqL innerL
        exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun u _ =>
          mul_nonneg (syrDens3_nonneg hp0 hp1 v_min L _) (mul_self_nonneg _)))
      exact div_nonneg hnum hden
    linarith
  have hε_lt1 : ε < 1 := lt_of_not_ge hε1
  rcases peak_isolated_choose_cutoffs hp0 hp1 v_min hC0 hdecay hε with
    ⟨T, M, L1, L2, hM1, hT, hM, hL2_pow, hL2_rho, hL1⟩
  refine ⟨max L1 L2, fun L hL => ?_⟩
  have hL_L1 : L1 ≤ L := le_trans (le_max_left _ _) hL
  have hL_L2 : L2 ≤ L := le_trans (le_max_right _ _) hL
  have h3L_gt : T + M + 1 < 3 ^ L :=
    lt_of_lt_of_le hL2_pow (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hL_L2)
  set ρ := r ^ (2 * 3 ^ L)
  have hρ_pos : 0 < ρ := pow_pos hr0 _
  have hρ_lt : ρ < ε / 8 := by
    have hle : r ^ (2 * 3 ^ L) ≤ r ^ (2 * 3 ^ L2) :=
      pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1)
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hL_L2))
    exact lt_of_le_of_lt hle hL2_rho
  have hρ_lt1 : ρ < 1 := by
    have := one_sub_pow_pos (le_of_lt hr0) hr1 (by have := Nat.pow_pos (a := 3) (n := L) (by decide); omega)
    linarith
  set xL := syrFixedPt v_min L
  have hxL_pos : 0 < syrDens3 p v_min L xL :=
    lt_of_lt_of_le (pow_pos (by positivity) L) (syrDens3_syrFixedPt_lower hp0 hp1 v_min L)
  have hratio := barrier63B_delta_exact_ratio hp0 hp1 v_min L (syrFixedPt v_min (L + 1))
    (by rw [proj3Step_syrFixedPt]; exact hxL_pos)
  rw [proj3Step_syrFixedPt] at hratio
  rw [hratio]
  have hres_up : ∀ t : Fin (3 ^ L), t.val ≤ T →
      res4 L r (syrDens3 p v_min L) (aff4InvIter L t.val xL) ≤
        (1 - ρ)⁻¹ * r ^ (2 * t.val) * syrDens3 p v_min L xL * (1 + ε / 4) := fun t ht =>
    peak_isolated_res4_upper hp0 hp1 v_min L T M hC0 hε hM1 h3L_gt (hC L) hM
      (fun s hs1 hs2 => hL1 s hs1 hs2 L hL_L1) t ht
  -- Lower bound the sum by restricting to t ≤ T
  have hsum_low : (1 - ρ) * (1 + ε / 4)⁻¹ * ((1 - r ^ (2 * (T + 1))) / (1 - r ^ 2)) ≤
      ∑ t : Fin (3 ^ L), r ^ (4 * t.val) * syrDens3 p v_min L xL /
        res4 L r (syrDens3 p v_min L) (aff4InvIter L t.val xL) := by
    have hterm_low : ∀ t : Fin (3 ^ L),
        (if t.val ≤ T then (1 - ρ) * (1 + ε / 4)⁻¹ * r ^ (2 * t.val) else 0) ≤
        r ^ (4 * t.val) * syrDens3 p v_min L xL /
          res4 L r (syrDens3 p v_min L) (aff4InvIter L t.val xL) := fun t => by
      by_cases ht : t.val ≤ T
      · simp only [ht, ↓reduceIte]
        have hres_pos : 0 < res4 L r (syrDens3 p v_min L) (aff4InvIter L t.val xL) :=
          res4_syrDens3_pos hp0 hp1 v_min L _
        have hup := hres_up t ht
        rw [le_div_iff₀ hres_pos]
        have h1 : (1 - ρ) * (1 + ε / 4)⁻¹ * r ^ (2 * t.val) *
            res4 L r (syrDens3 p v_min L) (aff4InvIter L t.val xL) ≤
            (1 - ρ) * (1 + ε / 4)⁻¹ * r ^ (2 * t.val) *
            ((1 - ρ)⁻¹ * r ^ (2 * t.val) * syrDens3 p v_min L xL * (1 + ε / 4)) :=
          mul_le_mul_of_nonneg_left hup (by positivity)
        have h1ρ : 1 - ρ ≠ 0 := by linarith
        have h1ε : 1 + ε / 4 ≠ 0 := by linarith
        have hr4 : r ^ (2 * t.val) * r ^ (2 * t.val) = r ^ (4 * t.val) := by
          rw [← pow_add]; congr 1; omega
        have heq : (1 - ρ) * (1 + ε / 4)⁻¹ * r ^ (2 * t.val) *
            ((1 - ρ)⁻¹ * r ^ (2 * t.val) * syrDens3 p v_min L xL * (1 + ε / 4)) =
            r ^ (4 * t.val) * syrDens3 p v_min L xL := by
          rw [← hr4]; field_simp
        linarith
      · simp only [ht, ↓reduceIte]
        exact div_nonneg (by positivity) (le_of_lt (res4_syrDens3_pos hp0 hp1 v_min L _))
    have hgeomT : ∑ t : Fin (3 ^ L), (if t.val ≤ T then r ^ (2 * t.val) else 0) =
        (1 - r ^ (2 * (T + 1))) / (1 - r ^ 2) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ T then r ^ (2 * k) else 0)]
      have hsplit : 3 ^ L = (T + 1) + (3 ^ L - (T + 1)) := by omega
      conv_lhs => rw [hsplit, Finset.sum_range_add]
      have h0 : ∑ k ∈ Finset.range (3 ^ L - (T + 1)), (if T + 1 + k ≤ T then r ^ (2 * (T + 1 + k)) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun k _ => ?_)
        have hf : (T + 1 + k ≤ T) ↔ False := iff_false_intro (by omega)
        simp only [hf, ↓reduceIte]
      rw [h0, add_zero]
      have h1 : ∑ k ∈ Finset.range (T + 1), (if k ≤ T then r ^ (2 * k) else 0) =
          ∑ k ∈ Finset.range (T + 1), (r ^ 2) ^ k :=
        Finset.sum_congr rfl (fun k hk => by
          rw [Finset.mem_range] at hk
          have ht' : (k ≤ T) ↔ True := iff_true_intro (by omega)
          simp only [ht', ↓reduceIte, pow_mul])
      rw [h1]
      have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith
      have hg := mul_geom_sum (r ^ 2) (T + 1)
      have hpow : (r ^ 2) ^ (T + 1) = r ^ (2 * (T + 1)) := by rw [← pow_mul]
      rw [hpow] at hg
      rw [eq_div_iff h1r2]; linarith
    calc (1 - ρ) * (1 + ε / 4)⁻¹ * ((1 - r ^ (2 * (T + 1))) / (1 - r ^ 2))
        = ∑ t : Fin (3 ^ L), (if t.val ≤ T then (1 - ρ) * (1 + ε / 4)⁻¹ * r ^ (2 * t.val) else 0) := by
          rw [← hgeomT, Finset.mul_sum]; refine Finset.sum_congr rfl (fun t _ => by split_ifs <;> ring)
      _ ≤ _ := Finset.sum_le_sum (fun t _ => hterm_low t)
  -- Final arithmetic: ((1 - ρ) / (1 + ρ + ρ^2)) * (1 + ε/4)^{-1} * (1 - r^{2(T+1)}) ≥ 1 - ε
  have h1r2_ne : 1 - r ^ 2 ≠ 0 := by nlinarith
  have hlow_prod : (1 - ρ) / (1 + ρ + ρ ^ 2) * (1 + ε / 4)⁻¹ * (1 - r ^ (2 * (T + 1))) ≤
      ((1 - r ^ 2) / (1 + ρ + ρ ^ 2)) *
        ∑ t : Fin (3 ^ L), r ^ (4 * t.val) * syrDens3 p v_min L xL /
          res4 L r (syrDens3 p v_min L) (aff4InvIter L t.val xL) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_low (div_nonneg (by nlinarith) (by positivity) : 0 ≤ (1 - r ^ 2) / (1 + ρ + ρ ^ 2))
    have hsimp : (1 - r ^ 2) / (1 + ρ + ρ ^ 2) * ((1 - ρ) * (1 + ε / 4)⁻¹ * ((1 - r ^ (2 * (T + 1))) / (1 - r ^ 2))) =
        (1 - ρ) / (1 + ρ + ρ ^ 2) * (1 + ε / 4)⁻¹ * (1 - r ^ (2 * (T + 1))) := by field_simp
    linarith
  -- Show (1 - ρ) / (1 + ρ + ρ^2) ≥ 1 - 3 ρ ≥ 1 - 3 ε / 8, (1 + ε/4)^{-1} ≥ 1 - ε/4, 1 - r^{2(T+1)} ≥ 1 - ε/4
  have h1 : 1 - 3 * ρ ≤ (1 - ρ) / (1 + ρ + ρ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have : (1 - 3 * ρ) * (1 + ρ + ρ ^ 2) = 1 - 2 * ρ - 2 * ρ ^ 2 - 3 * ρ ^ 3 := by ring
    nlinarith [pow_pos hρ_pos 3]
  have h2 : 1 - ε / 4 ≤ (1 + ε / 4)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε / 4)]
    nlinarith [sq_nonneg ε]
  have h1' : 1 - 3 * ε / 8 ≤ (1 - ρ) / (1 + ρ + ρ ^ 2) := by linarith
  have h3' : 1 - ε / 4 ≤ 1 - r ^ (2 * (T + 1)) := by linarith
  have hprod1 : (1 - 3 * ε / 8) * (1 - ε / 4) ≤ (1 - ρ) / (1 + ρ + ρ ^ 2) * (1 + ε / 4)⁻¹ :=
    mul_le_mul h1' h2 (by linarith) (div_nonneg (by linarith) (by positivity))
  have hprod2 : (1 - 3 * ε / 8) * (1 - ε / 4) * (1 - ε / 4) ≤
      (1 - ρ) / (1 + ρ + ρ ^ 2) * (1 + ε / 4)⁻¹ * (1 - r ^ (2 * (T + 1))) :=
    mul_le_mul hprod1 h3' (by linarith) (mul_nonneg (div_nonneg (by linarith) (by positivity)) (by positivity))
  have hpoly : 1 - ε ≤ (1 - 3 * ε / 8) * (1 - ε / 4) * (1 - ε / 4) := by
    have hdiff : (1 - 3 * ε / 8) * (1 - ε / 4) * (1 - ε / 4) - (1 - ε) =
        ε / 8 + (1 / 4 - 3 * ε / 128) * ε ^ 2 := by ring
    have hcoeff : 0 ≤ 1 / 4 - 3 * ε / 128 := by linarith
    have hsq : 0 ≤ (1 / 4 - 3 * ε / 128) * ε ^ 2 := mul_nonneg hcoeff (sq_nonneg ε)
    linarith
  linarith

/-! ### Exact Invariant Doubling Subspace `W_L^{dbl}` (`[NA3A]`) & Barrier `#64` (`[MY3A]`) -/

private lemma applyML_inDoublingSpace {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (g : ZMod (3 ^ (L + 1)) → ℝ) :
    InDoublingSpace v_min (L + 1) (applyML p v_min L g) := by
  intro u hu0 hu2
  have h2u_mod : (2 * u).val % 3 = (2 * u.val) % 3 := by
    have hc : (2 * u : ZMod (3 ^ (L + 2))) = ((2 * u.val : ℕ) : ZMod (3 ^ (L + 2))) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast]
    exact Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero (L + 1)))
  have h2v : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := two_pow_mod3 v_min
  have h2u_ne0 : (2 * u).val % 3 ≠ 0 := by rw [h2u_mod]; omega
  have h2u_eq1 : (2 ^ v_min * (2 * u).val) % 3 = 1 := by
    have hne0 : (2 ^ v_min * u.val) % 3 ≠ 0 := by
      rw [Nat.mul_mod]; rcases h2v with h | h <;> rw [h] <;> omega
    have h2 : (2 ^ v_min * u.val) % 3 = 2 := by omega
    rw [Nat.mul_mod, h2u_mod, ← Nat.mul_mod, ← mul_assoc, mul_comm (2 ^ v_min) 2, mul_assoc,
      Nat.mul_mod, h2]
  have hπ0 : (proj3Step (L + 1) u).val % 3 ≠ 0 := by
    rw [proj3Step_mod3 (L + 1) (by omega)]; exact hu0
  have hπ2 : (2 ^ v_min * (proj3Step (L + 1) u).val) % 3 ≠ 1 := by
    rw [Nat.mul_mod, proj3Step_mod3 (L + 1) (by omega), ← Nat.mul_mod]; exact hu2
  unfold applyML
  have hf0 : (u.val % 3 = 0) ↔ False := iff_false_intro hu0
  have hf1 : ((2 ^ v_min * u.val) % 3 = 1) ↔ False := iff_false_intro hu2
  have hf20 : ((2 * u).val % 3 = 0) ↔ False := iff_false_intro h2u_ne0
  have ht21 : ((2 ^ v_min * (2 * u).val) % 3 = 1) ↔ True := iff_true_intro h2u_eq1
  simp only [hf0, hf1, hf20, ht21, ↓reduceIte, phi3_shift_two]
  rw [show proj3Step (L + 1) (2 * u) = 2 * proj3Step (L + 1) u by rw [map_mul, map_ofNat]]
  rw [syrDens3_mod3_symmetry p v_min L (proj3Step (L + 1) u) hπ0 hπ2]
  have hr_ne : (1 - p : ℝ) ≠ 0 := by linarith
  have hd_ne : syrDens3 p v_min (L + 1) (2 * proj3Step (L + 1) u) ≠ 0 := by
    have h2π0 : (2 * proj3Step (L + 1) u).val % 3 ≠ 0 := by
      rw [← show proj3Step (L + 1) (2 * u) = 2 * proj3Step (L + 1) u by rw [map_mul, map_ofNat],
        proj3Step_mod3 (L + 1) (by omega)]
      exact h2u_ne0
    exact ne_of_gt (syrDens3_pos_of_ne_mod3 hp0 hp1 v_min L _ h2π0)
  field_simp

private lemma applyML_smul (p : ℝ) (v_min L : ℕ) (c : ℝ) (g : ZMod (3 ^ (L + 1)) → ℝ)
    (u : ZMod (3 ^ (L + 2))) :
    applyML p v_min L (fun y => c * g y) u = c * applyML p v_min L g u := by
  have hres_smul : ∀ (f : ZMod (3 ^ (L + 1)) → ℝ) (y : ZMod (3 ^ (L + 1))),
      res4 (L + 1) (1 - p) (fun z => c * f z) y = c * res4 (L + 1) (1 - p) f y := fun f y => by
    unfold res4
    have : ∑ t : Fin (3 ^ (L + 1)), (1 - p) ^ (2 * t.val) * (c * f (aff4Iter (L + 1) t.val y)) =
        c * ∑ t : Fin (3 ^ (L + 1)), (1 - p) ^ (2 * t.val) * f (aff4Iter (L + 1) t.val y) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun t _ => by ring)
    rw [this]; ring
  unfold applyML
  have hfn : (fun y : ZMod (3 ^ (L + 1)) => syrDens3 p v_min L (proj3Step L y) * (c * g y)) =
      (fun y => c * (syrDens3 p v_min L (proj3Step L y) * g y)) := by funext y; ring
  rw [hfn]
  split_ifs
  · simp
  · rw [hres_smul]; ring
  · rw [hres_smul]; ring

private lemma applyMLIter_smul (p : ℝ) (v_min L : ℕ) (k : ℕ) (c : ℝ)
    (g : ZMod (3 ^ (L + 1)) → ℝ) :
    applyMLIter p v_min L k (fun y => c * g y) = fun u => c * applyMLIter p v_min L k g u := by
  induction k with
  | zero => rfl
  | succ m ih =>
    funext u
    change applyML p v_min (L + m) (applyMLIter p v_min L m (fun y => c * g y)) u =
      c * applyML p v_min (L + m) (applyMLIter p v_min L m g) u
    rw [ih, applyML_smul]

private lemma normSqL_smul (p : ℝ) (v_min L : ℕ) (c : ℝ) (g : ZMod (3 ^ (L + 1)) → ℝ) :
    normSqL p v_min L (fun y => c * g y) = c ^ 2 * normSqL p v_min L g := by
  unfold normSqL innerL
  have hpull : ∑ u : ZMod (3 ^ (L + 1)), syrDens3 p v_min L (proj3Step L u) * ((c * g u) * (c * g u)) =
      c ^ 2 * ∑ u : ZMod (3 ^ (L + 1)), syrDens3 p v_min L (proj3Step L u) * (g u * g u) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun u _ => by ring)
  rw [hpull]; ring

/-- **Explicit Separation: `cycWave 2` (on `ZMod 27`) Violates `InDoublingSpace 1 2` (`TRUE`)**:
`τ_3(1) = 1`, `τ_3(2) = 8`, so `cos(2π / 27) > cos(16π / 27)` (`g_cyc(2 · 1) ≠ g_cyc(1)`),
demonstrating directly how `W_L^{dbl}` kills Barrier `#63A`'s `(4x + 1)`-cycle wave! -/
private lemma cycWave_not_inDoublingSpace_L2 : ¬ InDoublingSpace 1 2 (cycWave 2) := by
  intro hdbl
  have h1 : (1 : ZMod (3 ^ 3)).val % 3 ≠ 0 := by decide
  have h2 : (2 ^ 1 * (1 : ZMod (3 ^ 3)).val) % 3 ≠ 1 := by decide
  have heq := hdbl 1 h1 h2
  have hidx1 : cycleIdx 3 (1 : ZMod (3 ^ 3)) = ⟨1, by decide⟩ := by
    have ha : aff4Iter 3 1 (0 : ZMod (3 ^ 3)) = 1 := by decide
    rw [← ha]; exact cycleIdx_aff4Iter_zero 3 ⟨1, by decide⟩
  have hidx2 : cycleIdx 3 (2 : ZMod (3 ^ 3)) = ⟨8, by decide⟩ := by
    have ha : aff4Iter 3 8 (0 : ZMod (3 ^ 3)) = 2 := by decide
    rw [← ha]; exact cycleIdx_aff4Iter_zero 3 ⟨8, by decide⟩
  have h21 : (2 : ZMod (3 ^ 3)) * 1 = 2 := mul_one 2
  rw [h21] at heq
  unfold cycWave at heq
  rw [hidx1, hidx2] at heq
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_mem : (2 * Real.pi * ((1 : ℕ) : ℝ) / (3 ^ 3 : ℝ)) ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · norm_num; linarith
  have hb_mem : (2 * Real.pi * ((8 : ℕ) : ℝ) / (3 ^ 3 : ℝ)) ∈ Set.Icc 0 Real.pi := by
    constructor
    · positivity
    · norm_num; linarith
  have hlt : 2 * Real.pi * ((1 : ℕ) : ℝ) / (3 ^ 3 : ℝ) < 2 * Real.pi * ((8 : ℕ) : ℝ) / (3 ^ 3 : ℝ) := by
    norm_num; linarith
  have hne := ne_of_lt (Real.strictAntiOn_cos ha_mem hb_mem hlt)
  exact hne heq

/-- **Flagship Theorem 3 (`[MX3A / MY3A / NA3A]` — FORMAL BARRIER `#63` (`#63A` Unconditional
`O(9^{-L})` Spectral-Gap Collapse & `#63B` Exact `1`-Fiber Delta Formula, `2`-Ray Even-Wavelet
Parity Invariance, Peak-Isolation Limit `→ 1`, & Unconditional Exponential `L^∞` Spike Blowup vs
Physical `[-1, +2]` Box), FORMAL BARRIER `#64` (Degree-`0` Box Scale-Invariance Trap & `K = √2 < 2`
Crest-Factor Collapse), & Exact Invariant Doubling Subspace `W_L^{dbl}`)**:
Proves all core obstructions of Barriers `#63`–`#64` and the exact `W_L^{dbl}` invariance law. -/
theorem formal_barriers_63_64_and_invariant_doubling_wavelet_subspace :
    -- (1) BARRIER #63A (Unconditional O(9^{-L}) collapse + crest-factor K = √2 < 2 bound):
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ),
      let r := 1 - p
      InWaveletSpace L (cycWave L) ∧
      normSqL p v_min L (cycWave L) = 1 / 2 ∧
      (∀ y : ZMod (3 ^ (L + 1)), |cycWave L y| ≤ 1 ∧
        |cycWave L y| ≤ 2 * Real.sqrt (normSqL p v_min L (cycWave L))) ∧
      1 - normSqL p v_min (L + 1) (applyML p v_min L (cycWave L)) / normSqL p v_min L (cycWave L) ≤
        (8 * Real.pi ^ 2 / (9 ^ (L + 1) : ℝ)) * (r ^ 2 * (1 + r ^ 2) / (1 - r ^ 2) ^ 3)) ∧
    -- (2) BARRIER #63A Asymptotic: NO uniform 1-step spectral gap < 1 exists even under box + crest bound!
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min : ℕ) (ε : ℝ), 0 < ε → ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L →
      (1 - ε) * normSqL p v_min L (cycWave L) ≤
        normSqL p v_min (L + 1) (applyML p v_min L (cycWave L))) ∧
    -- (3) BARRIER #63B: Exact 1-fiber delta formula + [+2, -1, -1] parity invariance + peak-isolation limit → 1:
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ) (x0 : ZMod (3 ^ (L + 1))),
      0 < syrDens3 p v_min L (proj3Step L x0) →
      let r := 1 - p
      let ρ := r ^ (2 * 3 ^ L)
      InWaveletSpace L (deltaWavelet L x0) ∧
      normSqL p v_min (L + 1) (applyML p v_min L (deltaWavelet L x0)) /
        normSqL p v_min L (deltaWavelet L x0) =
        ((1 - r ^ 2) / (1 + ρ + ρ ^ 2)) *
          ∑ t : Fin (3 ^ L),
            r ^ (4 * t.val) * syrDens3 p v_min L (proj3Step L x0) /
              res4 L r (syrDens3 p v_min L) (aff4InvIter L t.val (proj3Step L x0))) ∧
    ((∀ (v : ℕ) (s : ZMod 3), evenWaveletMod3 ((2 : ZMod 3) ^ v * s) = evenWaveletMod3 s) ∧
      ∑ s : ZMod 3, evenWaveletMod3 s = 0) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min : ℕ), PeakIsolatedAtFixedPt p v_min →
      ∀ ε : ℝ, 0 < ε → ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L →
        1 - ε ≤ normSqL p v_min (L + 1) (applyML p v_min L (deltaWavelet L (syrFixedPt v_min (L + 1)))) /
          normSqL p v_min L (deltaWavelet L (syrFixedPt v_min (L + 1)))) ∧
    -- (4) BARRIER #63B Unconditional Exponential L^∞ Spike Blowup vs Physical Box & Finite-Ray Decay:
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ) (x0 : ZMod (3 ^ (L + 1))),
      0 < syrDens3 p v_min L (proj3Step L x0) →
      2 * (2 - p) ^ L ≤ 2 ^ 2 / normSqL p v_min L (deltaWavelet L x0)) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ) (S : Finset (ZMod (3 ^ L))),
      (1 / (3 ^ (L + 1) : ℝ)) * ∑ x ∈ S, ∑ s : Fin 3,
        syrDens3 p v_min L x * (physWavelet3 p v_min L (lift3 L x s)) ^ 2 ≤
        4 * (S.card : ℝ) / (2 - p) ^ L) ∧
    -- (5) BARRIER #64: Exact Degree-0 Homogeneity / Physical-Box Scale-Invariance Trap:
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L k : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ) (c : ℝ),
      c ≠ 0 →
      normSqL p v_min (L + k) (applyMLIter p v_min L k (fun y => c * g y)) /
        normSqL p v_min L (fun y => c * g y) =
      normSqL p v_min (L + k) (applyMLIter p v_min L k g) / normSqL p v_min L g) ∧
    -- (6) [NA3A] Exact Invariant Doubling Subspace W_L^{dbl} (M_L maps W_L → W_{L+1}^{dbl}, kills cycWave 2):
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ),
      InDoublingWaveletSpace v_min (L + 1) (physWavelet3 p v_min (L + 1)) ∧
      (InWaveletSpace L g → InDoublingWaveletSpace v_min (L + 1) (applyML p v_min L g))) ∧
    ¬ InDoublingSpace 1 2 (cycWave 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cycWave_not_inDoublingSpace_L2⟩
  · intro p hp0 hp1 v_min L
    have hc := cycWave_props hp0 hp1 v_min L
    refine ⟨hc.1, hc.2.2, fun y => ⟨hc.2.1 y, ?_⟩, barrier63A_cycWave_drop hp0 hp1 v_min L⟩
    rw [hc.2.2]
    have hsq : (1 : ℝ) ≤ 2 * Real.sqrt (1 / 2) := by
      have h2 : (1 : ℝ) ^ 2 ≤ (2 * Real.sqrt (1 / 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ)]
    exact le_trans (hc.2.1 y) hsq
  · intro p hp0 hp1 v_min ε hε
    set r := 1 - p
    have hr0 : 0 < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    set C := 8 * Real.pi ^ 2 * (r ^ 2 * (1 + r ^ 2) / (1 - r ^ 2) ^ 3)
    have hC0 : 0 ≤ C := by
      have : 0 < 1 - r ^ 2 := by nlinarith
      positivity
    obtain ⟨L0, hL0⟩ := exists_nat_gt (C / ε)
    refine ⟨L0, fun L hL => ?_⟩
    have hdrop := barrier63A_cycWave_drop hp0 hp1 v_min L
    have hnorm := (cycWave_props hp0 hp1 v_min L).2.2
    have h9ge : ∀ n : ℕ, (n : ℝ) < (9 ^ (n + 1) : ℝ) := by
      intro n
      have hnat : n < 9 ^ (n + 1) := by
        induction n with
        | zero => norm_num
        | succ k ih => rw [pow_succ']; omega
      exact_mod_cast hnat
    have h9gt : C / ε < (9 ^ (L + 1) : ℝ) :=
      lt_of_lt_of_le (lt_of_lt_of_le hL0 (Nat.cast_le.mpr hL)) (le_of_lt (h9ge L))
    have hsmall : (8 * Real.pi ^ 2 / (9 ^ (L + 1) : ℝ)) * (r ^ 2 * (1 + r ^ 2) / (1 - r ^ 2) ^ 3) < ε := by
      have heq : (8 * Real.pi ^ 2 / (9 ^ (L + 1) : ℝ)) * (r ^ 2 * (1 + r ^ 2) / (1 - r ^ 2) ^ 3) =
          C / (9 ^ (L + 1) : ℝ) := by dsimp only [C]; ring
      rw [heq, div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε).mp h9gt
      linarith
    have h1sub : 1 - normSqL p v_min (L + 1) (applyML p v_min L (cycWave L)) /
        normSqL p v_min L (cycWave L) ≤ ε := le_trans hdrop (le_of_lt hsmall)
    rw [hnorm] at h1sub ⊢
    linarith
  · intro p hp0 hp1 v_min L x0 hx0
    exact ⟨(deltaWavelet_props p v_min L x0).1, barrier63B_delta_exact_ratio hp0 hp1 v_min L x0 hx0⟩
  · constructor
    · intro v s
      have h2v : (2 : ZMod 3) ^ v = 1 ∨ (2 : ZMod 3) ^ v = 2 := by
        induction v with
        | zero => left; rfl
        | succ k ih =>
          rw [pow_succ]
          rcases ih with h | h <;> rw [h]
          · right; decide
          · left; decide
      rcases h2v with h | h <;> rw [h]
      · simp
      · have hiff : ((2 : ZMod 3) * s = 0) ↔ s = 0 := by revert s; decide
        unfold evenWaveletMod3
        simp only [hiff]
    · have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
      have h1ne : ((1 : ZMod 3) = 0) ↔ False := by decide
      have h2ne : ((2 : ZMod 3) = 0) ↔ False := by decide
      rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [evenWaveletMod3, h1ne, h2ne, ↓reduceIte]
      norm_num
  · intro p hp0 hp1 v_min hiso
    exact barrier63B_peak_isolated_limit hp0 hp1 v_min hiso
  · intro p hp0 hp1 v_min L x0 hx0
    rw [(deltaWavelet_props p v_min L x0).2]
    have hup := syrDens3_upper_bound hp0 hp1 v_min L (proj3Step L x0)
    have hden_pos : 0 < (6 / (3 ^ (L + 1) : ℝ)) * syrDens3 p v_min L (proj3Step L x0) :=
      mul_pos (by positivity) hx0
    have hden_le : (6 / (3 ^ (L + 1) : ℝ)) * syrDens3 p v_min L (proj3Step L x0) ≤ 2 / (2 - p) ^ L := by
      have h3p : (3 ^ (L + 1) : ℝ) = 3 * (3 ^ L : ℝ) := by rw [pow_succ']
      have h3ne : (3 ^ L : ℝ) ≠ 0 := by positivity
      have h2p : (0 : ℝ) < 2 - p := by linarith
      calc (6 / (3 ^ (L + 1) : ℝ)) * syrDens3 p v_min L (proj3Step L x0)
          ≤ (6 / (3 ^ (L + 1) : ℝ)) * (3 / (2 - p)) ^ L :=
            mul_le_mul_of_nonneg_left hup (by positivity)
        _ = 2 / (2 - p) ^ L := by rw [h3p, div_pow]; field_simp; ring
    rw [le_div_iff₀ hden_pos]
    have h2p_pos : (0 : ℝ) < (2 - p) ^ L := pow_pos (by linarith) L
    calc 2 * (2 - p) ^ L * ((6 / (3 ^ (L + 1) : ℝ)) * syrDens3 p v_min L (proj3Step L x0))
        ≤ 2 * (2 - p) ^ L * (2 / (2 - p) ^ L) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = 2 ^ 2 := by field_simp
  · intro p hp0 hp1 v_min L S
    have hterm : ∀ x ∈ S, ∑ s : Fin 3,
        syrDens3 p v_min L x * (physWavelet3 p v_min L (lift3 L x s)) ^ 2 ≤
        12 * (3 / (2 - p)) ^ L := fun x _ => by
      have h1 : ∀ s : Fin 3, syrDens3 p v_min L x * (physWavelet3 p v_min L (lift3 L x s)) ^ 2 ≤
          4 * (3 / (2 - p)) ^ L := fun s => by
        have hb := condRatio3_bounds hp0 hp1 v_min L (lift3 L x s)
        have hsq4 : (physWavelet3 p v_min L (lift3 L x s)) ^ 2 ≤ 4 := by
          have hlo := hb.2.2.1; have hhi := hb.2.2.2; nlinarith
        have hup := syrDens3_upper_bound hp0 hp1 v_min L x
        have h2p : (0 : ℝ) < 2 - p := by linarith
        calc syrDens3 p v_min L x * (physWavelet3 p v_min L (lift3 L x s)) ^ 2
            ≤ (3 / (2 - p)) ^ L * 4 :=
              mul_le_mul hup hsq4 (sq_nonneg _) (by positivity)
          _ = 4 * (3 / (2 - p)) ^ L := by ring
      calc ∑ s : Fin 3, syrDens3 p v_min L x * (physWavelet3 p v_min L (lift3 L x s)) ^ 2
          ≤ ∑ _s : Fin 3, (4 * (3 / (2 - p)) ^ L) := Finset.sum_le_sum (fun s _ => h1 s)
        _ = 12 * (3 / (2 - p)) ^ L := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
            ring
    have hsum_le : ∑ x ∈ S, ∑ s : Fin 3,
        syrDens3 p v_min L x * (physWavelet3 p v_min L (lift3 L x s)) ^ 2 ≤
        (S.card : ℝ) * (12 * (3 / (2 - p)) ^ L) := by
      calc _ ≤ ∑ _x ∈ S, (12 * (3 / (2 - p)) ^ L) := Finset.sum_le_sum hterm
        _ = (S.card : ℝ) * (12 * (3 / (2 - p)) ^ L) := by simp [nsmul_eq_mul]
    have h3p : (3 ^ (L + 1) : ℝ) = 3 * (3 ^ L : ℝ) := by rw [pow_succ']
    have h3ne : (3 ^ L : ℝ) ≠ 0 := by positivity
    have h2p : (2 - p : ℝ) ≠ 0 := by linarith
    calc (1 / (3 ^ (L + 1) : ℝ)) * ∑ x ∈ S, ∑ s : Fin 3,
            syrDens3 p v_min L x * (physWavelet3 p v_min L (lift3 L x s)) ^ 2
        ≤ (1 / (3 ^ (L + 1) : ℝ)) * ((S.card : ℝ) * (12 * (3 / (2 - p)) ^ L)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 4 * (S.card : ℝ) / (2 - p) ^ L := by rw [h3p, div_pow]; field_simp; ring
  · intro p _ _ v_min L k g c hc
    rw [applyMLIter_smul, normSqL_smul, normSqL_smul]
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    exact mul_div_mul_left _ _ hc2
  · intro p hp0 hp1 v_min L g
    refine ⟨⟨physWavelet3_inWaveletSpace hp0 hp1 v_min (L + 1), ?_⟩,
      fun hg => ⟨applyML_inWaveletSpace hp0 hp1 v_min L hg, applyML_inDoublingSpace hp0 hp1 v_min L g⟩⟩
    intro u hu0 hu2
    rw [← applyML_physWavelet3 hp0 hp1 v_min L u, ← applyML_physWavelet3 hp0 hp1 v_min L (2 * u)]
    exact applyML_inDoublingSpace hp0 hp1 v_min L (physWavelet3 p v_min L) u hu0 hu2


/-!
## Section 4 (`[MY3B / MW3A]`): Pure-Algebra `3`-Point AM–GM vs `2 · χ²_cond` Bridge & Exact `L = 2` (`ZMod 9`) `χ²_cond` Coincidence vs Strict `δ_2` Separation
-/

/-- Exact `3`-lift geometric mean `GM_3(R_{L+1}; x) = (∏_{s : Fin 3} R_{L+1}(lift3 L x s))^{1/3}`. -/
noncomputable def fiberGM3 (p : ℝ) (v_min L : ℕ) (x : ZMod (3 ^ L)) : ℝ :=
  (∏ s : Fin 3, condRatio3 p v_min L (lift3 L x s)) ^ (1 / 3 : ℝ)

/-- Exact weighted Wall-1 AM–GM fiber deficit `E_{μ_L}[1 - GM_3(R_{L+1})]`. -/
noncomputable def amgmDeficit3 (p : ℝ) (v_min L : ℕ) : ℝ :=
  (1 / (3 ^ L : ℝ)) * ∑ x : ZMod (3 ^ L),
    syrDens3 p v_min L x * (1 - fiberGM3 p v_min L x)

/-- **Sharp 5-Line Pure-Algebra `3`-Point AM–GM vs Variance Inequality (ZERO Calculus!)**:
For ALL `a, b, c ≥ 0` with `a + b + c = 3`:
`0 ≤ 1 - (a b c)^{1/3} ≤ 1 - a b c ≤ (2 / 3) * ((a - 1)^2 + (b - 1)^2 + (c - 1)^2)`!
Sharp equality holds at BOTH `(1, 1, 1)` AND `(0, 3/2, 3/2)`. -/
private lemma three_point_amgm_deficit_le_two_thirds_var {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 3) :
    0 ≤ 1 - (a * b * c) ^ (1 / 3 : ℝ) ∧
    1 - (a * b * c) ^ (1 / 3 : ℝ) ≤ 1 - a * b * c ∧
    1 - a * b * c ≤ (2 / 3 : ℝ) * ((a - 1) ^ 2 + (b - 1) ^ 2 + (c - 1) ^ 2) := by
  have habc0 : 0 ≤ a * b * c := mul_nonneg (mul_nonneg ha hb) hc
  -- AM-GM: a * b * c ≤ 1 via 1 - a*b*c = ...? Actually prove a*b*c ≤ 1 directly!
  have habc_le1 : a * b * c ≤ 1 := by
    have h1 : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
      have hsq : 0 ≤ (a - b) ^ 2 * (a + b + c) + (b - c) ^ 2 * (a + b + c) + (c - a) ^ 2 * (a + b + c) := by
        positivity
      -- Direct SOS identity: (a + b + c)^3 - 27 a b c = a (b - c)^2 + b (c - a)^2 + c (a - b)^2 + ...
      -- Exact SOS: (a + b + c)^3 - 27 a b c = (a+b+c)*((a-b)^2+(b-c)^2+(c-a)^2)/2 + 3*(a(b-c)^2 + b(c-a)^2 + c(a-b)^2)/2?
      -- Check: a(b-c)^2 + b(c-a)^2 + c(a-b)^2 = (a+b+c)(ab+bc+ca) - 9abc!
      -- And (a+b+c)^3 - 27abc = (a+b+c)((a-b)^2+(b-c)^2+(c-a)^2)/2 + 3(a(b-c)^2 + b(c-a)^2 + c(a-b)^2)
      -- Wait: check coeff of a^3: 1/2 + 1/2 = 1; coeff of a^2 b: (-1 + 1/2) + 3(1) = ... check directly!
      -- Even simpler: (a+b+c)^3 - 27abc = (a + b + c) * ((a - b)^2 + (b - c)^2 + (c - a)^2) / 2 + ...
      -- Let's check exact SOS: (a + b + c)^3 - 27abc = (a+b+c) * (a^2+b^2+c^2-ab-bc-ca) + 3*(a+b+c)*(ab+bc+ca) - 27abc
      -- = (a+b+c)*((a-b)^2+(b-c)^2+(c-a)^2)/2 + 3*(a*(b-c)^2 + b*(c-a)^2 + c*(a-b)^2)!
      -- Check at (1,0,0): LHS = 1, RHS = 1*(1+0+1)/2 + 3*(0+0+0) = 1!
      -- Check at (1,1,0): LHS = 8, RHS = 2*(0+1+1)/2 + 3*(1+1+0) = 2 + 6 = 8!
      -- Check at (1,1,1): LHS = 0, RHS = 0!
      have hid : (a + b + c) ^ 3 - 27 * (a * b * c) =
          (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 +
          3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by ring
      have hnn : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 +
          3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by positivity
      linarith
    rw [hsum] at h1; linarith
  -- Show a*b*c ≤ (a*b*c)^{1/3} ≤ 1
  have hrpow_le1 : (a * b * c) ^ (1 / 3 : ℝ) ≤ 1 := by
    calc (a * b * c) ^ (1 / 3 : ℝ) ≤ (1 : ℝ) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow habc0 habc_le1 (by norm_num)
      _ = 1 := Real.one_rpow _
  have habc_le_rpow : a * b * c ≤ (a * b * c) ^ (1 / 3 : ℝ) := by
    rcases eq_or_lt_of_le habc0 with h0 | hpos
    · rw [← h0, Real.zero_rpow (by norm_num)]
    · calc a * b * c = (a * b * c) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (a * b * c) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos habc_le1 (by norm_num)
  -- Sharp polynomial inequality: 1 - a*b*c ≤ (2/3)*((a-1)^2 + (b-1)^2 + (c-1)^2)
  have hpoly : 1 - a * b * c ≤ (2 / 3 : ℝ) * ((a - 1) ^ 2 + (b - 1) ^ 2 + (c - 1) ^ 2) := by
    set x := a - 1; set y := b - 1; set z := c - 1
    have hxyz : x + y + z = 0 := by dsimp only [x, y, z]; linarith
    have hx : -1 ≤ x := by dsimp only [x]; linarith
    have hy : -1 ≤ y := by dsimp only [y]; linarith
    have hz : -1 ≤ z := by dsimp only [z]; linarith
    have habc_xyz : 1 - a * b * c = (1 / 2 : ℝ) * (x ^ 2 + y ^ 2 + z ^ 2) - x * y * z := by
      have ha' : a = 1 + x := by dsimp only [x]; ring
      have hb' : b = 1 + y := by dsimp only [y]; ring
      have hc' : c = 1 + z := by dsimp only [z]; ring
      rw [ha', hb', hc']
      have hsq : (x + y + z) ^ 2 = 0 := by rw [hxyz]; ring
      nlinarith
    rw [habc_xyz]
    change (1 / 2 : ℝ) * (x ^ 2 + y ^ 2 + z ^ 2) - x * y * z ≤ (2 / 3 : ℝ) * (x ^ 2 + y ^ 2 + z ^ 2)
    -- Case split on sign of x * y * z
    by_cases hpos : 0 ≤ x * y * z
    · nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    · have hneg : x * y * z < 0 := lt_of_not_ge hpos
      -- Since x + y + z = 0 and x*y*z < 0, one variable is negative and the other two are positive!
      have hcase : (z < 0 ∧ 0 < x ∧ 0 < y) ∨ (y < 0 ∧ 0 < x ∧ 0 < z) ∨ (x < 0 ∧ 0 < y ∧ 0 < z) := by
        rcases lt_trichotomy x 0 with hx' | hx0 | hx'
        · rcases lt_trichotomy y 0 with hy' | hy0 | hy'
          · have : 0 < z := by linarith
            exfalso; have : 0 < x * y * z := mul_pos (mul_pos_of_neg_of_neg hx' hy') this; linarith
          · exfalso; rw [hy0] at hneg; simp at hneg
          · rcases lt_trichotomy z 0 with hz' | hz0 | hz'
            · exfalso; have : 0 < x * y * z := by nlinarith
              linarith
            · exfalso; rw [hz0] at hneg; simp at hneg
            · right; right; exact ⟨hx', hy', hz'⟩
        · exfalso; rw [hx0] at hneg; simp at hneg
        · rcases lt_trichotomy y 0 with hy' | hy0 | hy'
          · rcases lt_trichotomy z 0 with hz' | hz0 | hz'
            · exfalso; have : 0 < x * y * z := by nlinarith
              linarith
            · exfalso; rw [hz0] at hneg; simp at hneg
            · right; left; exact ⟨hy', hx', hz'⟩
          · exfalso; rw [hy0] at hneg; simp at hneg
          · have : z < 0 := by linarith
            left; exact ⟨this, hx', hy'⟩
      have hsym : ∀ u v w : ℝ, u + v + w = 0 → -1 ≤ w → 0 < u → 0 < v →
          (1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2) - u * v * w ≤ (2 / 3 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2) := by
        intro u v w huvw hw hu hv
        have hw_eq : w = -(u + v) := by linarith
        have huv_le1 : 0 ≤ 1 - u - v := by linarith
        have hid : (2 / 3 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2) - ((1 / 2 : ℝ) * (u ^ 2 + v ^ 2 + w ^ 2) - u * v * w) =
            (1 / 3 : ℝ) * (u - v) ^ 2 + u * v * (1 - u - v) := by
          rw [hw_eq]; ring
        have hnn : 0 ≤ (1 / 3 : ℝ) * (u - v) ^ 2 + u * v * (1 - u - v) := by positivity
        linarith
      rcases hcase with ⟨hz', hx', hy'⟩ | ⟨hy', hx', hz'⟩ | ⟨hx', hy', hz'⟩
      · exact hsym x y z hxyz hz hx' hy'
      · have h := hsym x z y (by linarith) hy hx' hz'
        linarith [show x * z * y = x * y * z by ring]
      · have h := hsym y z x (by linarith) hx hy' hz'
        linarith [show y * z * x = x * y * z by ring]
  exact ⟨by linarith, by linarith, hpoly⟩

/-- **Wall-1 AM–GM Deficit vs `2 · χ²_cond` Bridge** (`∀ p ∈ (0, 1), v_min, L`):
`0 ≤ E_{μ_L}[1 - GM_3(R_{L+1})] ≤ 2 * χ²_cond(L + 1)`! -/
private lemma amgmDeficit3_le_two_chiSqCond3 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    0 ≤ amgmDeficit3 p v_min L ∧ amgmDeficit3 p v_min L ≤ 2 * chiSqCond3 p v_min L := by
  have hfib : ∀ x : ZMod (3 ^ L),
      0 ≤ syrDens3 p v_min L x * (1 - fiberGM3 p v_min L x) ∧
      syrDens3 p v_min L x * (1 - fiberGM3 p v_min L x) ≤
        (2 / 3 : ℝ) * ∑ s : Fin 3, syrDens3 p v_min L x * (condRatio3 p v_min L (lift3 L x s) - 1) ^ 2 := fun x => by
    by_cases hx : syrDens3 p v_min L x = 0
    · simp [hx]
    · have hx_pos : 0 < syrDens3 p v_min L x :=
        lt_of_le_of_ne (syrDens3_nonneg hp0 hp1 v_min L x) (Ne.symm hx)
      set a := condRatio3 p v_min L (lift3 L x 0)
      set b := condRatio3 p v_min L (lift3 L x 1)
      set c := condRatio3 p v_min L (lift3 L x 2)
      have ha : 0 ≤ a := (condRatio3_bounds hp0 hp1 v_min L _).1
      have hb : 0 ≤ b := (condRatio3_bounds hp0 hp1 v_min L _).1
      have hc : 0 ≤ c := (condRatio3_bounds hp0 hp1 v_min L _).1
      have hsum : a + b + c = 3 := by
        have hproj := syrDens3_projective hp0 hp1 v_min L x
        have h3 : ∑ s : Fin 3, syrDens3 p v_min (L + 1) (lift3 L x s) = 3 * syrDens3 p v_min L x := by linarith
        have hf : (syrDens3 p v_min L x = 0) ↔ False := iff_false_intro hx
        have hR : ∀ s : Fin 3, condRatio3 p v_min L (lift3 L x s) =
            syrDens3 p v_min (L + 1) (lift3 L x s) / syrDens3 p v_min L x := fun s => by
          unfold condRatio3; rw [proj3Step_lift3]; simp only [hf, ↓reduceIte]
        dsimp only [a, b, c]
        rw [hR 0, hR 1, hR 2, ← add_div, ← add_div]
        rw [Fin.sum_univ_three] at h3
        rw [h3, mul_div_cancel_right₀ _ hx]
      have hamgm := three_point_amgm_deficit_le_two_thirds_var ha hb hc hsum
      have hgm_eq : fiberGM3 p v_min L x = (a * b * c) ^ (1 / 3 : ℝ) := by
        unfold fiberGM3; rw [Fin.prod_univ_three]
      rw [hgm_eq]
      refine ⟨mul_nonneg (le_of_lt hx_pos) hamgm.1, ?_⟩
      rw [Fin.sum_univ_three]
      have hle : 1 - (a * b * c) ^ (1 / 3 : ℝ) ≤ (2 / 3 : ℝ) * ((a - 1) ^ 2 + (b - 1) ^ 2 + (c - 1) ^ 2) :=
        le_trans hamgm.2.1 hamgm.2.2
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hx_pos)
      calc syrDens3 p v_min L x * (1 - (a * b * c) ^ (1 / 3 : ℝ))
          ≤ syrDens3 p v_min L x * ((2 / 3 : ℝ) * ((a - 1) ^ 2 + (b - 1) ^ 2 + (c - 1) ^ 2)) := hmul
        _ = (2 / 3 : ℝ) * (syrDens3 p v_min L x * (a - 1) ^ 2 +
            syrDens3 p v_min L x * (b - 1) ^ 2 + syrDens3 p v_min L x * (c - 1) ^ 2) := by ring
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg (fun x _ => (hfib x).1)), ?_⟩
  unfold amgmDeficit3 chiSqCond3 condFDiv3
  rw [sum_zmod_fibers L]
  simp only [proj3Step_lift3]
  have h3p : (3 ^ (L + 1) : ℝ) = 3 * (3 ^ L : ℝ) := by rw [pow_succ']
  have hsum_le := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => (hfib x).2)
  rw [← Finset.mul_sum] at hsum_le
  have hcoeff : (1 / (3 ^ L : ℝ)) * (2 / 3 : ℝ) = 2 * (1 / (3 ^ (L + 1) : ℝ)) := by
    rw [h3p]; ring
  calc (1 / (3 ^ L : ℝ)) * ∑ x : ZMod (3 ^ L), syrDens3 p v_min L x * (1 - fiberGM3 p v_min L x)
      ≤ (1 / (3 ^ L : ℝ)) * ((2 / 3 : ℝ) * ∑ x : ZMod (3 ^ L), ∑ s : Fin 3,
          syrDens3 p v_min L x * (condRatio3 p v_min L (lift3 L x s) - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * ((1 / (3 ^ (L + 1) : ℝ)) * ∑ x : ZMod (3 ^ L), ∑ s : Fin 3,
          syrDens3 p v_min L x * (condRatio3 p v_min L (lift3 L x s) - 1) ^ 2) := by
        rw [← mul_assoc, hcoeff, mul_assoc]

/-! ### Exact `L = 2` (`ZMod 9`, `p = 1/2`) `TRUE` vs `SHIFT` `χ²_cond` Coincidence vs Strict `δ_2` Separation -/

private lemma exp_upper_bound4 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * 5 / 96 := by
  have hb := Real.exp_bound' hx0 hx1 (n := 4) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at hb
  norm_num [Nat.factorial] at hb
  linarith

private lemma sum_zmod9_explicit (f : ZMod (3 ^ 2) → ℝ) :
    ∑ u : ZMod (3 ^ 2), f u = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  have hu : (Finset.univ : Finset (ZMod (3 ^ 2))) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma level2_true_vs_shift_exact :
    chiSqCond3 (1 / 2) 1 0 = 2 / 3 ∧
    chiSqCond3 (1 / 2) 0 0 = 2 / 3 ∧
    chiSqCond3 (1 / 2) 1 1 = 2 / 7 ∧
    chiSqCond3 (1 / 2) 0 1 = 2 / 7 ∧
    chiSqCond3 (1 / 2) 1 0 - chiSqCond3 (1 / 2) 1 1 = 8 / 21 ∧
    chiSqCond3 (1 / 2) 0 0 - chiSqCond3 (1 / 2) 0 1 = 8 / 21 ∧
    deltaL3 (1 / 2) 1 1 - deltaL3 (1 / 2) 0 1 =
      (1 / 21 : ℝ) * Real.log ((11 : ℝ) ^ (11 : ℕ) / ((2 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (21 : ℕ))) ∧
    (25 / 1000 : ℝ) < deltaL3 (1 / 2) 1 1 - deltaL3 (1 / 2) 0 1 := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  -- Exact L = 1 values for TRUE (v_min = 1) and SHIFT (v_min = 0)
  have hres0 : ∀ (v : ℕ) (y : ZMod (3 ^ 0)), res4 0 (1 / 2) (syrDens3 (1 / 2) v 0) y = 4 / 3 := fun v y => by
    rw [zmod_three_pow_zero_eq y]
    unfold res4
    simp [syrDens3]
    norm_num
  have h1_true :
      syrDens3 (1 / 2) 1 1 (0 : ZMod (3 ^ 1)) = 0 ∧
      syrDens3 (1 / 2) 1 1 (1 : ZMod (3 ^ 1)) = 1 ∧
      syrDens3 (1 / 2) 1 1 (2 : ZMod (3 ^ 1)) = 2 := by
    refine ⟨syrDens3_zero_of_mod3 1 0 0 (by decide), ?_, ?_⟩
    · conv_lhs => unfold syrDens3
      rw [show ((1 : ZMod (3 ^ 1)).val) = 1 by decide]
      norm_num [hres0]
    · conv_lhs => unfold syrDens3
      rw [show ((2 : ZMod (3 ^ 1)).val) = 2 by decide]
      norm_num [hres0]
  have h1_shift :
      syrDens3 (1 / 2) 0 1 (0 : ZMod (3 ^ 1)) = 0 ∧
      syrDens3 (1 / 2) 0 1 (1 : ZMod (3 ^ 1)) = 2 ∧
      syrDens3 (1 / 2) 0 1 (2 : ZMod (3 ^ 1)) = 1 := by
    refine ⟨syrDens3_zero_of_mod3 0 0 0 (by decide), ?_, ?_⟩
    · conv_lhs => unfold syrDens3
      rw [show ((1 : ZMod (3 ^ 1)).val) = 1 by decide]
      norm_num [hres0]
    · conv_lhs => unfold syrDens3
      rw [show ((2 : ZMod (3 ^ 1)).val) = 2 by decide]
      norm_num [hres0]
  -- Exact L = 1 resolvent values on ZMod 3
  have hres1_true :
      res4 1 (1 / 2) (syrDens3 (1 / 2) 1 1) (0 : ZMod (3 ^ 1)) = 8 / 21 ∧
      res4 1 (1 / 2) (syrDens3 (1 / 2) 1 1) (1 : ZMod (3 ^ 1)) = 32 / 21 ∧
      res4 1 (1 / 2) (syrDens3 (1 / 2) 1 1) (2 : ZMod (3 ^ 1)) = 44 / 21 := by
    have ha :
        aff4Iter 1 0 (0 : ZMod (3 ^ 1)) = 0 ∧ aff4Iter 1 1 (0 : ZMod (3 ^ 1)) = 1 ∧ aff4Iter 1 2 (0 : ZMod (3 ^ 1)) = 2 ∧
        aff4Iter 1 0 (1 : ZMod (3 ^ 1)) = 1 ∧ aff4Iter 1 1 (1 : ZMod (3 ^ 1)) = 2 ∧ aff4Iter 1 2 (1 : ZMod (3 ^ 1)) = 0 ∧
        aff4Iter 1 0 (2 : ZMod (3 ^ 1)) = 2 ∧ aff4Iter 1 1 (2 : ZMod (3 ^ 1)) = 0 ∧ aff4Iter 1 2 (2 : ZMod (3 ^ 1)) = 1 := by
      decide
    refine ⟨?_, ?_, ?_⟩ <;>
    · unfold res4
      change (1 - (1 / 2 : ℝ) ^ (2 * 3))⁻¹ * (∑ t : Fin 3, _) = _
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ha, h1_true]
      norm_num
  have hres1_shift :
      res4 1 (1 / 2) (syrDens3 (1 / 2) 0 1) (0 : ZMod (3 ^ 1)) = 4 / 7 ∧
      res4 1 (1 / 2) (syrDens3 (1 / 2) 0 1) (1 : ZMod (3 ^ 1)) = 16 / 7 ∧
      res4 1 (1 / 2) (syrDens3 (1 / 2) 0 1) (2 : ZMod (3 ^ 1)) = 8 / 7 := by
    have ha :
        aff4Iter 1 0 (0 : ZMod (3 ^ 1)) = 0 ∧ aff4Iter 1 1 (0 : ZMod (3 ^ 1)) = 1 ∧ aff4Iter 1 2 (0 : ZMod (3 ^ 1)) = 2 ∧
        aff4Iter 1 0 (1 : ZMod (3 ^ 1)) = 1 ∧ aff4Iter 1 1 (1 : ZMod (3 ^ 1)) = 2 ∧ aff4Iter 1 2 (1 : ZMod (3 ^ 1)) = 0 ∧
        aff4Iter 1 0 (2 : ZMod (3 ^ 1)) = 2 ∧ aff4Iter 1 1 (2 : ZMod (3 ^ 1)) = 0 ∧ aff4Iter 1 2 (2 : ZMod (3 ^ 1)) = 1 := by
      decide
    refine ⟨?_, ?_, ?_⟩ <;>
    · unfold res4
      change (1 - (1 / 2 : ℝ) ^ (2 * 3))⁻¹ * (∑ t : Fin 3, _) = _
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ha, h1_shift]
      norm_num
  -- Exact L = 2 density values on ZMod 9 for TRUE (v_min = 1)
  have h2_true :
      syrDens3 (1 / 2) 1 2 0 = 0 ∧ syrDens3 (1 / 2) 1 2 1 = 8 / 7 ∧ syrDens3 (1 / 2) 1 2 2 = 16 / 7 ∧
      syrDens3 (1 / 2) 1 2 3 = 0 ∧ syrDens3 (1 / 2) 1 2 4 = 11 / 7 ∧ syrDens3 (1 / 2) 1 2 5 = 4 / 7 ∧
      syrDens3 (1 / 2) 1 2 6 = 0 ∧ syrDens3 (1 / 2) 1 2 7 = 2 / 7 ∧ syrDens3 (1 / 2) 1 2 8 = 22 / 7 := by
    have hphi :
        phi3 1 2 (1 : ZMod (3 ^ 2)) = 1 ∧ phi3 1 1 (2 : ZMod (3 ^ 2)) = 1 ∧
        phi3 1 2 (4 : ZMod (3 ^ 2)) = 2 ∧ phi3 1 1 (5 : ZMod (3 ^ 2)) = 0 ∧
        phi3 1 2 (7 : ZMod (3 ^ 2)) = 0 ∧ phi3 1 1 (8 : ZMod (3 ^ 2)) = 2 := by decide
    refine ⟨syrDens3_zero_of_mod3 1 1 0 (by decide), ?_, ?_,
      syrDens3_zero_of_mod3 1 1 3 (by decide), ?_, ?_,
      syrDens3_zero_of_mod3 1 1 6 (by decide), ?_, ?_⟩
    · conv_lhs => unfold syrDens3
      rw [show ((1 : ZMod (3 ^ 2)).val) = 1 by decide]
      norm_num [hphi, hres1_true]
    · conv_lhs => unfold syrDens3
      rw [show ((2 : ZMod (3 ^ 2)).val) = 2 by decide]
      norm_num [hphi, hres1_true]
    · conv_lhs => unfold syrDens3
      rw [show ((4 : ZMod (3 ^ 2)).val) = 4 by decide]
      norm_num [hphi, hres1_true]
    · conv_lhs => unfold syrDens3
      rw [show ((5 : ZMod (3 ^ 2)).val) = 5 by decide]
      norm_num [hphi, hres1_true]
    · conv_lhs => unfold syrDens3
      rw [show ((7 : ZMod (3 ^ 2)).val) = 7 by decide]
      norm_num [hphi, hres1_true]
    · conv_lhs => unfold syrDens3
      rw [show ((8 : ZMod (3 ^ 2)).val) = 8 by decide]
      norm_num [hphi, hres1_true]
  -- Exact L = 2 density values on ZMod 9 for SHIFT (v_min = 0)
  have h2_shift :
      syrDens3 (1 / 2) 0 2 0 = 0 ∧ syrDens3 (1 / 2) 0 2 1 = 6 / 7 ∧ syrDens3 (1 / 2) 0 2 2 = 12 / 7 ∧
      syrDens3 (1 / 2) 0 2 3 = 0 ∧ syrDens3 (1 / 2) 0 2 4 = 24 / 7 ∧ syrDens3 (1 / 2) 0 2 5 = 3 / 7 ∧
      syrDens3 (1 / 2) 0 2 6 = 0 ∧ syrDens3 (1 / 2) 0 2 7 = 12 / 7 ∧ syrDens3 (1 / 2) 0 2 8 = 6 / 7 := by
    have hphi :
        phi3 1 0 (1 : ZMod (3 ^ 2)) = 0 ∧ phi3 1 1 (2 : ZMod (3 ^ 2)) = 1 ∧
        phi3 1 0 (4 : ZMod (3 ^ 2)) = 1 ∧ phi3 1 1 (5 : ZMod (3 ^ 2)) = 0 ∧
        phi3 1 0 (7 : ZMod (3 ^ 2)) = 2 ∧ phi3 1 1 (8 : ZMod (3 ^ 2)) = 2 := by decide
    refine ⟨syrDens3_zero_of_mod3 0 1 0 (by decide), ?_, ?_,
      syrDens3_zero_of_mod3 0 1 3 (by decide), ?_, ?_,
      syrDens3_zero_of_mod3 0 1 6 (by decide), ?_, ?_⟩
    · conv_lhs => unfold syrDens3
      rw [show ((1 : ZMod (3 ^ 2)).val) = 1 by decide]
      norm_num [hphi, hres1_shift]
    · conv_lhs => unfold syrDens3
      rw [show ((2 : ZMod (3 ^ 2)).val) = 2 by decide]
      norm_num [hphi, hres1_shift]
    · conv_lhs => unfold syrDens3
      rw [show ((4 : ZMod (3 ^ 2)).val) = 4 by decide]
      norm_num [hphi, hres1_shift]
    · conv_lhs => unfold syrDens3
      rw [show ((5 : ZMod (3 ^ 2)).val) = 5 by decide]
      norm_num [hphi, hres1_shift]
    · conv_lhs => unfold syrDens3
      rw [show ((7 : ZMod (3 ^ 2)).val) = 7 by decide]
      norm_num [hphi, hres1_shift]
    · conv_lhs => unfold syrDens3
      rw [show ((8 : ZMod (3 ^ 2)).val) = 8 by decide]
      norm_num [hphi, hres1_shift]
  have hc1_t : chiSqCond3 (1 / 2) 1 0 = 2 / 3 := by
    rw [(level1_exact_values hp0 hp1 1).1]; norm_num
  have hc1_s : chiSqCond3 (1 / 2) 0 0 = 2 / 3 := by
    rw [(level1_exact_values hp0 hp1 0).1]; norm_num
  have hproj9 :
      proj3Step 1 (0 : ZMod (3 ^ 2)) = 0 ∧ proj3Step 1 (1 : ZMod (3 ^ 2)) = 1 ∧
      proj3Step 1 (2 : ZMod (3 ^ 2)) = 2 ∧ proj3Step 1 (3 : ZMod (3 ^ 2)) = 0 ∧
      proj3Step 1 (4 : ZMod (3 ^ 2)) = 1 ∧ proj3Step 1 (5 : ZMod (3 ^ 2)) = 2 ∧
      proj3Step 1 (6 : ZMod (3 ^ 2)) = 0 ∧ proj3Step 1 (7 : ZMod (3 ^ 2)) = 1 ∧
      proj3Step 1 (8 : ZMod (3 ^ 2)) = 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (apply ZMod.val_injective; rw [proj3Step_val]; decide)
  have hc2_t : chiSqCond3 (1 / 2) 1 1 = 2 / 7 := by
    rw [chiSqCond3_eq_ratio_sum_sub_one hp0 hp1 1 1, sum_zmod9_explicit]
    simp only [hproj9, h1_true, h2_true]
    norm_num
  have hc2_s : chiSqCond3 (1 / 2) 0 1 = 2 / 7 := by
    rw [chiSqCond3_eq_ratio_sum_sub_one hp0 hp1 0 1, sum_zmod9_explicit]
    simp only [hproj9, h1_shift, h2_shift]
    norm_num
  -- Exact δ_2 separation: H(μ_1) identical for TRUE & SHIFT, so δ_2(TRUE) - δ_2(SHIFT) = H(μ_2^SHIFT) - H(μ_2^TRUE)
  have hH1_eq : shannonEnt3 (1 / 2) 1 1 = shannonEnt3 (1 / 2) 0 1 := by
    unfold shannonEnt3 syrProb3
    rw [sum_zmod3_pow1, sum_zmod3_pow1, h1_true.1, h1_true.2.1, h1_true.2.2,
      h1_shift.1, h1_shift.2.1, h1_shift.2.2]
    ring
  have hH2_shift : shannonEnt3 (1 / 2) 0 2 = Real.log 21 - (44 / 21 : ℝ) * Real.log 2 := by
    unfold shannonEnt3 syrProb3
    rw [sum_zmod9_explicit, h2_shift.1, h2_shift.2.1, h2_shift.2.2.1, h2_shift.2.2.2.1,
      h2_shift.2.2.2.2.1, h2_shift.2.2.2.2.2.1, h2_shift.2.2.2.2.2.2.1,
      h2_shift.2.2.2.2.2.2.2.1, h2_shift.2.2.2.2.2.2.2.2]
    have h9 : (3 ^ 2 : ℝ) = 9 := by norm_num
    rw [h9]
    have hs1 : (6 / 7 : ℝ) / 9 = 2 / 21 := by norm_num
    have hs2 : (12 / 7 : ℝ) / 9 = 4 / 21 := by norm_num
    have hs3 : (24 / 7 : ℝ) / 9 = 8 / 21 := by norm_num
    have hs4 : (3 / 7 : ℝ) / 9 = 1 / 21 := by norm_num
    rw [hs1, hs2, hs3, hs4]
    simp only [zero_div, zero_mul, zero_add, add_zero]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, h4, h8, Real.log_pow, Real.log_pow]; push_cast; ring
  have hH2_true : shannonEnt3 (1 / 2) 1 2 =
      Real.log 21 + Real.log 3 - (40 / 21 : ℝ) * Real.log 2 - (11 / 21 : ℝ) * Real.log 11 := by
    unfold shannonEnt3 syrProb3
    rw [sum_zmod9_explicit, h2_true.1, h2_true.2.1, h2_true.2.2.1, h2_true.2.2.2.1,
      h2_true.2.2.2.2.1, h2_true.2.2.2.2.2.1, h2_true.2.2.2.2.2.2.1,
      h2_true.2.2.2.2.2.2.2.1, h2_true.2.2.2.2.2.2.2.2]
    have h9 : (3 ^ 2 : ℝ) = 9 := by norm_num
    rw [h9]
    have ht1 : (8 / 7 : ℝ) / 9 = 8 / 63 := by norm_num
    have ht2 : (16 / 7 : ℝ) / 9 = 16 / 63 := by norm_num
    have ht3 : (11 / 7 : ℝ) / 9 = 11 / 63 := by norm_num
    have ht4 : (4 / 7 : ℝ) / 9 = 4 / 63 := by norm_num
    have ht5 : (2 / 7 : ℝ) / 9 = 2 / 63 := by norm_num
    have ht6 : (22 / 7 : ℝ) / 9 = 22 / 63 := by norm_num
    rw [ht1, ht2, ht3, ht4, ht5, ht6]
    simp only [zero_div, zero_mul, zero_add, add_zero]
    have h63 : (63 : ℝ) = 21 * 3 := by norm_num
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    have h22 : (22 : ℝ) = 2 * 11 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      h63, Real.log_mul (by norm_num) (by norm_num),
      h4, h8, h16, h22, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; ring
  have hdel_diff : deltaL3 (1 / 2) 1 1 - deltaL3 (1 / 2) 0 1 =
      (1 / 21 : ℝ) * Real.log ((11 : ℝ) ^ (11 : ℕ) / ((2 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (21 : ℕ))) := by
    unfold deltaL3
    rw [hH1_eq, hH2_shift, hH2_true]
    have hlog_rhs : Real.log ((11 : ℝ) ^ (11 : ℕ) / ((2 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (21 : ℕ))) =
        11 * Real.log 11 - 4 * Real.log 2 - 21 * Real.log 3 := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; ring
    rw [hlog_rhs]; ring
  have hdel_gt : (25 / 1000 : ℝ) < deltaL3 (1 / 2) 1 1 - deltaL3 (1 / 2) 0 1 := by
    rw [hdel_diff]
    have hexp : Real.exp (21 / 40 : ℝ) < (11 : ℝ) ^ (11 : ℕ) / ((2 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (21 : ℕ)) := by
      have hb := exp_upper_bound4 (x := 21 / 40) (by norm_num) (by norm_num)
      have hnum : (1 : ℝ) + 21 / 40 + (21 / 40) ^ 2 / 2 + (21 / 40) ^ 3 / 6 + (21 / 40) ^ 4 * 5 / 96 <
          (11 : ℝ) ^ (11 : ℕ) / ((2 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (21 : ℕ)) := by norm_num
      linarith
    have hlog := (Real.lt_log_iff_exp_lt
      (by positivity : (0 : ℝ) < (11 : ℝ) ^ (11 : ℕ) / ((2 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (21 : ℕ)))).mpr hexp
    linarith
  exact ⟨hc1_t, hc1_s, hc2_t, hc2_s, by rw [hc1_t, hc2_t]; norm_num, by rw [hc1_s, hc2_s]; norm_num,
    hdel_diff, hdel_gt⟩

/-- **Flagship Theorem 4 (`[MY3B / MW3A]` — Sharp Pure-Algebra `3`-Point AM–GM vs `2 · χ²_cond` Bridge
& Exact `L = 2` (`ZMod 9`) `TRUE` vs `SHIFT` `χ²_cond` Coincidence `2/3 → 2/7` vs Strict `δ_2` Separation)**:
Proves the sharp universal Wall-1 AM–GM bound `0 ≤ E[1 - GM_3(R_L)] ≤ 2 χ²_cond(L)` (with sharp attainment
at `(0, 3/2, 3/2)`) AND the exact `L = 2` `χ²_cond` coincidence (`2/3 → 2/7`, Lagrange drop `8/21`) vs strict
`δ_2` separation (`> 25/1000`). -/
theorem wall_one_amgm_chi_sq_bridge_and_zmod9_chi_sq_vs_delta_separation :
    (∀ (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 3 →
      0 ≤ 1 - (a * b * c) ^ (1 / 3 : ℝ) ∧
      1 - (a * b * c) ^ (1 / 3 : ℝ) ≤ 1 - a * b * c ∧
      1 - a * b * c ≤ (2 / 3 : ℝ) * ((a - 1) ^ 2 + (b - 1) ^ 2 + (c - 1) ^ 2)) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ),
      0 ≤ amgmDeficit3 p v_min L ∧ amgmDeficit3 p v_min L ≤ 2 * chiSqCond3 p v_min L) ∧
    (chiSqCond3 (1 / 2) 1 0 = 2 / 3 ∧ chiSqCond3 (1 / 2) 0 0 = 2 / 3 ∧
      chiSqCond3 (1 / 2) 1 1 = 2 / 7 ∧ chiSqCond3 (1 / 2) 0 1 = 2 / 7 ∧
      chiSqCond3 (1 / 2) 1 0 - chiSqCond3 (1 / 2) 1 1 = 8 / 21 ∧
      chiSqCond3 (1 / 2) 0 0 - chiSqCond3 (1 / 2) 0 1 = 8 / 21 ∧
      deltaL3 (1 / 2) 1 1 - deltaL3 (1 / 2) 0 1 =
        (1 / 21 : ℝ) * Real.log ((11 : ℝ) ^ (11 : ℕ) / ((2 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (21 : ℕ))) ∧
      (25 / 1000 : ℝ) < deltaL3 (1 / 2) 1 1 - deltaL3 (1 / 2) 0 1) :=
  ⟨fun _ _ _ ha hb hc hsum => three_point_amgm_deficit_le_two_thirds_var ha hb hc hsum,
   fun _ hp0 hp1 v_min L => amgmDeficit3_le_two_chiSqCond3 hp0 hp1 v_min L,
   level2_true_vs_shift_exact⟩


/-!
## Section 5: Unified Phase 25 Pillar 1 Milestone Wave 36 Master Capstone
-/

/-- **Master Theorem (Phase 25 Pillar 1 Milestone Wave 36 — Pure-Algebra `χ²_cond` Dominance,
Exact Lagrange Variance-Drop Identity, Scale-Shifting Doob-`h` Operator `M_L` & Exact Adjoint `M_L^*`,
Unified Convex `f`-Divergence DPI, Formal Barriers `#63` & `#64`, Exact Invariant Doubling Subspace
`W_L^{dbl}`, Wall-1 `2 · χ²_cond` AM–GM Bridge, & `L = 2` `χ²_cond` vs `δ_2` Separation)**:
Unifies ALL four flagship pure-theory pillars of Wave 36 in a single self-contained pure-`ℝ` module
(`0` `ℂ`, `0` `Collatz/` dependencies, `0` finite tables, `0` linter overrides). -/
theorem wall_one_wave36_chi_sq_cond_lagrange_drop_doob_h_and_barriers_63_64_master :
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ),
      0 ≤ hellSqCond3 p v_min L ∧
      hellSqCond3 p v_min L ≤ deltaL3 p v_min L ∧
      deltaL3 p v_min L ≤ chiSqCond3 p v_min L ∧
      deltaL3 p v_min (L + 1) ≤ deltaL3 p v_min L ∧
      chiSqCond3 p v_min (L + 1) ≤ chiSqCond3 p v_min L ∧
      hellSqCond3 p v_min (L + 1) ≤ hellSqCond3 p v_min L ∧
      chiSqCond3 p v_min L - chiSqCond3 p v_min (L + 1) =
        (1 / (3 ^ (L + 1) : ℝ)) * ∑ x : ZMod (3 ^ (L + 1)),
          syrDens3 p v_min (L + 1) x *
            ((1 / 3 : ℝ) * ∑ s : Fin 3, mlVar p v_min L (condRatio3 p v_min L) (lift3 (L + 1) x s))) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ)
        (z : ZMod (3 ^ (L + 2)) → ℝ),
      innerL p v_min (L + 1) (applyML p v_min L g) z = innerL p v_min L g (applyMLAdj p v_min L z) ∧
      (InWaveletSpace L g → InDoublingWaveletSpace v_min (L + 1) (applyML p v_min L g))) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min : ℕ) (ε : ℝ), 0 < ε → ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L →
      InWaveletSpace L (cycWave L) ∧
      (∀ y : ZMod (3 ^ (L + 1)), |cycWave L y| ≤ 1 ∧
        |cycWave L y| ≤ 2 * Real.sqrt (normSqL p v_min L (cycWave L))) ∧
      (1 - ε) * normSqL p v_min L (cycWave L) ≤
        normSqL p v_min (L + 1) (applyML p v_min L (cycWave L))) ∧
    (∀ (p : ℝ), 1 / 3 < p → p < 1 → ∀ (v_min L : ℕ),
      ((3 * p - 1) ^ 2 / 3) * p ^ L ≤ chiSqCond3 p v_min L) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ),
      0 ≤ amgmDeficit3 p v_min L ∧ amgmDeficit3 p v_min L ≤ 2 * chiSqCond3 p v_min L) ∧
    (¬ InDoublingSpace 1 2 (cycWave 2) ∧
      chiSqCond3 (1 / 2) 1 1 = 2 / 7 ∧ chiSqCond3 (1 / 2) 0 1 = 2 / 7 ∧
      (25 / 1000 : ℝ) < deltaL3 (1 / 2) 1 1 - deltaL3 (1 / 2) 0 1) := by
  have h1 := pure_algebra_f_divergence_sandwich_stratum_law_and_stage647_reduction
  have h2 := scale_shifting_doob_h_operator_adjoint_unified_dpi_and_lagrange_drop
  have h3 := formal_barriers_63_64_and_invariant_doubling_wavelet_subspace
  have h4 := wall_one_amgm_chi_sq_bridge_and_zmod9_chi_sq_vs_delta_separation
  refine ⟨fun p hp0 hp1 v_min L => ?_, fun p hp0 hp1 v_min L g z => ?_, fun p hp0 hp1 v_min ε hε => ?_,
    h1.2.2.2.2.1, h4.2.1, ⟨h3.2.2.2.2.2.2.2.2.2, h4.2.2.2.2.1, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2⟩⟩
  · rcases h1.1 p hp0 hp1 v_min L with ⟨ha, hb, hc⟩
    rcases h2.2.2.2.1 p hp0 hp1 v_min L with ⟨hd, he, hf, hg⟩
    exact ⟨ha, hb, hc, hd, he, hf, hg⟩
  · exact ⟨(h2.1 p hp0 hp1 v_min L g z).1, (h3.2.2.2.2.2.2.2.2.1 p hp0 hp1 v_min L g).2⟩
  · rcases h3.2.1 p hp0 hp1 v_min ε hε with ⟨L0, hL0⟩
    refine ⟨L0, fun L hL => ?_⟩
    rcases h3.1 p hp0 hp1 v_min L with ⟨hW, _, hbd, _⟩
    exact ⟨hW, hbd, hL0 L hL⟩

end WallOneConditionalChiSqLagrangeDropDoobHOperatorAndBarrier63

end

