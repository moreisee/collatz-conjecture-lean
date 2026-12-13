module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
# Wall 1 — Formal Barriers `#65` & `#66`: Closed-Form `(64x + 21)`-Cycle Analytic Witness in `W_L^{dbl}`, Exact `L^1`/Dobrushin Extreme-Point Theory, Super-Exponential `k = 1` & All-`k` Dobrushin Collapse, & 4-Divergence Hierarchy (Wave 37)

Self-contained pure-`ℝ` formalization (`0` `ℂ`, `0` `Collatz/` dependencies, `0` finite lookup tables,
`0` linter overrides) establishing:
1. **§0**: Exact single-`3^L`-cycle algebra of `A(y) = 4 y + 1` on `ZMod (3^L)`, exact finite-sum
   resolvent `res4`, projective `3`-adic Syracuse density `syrDens3 p v_min L`, scale-shifting Doob-`h`
   Markov operator `M_L` (`applyML`, `applyMLIter`), wavelet space `W_L`, and exact invariant doubling
   wavelet subspace `W_L^{dbl}` (`InDoublingWaveletSpace`).
2. **§1 (`[ND3A]` — Exact `L^1` / Dobrushin Operator Theory & Extreme-Point Theorems)**:
   - Unconditional `L^1` Markov non-expansiveness `‖M_L^{(k)} g‖_{L^1} ≤ ‖g‖_{L^1}`,
   - Exact `L^1` resolvent cancellation identity `‖M_L g‖_{L^1} = ((1 - r^2) / 3^{L+1}) ∑ |res4 (h_L ∘ π · g)|`,
   - Exact total-variation overlap identity `‖M_L^{(k)} g‖_{L^1} = ‖g‖_{L^1} - 2 E[min(M_L^{(k)} g_+, M_L^{(k)} g_-)]`,
   - **Exact `L^1` Extreme-Point Theorems** on BOTH `W_L` (single-fiber dipoles `fiberDipole`) AND
     `W_{L+1}^{dbl}` (paired doubling dipoles `dblDipole`), proving that the exact `k`-step `L^1`
     operator norm on `W_{L+1}^{dbl}` is attained with zero approximation error on paired single-fiber dipoles!
3. **§2 (`[ND3A]` — FORMAL BARRIER `#66`: Super-Exponential `k = 1` & Unconditional All-`k` `L^1` / Dobrushin Collapse)**:
   - **Exact `k = 1` Closed-Form on `W_L`**: For EVERY `p ∈ (0, 1)`, `v_min`, `L`, `x` (`h_L(x) > 0`), `i ≠ j`,
     `‖M_L (fiberDipole L x i j)‖_{L^1} / ‖fiberDipole L x i j‖_{L^1} = (1 - ρ^2) / (1 + ρ + ρ^2) ≥ 1 - 3 (1 - p)^{2 · 3^L}`;
   - **Super-Exponential `k = 1` Collapse on `W_{L+1}^{dbl}`**: Explicit algebraic witness `x_{t_0}` solving
     `(4^{t_0} - 2) x_0 = -(4^{t_0} - 1)/3` (`t_0 = 3^L + r_minor`) yields `d ∈ W_{L+1}^{dbl}` with
     `1 - ‖M_{L+1} d‖_{L^1} / ‖d‖_{L^1} ≤ 4 (1 - p)^{2 · 3^L}` (`∀ L ≥ 1, p ∈ (0, 1), v_min`);
   - **Full Unconditional All-`k` (`∀ k ≥ 1`) `L^1` / Dobrushin Collapse on `W_{L+1}^{dbl}`**: Via exact
     `M_{< T}` / `M_{≥ T}` tail truncation (`‖M_{≥ T}‖_{L^1} ≤ r^{2 T}`) and backward-path congruence
     pigeonhole (`3^k y_k + C(a) ≡ 2^{S(a)} u`), proves that for EVERY `p ∈ (0, 1)` (both supercritical
     `3p > 1` AND subcritical `3p < 1`!), EVERY `v_min`, EVERY `k ≥ 1`, and EVERY `ε > 0`, there exists
     `L0` such that for all `L ≥ L0`, some nonzero `d ∈ W_{L+1}^{dbl}` satisfies
     `(1 - ε) ‖d‖_{L^1} ≤ ‖M_{L+1}^{(k)} d‖_{L^1}`!
4. **§3 (`[NC3A]` — FORMAL BARRIER `#65`: Exact `(64x + 21)` Single-Cycle Algebra, Closed-Form Analytic Witness `wave64 ∈ W_{L+1}^{dbl}` with Exact Crest Factor `√2 ≤ 2`, & `mod 3` `mlWeight` Zero-Interference Law)**:
   - Exact single-`3^L`-cycle bijection of `B(x) = 64 x + 21 = A^3(x)` on each non-zero residue stratum `U_3^{(r)}(L + 1)`,
   - Closed-form analytic witness `wave64 v_min L ∈ W_{L+1}^{dbl}` with exact `L^2` norm `1 / 2`, exact
     crest factor `√2 ≤ 2` (`|wave64| ≤ 1`, attained at `1`), `1 / 2 ≤ ‖wave64‖_{L^1} ≤ √(1 / 2)`, exact
     `O(3^{-L})` shift Lipschitz along `(64x + 21)^m`, and exact `mod 3` `mlWeight` vanishing (`t ≡ 1 (mod 3)`
     identically zero on `y ≡ 2 (mod 3)`).
5. **§4–§5 (Pure-Algebra 4-Divergence Wall-1 Hierarchy & Master Capstone)**:
   - Universal zero-calculus chain `TV_cond(L)^2 ≤ H²_cond(L) ≤ min(2 TV_cond(L), D_KL(L)) ≤ χ²_cond(L)`,
     `TV_cond` DPI, `TV_cond` exact `r : 1` stratum law, exact `L = 1` closed form
     `TV_cond(1) = max (1/3) ((1 + p) / (3 (2 - p)))`, and unified Wave 37 Master Capstone.
-/

@[expose] public section

namespace WallOneBarriers65And66SixtyFourXPlusTwentyOneWaveAndSuperExponentialL1DobrushinCollapse

open scoped BigOperators

/-!
## Section 0: Exact `(4y + 1)` Single `3^L`-Cycle, Finite-Sum Resolvent, Projective Density `h_L`, & Scale-Shifting Doob-`h` Operator `M_L`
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

/-- Fiber lift `lift3 L x s = x + s * 3^L` in `ZMod (3^(L + 1))` for `s : Fin 3`. -/
def lift3 (L : ℕ) (x : ZMod (3 ^ L)) (s : Fin 3) : ZMod (3 ^ (L + 1)) :=
  ((x.val + s.val * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1)))

/-- Exact minimal admissible exponent `v_0(u) ∈ {v_min, v_min + 1}` for `u ≢ 0 (mod 3)`. -/
def v0Mod3 (v_min : ℕ) (u_val : ℕ) : ℕ :=
  if (2 ^ v_min * u_val) % 3 = 1 then v_min else v_min + 1

/-- Exact finite-sum resolvent `(I - r^2 A)^{-1} f` on `ZMod (3^L)` along the single `3^L`-cycle `A`. -/
noncomputable def res4 (L : ℕ) (r : ℝ) (f : ZMod (3 ^ L) → ℝ) (y : ZMod (3 ^ L)) : ℝ :=
  (1 - r ^ (2 * 3 ^ L))⁻¹ * ∑ t : Fin (3 ^ L), r ^ (2 * t.val) * f (aff4Iter L t.val y)

/-- Exact projective `3`-adic Syracuse transfer density `h_L : ZMod (3^L) → ℝ`
normalized to `∑ u, h_L u = 3^L`. -/
noncomputable def syrDens3 (p : ℝ) (v_min : ℕ) : (L : ℕ) → ZMod (3 ^ L) → ℝ
  | 0, _ => 1
  | L + 1, u =>
      if u.val % 3 = 0 then 0
      else if (2 ^ v_min * u.val) % 3 = 1 then
        3 * p * res4 L (1 - p) (syrDens3 p v_min L) (phi3 L v_min u)
      else
        3 * p * (1 - p) * res4 L (1 - p) (syrDens3 p v_min L) (phi3 L (v_min + 1) u)

/-- Exact conditional fiber ratio `R_L(u) = h_L(u) / h_{L-1}(π u)`. -/
noncomputable def condRatio3 (p : ℝ) (v_min L : ℕ) (u : ZMod (3 ^ (L + 1))) : ℝ :=
  if syrDens3 p v_min L (proj3Step L u) = 0 then 0
  else syrDens3 p v_min (L + 1) u / syrDens3 p v_min L (proj3Step L u)

/-- Exact centered conditional wavelet `g_L(u) = R_L(u) - 1` on support. -/
noncomputable def physWavelet3 (p : ℝ) (v_min L : ℕ) (u : ZMod (3 ^ (L + 1))) : ℝ :=
  if syrDens3 p v_min L (proj3Step L u) = 0 then 0
  else condRatio3 p v_min L u - 1

/-- Scale-`L` weighted `L^2(ν_L)` squared norm `‖g‖_L^2 = (1/3^{L+1}) ∑ h_L(π u) g(u)^2`. -/
noncomputable def normSqL (p : ℝ) (v_min L : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ) : ℝ :=
  (1 / (3 ^ (L + 1) : ℝ)) * ∑ u : ZMod (3 ^ (L + 1)),
    syrDens3 p v_min L (proj3Step L u) * (g u) ^ 2

/-- Scale-`L` weighted `L^1(ν_L)` norm `‖g‖_{L^1(ν_L)} = (1/3^{L+1}) ∑ h_L(π u) |g(u)|`. -/
noncomputable def normL1 (p : ℝ) (v_min L : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ) : ℝ :=
  (1 / (3 ^ (L + 1) : ℝ)) * ∑ u : ZMod (3 ^ (L + 1)),
    syrDens3 p v_min L (proj3Step L u) * |g u|

/-- Exact scale-shifting Doob-`h` Markov operator `M_L : L^1(ν_L) → L^1(ν_{L+1})`. -/
noncomputable def applyML (p : ℝ) (v_min L : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ)
    (u : ZMod (3 ^ (L + 2))) : ℝ :=
  if u.val % 3 = 0 then 0
  else if (2 ^ v_min * u.val) % 3 = 1 then
    (3 * p * res4 (L + 1) (1 - p) (fun y => syrDens3 p v_min L (proj3Step L y) * g y)
      (phi3 (L + 1) v_min u)) / syrDens3 p v_min (L + 1) (proj3Step (L + 1) u)
  else
    (3 * p * (1 - p) * res4 (L + 1) (1 - p) (fun y => syrDens3 p v_min L (proj3Step L y) * g y)
      (phi3 (L + 1) (v_min + 1) u)) / syrDens3 p v_min (L + 1) (proj3Step (L + 1) u)

/-- Exact Markov transition weight `w_L(u, t)` representing `(M_L g)(u)`. -/
noncomputable def mlWeight (p : ℝ) (v_min L : ℕ) (u : ZMod (3 ^ (L + 2)))
    (t : Fin (3 ^ (L + 1))) : ℝ :=
  if u.val % 3 = 0 then 0
  else
    let y := phi3 (L + 1) (v0Mod3 v_min u.val) u
    ((1 - (1 - p) ^ (2 * 3 ^ (L + 1)))⁻¹ *
      (1 - p) ^ (2 * t.val) * syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) t.val y))) /
      res4 L (1 - p) (syrDens3 p v_min L) (proj3Step L y)

/-- Iterated `k`-step scale-shifting operator `M_L^{(k)} = M_{L+k-1} ∘ ⋯ ∘ M_L`. -/
noncomputable def applyMLIter (p : ℝ) (v_min L : ℕ) :
    (k : ℕ) → (ZMod (3 ^ (L + 1)) → ℝ) → (ZMod (3 ^ (L + k + 1)) → ℝ)
  | 0, g => g
  | k + 1, g => applyML p v_min (L + k) (applyMLIter p v_min L k g)

/-- Wavelet zero-fiber-mean subspace `W_L = {g : ∀ x, ∑_{s : Fin 3} g(lift3 L x s) = 0}`. -/
def InWaveletSpace (L : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ) : Prop :=
  ∀ x : ZMod (3 ^ L), ∑ s : Fin 3, g (lift3 L x s) = 0

/-- Exact doubling-symmetry subspace `g(2 u) = g(u)` on Stratum 2 (`u ≢ 0, 2^{v_min} u ≢ 1 mod 3`). -/
def InDoublingSpace (v_min L : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ) : Prop :=
  ∀ u : ZMod (3 ^ (L + 1)), u.val % 3 ≠ 0 → (2 ^ v_min * u.val) % 3 ≠ 1 → g (2 * u) = g u

/-- Exact invariant doubling-wavelet subspace `W_L^{dbl} = W_L ∩ InDoublingSpace`. -/
def InDoublingWaveletSpace (v_min L : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ) : Prop :=
  InWaveletSpace L g ∧ InDoublingSpace v_min L g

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

private lemma mul_two_injective (L : ℕ) :
    Function.Injective (fun u : ZMod (3 ^ L) => (2 : ZMod (3 ^ L)) * u) := by
  intro a b hab
  have h := congrArg (inv2_3 L * ·) hab
  simpa [← mul_assoc, inv2_3_mul_two] using h

private lemma proj3Step_val (L : ℕ) (u : ZMod (3 ^ (L + 1))) :
    (proj3Step L u).val = u.val % 3 ^ L := by
  unfold proj3Step proj3
  conv_lhs => rw [← ZMod.natCast_zmod_val u]
  rw [map_natCast, ZMod.val_natCast]

private lemma proj3Step_mod3 (L : ℕ) (hL : 1 ≤ L) (u : ZMod (3 ^ (L + 1))) :
    (proj3Step L u).val % 3 = u.val % 3 := by
  rw [proj3Step_val]
  exact Nat.mod_mod_of_dvd u.val (dvd_pow_self 3 (by omega))

private lemma two_mul_val_mod3 (L : ℕ) (u : ZMod (3 ^ (L + 1))) :
    (2 * u).val % 3 = (2 * u.val) % 3 := by
  have hc : (2 * u : ZMod (3 ^ (L + 1))) = ((2 * u.val : ℕ) : ZMod (3 ^ (L + 1))) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  rw [hc, ZMod.val_natCast]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero L))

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
  | succ k ih => rw [Nat.succ_add]; simp only [aff4Iter, ih]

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
    rw [hstep, h2, h1]; dsimp only [m]; ring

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
  | succ k ih => simp only [aff4Iter, qLift3_aff4, ih, pow_succ', mul_assoc]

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
    | succ k ih => intro z; rw [Nat.mul_succ, aff4Iter_add, aff4Iter_period, ih]
  rw [hmul]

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
    have hnat : (3 * n + 1) + 3 ^ (L + 1) = 3 ^ (L + 2) * q + (3 * rem + 1) := by
      have hp1 : 3 ^ (L + 1) = 3 * 3 ^ L := pow_succ' 3 L
      have hp2 : 3 ^ (L + 2) = 3 * 3 ^ (L + 1) := pow_succ' 3 (L + 1)
      calc (3 * n + 1) + 3 ^ (L + 1) = 3 * (n + 3 ^ L) + 1 := by rw [hp1]; ring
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

/-- **Exact Single `3^L`-Cycle Bijection Theorem**: `t : Fin (3^L) ↦ A^t(0)` bijects `Fin (3^L) ≃ ZMod (3^L)`. -/
theorem aff4Iter_zero_bijective (L : ℕ) :
    Function.Bijective (fun t : Fin (3 ^ L) => aff4Iter L t.val 0) := by
  have hinj : Function.Injective (fun t : Fin (3 ^ L) => aff4Iter L t.val 0) := by
    induction L with
    | zero => intro a b _; ext; omega
    | succ k ih =>
      intro a b hab
      have hproj := congrArg (proj3Step k) hab
      simp only [proj3Step_aff4Iter, map_zero] at hproj
      rw [aff4Iter_mod_period k a.val 0, aff4Iter_mod_period k b.val 0] at hproj
      have hmod : a.val % 3 ^ k = b.val % 3 ^ k := by
        have hlt_a : a.val % 3 ^ k < 3 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
        have hlt_b : b.val % 3 ^ k < 3 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
        exact congrArg Fin.val (ih (a₁ := ⟨a.val % 3 ^ k, hlt_a⟩) (a₂ := ⟨b.val % 3 ^ k, hlt_b⟩) hproj)
      set r := a.val % 3 ^ k
      set qa := a.val / 3 ^ k
      set qb := b.val / 3 ^ k
      have ha_eq : a.val = qa * 3 ^ k + r := by
        have hdm := Nat.div_add_mod a.val (3 ^ k); dsimp only [qa, r]; linarith
      have hb_eq : b.val = qb * 3 ^ k + r := by
        have hdm := Nat.div_add_mod b.val (3 ^ k)
        rw [mul_comm] at hdm; rw [hmod]; dsimp only [qb]; exact hdm.symm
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
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, ZMod.card]⟩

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

private lemma one_sub_pow_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {n : ℕ} (hn : 1 ≤ n) :
    0 < 1 - r ^ n := by
  have h1 : r ^ n ≤ r ^ 1 := pow_le_pow_of_le_one hr0 (le_of_lt hr1) hn
  linarith [pow_one r]

private lemma res4_eq (L : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : ZMod (3 ^ L) → ℝ) (y : ZMod (3 ^ L)) :
    res4 L r f y - r ^ 2 * res4 L r f (aff4 L y) = f y := by
  let M := 3 ^ L
  have hM : 1 ≤ M := Nat.pow_pos (by decide)
  have hden : 0 < 1 - r ^ (2 * M) := one_sub_pow_pos hr0 hr1 (by omega)
  have hden_ne : 1 - r ^ (2 * M) ≠ 0 := ne_of_gt hden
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
    rw [hpull,
      Fin.sum_univ_eq_sum_range (fun k => r ^ (2 * k) * f (aff4Iter L k y)) M,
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
      rw [Finset.sum_range_succ, show (M - 1) + 1 = M by omega, aff4Iter_period]
    rw [hsplit1, hsplit2]; ring
  calc res4 L r f y - r ^ 2 * res4 L r f (aff4 L y)
      = (1 - r ^ (2 * M))⁻¹ *
          ((∑ t : Fin M, r ^ (2 * t.val) * f (aff4Iter L t.val y)) -
            r ^ 2 * (∑ t : Fin M, r ^ (2 * t.val) * f (aff4Iter L t.val (aff4 L y)))) := by
        unfold res4; dsimp only [M]; ring
    _ = (1 - r ^ (2 * M))⁻¹ * ((1 - r ^ (2 * M)) * f y) := by rw [hshift]
    _ = f y := by rw [← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]

private lemma res4_unique (L : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f G : ZMod (3 ^ L) → ℝ) (hG : ∀ y, G y - r ^ 2 * G (aff4 L y) = f y) :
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
      have hGt := hG (aff4Iter L t.val y)
      rw [ha, show 2 * (t.val + 1) = 2 * t.val + 2 by omega, pow_add]
      have hmul := congrArg (fun z => r ^ (2 * t.val) * z) hGt
      linarith [hmul]
    rw [Finset.sum_congr rfl (fun t _ => hsub t), Finset.sum_sub_distrib,
      Fin.sum_univ_eq_sum_range (fun k => r ^ (2 * k) * G (aff4Iter L k y)) M,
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
      rw [show (M - 1) + 1 = M by omega, aff4Iter_period]
    rw [h1, h2]; ring
  calc G y = (1 - r ^ (2 * M))⁻¹ * ((1 - r ^ (2 * M)) * G y) := by
        rw [← mul_assoc, inv_mul_cancel₀ hden, one_mul]
    _ = (1 - r ^ (2 * M))⁻¹ * ∑ t : Fin M, r ^ (2 * t.val) * f (aff4Iter L t.val y) := by rw [← htele]
    _ = res4 L r f y := by unfold res4; rfl

private lemma res4_sum (L : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (f : ZMod (3 ^ L) → ℝ) :
    ∑ y : ZMod (3 ^ L), res4 L r f y = (1 - r ^ 2)⁻¹ * ∑ y : ZMod (3 ^ L), f y := by
  have h1 : ∑ y : ZMod (3 ^ L), (res4 L r f y - r ^ 2 * res4 L r f (aff4 L y)) =
      ∑ y : ZMod (3 ^ L), f y := Finset.sum_congr rfl (fun y _ => res4_eq L hr0 hr1 f y)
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
  have hden : 0 < 1 - r ^ (2 * 3 ^ L) := one_sub_pow_pos hr0 hr1
    (by have := Nat.pow_pos (a := 3) (n := L) (by decide); omega)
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
  set t0 : Fin (3 ^ L) :=
    ⟨((cycleIdx L y0).val + 3 ^ L - (cycleIdx L y).val) % 3 ^ L,
     Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have hhit : aff4Iter L t0.val y = y0 := by
    apply (aff4CycleEquiv L).symm.injective
    change cycleIdx L (aff4Iter L t0.val y) = cycleIdx L y0
    ext; rw [cycleIdx_aff4Iter_val]
    have hlt1 := (cycleIdx L y).isLt; have hlt2 := (cycleIdx L y0).isLt
    have hmod : (((cycleIdx L y0).val + 3 ^ L - (cycleIdx L y).val) % 3 ^ L + (cycleIdx L y).val) % 3 ^ L =
        ((cycleIdx L y0).val + 3 ^ L) % 3 ^ L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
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
    rw [proj3Step_aff4]; exact res4_eq L hr0 hr1 ψ (proj3Step L z)
  exact (res4_unique (L + 1) hr0 hr1 (fun z => ψ (proj3Step L z)) (fun z => res4 L r ψ (proj3Step L z)) hG y).symm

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

private lemma qLift3_phi3 (L v : ℕ) (u : ZMod (3 ^ (L + 1))) (h1 : (2 ^ v * u.val) % 3 = 1) :
    qLift3 L (phi3 L v u) = (2 : ZMod (3 ^ (L + 1))) ^ v * u := by
  set w : ZMod (3 ^ (L + 1)) := (2 : ZMod (3 ^ (L + 1))) ^ v * u - 1
  have hw_mod : w.val % 3 = 0 := by
    set n := ((2 : ZMod (3 ^ (L + 1))) ^ v * u).val
    have hn_lt : n < 3 ^ (L + 1) := ((2 : ZMod (3 ^ (L + 1))) ^ v * u).val_lt
    have h2 : n % 3 = 1 := by dsimp only [n]; rw [two_pow_val_mod3]; exact h1
    have hpos : 1 ≤ n := by omega
    have hw_eq : w = ((n - 1 : ℕ) : ZMod (3 ^ (L + 1))) := by
      dsimp only [w, n]; rw [Nat.cast_sub hpos, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [hw_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : n - 1 < 3 ^ (L + 1))]; omega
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

private lemma proj3Step_phi3 (L v : ℕ) (u : ZMod (3 ^ (L + 2))) (h1 : (2 ^ v * u.val) % 3 = 1) :
    proj3Step L (phi3 (L + 1) v u) = phi3 L v (proj3Step (L + 1) u) := by
  apply qLift3_injective L
  have h1p : (2 ^ v * (proj3Step (L + 1) u).val) % 3 = 1 := by
    rw [Nat.mul_mod, proj3Step_mod3 (L + 1) (by omega), ← Nat.mul_mod]; exact h1
  rw [qLift3_phi3 L v (proj3Step (L + 1) u) h1p]
  have hq := congrArg (proj3Step (L + 1)) (qLift3_phi3 (L + 1) v u h1)
  rw [map_mul, map_pow, map_ofNat] at hq
  rw [← hq]; unfold qLift3; rw [map_natCast, proj3Step_val]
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

private lemma lift3_val (L : ℕ) (x : ZMod (3 ^ L)) (s : Fin 3) :
    (lift3 L x s).val = x.val + s.val * 3 ^ L := by
  unfold lift3; rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have hx := x.val_lt; have hs := s.isLt; rw [pow_succ']; nlinarith

private lemma proj3Step_lift3 (L : ℕ) (x : ZMod (3 ^ L)) (s : Fin 3) :
    proj3Step L (lift3 L x s) = x := by
  unfold proj3Step proj3 lift3
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]

private lemma lift3_inj (L : ℕ) (x : ZMod (3 ^ L)) {s1 s2 : Fin 3}
    (h : lift3 L x s1 = lift3 L x s2) : s1 = s2 := by
  have hv := congrArg ZMod.val h
  rw [lift3_val, lift3_val] at hv
  have hmul : s1.val * 3 ^ L = s2.val * 3 ^ L := by omega
  ext; exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) hmul

private lemma eq_lift3_proj (L : ℕ) (u : ZMod (3 ^ (L + 1))) :
    u = lift3 L (proj3Step L u) ⟨u.val / 3 ^ L, val_div_three_pow_lt L u⟩ := by
  apply ZMod.val_injective; rw [lift3_val, proj3Step_val]
  have hdm := Nat.div_add_mod u.val (3 ^ L); linarith

private lemma lift3_mod3 (L : ℕ) (x : ZMod (3 ^ (L + 1))) (s : Fin 3) :
    (lift3 (L + 1) x s).val % 3 = x.val % 3 := by
  rw [lift3_val, Nat.add_mod,
    show (s.val * 3 ^ (L + 1)) % 3 = 0 from
      Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (dvd_pow_self 3 (Nat.succ_ne_zero L)) _),
    add_zero, Nat.mod_mod]

private lemma sum_zmod_fibers (L : ℕ) (f : ZMod (3 ^ (L + 1)) → ℝ) :
    ∑ u : ZMod (3 ^ (L + 1)), f u = ∑ x : ZMod (3 ^ L), ∑ s : Fin 3, f (lift3 L x s) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun p : ZMod (3 ^ L) × Fin 3 => lift3 L p.1 p.2) ?_ _ _ (fun _ => rfl)).symm
  have hinj : Function.Injective (fun p : ZMod (3 ^ L) × Fin 3 => lift3 L p.1 p.2) := by
    intro a b hab
    have hx := congrArg (proj3Step L) hab
    rw [proj3Step_lift3, proj3Step_lift3] at hx
    have hs : a.2 = b.2 := lift3_inj L a.1 (by dsimp only at hab; rw [← hx] at hab; exact hab)
    exact Prod.ext hx hs
  have hcard : Fintype.card (ZMod (3 ^ L) × Fin 3) = Fintype.card (ZMod (3 ^ (L + 1))) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, ZMod.card, pow_succ]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

private lemma stratum_sum_eq (L v : ℕ) (F : ZMod (3 ^ L) → ℝ) :
    ∑ u : ZMod (3 ^ (L + 1)),
      (if u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1 then F (phi3 L v u) else 0) =
    ∑ y : ZMod (3 ^ L), F y := by
  let ψ : ZMod (3 ^ L) → ZMod (3 ^ (L + 1)) := fun y => (inv2_3 (L + 1)) ^ v * qLift3 L y
  have hψ_inj : Function.Injective ψ := fun a b hab => by
    have h := congrArg (phi3 L v) hab; simpa [ψ, phi3_qLift3_inv2] using h
  have hψ_mod : ∀ y : ZMod (3 ^ L), (ψ y).val % 3 ≠ 0 ∧ (2 ^ v * (ψ y).val) % 3 = 1 := fun y => by
    have h2 : (2 : ZMod (3 ^ (L + 1))) ^ v * ψ y = qLift3 L y := by
      dsimp only [ψ]; rw [← mul_assoc, two_pow_mul_inv2_3_pow, one_mul]
    have hm : (2 ^ v * (ψ y).val) % 3 = 1 := by rw [← two_pow_val_mod3, h2, qLift3_val]; omega
    exact ⟨fun h0 => by rw [Nat.mul_mod, h0, mul_zero] at hm; omega, hm⟩
  have hmem : ∀ u : ZMod (3 ^ (L + 1)),
      (u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1) ↔ ∃ y : ZMod (3 ^ L), ψ y = u := fun u => by
    constructor
    · intro ⟨_, h1⟩
      refine ⟨phi3 L v u, ?_⟩
      dsimp only [ψ]; rw [qLift3_phi3 L v u h1, ← mul_assoc, inv2_3_pow_mul_two_pow, one_mul]
    · rintro ⟨y, rfl⟩; exact hψ_mod y
  symm
  calc ∑ y : ZMod (3 ^ L), F y
      = ∑ y : ZMod (3 ^ L),
          if (ψ y).val % 3 ≠ 0 ∧ (2 ^ v * (ψ y).val) % 3 = 1 then F (phi3 L v (ψ y)) else 0 := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have hc : ((ψ y).val % 3 ≠ 0 ∧ (2 ^ v * (ψ y).val) % 3 = 1) ↔ True := iff_true_intro (hψ_mod y)
        simp only [hc, ↓reduceIte, ψ, phi3_qLift3_inv2]
    _ = ∑ u ∈ Finset.univ.image ψ,
          if u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1 then F (phi3 L v u) else 0 := by
        rw [Finset.sum_image (fun a _ b _ h => hψ_inj h)]
    _ = ∑ u : ZMod (3 ^ (L + 1)),
          if u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1 then F (phi3 L v u) else 0 := by
        refine Finset.sum_subset (Finset.subset_univ _) (fun u _ hu => ?_)
        have hnot : ¬ (u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 = 1) := fun hc => by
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
    have h2v := two_pow_mod3 v
    have hstep : (2 ^ (v + 1) * u.val) % 3 = (2 * ((2 ^ v * u.val) % 3)) % 3 := by
      rw [pow_succ', mul_assoc, Nat.mul_mod, Nat.mul_mod (2 ^ v)]
    constructor
    · rintro ⟨hu0, hne1⟩
      refine ⟨hu0, ?_⟩
      have hne0 : (2 ^ v * u.val) % 3 ≠ 0 := by
        rw [Nat.mul_mod]; rcases h2v with h | h <;> rw [h] <;> omega
      have h2 : (2 ^ v * u.val) % 3 = 2 := by omega
      rw [hstep, h2]
    · rintro ⟨hu0, h1⟩; refine ⟨hu0, fun heq => by rw [hstep, heq] at h1; omega⟩
  have hcong : ∑ u : ZMod (3 ^ (L + 1)),
      (if u.val % 3 ≠ 0 ∧ (2 ^ v * u.val) % 3 ≠ 1 then F (phi3 L (v + 1) u) else 0) =
      ∑ u : ZMod (3 ^ (L + 1)),
      (if u.val % 3 ≠ 0 ∧ (2 ^ (v + 1) * u.val) % 3 = 1 then F (phi3 L (v + 1) u) else 0) :=
    Finset.sum_congr rfl (fun u _ => by simp only [hcond_eq u])
  rw [hcong]
  exact stratum_sum_eq L (v + 1) F

private lemma sum_fiber_phi3 (L v : ℕ) (x : ZMod (3 ^ (L + 1)))
    (h1 : (2 ^ v * x.val) % 3 = 1) (F : ZMod (3 ^ (L + 1)) → ℝ) :
    ∑ s : Fin 3, F (phi3 (L + 1) v (lift3 (L + 1) x s)) =
    ∑ t : Fin 3, F (lift3 L (phi3 L v x) t) := by
  have h1s : ∀ s : Fin 3, (2 ^ v * (lift3 (L + 1) x s).val) % 3 = 1 := fun s => by
    rw [Nat.mul_mod, lift3_mod3, ← Nat.mul_mod]; exact h1
  have hproj : ∀ s : Fin 3, proj3Step L (phi3 (L + 1) v (lift3 (L + 1) x s)) = phi3 L v x := fun s => by
    rw [proj3Step_phi3 L v (lift3 (L + 1) x s) (h1s s), proj3Step_lift3]
  let τ : Fin 3 → Fin 3 := fun s =>
    ⟨(phi3 (L + 1) v (lift3 (L + 1) x s)).val / 3 ^ L, val_div_three_pow_lt L _⟩
  have hτ_eq : ∀ s : Fin 3, phi3 (L + 1) v (lift3 (L + 1) x s) = lift3 L (phi3 L v x) (τ s) := fun s => by
    rw [eq_lift3_proj L (phi3 (L + 1) v (lift3 (L + 1) x s)), hproj s]
  have hτ_inj : Function.Injective τ := fun s1 s2 hs => by
    have hphi : phi3 (L + 1) v (lift3 (L + 1) x s1) = phi3 (L + 1) v (lift3 (L + 1) x s2) := by
      rw [hτ_eq s1, hτ_eq s2, hs]
    have hq := congrArg (qLift3 (L + 1)) hphi
    rw [qLift3_phi3 (L + 1) v _ (h1s s1), qLift3_phi3 (L + 1) v _ (h1s s2)] at hq
    have hl : lift3 (L + 1) x s1 = lift3 (L + 1) x s2 := by
      have := congrArg ((inv2_3 (L + 2)) ^ v * ·) hq
      simpa [← mul_assoc, inv2_3_pow_mul_two_pow] using this
    exact lift3_inj (L + 1) x hl
  have hτ_bij : Function.Bijective τ := (Fintype.bijective_iff_injective_and_card τ).mpr ⟨hτ_inj, rfl⟩
  calc ∑ s : Fin 3, F (phi3 (L + 1) v (lift3 (L + 1) x s))
      = ∑ s : Fin 3, F (lift3 L (phi3 L v x) (τ s)) := Finset.sum_congr rfl (fun s _ => by rw [hτ_eq s])
    _ = ∑ t : Fin 3, F (lift3 L (phi3 L v x) t) := Fintype.sum_bijective τ hτ_bij _ _ (fun _ => rfl)

private lemma sum_fiber_aff4 (L : ℕ) (x : ZMod (3 ^ L)) (F : ZMod (3 ^ (L + 1)) → ℝ) :
    ∑ s : Fin 3, F (aff4 (L + 1) (lift3 L x s)) = ∑ t : Fin 3, F (lift3 L (aff4 L x) t) := by
  let τ : Fin 3 → Fin 3 := fun s =>
    ⟨(aff4 (L + 1) (lift3 L x s)).val / 3 ^ L, val_div_three_pow_lt L _⟩
  have hτ_eq : ∀ s : Fin 3, aff4 (L + 1) (lift3 L x s) = lift3 L (aff4 L x) (τ s) := fun s => by
    rw [eq_lift3_proj L (aff4 (L + 1) (lift3 L x s)), proj3Step_aff4, proj3Step_lift3]
  have hτ_inj : Function.Injective τ := fun s1 s2 hs => by
    have h1 : aff4 (L + 1) (lift3 L x s1) = aff4 (L + 1) (lift3 L x s2) := by
      rw [hτ_eq s1, hτ_eq s2, hs]
    exact lift3_inj L x ((aff4_bijective (L + 1)).1 h1)
  have hτ_bij : Function.Bijective τ := (Fintype.bijective_iff_injective_and_card τ).mpr ⟨hτ_inj, rfl⟩
  calc ∑ s : Fin 3, F (aff4 (L + 1) (lift3 L x s))
      = ∑ s : Fin 3, F (lift3 L (aff4 L x) (τ s)) := Finset.sum_congr rfl (fun s _ => by rw [hτ_eq s])
    _ = ∑ t : Fin 3, F (lift3 L (aff4 L x) t) := Fintype.sum_bijective τ hτ_bij _ _ (fun _ => rfl)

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
    rw [h1, Finset.sum_congr rfl (fun s _ => res4_eq (L + 1) hr0 hr1 f (lift3 L x s))]
    exact havg x
  exact res4_unique L hr0 hr1 g G hG

private lemma syrDens3_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min : ℕ) :
    ∀ (L : ℕ) (u : ZMod (3 ^ L)), 0 ≤ syrDens3 p v_min L u := by
  intro L
  induction L with
  | zero => intro u; simp [syrDens3]
  | succ k ih =>
    intro u; simp only [syrDens3]; split_ifs
    · exact le_refl 0
    · exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hp0)) (res4_nonneg k (by linarith) (by linarith) ih _)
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
    intro u hu; simp only [syrDens3]
    have hf : (u.val % 3 = 0) ↔ False := iff_false_intro hu
    simp only [hf, ↓reduceIte]
    have hres : ∀ y : ZMod (3 ^ 0), 0 < res4 0 (1 - p) (syrDens3 p v_min 0) y := fun y =>
      res4_pos_of_exists_pos 0 (by linarith) (by linarith) (syrDens3_nonneg hp0 hp1 v_min 0)
        (y0 := 0) (by simp [syrDens3]) y
    split_ifs
    · exact mul_pos (mul_pos (by norm_num) hp0) (hres _)
    · exact mul_pos (mul_pos (mul_pos (by norm_num) hp0) (by linarith)) (hres _)
  | succ k ih =>
    intro u hu; simp only [syrDens3]
    have hf : (u.val % 3 = 0) ↔ False := iff_false_intro hu
    simp only [hf, ↓reduceIte]
    have h1_ne : ((1 : ZMod (3 ^ (k + 1))).val % 3) ≠ 0 := by
      have hgt : 1 < 3 ^ (k + 1) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (Nat.succ_le_succ (Nat.zero_le k)); omega
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hgt]; decide
    have hy0 : 0 < syrDens3 p v_min (k + 1) 1 := ih 1 h1_ne
    have hres : ∀ y : ZMod (3 ^ (k + 1)), 0 < res4 (k + 1) (1 - p) (syrDens3 p v_min (k + 1)) y := fun y =>
      res4_pos_of_exists_pos (k + 1) (by linarith) (by linarith) (syrDens3_nonneg hp0 hp1 v_min (k + 1)) hy0 y
    split_ifs
    · exact mul_pos (mul_pos (by norm_num) hp0) (hres _)
    · exact mul_pos (mul_pos (mul_pos (by norm_num) hp0) (by linarith)) (hres _)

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
      · by_cases h1 : (2 ^ v_min * u.val) % 3 = 1 <;> simp [h0, h1]
    rw [Finset.sum_congr rfl (fun u _ => hsplit u), Finset.sum_add_distrib,
      stratum_sum_eq k v_min (fun y => 3 * p * res4 k (1 - p) (syrDens3 p v_min k) y),
      stratum2_sum_eq k v_min (fun y => 3 * p * (1 - p) * res4 k (1 - p) (syrDens3 p v_min k) y),
      ← Finset.mul_sum, ← Finset.mul_sum, res4_sum k (by linarith) (by linarith), ih]
    have hden : 1 - (1 - p) ^ 2 = p * (2 - p) := by ring
    have hp_ne : p ≠ 0 := ne_of_gt hp0
    have h2p_ne : (2 - p : ℝ) ≠ 0 := by linarith
    rw [hden, pow_succ]; field_simp; ring

private lemma syrDens3_projective {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min : ℕ) :
    ∀ (L : ℕ) (x : ZMod (3 ^ L)),
      (∑ s : Fin 3, syrDens3 p v_min (L + 1) (lift3 L x s)) / 3 = syrDens3 p v_min L x := by
  intro L
  induction L with
  | zero =>
    intro x; rw [zmod_three_pow_zero_eq x]
    have hsum := syrDens3_sum hp0 hp1 v_min 1
    rw [sum_zmod_fibers 0, Fintype.sum_eq_single (0 : ZMod (3 ^ 0))
      (fun z hz => absurd (zmod_three_pow_zero_eq z) hz)] at hsum
    simp only [syrDens3, pow_one] at hsum ⊢; linarith
  | succ k ih =>
    intro x
    by_cases hx0 : x.val % 3 = 0
    · have hzero : ∀ s : Fin 3, syrDens3 p v_min (k + 2) (lift3 (k + 1) x s) = 0 := fun s =>
        syrDens3_zero_of_mod3 v_min (k + 1) _ (by rw [lift3_mod3, hx0])
      rw [Finset.sum_congr rfl (fun s _ => hzero s), Finset.sum_const_zero, zero_div,
        syrDens3_zero_of_mod3 v_min k x hx0]
    · by_cases hx1 : (2 ^ v_min * x.val) % 3 = 1
      · have hval_s : ∀ s : Fin 3, syrDens3 p v_min (k + 2) (lift3 (k + 1) x s) =
            3 * p * res4 (k + 1) (1 - p) (syrDens3 p v_min (k + 1)) (phi3 (k + 1) v_min (lift3 (k + 1) x s)) := fun s => by
          simp only [syrDens3]
          have h0f : ((lift3 (k + 1) x s).val % 3 = 0) ↔ False := iff_false_intro (by rw [lift3_mod3]; exact hx0)
          have h1t : ((2 ^ v_min * (lift3 (k + 1) x s).val) % 3 = 1) ↔ True :=
            iff_true_intro (by rw [Nat.mul_mod, lift3_mod3, ← Nat.mul_mod]; exact hx1)
          simp only [h0f, h1t, ↓reduceIte]
        rw [Finset.sum_congr rfl (fun s _ => hval_s s), ← Finset.mul_sum,
          sum_fiber_phi3 k v_min x hx1 (res4 (k + 1) (1 - p) (syrDens3 p v_min (k + 1))),
          mul_div_assoc, res4_fiber_avg k (by linarith) (by linarith) _ _ ih]
        simp only [syrDens3, iff_false_intro hx0, iff_true_intro hx1, ↓reduceIte]
      · have h1' : (2 ^ (v_min + 1) * x.val) % 3 = 1 := by
          have h2v := two_pow_mod3 v_min
          have hne0 : (2 ^ v_min * x.val) % 3 ≠ 0 := by rw [Nat.mul_mod]; rcases h2v with h | h <;> rw [h] <;> omega
          have h2 : (2 ^ v_min * x.val) % 3 = 2 := by omega
          rw [pow_succ', mul_assoc, Nat.mul_mod, h2]
        have hval_s : ∀ s : Fin 3, syrDens3 p v_min (k + 2) (lift3 (k + 1) x s) =
            3 * p * (1 - p) * res4 (k + 1) (1 - p) (syrDens3 p v_min (k + 1)) (phi3 (k + 1) (v_min + 1) (lift3 (k + 1) x s)) := fun s => by
          simp only [syrDens3]
          have h0f : ((lift3 (k + 1) x s).val % 3 = 0) ↔ False := iff_false_intro (by rw [lift3_mod3]; exact hx0)
          have h1f : ((2 ^ v_min * (lift3 (k + 1) x s).val) % 3 = 1) ↔ False :=
            iff_false_intro (by rw [Nat.mul_mod, lift3_mod3, ← Nat.mul_mod]; exact hx1)
          simp only [h0f, h1f, ↓reduceIte]
        rw [Finset.sum_congr rfl (fun s _ => hval_s s), ← Finset.mul_sum,
          sum_fiber_phi3 k (v_min + 1) x h1' (res4 (k + 1) (1 - p) (syrDens3 p v_min (k + 1))),
          mul_div_assoc, res4_fiber_avg k (by linarith) (by linarith) _ _ ih]
        simp only [syrDens3, iff_false_intro hx0, iff_false_intro hx1, ↓reduceIte]

private lemma syrDens3_mod3_symmetry (p : ℝ) (v_min L : ℕ) (u : ZMod (3 ^ (L + 1)))
    (hu0 : u.val % 3 ≠ 0) (hu2 : (2 ^ v_min * u.val) % 3 ≠ 1) :
    syrDens3 p v_min (L + 1) u = (1 - p) * syrDens3 p v_min (L + 1) (2 * u) := by
  have h2u_mod := two_mul_val_mod3 L u
  have h2u_ne0 : (2 * u).val % 3 ≠ 0 := by rw [h2u_mod]; omega
  have h2u_eq1 : (2 ^ v_min * (2 * u).val) % 3 = 1 := by
    have h2v := two_pow_mod3 v_min
    have hne0 : (2 ^ v_min * u.val) % 3 ≠ 0 := by rw [Nat.mul_mod]; rcases h2v with h | h <;> rw [h] <;> omega
    have h2 : (2 ^ v_min * u.val) % 3 = 2 := by omega
    rw [Nat.mul_mod, h2u_mod, ← Nat.mul_mod, ← mul_assoc, mul_comm (2 ^ v_min) 2, mul_assoc, Nat.mul_mod, h2]
  simp only [syrDens3, iff_false_intro hu0, iff_false_intro hu2, iff_false_intro h2u_ne0,
    iff_true_intro h2u_eq1, ↓reduceIte, phi3_shift_two]
  ring

private lemma v0Mod3_cond (v_min : ℕ) (u_val : ℕ) (hu0 : u_val % 3 ≠ 0) :
    (2 ^ (v0Mod3 v_min u_val) * u_val) % 3 = 1 := by
  unfold v0Mod3
  by_cases h1 : (2 ^ v_min * u_val) % 3 = 1
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    have h2v := two_pow_mod3 v_min
    have hne0 : (2 ^ v_min * u_val) % 3 ≠ 0 := by rw [Nat.mul_mod]; rcases h2v with h | h <;> rw [h] <;> omega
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
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (Nat.succ_le_succ (Nat.zero_le k)); omega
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
  simp only [iff_false_intro hu0, ↓reduceIte]
  set y := phi3 (L + 1) (v0Mod3 v_min u.val) u
  have hden_pos : 0 < res4 L (1 - p) (syrDens3 p v_min L) (proj3Step L y) :=
    res4_syrDens3_pos hp0 hp1 v_min L _
  rw [← Finset.sum_div]
  have hnum : ∑ t : Fin (3 ^ (L + 1)),
      (1 - (1 - p) ^ (2 * 3 ^ (L + 1)))⁻¹ * (1 - p) ^ (2 * t.val) *
        syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) t.val y)) =
      res4 (L + 1) (1 - p) (fun z => syrDens3 p v_min L (proj3Step L z)) y := by
    unfold res4; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun t _ => by ring)
  rw [hnum, res4_pullback_proj L (by linarith) (by linarith), div_self (ne_of_gt hden_pos)]

private lemma applyML_eq_weighted_sum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (g : ZMod (3 ^ (L + 1)) → ℝ) (u : ZMod (3 ^ (L + 2))) :
    applyML p v_min L g u =
      ∑ t : Fin (3 ^ (L + 1)),
        mlWeight p v_min L u t * g (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u)) := by
  by_cases hu0 : u.val % 3 = 0
  · simp [applyML, mlWeight, hu0]
  · have hπ0 : (proj3Step (L + 1) u).val % 3 ≠ 0 := by rw [proj3Step_mod3 (L + 1) (by omega)]; exact hu0
    have hπ_mod : (2 ^ v_min * (proj3Step (L + 1) u).val) % 3 = (2 ^ v_min * u.val) % 3 := by
      rw [Nat.mul_mod, proj3Step_mod3 (L + 1) (by omega), ← Nat.mul_mod]
    have hf0 : (u.val % 3 = 0) ↔ False := iff_false_intro hu0
    have hfπ : ((proj3Step (L + 1) u).val % 3 = 0) ↔ False := iff_false_intro hπ0
    have hrhs : ∑ t : Fin (3 ^ (L + 1)),
        mlWeight p v_min L u t * g (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u)) =
        res4 (L + 1) (1 - p) (fun z => syrDens3 p v_min L (proj3Step L z) * g z)
          (phi3 (L + 1) (v0Mod3 v_min u.val) u) /
        res4 L (1 - p) (syrDens3 p v_min L) (proj3Step L (phi3 (L + 1) (v0Mod3 v_min u.val) u)) := by
      unfold mlWeight res4
      simp only [hf0, ↓reduceIte, div_mul_eq_mul_div, ← Finset.sum_div]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun t _ => by ring)
    rw [hrhs, proj3Step_phi3 L (v0Mod3 v_min u.val) u (v0Mod3_cond v_min u.val hu0)]
    unfold applyML v0Mod3
    by_cases h1 : (2 ^ v_min * u.val) % 3 = 1
    · have ht1 : ((2 ^ v_min * u.val) % 3 = 1) ↔ True := iff_true_intro h1
      have ht1π : ((2 ^ v_min * (proj3Step (L + 1) u).val) % 3 = 1) ↔ True :=
        iff_true_intro (by rw [hπ_mod]; exact h1)
      simp only [hf0, ht1, ↓reduceIte]
      have hd : syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) =
          3 * p * res4 L (1 - p) (syrDens3 p v_min L) (phi3 L v_min (proj3Step (L + 1) u)) := by
        simp only [syrDens3, hfπ, ht1π, ↓reduceIte]
      rw [hd, mul_div_mul_left _ _ (by positivity : (3 * p : ℝ) ≠ 0)]
    · have hf1 : ((2 ^ v_min * u.val) % 3 = 1) ↔ False := iff_false_intro h1
      have hf1π : ((2 ^ v_min * (proj3Step (L + 1) u).val) % 3 = 1) ↔ False :=
        iff_false_intro (by rw [hπ_mod]; exact h1)
      simp only [hf0, hf1, ↓reduceIte]
      have hd : syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) =
          3 * p * (1 - p) * res4 L (1 - p) (syrDens3 p v_min L) (phi3 L (v_min + 1) (proj3Step (L + 1) u)) := by
        simp only [syrDens3, hfπ, hf1π, ↓reduceIte]
      rw [hd, mul_div_mul_left _ _ (mul_ne_zero (by positivity) (by linarith) : (3 * p * (1 - p) : ℝ) ≠ 0)]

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
      by_cases h1 : (2 ^ v_min * u.val) % 3 = 1 <;> simp [hu0, h1, mul_div_cancel₀ _ hne]
  rw [Finset.sum_congr rfl (fun u _ => hsplit u), Finset.sum_add_distrib,
    stratum_sum_eq (L + 1) v_min (fun y => 3 * p * res4 (L + 1) (1 - p) (fun z => syrDens3 p v_min L (proj3Step L z) * g z) y),
    stratum2_sum_eq (L + 1) v_min (fun y => 3 * p * (1 - p) * res4 (L + 1) (1 - p) (fun z => syrDens3 p v_min L (proj3Step L z) * g z) y)]
  have hpull1 : ∑ y : ZMod (3 ^ (L + 1)),
        3 * p * res4 (L + 1) (1 - p) (fun z => syrDens3 p v_min L (proj3Step L z) * g z) y =
      3 * p * ∑ y : ZMod (3 ^ (L + 1)),
        res4 (L + 1) (1 - p) (fun z => syrDens3 p v_min L (proj3Step L z) * g z) y := (Finset.mul_sum ..).symm
  have hpull2 : ∑ y : ZMod (3 ^ (L + 1)),
        3 * p * (1 - p) * res4 (L + 1) (1 - p) (fun z => syrDens3 p v_min L (proj3Step L z) * g z) y =
      3 * p * (1 - p) * ∑ y : ZMod (3 ^ (L + 1)),
        res4 (L + 1) (1 - p) (fun z => syrDens3 p v_min L (proj3Step L z) * g z) y := (Finset.mul_sum ..).symm
  rw [hpull1, hpull2, res4_sum (L + 1) (by linarith) (by linarith)]
  have hden : 1 - (1 - p) ^ 2 = p * (2 - p) := by ring
  have hp_ne : p ≠ 0 := ne_of_gt hp0
  have h2p_ne : (2 - p : ℝ) ≠ 0 := by linarith
  have h3_ne : (3 ^ (L + 1) : ℝ) ≠ 0 := by positivity
  rw [hden, pow_succ' (3 : ℝ) (L + 1)]; field_simp; ring

private lemma applyML_add {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (g1 g2 : ZMod (3 ^ (L + 1)) → ℝ) (u : ZMod (3 ^ (L + 2))) :
    applyML p v_min L (fun y => g1 y + g2 y) u = applyML p v_min L g1 u + applyML p v_min L g2 u := by
  rw [applyML_eq_weighted_sum hp0 hp1, applyML_eq_weighted_sum hp0 hp1, applyML_eq_weighted_sum hp0 hp1,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun t _ => by ring)

private lemma applyML_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (g1 g2 : ZMod (3 ^ (L + 1)) → ℝ) (u : ZMod (3 ^ (L + 2))) :
    applyML p v_min L (fun y => g1 y - g2 y) u = applyML p v_min L g1 u - applyML p v_min L g2 u := by
  rw [applyML_eq_weighted_sum hp0 hp1, applyML_eq_weighted_sum hp0 hp1, applyML_eq_weighted_sum hp0 hp1,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun t _ => by ring)

private lemma applyML_smul {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (c : ℝ) (g : ZMod (3 ^ (L + 1)) → ℝ) (u : ZMod (3 ^ (L + 2))) :
    applyML p v_min L (fun y => c * g y) u = c * applyML p v_min L g u := by
  rw [applyML_eq_weighted_sum hp0 hp1, applyML_eq_weighted_sum hp0 hp1, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => by ring)

private lemma applyML_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    {g : ZMod (3 ^ (L + 1)) → ℝ} (hg : ∀ y, 0 ≤ g y) (u : ZMod (3 ^ (L + 2))) :
    0 ≤ applyML p v_min L g u := by
  rw [applyML_eq_weighted_sum hp0 hp1]
  exact Finset.sum_nonneg (fun t _ => mul_nonneg (mlWeight_nonneg hp0 hp1 v_min L u t) (hg _))

private lemma applyML_congr_supp {p : ℝ} (_hp0 : 0 < p) (_hp1 : p < 1) (v_min L : ℕ)
    {g1 g2 : ZMod (3 ^ (L + 1)) → ℝ}
    (h : ∀ y : ZMod (3 ^ (L + 1)), syrDens3 p v_min L (proj3Step L y) ≠ 0 → g1 y = g2 y)
    (u : ZMod (3 ^ (L + 2))) :
    applyML p v_min L g1 u = applyML p v_min L g2 u := by
  have hfun : (fun y => syrDens3 p v_min L (proj3Step L y) * g1 y) =
      (fun y => syrDens3 p v_min L (proj3Step L y) * g2 y) := by
    funext y
    by_cases hz : syrDens3 p v_min L (proj3Step L y) = 0
    · simp [hz]
    · rw [h y hz]
  unfold applyML; rw [hfun]

private lemma applyMLIter_add {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    ∀ (k : ℕ) (g1 g2 : ZMod (3 ^ (L + 1)) → ℝ) (u : ZMod (3 ^ (L + k + 1))),
      applyMLIter p v_min L k (fun y => g1 y + g2 y) u =
        applyMLIter p v_min L k g1 u + applyMLIter p v_min L k g2 u := by
  intro k
  induction k with
  | zero => intro g1 g2 u; rfl
  | succ m ih =>
    intro g1 g2 u
    change applyML p v_min (L + m) (applyMLIter p v_min L m (fun y => g1 y + g2 y)) u = _
    have hfun : applyMLIter p v_min L m (fun y => g1 y + g2 y) =
        fun y => applyMLIter p v_min L m g1 y + applyMLIter p v_min L m g2 y := funext (ih g1 g2)
    rw [hfun, applyML_add hp0 hp1]; rfl

private lemma applyMLIter_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    ∀ (k : ℕ) (g1 g2 : ZMod (3 ^ (L + 1)) → ℝ) (u : ZMod (3 ^ (L + k + 1))),
      applyMLIter p v_min L k (fun y => g1 y - g2 y) u =
        applyMLIter p v_min L k g1 u - applyMLIter p v_min L k g2 u := by
  intro k
  induction k with
  | zero => intro g1 g2 u; rfl
  | succ m ih =>
    intro g1 g2 u
    change applyML p v_min (L + m) (applyMLIter p v_min L m (fun y => g1 y - g2 y)) u = _
    have hfun : applyMLIter p v_min L m (fun y => g1 y - g2 y) =
        fun y => applyMLIter p v_min L m g1 y - applyMLIter p v_min L m g2 y := funext (ih g1 g2)
    rw [hfun, applyML_sub hp0 hp1]; rfl

private lemma applyMLIter_smul {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    ∀ (k : ℕ) (c : ℝ) (g : ZMod (3 ^ (L + 1)) → ℝ) (u : ZMod (3 ^ (L + k + 1))),
      applyMLIter p v_min L k (fun y => c * g y) u = c * applyMLIter p v_min L k g u := by
  intro k
  induction k with
  | zero => intro c g u; rfl
  | succ m ih =>
    intro c g u
    change applyML p v_min (L + m) (applyMLIter p v_min L m (fun y => c * g y)) u = _
    have hfun : applyMLIter p v_min L m (fun y => c * g y) =
        fun y => c * applyMLIter p v_min L m g y := funext (ih c g)
    rw [hfun, applyML_smul hp0 hp1]; rfl

private lemma applyMLIter_sum {α : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L k : ℕ)
    (s : Finset α) (f : α → ZMod (3 ^ (L + 1)) → ℝ) (u : ZMod (3 ^ (L + k + 1))) :
    applyMLIter p v_min L k (fun y => ∑ a ∈ s, f a y) u =
      ∑ a ∈ s, applyMLIter p v_min L k (f a) u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hzero : ∀ m (w : ZMod (3 ^ (L + m + 1))), applyMLIter p v_min L m (fun _ => 0) w = 0 := by
      intro m; induction m with
      | zero => intro w; rfl
      | succ j ihj =>
        intro w
        change applyML p v_min (L + j) (applyMLIter p v_min L j (fun _ => 0)) w = 0
        rw [show applyMLIter p v_min L j (fun _ => 0) = fun _ => 0 from funext ihj,
          applyML_eq_weighted_sum hp0 hp1]
        simp
    exact hzero k u
  | insert a s ha ih =>
    have hfun : (fun y => ∑ b ∈ insert a s, f b y) = fun y => f a y + ∑ b ∈ s, f b y := by
      funext y; exact Finset.sum_insert ha
    rw [hfun, applyMLIter_add hp0 hp1, ih, Finset.sum_insert ha]

private lemma applyMLIter_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    ∀ (k : ℕ) {g : ZMod (3 ^ (L + 1)) → ℝ}, (∀ y, 0 ≤ g y) →
      ∀ u : ZMod (3 ^ (L + k + 1)), 0 ≤ applyMLIter p v_min L k g u := by
  intro k
  induction k with
  | zero => intro g hg u; exact hg u
  | succ m ih => intro g hg u; exact applyML_nonneg hp0 hp1 v_min (L + m) (ih hg) u

private lemma applyMLIter_expectation {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    ∀ (k : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ),
      (1 / (3 ^ (L + k + 1) : ℝ)) * ∑ u : ZMod (3 ^ (L + k + 1)),
        syrDens3 p v_min (L + k) (proj3Step (L + k) u) * applyMLIter p v_min L k g u =
      (1 / (3 ^ (L + 1) : ℝ)) * ∑ y : ZMod (3 ^ (L + 1)),
        syrDens3 p v_min L (proj3Step L y) * g y := by
  intro k
  induction k with
  | zero => intro g; rfl
  | succ m ih =>
    intro g
    change (1 / (3 ^ (L + m + 2) : ℝ)) * ∑ u : ZMod (3 ^ (L + m + 2)),
        syrDens3 p v_min (L + m + 1) (proj3Step (L + m + 1) u) *
          applyML p v_min (L + m) (applyMLIter p v_min L m g) u = _
    rw [applyML_expectation hp0 hp1, ih]

private lemma applyMLIter_congr_supp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    {g1 g2 : ZMod (3 ^ (L + 1)) → ℝ}
    (h : ∀ y : ZMod (3 ^ (L + 1)), syrDens3 p v_min L (proj3Step L y) ≠ 0 → g1 y = g2 y) :
    ∀ (k : ℕ), 1 ≤ k → ∀ u : ZMod (3 ^ (L + k + 1)),
      applyMLIter p v_min L k g1 u = applyMLIter p v_min L k g2 u := by
  intro k hk
  cases k with
  | zero => omega
  | succ m =>
    induction m with
    | zero => intro u; exact applyML_congr_supp hp0 hp1 v_min L h u
    | succ j ih =>
      intro u
      change applyML p v_min (L + j + 1) (applyMLIter p v_min L (j + 1) g1) u =
        applyML p v_min (L + j + 1) (applyMLIter p v_min L (j + 1) g2) u
      rw [show applyMLIter p v_min L (j + 1) g1 = applyMLIter p v_min L (j + 1) g2 from
        funext (ih (by omega))]


/-!
## Section 1 (`[ND3A]`): Exact `L^1` / Dobrushin Markov Contraction, Exact Resolvent Cancellation, TV-Overlap Identity, & Exact Extreme-Point Theorems on `W_L` and `W_{L+1}^{dbl}`
-/

/-- Canonical single-fiber dipole `e_{x, i, j} ∈ W_L`: `+1` at `lift3 L x i`, `-1` at `lift3 L x j`, `0` elsewhere. -/
def fiberDipole (L : ℕ) (x : ZMod (3 ^ L)) (i j : Fin 3) (u : ZMod (3 ^ (L + 1))) : ℝ :=
  if u = lift3 L x i then 1 else if u = lift3 L x j then -1 else 0

/-- Canonical paired doubling dipole `d_{x, i, j} ∈ W_{L+1}^{dbl}`: `+1` on `{u_i, 2 u_i}`, `-1` on `{u_j, 2 u_j}`, `0` elsewhere. -/
def dblDipole (L : ℕ) (x : ZMod (3 ^ (L + 1))) (i j : Fin 3) (u : ZMod (3 ^ (L + 2))) : ℝ :=
  if u = lift3 (L + 1) x i ∨ u = 2 * lift3 (L + 1) x i then 1
  else if u = lift3 (L + 1) x j ∨ u = 2 * lift3 (L + 1) x j then -1
  else 0

private lemma normL1_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (g : ZMod (3 ^ (L + 1)) → ℝ) :
    0 ≤ normL1 p v_min L g := by
  unfold normL1
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun u _ =>
    mul_nonneg (syrDens3_nonneg hp0 hp1 v_min L _) (abs_nonneg _)))

private lemma normL1_add_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (g1 g2 : ZMod (3 ^ (L + 1)) → ℝ) :
    normL1 p v_min L (fun u => g1 u + g2 u) ≤ normL1 p v_min L g1 + normL1 p v_min L g2 := by
  unfold normL1
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ => ?_)) (by positivity)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le (g1 u) (g2 u)) (syrDens3_nonneg hp0 hp1 v_min L _)

private lemma normL1_smul {p : ℝ} (v_min L : ℕ) (c : ℝ) (g : ZMod (3 ^ (L + 1)) → ℝ) :
    normL1 p v_min L (fun u => c * g u) = |c| * normL1 p v_min L g := by
  unfold normL1
  have h1 : ∑ u : ZMod (3 ^ (L + 1)), syrDens3 p v_min L (proj3Step L u) * |c * g u| =
      |c| * ∑ u : ZMod (3 ^ (L + 1)), syrDens3 p v_min L (proj3Step L u) * |g u| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => by rw [abs_mul]; ring)
  rw [h1]; ring

private lemma normL1_sum_le {α : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (s : Finset α) (f : α → ZMod (3 ^ (L + 1)) → ℝ) :
    normL1 p v_min L (fun u => ∑ a ∈ s, f a u) ≤ ∑ a ∈ s, normL1 p v_min L (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normL1]
  | insert a s ha ih =>
    have hfun : (fun u => ∑ b ∈ insert a s, f b u) = fun u => f a u + ∑ b ∈ s, f b u := by
      funext u; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact le_trans (normL1_add_le hp0 hp1 v_min L _ _) (add_le_add (le_refl _) ih)

private lemma normL1_congr_supp {p : ℝ} (v_min L : ℕ) {g1 g2 : ZMod (3 ^ (L + 1)) → ℝ}
    (h : ∀ u : ZMod (3 ^ (L + 1)), syrDens3 p v_min L (proj3Step L u) ≠ 0 → g1 u = g2 u) :
    normL1 p v_min L g1 = normL1 p v_min L g2 := by
  unfold normL1; congr 1
  refine Finset.sum_congr rfl (fun u _ => ?_)
  by_cases hz : syrDens3 p v_min L (proj3Step L u) = 0
  · simp [hz]
  · rw [h u hz]

/-- **Unconditional `L^1` Markov Non-Expansiveness**: `‖M_L g‖_{L^1(ν_{L+1})} ≤ ‖g‖_{L^1(ν_L)}`. -/
private lemma applyML_normL1_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (g : ZMod (3 ^ (L + 1)) → ℝ) :
    normL1 p v_min (L + 1) (applyML p v_min L g) ≤ normL1 p v_min L g := by
  have hpt : ∀ u : ZMod (3 ^ (L + 2)),
      |applyML p v_min L g u| ≤ applyML p v_min L (fun y => |g y|) u := fun u => by
    rw [applyML_eq_weighted_sum hp0 hp1, applyML_eq_weighted_sum hp0 hp1]
    calc |∑ t : Fin (3 ^ (L + 1)),
            mlWeight p v_min L u t * g (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u))|
        ≤ ∑ t : Fin (3 ^ (L + 1)),
            |mlWeight p v_min L u t * g (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t : Fin (3 ^ (L + 1)),
            mlWeight p v_min L u t * |g (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u))| :=
          Finset.sum_congr rfl (fun t _ => by rw [abs_mul, abs_of_nonneg (mlWeight_nonneg hp0 hp1 v_min L u t)])
  calc normL1 p v_min (L + 1) (applyML p v_min L g)
      ≤ (1 / (3 ^ (L + 2) : ℝ)) * ∑ u : ZMod (3 ^ (L + 2)),
          syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) * applyML p v_min L (fun y => |g y|) u := by
        unfold normL1
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ =>
          mul_le_mul_of_nonneg_left (hpt u) (syrDens3_nonneg hp0 hp1 v_min (L + 1) _))) (by positivity)
    _ = normL1 p v_min L g := applyML_expectation hp0 hp1 v_min L (fun y => |g y|)

private lemma applyMLIter_normL1_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    ∀ (k : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ),
      normL1 p v_min (L + k) (applyMLIter p v_min L k g) ≤ normL1 p v_min L g := by
  intro k
  induction k with
  | zero => intro g; exact le_refl _
  | succ m ih =>
    intro g
    exact le_trans (applyML_normL1_le hp0 hp1 v_min (L + m) (applyMLIter p v_min L m g)) (ih g)

/-- **Exact `L^1` Resolvent Cancellation Identity**: `h_{L+1}` cancels out COMPLETELY in `‖M_L g‖_{L^1}`! -/
private lemma applyML_normL1_eq_res4 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (g : ZMod (3 ^ (L + 1)) → ℝ) :
    let r := 1 - p
    normL1 p v_min (L + 1) (applyML p v_min L g) =
      ((1 - r ^ 2) / (3 ^ (L + 1) : ℝ)) * ∑ y : ZMod (3 ^ (L + 1)),
        |res4 (L + 1) r (fun z => syrDens3 p v_min L (proj3Step L z) * g z) y| := by
  intro r
  set F : ZMod (3 ^ (L + 1)) → ℝ :=
    res4 (L + 1) r (fun z => syrDens3 p v_min L (proj3Step L z) * g z)
  have hsplit : ∀ u : ZMod (3 ^ (L + 2)),
      syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) * |applyML p v_min L g u| =
        (if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 = 1 then
          3 * p * |F (phi3 (L + 1) v_min u)| else 0) +
        (if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1 then
          3 * p * r * |F (phi3 (L + 1) (v_min + 1) u)| else 0) := fun u => by
    unfold applyML
    by_cases hu0 : u.val % 3 = 0
    · simp [hu0]
    · have hpos : 0 < syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) :=
        syrDens3_proj_pos hp0 hp1 v_min L u hu0
      have hne : syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) ≠ 0 := ne_of_gt hpos
      have hf0 : (u.val % 3 = 0) ↔ False := iff_false_intro hu0
      by_cases h1 : (2 ^ v_min * u.val) % 3 = 1
      · have ht1 : ((2 ^ v_min * u.val) % 3 = 1) ↔ True := iff_true_intro h1
        have hc1 : (u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 = 1) ↔ True := iff_true_intro ⟨hu0, h1⟩
        have hc2 : (u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1) ↔ False := iff_false_intro (fun h => h.2 h1)
        simp only [hc1, hc2, ↓reduceIte, add_zero]
        simp only [hf0, ht1, ↓reduceIte]
        rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 * p), abs_of_pos hpos,
          mul_div_cancel₀ _ hne]
      · have hf1 : ((2 ^ v_min * u.val) % 3 = 1) ↔ False := iff_false_intro h1
        have hc1 : (u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 = 1) ↔ False := iff_false_intro (fun h => h1 h.2)
        have hc2 : (u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1) ↔ True := iff_true_intro ⟨hu0, h1⟩
        simp only [hc1, hc2, ↓reduceIte, zero_add]
        simp only [hf0, hf1, ↓reduceIte]
        have h3pr : (0 : ℝ) < 3 * p * r := mul_pos (by positivity) (by dsimp only [r]; linarith)
        rw [abs_div, abs_mul, abs_of_pos h3pr, abs_of_pos hpos, mul_div_cancel₀ _ hne]
  unfold normL1
  rw [Finset.sum_congr rfl (fun u _ => hsplit u), Finset.sum_add_distrib,
    stratum_sum_eq (L + 1) v_min (fun y => 3 * p * |F y|),
    stratum2_sum_eq (L + 1) v_min (fun y => 3 * p * r * |F y|)]
  have hpull1 : ∑ y : ZMod (3 ^ (L + 1)), 3 * p * |F y| = 3 * p * ∑ y : ZMod (3 ^ (L + 1)), |F y| :=
    (Finset.mul_sum ..).symm
  have hpull2 : ∑ y : ZMod (3 ^ (L + 1)), 3 * p * r * |F y| = 3 * p * r * ∑ y : ZMod (3 ^ (L + 1)), |F y| :=
    (Finset.mul_sum ..).symm
  rw [hpull1, hpull2, ← add_mul]
  have hpr : 3 * p + 3 * p * r = 3 * (1 - r ^ 2) := by dsimp only [r]; ring
  have h3p : (3 ^ (L + 2) : ℝ) = 3 * (3 ^ (L + 1) : ℝ) := by rw [pow_succ']
  have h3ne : (3 ^ (L + 1) : ℝ) ≠ 0 := by positivity
  rw [hpr, h3p]; field_simp

/-- **Exact Total-Variation Overlap Identity**:
`‖M_L^{(k)} g‖_{L^1} = ‖g‖_{L^1} - 2 E_{ν_{L+k}}[min(M_L^{(k)} g_+, M_L^{(k)} g_-)]`! -/
private lemma applyMLIter_normL1_overlap {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L k : ℕ)
    (g : ZMod (3 ^ (L + 1)) → ℝ) :
    let gp : ZMod (3 ^ (L + 1)) → ℝ := fun y => max (g y) 0
    let gm : ZMod (3 ^ (L + 1)) → ℝ := fun y => max (-g y) 0
    normL1 p v_min (L + k) (applyMLIter p v_min L k g) =
      normL1 p v_min L g -
        2 * ((1 / (3 ^ (L + k + 1) : ℝ)) * ∑ u : ZMod (3 ^ (L + k + 1)),
          syrDens3 p v_min (L + k) (proj3Step (L + k) u) *
            min (applyMLIter p v_min L k gp u) (applyMLIter p v_min L k gm u)) := by
  intro gp gm
  have hdecomp : g = fun y => gp y - gm y := by
    funext y; dsimp only [gp, gm]
    rcases le_or_gt 0 (g y) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (le_of_lt h), max_eq_left (by linarith)]; ring
  have habs : ∀ y, |g y| = gp y + gm y := fun y => by
    dsimp only [gp, gm]
    rcases le_or_gt 0 (g y) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [abs_of_neg h, max_eq_right (le_of_lt h), max_eq_left (by linarith)]; ring
  have hgp_nn : ∀ y, 0 ≤ gp y := fun y => le_max_right _ _
  have hgm_nn : ∀ y, 0 ≤ gm y := fun y => le_max_right _ _
  have hMgp_nn := applyMLIter_nonneg hp0 hp1 v_min L k hgp_nn
  have hMgm_nn := applyMLIter_nonneg hp0 hp1 v_min L k hgm_nn
  have hpt : ∀ u : ZMod (3 ^ (L + k + 1)),
      |applyMLIter p v_min L k g u| =
        applyMLIter p v_min L k gp u + applyMLIter p v_min L k gm u -
        2 * min (applyMLIter p v_min L k gp u) (applyMLIter p v_min L k gm u) := fun u => by
    have hsub : applyMLIter p v_min L k g u =
        applyMLIter p v_min L k gp u - applyMLIter p v_min L k gm u := by
      conv_lhs => rw [hdecomp]
      exact applyMLIter_sub hp0 hp1 v_min L k gp gm u
    rw [hsub]
    rcases le_total (applyMLIter p v_min L k gp u) (applyMLIter p v_min L k gm u) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  unfold normL1
  rw [Finset.sum_congr rfl (fun u _ => by rw [hpt u])]
  have hsplit : ∑ u : ZMod (3 ^ (L + k + 1)),
      syrDens3 p v_min (L + k) (proj3Step (L + k) u) *
        (applyMLIter p v_min L k gp u + applyMLIter p v_min L k gm u -
          2 * min (applyMLIter p v_min L k gp u) (applyMLIter p v_min L k gm u)) =
      (∑ u, syrDens3 p v_min (L + k) (proj3Step (L + k) u) * applyMLIter p v_min L k gp u) +
      (∑ u, syrDens3 p v_min (L + k) (proj3Step (L + k) u) * applyMLIter p v_min L k gm u) -
      2 * ∑ u, syrDens3 p v_min (L + k) (proj3Step (L + k) u) *
        min (applyMLIter p v_min L k gp u) (applyMLIter p v_min L k gm u) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun u _ => by ring)
  rw [hsplit, mul_sub, mul_add, ← mul_assoc, mul_comm (1 / (3 ^ (L + k + 1) : ℝ)) 2, mul_assoc,
    applyMLIter_expectation hp0 hp1 v_min L k gp, applyMLIter_expectation hp0 hp1 v_min L k gm,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1; congr 1
  refine Finset.sum_congr rfl (fun y _ => by rw [habs y]; ring)

/-! ### Exact `L^1`-Isometric Dipole Decomposition & Extreme-Point Theorems on `W_L` and `W_{L+1}^{dbl}` -/

private lemma three_zero_sum_dipole_decomp {a b c : ℝ} (hsum : a + b + c = 0) :
    ∃ (i1 j1 i2 j2 : Fin 3) (c1 c2 : ℝ),
      i1 ≠ j1 ∧ i2 ≠ j2 ∧ 0 ≤ c1 ∧ 0 ≤ c2 ∧
      (∀ s : Fin 3,
        (match s with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c) =
        c1 * (if s = i1 then 1 else if s = j1 then -1 else 0) +
        c2 * (if s = i2 then 1 else if s = j2 then -1 else 0)) ∧
      2 * (c1 + c2) = |a| + |b| + |c| := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have hc : c ≤ 0 := by linarith
      refine ⟨0, 2, 1, 2, a, b, by decide, by decide, ha, hb, ?_, ?_⟩
      · intro s; fin_cases s <;> simp; linarith
      · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonpos hc]; linarith
    · have hb' : b < 0 := lt_of_not_ge hb
      by_cases hc : 0 ≤ c
      · refine ⟨0, 1, 2, 1, a, c, by decide, by decide, ha, hc, ?_, ?_⟩
        · intro s; fin_cases s <;> simp; linarith
        · rw [abs_of_nonneg ha, abs_of_neg hb', abs_of_nonneg hc]; linarith
      · have hc' : c < 0 := lt_of_not_ge hc
        refine ⟨0, 1, 0, 2, -b, -c, by decide, by decide, by linarith, by linarith, ?_, ?_⟩
        · intro s; fin_cases s <;> simp; linarith
        · rw [abs_of_nonneg ha, abs_of_neg hb', abs_of_neg hc']; linarith
  · have ha' : a < 0 := lt_of_not_ge ha
    by_cases hb : 0 ≤ b
    · by_cases hc : 0 ≤ c
      · refine ⟨1, 0, 2, 0, b, c, by decide, by decide, hb, hc, ?_, ?_⟩
        · intro s; fin_cases s <;> simp; linarith
        · rw [abs_of_neg ha', abs_of_nonneg hb, abs_of_nonneg hc]; linarith
      · have hc' : c < 0 := lt_of_not_ge hc
        refine ⟨1, 0, 1, 2, -a, -c, by decide, by decide, by linarith, by linarith, ?_, ?_⟩
        · intro s; fin_cases s <;> simp; linarith
        · rw [abs_of_neg ha', abs_of_nonneg hb, abs_of_neg hc']; linarith
    · have hb' : b < 0 := lt_of_not_ge hb
      have hc : 0 ≤ c := by linarith
      refine ⟨2, 0, 2, 1, -a, -b, by decide, by decide, by linarith, by linarith, ?_, ?_⟩
      · intro s; fin_cases s <;> simp; linarith
      · rw [abs_of_neg ha', abs_of_neg hb', abs_of_nonneg hc]; linarith

private lemma fiberDipole_props (p : ℝ) (v_min L : ℕ) (x : ZMod (3 ^ L)) {i j : Fin 3} (hij : i ≠ j) :
    InWaveletSpace L (fiberDipole L x i j) ∧
    normL1 p v_min L (fiberDipole L x i j) = (2 / (3 ^ (L + 1) : ℝ)) * syrDens3 p v_min L x := by
  have hW : InWaveletSpace L (fiberDipole L x i j) := by
    intro z
    by_cases hz : z = x
    · subst hz
      unfold fiberDipole
      have heq : ∀ s : Fin 3, (if lift3 L z s = lift3 L z i then (1 : ℝ) else if lift3 L z s = lift3 L z j then -1 else 0) =
          (if s = i then 1 else if s = j then -1 else 0) := fun s => by
        simp only [show (lift3 L z s = lift3 L z i) ↔ s = i from ⟨lift3_inj L z, fun h => by rw [h]⟩,
          show (lift3 L z s = lift3 L z j) ↔ s = j from ⟨lift3_inj L z, fun h => by rw [h]⟩]
      rw [Finset.sum_congr rfl (fun s _ => heq s), Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp_all
    · refine Finset.sum_eq_zero (fun s _ => ?_)
      unfold fiberDipole
      have hne1 : lift3 L z s ≠ lift3 L x i := fun h => hz (by have := congrArg (proj3Step L) h; simpa [proj3Step_lift3] using this)
      have hne2 : lift3 L z s ≠ lift3 L x j := fun h => hz (by have := congrArg (proj3Step L) h; simpa [proj3Step_lift3] using this)
      simp [hne1, hne2]
  have hnorm : normL1 p v_min L (fiberDipole L x i j) = (2 / (3 ^ (L + 1) : ℝ)) * syrDens3 p v_min L x := by
    unfold normL1
    rw [sum_zmod_fibers L]
    have hzero : ∀ z : ZMod (3 ^ L), z ≠ x →
        ∑ s : Fin 3, syrDens3 p v_min L (proj3Step L (lift3 L z s)) * |fiberDipole L x i j (lift3 L z s)| = 0 := fun z hz => by
      refine Finset.sum_eq_zero (fun s _ => ?_)
      unfold fiberDipole
      have hne1 : lift3 L z s ≠ lift3 L x i := fun h => hz (by have := congrArg (proj3Step L) h; simpa [proj3Step_lift3] using this)
      have hne2 : lift3 L z s ≠ lift3 L x j := fun h => hz (by have := congrArg (proj3Step L) h; simpa [proj3Step_lift3] using this)
      simp [hne1, hne2]
    rw [Fintype.sum_eq_single x hzero]
    simp only [proj3Step_lift3, ← Finset.mul_sum]
    have hsum2 : ∑ s : Fin 3, |fiberDipole L x i j (lift3 L x s)| = 2 := by
      unfold fiberDipole
      have heq : ∀ s : Fin 3, |if lift3 L x s = lift3 L x i then (1 : ℝ) else if lift3 L x s = lift3 L x j then -1 else 0| =
          |if s = i then (1 : ℝ) else if s = j then -1 else 0| := fun s => by
        simp only [show (lift3 L x s = lift3 L x i) ↔ s = i from ⟨lift3_inj L x, fun h => by rw [h]⟩,
          show (lift3 L x s = lift3 L x j) ↔ s = j from ⟨lift3_inj L x, fun h => by rw [h]⟩]
      rw [Finset.sum_congr rfl (fun s _ => heq s), Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp_all; all_goals norm_num
    rw [hsum2]; ring
  exact ⟨hW, hnorm⟩

private lemma dblDipole_props {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (x : ZMod (3 ^ (L + 1))) (hx0 : x.val % 3 ≠ 0) (hx2 : (2 ^ v_min * x.val) % 3 ≠ 1)
    {i j : Fin 3} (hij : i ≠ j) :
    InDoublingWaveletSpace v_min (L + 1) (dblDipole L x i j) ∧
    normL1 p v_min (L + 1) (dblDipole L x i j) =
      (2 / (3 ^ (L + 2) : ℝ)) * (syrDens3 p v_min (L + 1) x + syrDens3 p v_min (L + 1) (2 * x)) ∧
    0 < normL1 p v_min (L + 1) (dblDipole L x i j) := by
  have hx_ne_2x : x ≠ 2 * x := by
    intro h
    have hv := congrArg (fun z : ZMod (3 ^ (L + 1)) => z.val % 3) h
    rw [two_mul_val_mod3] at hv; omega
  have h2_perm : ∀ s : Fin 3, proj3Step (L + 1) (2 * lift3 (L + 1) x s) = 2 * x := fun s => by
    rw [map_mul, map_ofNat, proj3Step_lift3]
  have hW : InWaveletSpace (L + 1) (dblDipole L x i j) := by
    intro z
    by_cases hzx : z = x
    · subst hzx
      have heq : ∀ s : Fin 3, dblDipole L z i j (lift3 (L + 1) z s) =
          (if s = i then 1 else if s = j then -1 else 0) := fun s => by
        unfold dblDipole
        have hne2i : lift3 (L + 1) z s ≠ 2 * lift3 (L + 1) z i := fun h => by
          have hp := congrArg (proj3Step (L + 1)) h
          rw [proj3Step_lift3, h2_perm] at hp; exact hx_ne_2x hp
        have hne2j : lift3 (L + 1) z s ≠ 2 * lift3 (L + 1) z j := fun h => by
          have hp := congrArg (proj3Step (L + 1)) h
          rw [proj3Step_lift3, h2_perm] at hp; exact hx_ne_2x hp
        simp only [show (lift3 (L + 1) z s = lift3 (L + 1) z i) ↔ s = i from ⟨lift3_inj (L + 1) z, fun h => by rw [h]⟩,
          show (lift3 (L + 1) z s = lift3 (L + 1) z j) ↔ s = j from ⟨lift3_inj (L + 1) z, fun h => by rw [h]⟩,
          iff_false_intro hne2i, iff_false_intro hne2j, or_false]
      rw [Finset.sum_congr rfl (fun s _ => heq s), Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp_all
    · by_cases hz2x : z = 2 * x
      · subst hz2x
        let σ : Fin 3 → Fin 3 := fun s =>
          ⟨(2 * lift3 (L + 1) x s).val / 3 ^ (L + 1), val_div_three_pow_lt (L + 1) _⟩
        have hσ_eq : ∀ s : Fin 3, 2 * lift3 (L + 1) x s = lift3 (L + 1) (2 * x) (σ s) := fun s => by
          rw [eq_lift3_proj (L + 1) (2 * lift3 (L + 1) x s), h2_perm s]
        have hσ_inj : Function.Injective σ := fun s1 s2 hs => by
          have h1 : 2 * lift3 (L + 1) x s1 = 2 * lift3 (L + 1) x s2 := by rw [hσ_eq s1, hσ_eq s2, hs]
          exact lift3_inj (L + 1) x (mul_two_injective (L + 2) h1)
        have hσ_bij : Function.Bijective σ := (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩
        rw [← Fintype.sum_bijective σ hσ_bij _ _ (fun _ => rfl)]
        have heq : ∀ s : Fin 3, dblDipole L x i j (lift3 (L + 1) (2 * x) (σ s)) =
            (if s = i then 1 else if s = j then -1 else 0) := fun s => by
          rw [← hσ_eq s]; unfold dblDipole
          have hne1i : 2 * lift3 (L + 1) x s ≠ lift3 (L + 1) x i := fun h => by
            have hp := congrArg (proj3Step (L + 1)) h
            rw [h2_perm, proj3Step_lift3] at hp; exact hx_ne_2x hp.symm
          have hne1j : 2 * lift3 (L + 1) x s ≠ lift3 (L + 1) x j := fun h => by
            have hp := congrArg (proj3Step (L + 1)) h
            rw [h2_perm, proj3Step_lift3] at hp; exact hx_ne_2x hp.symm
          have hi : (2 * lift3 (L + 1) x s = 2 * lift3 (L + 1) x i) ↔ s = i :=
            ⟨fun h => lift3_inj (L + 1) x (mul_two_injective (L + 2) h), fun h => by rw [h]⟩
          have hj : (2 * lift3 (L + 1) x s = 2 * lift3 (L + 1) x j) ↔ s = j :=
            ⟨fun h => lift3_inj (L + 1) x (mul_two_injective (L + 2) h), fun h => by rw [h]⟩
          simp only [iff_false_intro hne1i, iff_false_intro hne1j, hi, hj, false_or]
        rw [Finset.sum_congr rfl (fun s _ => heq s), Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> simp_all
      · refine Finset.sum_eq_zero (fun s _ => ?_)
        unfold dblDipole
        have h1 : lift3 (L + 1) z s ≠ lift3 (L + 1) x i := fun h => hzx (by have := congrArg (proj3Step (L + 1)) h; simpa [proj3Step_lift3] using this)
        have h2 : lift3 (L + 1) z s ≠ 2 * lift3 (L + 1) x i := fun h => hz2x (by have := congrArg (proj3Step (L + 1)) h; rw [proj3Step_lift3, h2_perm] at this; exact this)
        have h3 : lift3 (L + 1) z s ≠ lift3 (L + 1) x j := fun h => hzx (by have := congrArg (proj3Step (L + 1)) h; simpa [proj3Step_lift3] using this)
        have h4 : lift3 (L + 1) z s ≠ 2 * lift3 (L + 1) x j := fun h => hz2x (by have := congrArg (proj3Step (L + 1)) h; rw [proj3Step_lift3, h2_perm] at this; exact this)
        simp [h1, h2, h3, h4]
  have hD : InDoublingSpace v_min (L + 1) (dblDipole L x i j) := by
    intro u hu0 hu2
    have h2u_mod := two_mul_val_mod3 (L + 1) u
    have h2v := two_pow_mod3 v_min
    have h2u_eq1 : (2 ^ v_min * (2 * u).val) % 3 = 1 := by
      have hne0 : (2 ^ v_min * u.val) % 3 ≠ 0 := by rw [Nat.mul_mod]; rcases h2v with h | h <;> rw [h] <;> omega
      have h2 : (2 ^ v_min * u.val) % 3 = 2 := by omega
      rw [Nat.mul_mod, h2u_mod, ← Nat.mul_mod, ← mul_assoc, mul_comm (2 ^ v_min) 2, mul_assoc, Nat.mul_mod, h2]
    have h2x_eq1 : (2 ^ v_min * (2 * x).val) % 3 = 1 := by
      have hne0 : (2 ^ v_min * x.val) % 3 ≠ 0 := by rw [Nat.mul_mod]; rcases h2v with h | h <;> rw [h] <;> omega
      have h2 : (2 ^ v_min * x.val) % 3 = 2 := by omega
      rw [Nat.mul_mod, two_mul_val_mod3, ← Nat.mul_mod, ← mul_assoc, mul_comm (2 ^ v_min) 2, mul_assoc, Nat.mul_mod, h2]
    have hne_s2_s1 : ∀ s : Fin 3, u ≠ 2 * lift3 (L + 1) x s := fun s h => by
      have hm := congrArg (fun z : ZMod (3 ^ (L + 2)) => (2 ^ v_min * z.val) % 3) h
      have hval : (2 * lift3 (L + 1) x s).val % 3 = (2 * x).val % 3 := by
        rw [two_mul_val_mod3 (L + 1), Nat.mul_mod, lift3_mod3, ← Nat.mul_mod, ← two_mul_val_mod3 L x]
      have hm2 : (2 ^ v_min * (2 * lift3 (L + 1) x s).val) % 3 = 1 := by
        rw [Nat.mul_mod, hval, ← Nat.mul_mod]; exact h2x_eq1
      rw [hm2] at hm; exact hu2 hm
    have hne_s1_s2 : ∀ s : Fin 3, 2 * u ≠ lift3 (L + 1) x s := fun s h => by
      have hm := congrArg (fun z : ZMod (3 ^ (L + 2)) => (2 ^ v_min * z.val) % 3) h
      rw [h2u_eq1, Nat.mul_mod, lift3_mod3, ← Nat.mul_mod] at hm
      exact hx2 hm.symm
    have hbi : ∀ s : Fin 3, (2 * u = 2 * lift3 (L + 1) x s) ↔ u = lift3 (L + 1) x s := fun s =>
      ⟨fun h => mul_two_injective (L + 2) h, fun h => by rw [h]⟩
    unfold dblDipole
    simp only [iff_false_intro (hne_s1_s2 i), iff_false_intro (hne_s1_s2 j),
      iff_false_intro (hne_s2_s1 i), iff_false_intro (hne_s2_s1 j),
      hbi i, hbi j, false_or, or_false]
  have hnorm : normL1 p v_min (L + 1) (dblDipole L x i j) =
      (2 / (3 ^ (L + 2) : ℝ)) * (syrDens3 p v_min (L + 1) x + syrDens3 p v_min (L + 1) (2 * x)) := by
    unfold normL1; rw [sum_zmod_fibers (L + 1)]
    have hzero : ∀ z : ZMod (3 ^ (L + 1)), z ≠ x → z ≠ 2 * x →
        ∑ s : Fin 3, syrDens3 p v_min (L + 1) (proj3Step (L + 1) (lift3 (L + 1) z s)) *
          |dblDipole L x i j (lift3 (L + 1) z s)| = 0 := fun z hzx hz2x => by
      refine Finset.sum_eq_zero (fun s _ => ?_)
      unfold dblDipole
      have h1 : lift3 (L + 1) z s ≠ lift3 (L + 1) x i := fun h => hzx (by have := congrArg (proj3Step (L + 1)) h; simpa [proj3Step_lift3] using this)
      have h2 : lift3 (L + 1) z s ≠ 2 * lift3 (L + 1) x i := fun h => hz2x (by have := congrArg (proj3Step (L + 1)) h; rw [proj3Step_lift3, h2_perm] at this; exact this)
      have h3 : lift3 (L + 1) z s ≠ lift3 (L + 1) x j := fun h => hzx (by have := congrArg (proj3Step (L + 1)) h; simpa [proj3Step_lift3] using this)
      have h4 : lift3 (L + 1) z s ≠ 2 * lift3 (L + 1) x j := fun h => hz2x (by have := congrArg (proj3Step (L + 1)) h; rw [proj3Step_lift3, h2_perm] at this; exact this)
      simp [h1, h2, h3, h4]
    have hsub : ∑ z : ZMod (3 ^ (L + 1)),
        ∑ s : Fin 3, syrDens3 p v_min (L + 1) (proj3Step (L + 1) (lift3 (L + 1) z s)) *
          |dblDipole L x i j (lift3 (L + 1) z s)| =
      (∑ s : Fin 3, syrDens3 p v_min (L + 1) x * |dblDipole L x i j (lift3 (L + 1) x s)|) +
      (∑ s : Fin 3, syrDens3 p v_min (L + 1) (2 * x) * |dblDipole L x i j (lift3 (L + 1) (2 * x) s)|) := by
      have hpair : ∑ z ∈ ({x, 2 * x} : Finset (ZMod (3 ^ (L + 1)))),
          ∑ s : Fin 3, syrDens3 p v_min (L + 1) (proj3Step (L + 1) (lift3 (L + 1) z s)) *
            |dblDipole L x i j (lift3 (L + 1) z s)| =
          ∑ z : ZMod (3 ^ (L + 1)),
            ∑ s : Fin 3, syrDens3 p v_min (L + 1) (proj3Step (L + 1) (lift3 (L + 1) z s)) *
              |dblDipole L x i j (lift3 (L + 1) z s)| :=
        Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          exact hzero z hz.1 hz.2)
      rw [← hpair, Finset.sum_pair hx_ne_2x]
      simp only [proj3Step_lift3]
    rw [hsub, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum1 : ∑ s : Fin 3, |dblDipole L x i j (lift3 (L + 1) x s)| = 2 := by
      have heq : ∀ s : Fin 3, |dblDipole L x i j (lift3 (L + 1) x s)| =
          |if s = i then (1 : ℝ) else if s = j then -1 else 0| := fun s => by
        unfold dblDipole
        have hne2i : lift3 (L + 1) x s ≠ 2 * lift3 (L + 1) x i := fun h => by
          have hp := congrArg (proj3Step (L + 1)) h; rw [proj3Step_lift3, h2_perm] at hp; exact hx_ne_2x hp
        have hne2j : lift3 (L + 1) x s ≠ 2 * lift3 (L + 1) x j := fun h => by
          have hp := congrArg (proj3Step (L + 1)) h; rw [proj3Step_lift3, h2_perm] at hp; exact hx_ne_2x hp
        simp only [show (lift3 (L + 1) x s = lift3 (L + 1) x i) ↔ s = i from ⟨lift3_inj (L + 1) x, fun h => by rw [h]⟩,
          show (lift3 (L + 1) x s = lift3 (L + 1) x j) ↔ s = j from ⟨lift3_inj (L + 1) x, fun h => by rw [h]⟩,
          iff_false_intro hne2i, iff_false_intro hne2j, or_false]
      rw [Finset.sum_congr rfl (fun s _ => heq s), Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp_all; all_goals norm_num
    have hsum2 : ∑ s : Fin 3, |dblDipole L x i j (lift3 (L + 1) (2 * x) s)| = 2 := by
      let σ : Fin 3 → Fin 3 := fun s =>
        ⟨(2 * lift3 (L + 1) x s).val / 3 ^ (L + 1), val_div_three_pow_lt (L + 1) _⟩
      have hσ_eq : ∀ s : Fin 3, 2 * lift3 (L + 1) x s = lift3 (L + 1) (2 * x) (σ s) := fun s => by
        rw [eq_lift3_proj (L + 1) (2 * lift3 (L + 1) x s), h2_perm s]
      have hσ_inj : Function.Injective σ := fun s1 s2 hs => by
        have h1 : 2 * lift3 (L + 1) x s1 = 2 * lift3 (L + 1) x s2 := by rw [hσ_eq s1, hσ_eq s2, hs]
        exact lift3_inj (L + 1) x (mul_two_injective (L + 2) h1)
      have hσ_bij : Function.Bijective σ := (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩
      rw [← Fintype.sum_bijective σ hσ_bij _ _ (fun _ => rfl)]
      have heq : ∀ s : Fin 3, |dblDipole L x i j (lift3 (L + 1) (2 * x) (σ s))| =
          |if s = i then (1 : ℝ) else if s = j then -1 else 0| := fun s => by
        rw [← hσ_eq s]; unfold dblDipole
        have hne1i : 2 * lift3 (L + 1) x s ≠ lift3 (L + 1) x i := fun h => by
          have hp := congrArg (proj3Step (L + 1)) h; rw [h2_perm, proj3Step_lift3] at hp; exact hx_ne_2x hp.symm
        have hne1j : 2 * lift3 (L + 1) x s ≠ lift3 (L + 1) x j := fun h => by
          have hp := congrArg (proj3Step (L + 1)) h; rw [h2_perm, proj3Step_lift3] at hp; exact hx_ne_2x hp.symm
        have hi : (2 * lift3 (L + 1) x s = 2 * lift3 (L + 1) x i) ↔ s = i :=
          ⟨fun h => lift3_inj (L + 1) x (mul_two_injective (L + 2) h), fun h => by rw [h]⟩
        have hj : (2 * lift3 (L + 1) x s = 2 * lift3 (L + 1) x j) ↔ s = j :=
          ⟨fun h => lift3_inj (L + 1) x (mul_two_injective (L + 2) h), fun h => by rw [h]⟩
        simp only [iff_false_intro hne1i, iff_false_intro hne1j, hi, hj, false_or]
      rw [Finset.sum_congr rfl (fun s _ => heq s), Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> simp_all; all_goals norm_num
    rw [hsum1, hsum2]; ring
  have hpos : 0 < normL1 p v_min (L + 1) (dblDipole L x i j) := by
    rw [hnorm]
    have hx_pos : 0 < syrDens3 p v_min (L + 1) x := syrDens3_pos_of_ne_mod3 hp0 hp1 v_min L x hx0
    have h2x_nn : 0 ≤ syrDens3 p v_min (L + 1) (2 * x) := syrDens3_nonneg hp0 hp1 v_min (L + 1) (2 * x)
    exact mul_pos (by positivity) (by linarith)
  exact ⟨⟨hW, hD⟩, hnorm, hpos⟩

/-- **Exact `L^1` Extreme-Point Theorem on `W_L`**: `‖M_L^{(k)}|_{W_L}‖_{1→1}` is attained EXACTLY on single-fiber dipoles! -/
private lemma extreme_point_WL {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L k : ℕ) {θ : ℝ} (_hθ : 0 ≤ θ) :
    (∀ g : ZMod (3 ^ (L + 1)) → ℝ, InWaveletSpace L g →
      normL1 p v_min (L + k) (applyMLIter p v_min L k g) ≤ θ * normL1 p v_min L g) ↔
    (∀ (x : ZMod (3 ^ L)) (i j : Fin 3), i ≠ j →
      normL1 p v_min (L + k) (applyMLIter p v_min L k (fiberDipole L x i j)) ≤
        θ * normL1 p v_min L (fiberDipole L x i j)) := by
  constructor
  · intro hall x i j hij
    exact hall (fiberDipole L x i j) (fiberDipole_props p v_min L x hij).1
  · intro hdip g hg
    have hch : ∀ x : ZMod (3 ^ L),
        ∃ p_x : Fin 3 × Fin 3 × Fin 3 × Fin 3 × ℝ × ℝ,
          p_x.1 ≠ p_x.2.1 ∧ p_x.2.2.1 ≠ p_x.2.2.2.1 ∧
          0 ≤ p_x.2.2.2.2.1 ∧ 0 ≤ p_x.2.2.2.2.2 ∧
          (∀ s : Fin 3, g (lift3 L x s) =
            p_x.2.2.2.2.1 * (if s = p_x.1 then 1 else if s = p_x.2.1 then -1 else 0) +
            p_x.2.2.2.2.2 * (if s = p_x.2.2.1 then 1 else if s = p_x.2.2.2.1 then -1 else 0)) ∧
          2 * (p_x.2.2.2.2.1 + p_x.2.2.2.2.2) = ∑ s : Fin 3, |g (lift3 L x s)| := fun x => by
      have hsum : g (lift3 L x 0) + g (lift3 L x 1) + g (lift3 L x 2) = 0 := by
        simpa [Fin.sum_univ_three] using hg x
      rcases three_zero_sum_dipole_decomp hsum with ⟨i1, j1, i2, j2, c1, c2, h1, h2, hc1, hc2, hpt, hnorm⟩
      refine ⟨(i1, j1, i2, j2, c1, c2), h1, h2, hc1, hc2, fun s => ?_, ?_⟩
      · fin_cases s
        · exact hpt 0
        · exact hpt 1
        · exact hpt 2
      · rw [Fin.sum_univ_three]; exact hnorm
    choose f hf using hch
    let gpiece : ZMod (3 ^ L) → ZMod (3 ^ (L + 1)) → ℝ := fun x u =>
      (f x).2.2.2.2.1 * fiberDipole L x (f x).1 (f x).2.1 u +
      (f x).2.2.2.2.2 * fiberDipole L x (f x).2.2.1 (f x).2.2.2.1 u
    have hg_eq : g = fun u => ∑ x : ZMod (3 ^ L), gpiece x u := by
      funext u
      set x0 := proj3Step L u
      set s0 : Fin 3 := ⟨u.val / 3 ^ L, val_div_three_pow_lt L u⟩
      have hu_eq : u = lift3 L x0 s0 := eq_lift3_proj L u
      have hzero : ∀ x : ZMod (3 ^ L), x ≠ x0 → gpiece x u = 0 := fun x hx => by
        dsimp only [gpiece]; unfold fiberDipole
        have hne : ∀ s : Fin 3, u ≠ lift3 L x s := fun s h => hx (by
          have := congrArg (proj3Step L) h; rw [proj3Step_lift3] at this; exact this.symm)
        simp [hne]
      rw [Fintype.sum_eq_single x0 hzero, hu_eq]
      dsimp only [gpiece]; unfold fiberDipole
      simp only [show ∀ s : Fin 3, (lift3 L x0 s0 = lift3 L x0 s) ↔ s0 = s from
        fun s => ⟨lift3_inj L x0, fun h => by rw [h]⟩]
      exact (hf x0).2.2.2.2.1 s0
    have hL1_eq : normL1 p v_min L g =
        ∑ x : ZMod (3 ^ L),
          ((f x).2.2.2.2.1 * normL1 p v_min L (fiberDipole L x (f x).1 (f x).2.1) +
           (f x).2.2.2.2.2 * normL1 p v_min L (fiberDipole L x (f x).2.2.1 (f x).2.2.2.1)) := by
      conv_lhs => unfold normL1; rw [sum_zmod_fibers L, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [proj3Step_lift3, ← Finset.mul_sum,
        (fiberDipole_props p v_min L x (hf x).1).2,
        (fiberDipole_props p v_min L x (hf x).2.1).2, ← (hf x).2.2.2.2.2]
      ring
    have hstep : ∀ x : ZMod (3 ^ L),
        normL1 p v_min (L + k) (applyMLIter p v_min L k (gpiece x)) ≤
          θ * ((f x).2.2.2.2.1 * normL1 p v_min L (fiberDipole L x (f x).1 (f x).2.1) +
               (f x).2.2.2.2.2 * normL1 p v_min L (fiberDipole L x (f x).2.2.1 (f x).2.2.2.1)) := fun x => by
      have hlin : applyMLIter p v_min L k (gpiece x) = fun u =>
          (f x).2.2.2.2.1 * applyMLIter p v_min L k (fiberDipole L x (f x).1 (f x).2.1) u +
          (f x).2.2.2.2.2 * applyMLIter p v_min L k (fiberDipole L x (f x).2.2.1 (f x).2.2.2.1) u := by
        funext u; dsimp only [gpiece]
        rw [applyMLIter_add hp0 hp1, applyMLIter_smul hp0 hp1, applyMLIter_smul hp0 hp1]
      rw [hlin]
      have h1 := hdip x (f x).1 (f x).2.1 (hf x).1
      have h2 := hdip x (f x).2.2.1 (f x).2.2.2.1 (hf x).2.1
      have hc1 := (hf x).2.2.1
      have hc2 := (hf x).2.2.2.1
      calc normL1 p v_min (L + k) _
          ≤ normL1 p v_min (L + k) (fun u => (f x).2.2.2.2.1 * applyMLIter p v_min L k (fiberDipole L x (f x).1 (f x).2.1) u) +
            normL1 p v_min (L + k) (fun u => (f x).2.2.2.2.2 * applyMLIter p v_min L k (fiberDipole L x (f x).2.2.1 (f x).2.2.2.1) u) :=
            normL1_add_le hp0 hp1 v_min (L + k) _ _
        _ = (f x).2.2.2.2.1 * normL1 p v_min (L + k) (applyMLIter p v_min L k (fiberDipole L x (f x).1 (f x).2.1)) +
            (f x).2.2.2.2.2 * normL1 p v_min (L + k) (applyMLIter p v_min L k (fiberDipole L x (f x).2.2.1 (f x).2.2.2.1)) := by
            rw [normL1_smul, normL1_smul, abs_of_nonneg hc1, abs_of_nonneg hc2]
        _ ≤ (f x).2.2.2.2.1 * (θ * normL1 p v_min L (fiberDipole L x (f x).1 (f x).2.1)) +
            (f x).2.2.2.2.2 * (θ * normL1 p v_min L (fiberDipole L x (f x).2.2.1 (f x).2.2.2.1)) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hc1) (mul_le_mul_of_nonneg_left h2 hc2)
        _ = _ := by ring
    have hMsum : applyMLIter p v_min L k g = fun u => ∑ x : ZMod (3 ^ L), applyMLIter p v_min L k (gpiece x) u := by
      funext u; conv_lhs => rw [hg_eq]; exact applyMLIter_sum hp0 hp1 v_min L k Finset.univ gpiece u
    rw [hMsum, hL1_eq, Finset.mul_sum]
    exact le_trans (normL1_sum_le hp0 hp1 v_min (L + k) Finset.univ _) (Finset.sum_le_sum (fun x _ => hstep x))

/-- **Exact `L^1` Extreme-Point Theorem on `W_{L+1}^{dbl}` (`[ND3A]`)**:
`‖M_{L+1}^{(k)}|_{W_{L+1}^{dbl}}‖_{1→1}` is attained EXACTLY on paired doubling dipoles `dblDipole`! -/
private lemma extreme_point_Wdbl {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L k : ℕ) {θ : ℝ} (_hθ : 0 ≤ θ) :
    (∀ g : ZMod (3 ^ (L + 2)) → ℝ, InDoublingWaveletSpace v_min (L + 1) g →
      normL1 p v_min (L + 1 + k) (applyMLIter p v_min (L + 1) k g) ≤ θ * normL1 p v_min (L + 1) g) ↔
    (∀ (x : ZMod (3 ^ (L + 1))) (i j : Fin 3),
      x.val % 3 ≠ 0 → (2 ^ v_min * x.val) % 3 ≠ 1 → i ≠ j →
      normL1 p v_min (L + 1 + k) (applyMLIter p v_min (L + 1) k (dblDipole L x i j)) ≤
        θ * normL1 p v_min (L + 1) (dblDipole L x i j)) := by
  constructor
  · intro hall x i j hx0 hx2 hij
    exact hall (dblDipole L x i j) (dblDipole_props hp0 hp1 v_min L x hx0 hx2 hij).1
  · intro hdip g ⟨hgW, hgD⟩
    let S2 : Finset (ZMod (3 ^ (L + 1))) :=
      Finset.univ.filter (fun x : ZMod (3 ^ (L + 1)) => x.val % 3 ≠ 0 ∧ (2 ^ v_min * x.val) % 3 ≠ 1)
    have hch : ∀ x : ZMod (3 ^ (L + 1)),
        ∃ p_x : Fin 3 × Fin 3 × Fin 3 × Fin 3 × ℝ × ℝ,
          p_x.1 ≠ p_x.2.1 ∧ p_x.2.2.1 ≠ p_x.2.2.2.1 ∧
          0 ≤ p_x.2.2.2.2.1 ∧ 0 ≤ p_x.2.2.2.2.2 ∧
          (∀ s : Fin 3, g (lift3 (L + 1) x s) =
            p_x.2.2.2.2.1 * (if s = p_x.1 then 1 else if s = p_x.2.1 then -1 else 0) +
            p_x.2.2.2.2.2 * (if s = p_x.2.2.1 then 1 else if s = p_x.2.2.2.1 then -1 else 0)) ∧
          2 * (p_x.2.2.2.2.1 + p_x.2.2.2.2.2) = ∑ s : Fin 3, |g (lift3 (L + 1) x s)| := fun x => by
      have hsum : g (lift3 (L + 1) x 0) + g (lift3 (L + 1) x 1) + g (lift3 (L + 1) x 2) = 0 := by
        simpa [Fin.sum_univ_three] using hgW x
      rcases three_zero_sum_dipole_decomp hsum with ⟨i1, j1, i2, j2, c1, c2, h1, h2, hc1, hc2, hpt, hnorm⟩
      refine ⟨(i1, j1, i2, j2, c1, c2), h1, h2, hc1, hc2, fun s => ?_, ?_⟩
      · fin_cases s
        · exact hpt 0
        · exact hpt 1
        · exact hpt 2
      · rw [Fin.sum_univ_three]; exact hnorm
    choose f hf using hch
    let gpiece : ZMod (3 ^ (L + 1)) → ZMod (3 ^ (L + 2)) → ℝ := fun x u =>
      (f x).2.2.2.2.1 * dblDipole L x (f x).1 (f x).2.1 u +
      (f x).2.2.2.2.2 * dblDipole L x (f x).2.2.1 (f x).2.2.2.1 u
    let gsupp : ZMod (3 ^ (L + 2)) → ℝ := fun u => ∑ x ∈ S2, gpiece x u
    have h2v := two_pow_mod3 v_min
    have h2_stratum : ∀ w : ZMod (3 ^ (L + 1)),
        (w.val % 3 ≠ 0 ∧ (2 ^ v_min * w.val) % 3 ≠ 1) ↔
        ((2 * w).val % 3 ≠ 0 ∧ (2 ^ v_min * (2 * w).val) % 3 = 1) := fun w => by
      have hm : (2 ^ v_min * (2 * w).val) % 3 = (2 * ((2 ^ v_min * w.val) % 3)) % 3 := by
        rw [Nat.mul_mod, two_mul_val_mod3, ← Nat.mul_mod, ← mul_assoc, mul_comm (2 ^ v_min) 2, mul_assoc, Nat.mul_mod]
      rw [two_mul_val_mod3, hm]
      constructor
      · rintro ⟨hw0, hw2⟩
        refine ⟨by omega, ?_⟩
        have hne0 : (2 ^ v_min * w.val) % 3 ≠ 0 := by rw [Nat.mul_mod]; rcases h2v with h | h <;> rw [h] <;> omega
        have h2 : (2 ^ v_min * w.val) % 3 = 2 := by omega
        rw [h2]
      · rintro ⟨h20, h1⟩; refine ⟨by omega, fun heq => by rw [heq] at h1; omega⟩
    have hgsupp_eq : ∀ u : ZMod (3 ^ (L + 2)),
        syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) ≠ 0 → gsupp u = g u := fun u hnz => by
      have hu0 : u.val % 3 ≠ 0 := by
        intro h0
        have hπ0 : (proj3Step (L + 1) u).val % 3 = 0 := by rw [proj3Step_mod3 (L + 1) (by omega)]; exact h0
        exact hnz (syrDens3_zero_of_mod3 v_min L _ hπ0)
      have hD_piece : ∀ x ∈ S2, InDoublingSpace v_min (L + 1) (gpiece x) := fun x hx => by
        rw [Finset.mem_filter] at hx
        have hD1 := (dblDipole_props hp0 hp1 v_min L x hx.2.1 hx.2.2 (hf x).1).1.2
        have hD2 := (dblDipole_props hp0 hp1 v_min L x hx.2.1 hx.2.2 (hf x).2.1).1.2
        intro w hw0 hw2; dsimp only [gpiece]; rw [hD1 w hw0 hw2, hD2 w hw0 hw2]
      -- First prove gsupp w = g w for EVERY w in Stratum 2
      have hS2_eval : ∀ w : ZMod (3 ^ (L + 2)), w.val % 3 ≠ 0 → (2 ^ v_min * w.val) % 3 ≠ 1 →
          gsupp w = g w := fun w hw0 hw2 => by
        set x0 := proj3Step (L + 1) w
        set s0 : Fin 3 := ⟨w.val / 3 ^ (L + 1), val_div_three_pow_lt (L + 1) w⟩
        have hw_eq : w = lift3 (L + 1) x0 s0 := eq_lift3_proj (L + 1) w
        have hx0_mem : x0 ∈ S2 := by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_⟩
          · dsimp only [x0]; rw [proj3Step_mod3 (L + 1) (by omega)]; exact hw0
          · dsimp only [x0]; rw [Nat.mul_mod, proj3Step_mod3 (L + 1) (by omega), ← Nat.mul_mod]; exact hw2
        have hzero : ∀ x ∈ S2, x ≠ x0 → gpiece x w = 0 := fun x hx hne => by
          rw [Finset.mem_filter] at hx
          dsimp only [gpiece]; unfold dblDipole
          have hn1 : ∀ s : Fin 3, w ≠ lift3 (L + 1) x s := fun s h => hne (by
            have := congrArg (proj3Step (L + 1)) h; rw [proj3Step_lift3] at this; exact this.symm)
          have hn2 : ∀ s : Fin 3, w ≠ 2 * lift3 (L + 1) x s := fun s h => by
            have hp := congrArg (proj3Step (L + 1)) h
            rw [map_mul, map_ofNat, proj3Step_lift3] at hp
            have h1 := (h2_stratum x).mp hx.2
            have h2 := (Finset.mem_filter.mp hx0_mem).2
            rw [← hp] at h1; exact h2.2 h1.2
          simp [hn1, hn2]
        dsimp only [gsupp]
        rw [Finset.sum_eq_single x0 (fun x hx hne => hzero x hx hne) (fun h => absurd hx0_mem h)]
        have hn2 : ∀ s : Fin 3, w ≠ 2 * lift3 (L + 1) x0 s := fun s h => by
          have hp := congrArg (proj3Step (L + 1)) h
          rw [map_mul, map_ofNat, proj3Step_lift3] at hp
          have h1 := (h2_stratum x0).mp (Finset.mem_filter.mp hx0_mem).2
          rw [← hp] at h1; exact (Finset.mem_filter.mp hx0_mem).2.2 h1.2
        dsimp only [gpiece]; unfold dblDipole
        simp only [iff_false_intro (hn2 _), or_false]
        rw [hw_eq]
        simp only [show ∀ s : Fin 3, (lift3 (L + 1) x0 s0 = lift3 (L + 1) x0 s) ↔ s0 = s from
          fun s => ⟨lift3_inj (L + 1) x0, fun h => by rw [h]⟩]
        exact ((hf x0).2.2.2.2.1 s0).symm
      by_cases hu1 : (2 ^ v_min * u.val) % 3 = 1
      · -- u is in Stratum 1: let w = inv2_3 * u (in Stratum 2), so u = 2 * w!
        set w : ZMod (3 ^ (L + 2)) := inv2_3 (L + 2) * u
        have h2w : 2 * w = u := by dsimp only [w]; rw [← mul_assoc, two_mul_inv2_3, one_mul]
        have hw_cond : w.val % 3 ≠ 0 ∧ (2 ^ v_min * w.val) % 3 ≠ 1 := by
          have h2w_mod : (2 * w).val % 3 = u.val % 3 := by rw [h2w]
          have hm : (2 ^ v_min * u.val) % 3 = (2 * ((2 ^ v_min * w.val) % 3)) % 3 := by
            rw [← h2w, Nat.mul_mod, two_mul_val_mod3, ← Nat.mul_mod, ← mul_assoc, mul_comm (2 ^ v_min) 2,
              mul_assoc, Nat.mul_mod]
          rw [two_mul_val_mod3] at h2w_mod
          refine ⟨by omega, fun heq => by rw [heq] at hm; omega⟩
        have hgsupp_2w : gsupp (2 * w) = gsupp w := by
          dsimp only [gsupp]
          exact Finset.sum_congr rfl (fun x hx => hD_piece x hx w hw_cond.1 hw_cond.2)
        rw [← h2w, hgsupp_2w, hS2_eval w hw_cond.1 hw_cond.2, ← hgD w hw_cond.1 hw_cond.2]
      · exact hS2_eval u hu0 hu1
    have hnorm_eq : normL1 p v_min (L + 1) g =
        ∑ x ∈ S2,
          ((f x).2.2.2.2.1 * normL1 p v_min (L + 1) (dblDipole L x (f x).1 (f x).2.1) +
           (f x).2.2.2.2.2 * normL1 p v_min (L + 1) (dblDipole L x (f x).2.2.1 (f x).2.2.2.1)) := by
      have hnorm_g_supp : normL1 p v_min (L + 1) g =
          (1 / (3 ^ (L + 2) : ℝ)) * ∑ x ∈ S2,
            (syrDens3 p v_min (L + 1) x + syrDens3 p v_min (L + 1) (2 * x)) *
              (∑ s : Fin 3, |g (lift3 (L + 1) x s)|) := by
        unfold normL1; congr 1
        rw [sum_zmod_fibers (L + 1)]
        have hfib_dbl : ∀ x ∈ S2,
            ∑ s : Fin 3, |g (lift3 (L + 1) (2 * x) s)| = ∑ s : Fin 3, |g (lift3 (L + 1) x s)| := fun x hx => by
          rw [Finset.mem_filter] at hx
          let σ : Fin 3 → Fin 3 := fun s =>
            ⟨(2 * lift3 (L + 1) x s).val / 3 ^ (L + 1), val_div_three_pow_lt (L + 1) _⟩
          have hσ_eq : ∀ s : Fin 3, 2 * lift3 (L + 1) x s = lift3 (L + 1) (2 * x) (σ s) := fun s => by
            rw [eq_lift3_proj (L + 1) (2 * lift3 (L + 1) x s), map_mul, map_ofNat, proj3Step_lift3]
          have hσ_inj : Function.Injective σ := fun s1 s2 hs => by
            have h1 : 2 * lift3 (L + 1) x s1 = 2 * lift3 (L + 1) x s2 := by rw [hσ_eq s1, hσ_eq s2, hs]
            exact lift3_inj (L + 1) x (mul_two_injective (L + 2) h1)
          have hσ_bij : Function.Bijective σ := (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩
          rw [← Fintype.sum_bijective σ hσ_bij _ _ (fun _ => rfl)]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [← hσ_eq s, hgD (lift3 (L + 1) x s) (by rw [lift3_mod3]; exact hx.2.1)
            (by rw [Nat.mul_mod, lift3_mod3, ← Nat.mul_mod]; exact hx.2.2)]
        -- Split sum over ZMod (3^(L+1)) into S2 and 2 * S2 (since 0 mod 3 has h_{L+1} = 0)
        have hsplit : ∀ x : ZMod (3 ^ (L + 1)),
            ∑ s : Fin 3, syrDens3 p v_min (L + 1) (proj3Step (L + 1) (lift3 (L + 1) x s)) *
              |g (lift3 (L + 1) x s)| =
            (if x ∈ S2 then syrDens3 p v_min (L + 1) x * ∑ s : Fin 3, |g (lift3 (L + 1) x s)| else 0) +
            (if x.val % 3 ≠ 0 ∧ (2 ^ v_min * x.val) % 3 = 1 then
              syrDens3 p v_min (L + 1) x * ∑ s : Fin 3, |g (lift3 (L + 1) x s)| else 0) := fun x => by
          simp only [proj3Step_lift3, ← Finset.mul_sum]
          by_cases hx0 : x.val % 3 = 0
          · have h0 : syrDens3 p v_min (L + 1) x = 0 := syrDens3_zero_of_mod3 v_min L x hx0
            simp [S2, hx0, h0]
          · by_cases hx1 : (2 ^ v_min * x.val) % 3 = 1 <;> simp [S2, hx0, hx1]
        rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_add_distrib, ← Finset.sum_filter]
        have hS1_eq : ∑ x : ZMod (3 ^ (L + 1)),
            (if x.val % 3 ≠ 0 ∧ (2 ^ v_min * x.val) % 3 = 1 then
              syrDens3 p v_min (L + 1) x * ∑ s : Fin 3, |g (lift3 (L + 1) x s)| else 0) =
            ∑ x ∈ S2, syrDens3 p v_min (L + 1) (2 * x) * ∑ s : Fin 3, |g (lift3 (L + 1) x s)| := by
          have hbij2 : Function.Bijective (fun w : ZMod (3 ^ (L + 1)) => (2 : ZMod (3 ^ (L + 1))) * w) :=
            Function.bijective_iff_has_inverse.mpr ⟨fun w => inv2_3 (L + 1) * w,
              fun w => by dsimp only; rw [← mul_assoc, inv2_3_mul_two, one_mul],
              fun w => by dsimp only; rw [← mul_assoc, two_mul_inv2_3, one_mul]⟩
          rw [← Fintype.sum_bijective (fun w : ZMod (3 ^ (L + 1)) => (2 : ZMod (3 ^ (L + 1))) * w) hbij2 _ _ (fun _ => rfl)]
          have hcond : ∀ w : ZMod (3 ^ (L + 1)),
              ((2 * w).val % 3 ≠ 0 ∧ (2 ^ v_min * (2 * w).val) % 3 = 1) ↔ w ∈ S2 := fun w => by
            rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]; exact (h2_stratum w).symm
          have hsum_c : ∑ w : ZMod (3 ^ (L + 1)),
              (if (2 * w).val % 3 ≠ 0 ∧ (2 ^ v_min * (2 * w).val) % 3 = 1 then
                syrDens3 p v_min (L + 1) (2 * w) * ∑ s : Fin 3, |g (lift3 (L + 1) (2 * w) s)| else 0) =
              ∑ w : ZMod (3 ^ (L + 1)),
              (if w ∈ S2 then syrDens3 p v_min (L + 1) (2 * w) * ∑ s : Fin 3, |g (lift3 (L + 1) (2 * w) s)| else 0) :=
            Finset.sum_congr rfl (fun w _ => by simp only [hcond w])
          rw [hsum_c, ← Finset.sum_filter]
          have hf_eq : Finset.univ.filter (fun w : ZMod (3 ^ (L + 1)) => w ∈ S2) = S2 := by
            ext w; simp
          rw [hf_eq]
          exact Finset.sum_congr rfl (fun x hx => by rw [hfib_dbl x hx])
        rw [hS1_eq]
        have hf_eq2 : Finset.univ.filter (fun x : ZMod (3 ^ (L + 1)) => x ∈ S2) = S2 := by
          ext x; simp
        rw [hf_eq2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun x _ => by ring)
      rw [hnorm_g_supp, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [Finset.mem_filter] at hx
      rw [(dblDipole_props hp0 hp1 v_min L x hx.2.1 hx.2.2 (hf x).1).2.1,
        (dblDipole_props hp0 hp1 v_min L x hx.2.1 hx.2.2 (hf x).2.1).2.1,
        ← (hf x).2.2.2.2.2]
      ring
    have hL1_g_eq : normL1 p v_min (L + 1 + k) (applyMLIter p v_min (L + 1) k g) =
        normL1 p v_min (L + 1 + k) (applyMLIter p v_min (L + 1) k gsupp) := by
      cases k with
      | zero => exact normL1_congr_supp v_min (L + 1) (fun u hnz => (hgsupp_eq u hnz).symm)
      | succ m =>
        congr 1; funext u
        exact applyMLIter_congr_supp hp0 hp1 v_min (L + 1) (fun y hnz => (hgsupp_eq y hnz).symm) (m + 1) (by omega) u
    have hMsum : applyMLIter p v_min (L + 1) k gsupp =
        fun u => ∑ x ∈ S2, applyMLIter p v_min (L + 1) k (gpiece x) u := by
      funext u; exact applyMLIter_sum hp0 hp1 v_min (L + 1) k S2 gpiece u
    have hstep : ∀ x ∈ S2,
        normL1 p v_min (L + 1 + k) (applyMLIter p v_min (L + 1) k (gpiece x)) ≤
          θ * ((f x).2.2.2.2.1 * normL1 p v_min (L + 1) (dblDipole L x (f x).1 (f x).2.1) +
               (f x).2.2.2.2.2 * normL1 p v_min (L + 1) (dblDipole L x (f x).2.2.1 (f x).2.2.2.1)) := fun x hx => by
      rw [Finset.mem_filter] at hx
      have hlin : applyMLIter p v_min (L + 1) k (gpiece x) = fun u =>
          (f x).2.2.2.2.1 * applyMLIter p v_min (L + 1) k (dblDipole L x (f x).1 (f x).2.1) u +
          (f x).2.2.2.2.2 * applyMLIter p v_min (L + 1) k (dblDipole L x (f x).2.2.1 (f x).2.2.2.1) u := by
        funext u; dsimp only [gpiece]
        rw [applyMLIter_add hp0 hp1, applyMLIter_smul hp0 hp1, applyMLIter_smul hp0 hp1]
      rw [hlin]
      have h1 := hdip x (f x).1 (f x).2.1 hx.2.1 hx.2.2 (hf x).1
      have h2 := hdip x (f x).2.2.1 (f x).2.2.2.1 hx.2.1 hx.2.2 (hf x).2.1
      have hc1 := (hf x).2.2.1
      have hc2 := (hf x).2.2.2.1
      calc normL1 p v_min (L + 1 + k) _
          ≤ normL1 p v_min (L + 1 + k) (fun u => (f x).2.2.2.2.1 * applyMLIter p v_min (L + 1) k (dblDipole L x (f x).1 (f x).2.1) u) +
            normL1 p v_min (L + 1 + k) (fun u => (f x).2.2.2.2.2 * applyMLIter p v_min (L + 1) k (dblDipole L x (f x).2.2.1 (f x).2.2.2.1) u) :=
            normL1_add_le hp0 hp1 v_min (L + 1 + k) _ _
        _ = (f x).2.2.2.2.1 * normL1 p v_min (L + 1 + k) (applyMLIter p v_min (L + 1) k (dblDipole L x (f x).1 (f x).2.1)) +
            (f x).2.2.2.2.2 * normL1 p v_min (L + 1 + k) (applyMLIter p v_min (L + 1) k (dblDipole L x (f x).2.2.1 (f x).2.2.2.1)) := by
            rw [normL1_smul, normL1_smul, abs_of_nonneg hc1, abs_of_nonneg hc2]
        _ ≤ (f x).2.2.2.2.1 * (θ * normL1 p v_min (L + 1) (dblDipole L x (f x).1 (f x).2.1)) +
            (f x).2.2.2.2.2 * (θ * normL1 p v_min (L + 1) (dblDipole L x (f x).2.2.1 (f x).2.2.2.1)) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hc1) (mul_le_mul_of_nonneg_left h2 hc2)
        _ = _ := by ring
    rw [hL1_g_eq, hMsum, hnorm_eq, Finset.mul_sum]
    exact le_trans (normL1_sum_le hp0 hp1 v_min (L + 1 + k) S2 _) (Finset.sum_le_sum hstep)

/-- **Flagship Theorem 1 (`[ND3A]` — Exact `L^1` / Dobrushin Operator Theory & Extreme-Point Theorems)**:
Unconditionally establishes `L^1` Markov non-expansiveness, exact `h_{L+1}`-free resolvent cancellation,
exact total-variation overlap identity, and the exact `L^1` extreme-point theorems on BOTH `W_L` and `W_{L+1}^{dbl}`! -/
theorem wall_one_l1_markov_resolvent_overlap_and_extreme_point_theorems :
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L k : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ),
      normL1 p v_min (L + k) (applyMLIter p v_min L k g) ≤ normL1 p v_min L g ∧
      normL1 p v_min (L + 1) (applyML p v_min L g) =
        ((1 - (1 - p) ^ 2) / (3 ^ (L + 1) : ℝ)) * ∑ y : ZMod (3 ^ (L + 1)),
          |res4 (L + 1) (1 - p) (fun z => syrDens3 p v_min L (proj3Step L z) * g z) y| ∧
      normL1 p v_min (L + k) (applyMLIter p v_min L k g) =
        normL1 p v_min L g -
          2 * ((1 / (3 ^ (L + k + 1) : ℝ)) * ∑ u : ZMod (3 ^ (L + k + 1)),
            syrDens3 p v_min (L + k) (proj3Step (L + k) u) *
              min (applyMLIter p v_min L k (fun y => max (g y) 0) u)
                (applyMLIter p v_min L k (fun y => max (-g y) 0) u))) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L k : ℕ) (θ : ℝ), 0 ≤ θ →
      ((∀ g : ZMod (3 ^ (L + 1)) → ℝ, InWaveletSpace L g →
          normL1 p v_min (L + k) (applyMLIter p v_min L k g) ≤ θ * normL1 p v_min L g) ↔
        (∀ (x : ZMod (3 ^ L)) (i j : Fin 3), i ≠ j →
          normL1 p v_min (L + k) (applyMLIter p v_min L k (fiberDipole L x i j)) ≤
            θ * normL1 p v_min L (fiberDipole L x i j))) ∧
      ((∀ g : ZMod (3 ^ (L + 2)) → ℝ, InDoublingWaveletSpace v_min (L + 1) g →
          normL1 p v_min (L + 1 + k) (applyMLIter p v_min (L + 1) k g) ≤ θ * normL1 p v_min (L + 1) g) ↔
        (∀ (x : ZMod (3 ^ (L + 1))) (i j : Fin 3),
          x.val % 3 ≠ 0 → (2 ^ v_min * x.val) % 3 ≠ 1 → i ≠ j →
          normL1 p v_min (L + 1 + k) (applyMLIter p v_min (L + 1) k (dblDipole L x i j)) ≤
            θ * normL1 p v_min (L + 1) (dblDipole L x i j)))) := by
  refine ⟨fun p hp0 hp1 v_min L k g =>
      ⟨applyMLIter_normL1_le hp0 hp1 v_min L k g,
       applyML_normL1_eq_res4 hp0 hp1 v_min L g,
       applyMLIter_normL1_overlap hp0 hp1 v_min L k g⟩,
    fun p hp0 hp1 v_min L k θ hθ =>
      ⟨extreme_point_WL hp0 hp1 v_min L k hθ,
       extreme_point_Wdbl hp0 hp1 v_min L k hθ⟩⟩


/-!
## Section 2 (`[ND3A]`): FORMAL BARRIER `#66` — Exact `k = 1` Closed-Form Super-Exponential Collapse on `W_L` & `W_{L+1}^{dbl}` AND Full Unconditional All-`k` (`∀ k ≥ 1`) `L^1` / Dobrushin Non-Contraction on `W_{L+1}^{dbl}`
-/

private lemma aff4Iter_closed_form (L : ℕ) :
    ∀ (t : ℕ) (x : ZMod (3 ^ L)),
      aff4Iter L t x = (4 : ZMod (3 ^ L)) ^ t * x + (((4 ^ t - 1) / 3 : ℕ) : ZMod (3 ^ L)) := by
  intro t
  induction t with
  | zero => intro x; simp [aff4Iter]
  | succ m ih =>
    intro x
    change 4 * aff4Iter L m x + 1 = _
    rw [ih x]
    have h3dvd : 3 ∣ 4 ^ m - 1 := by
      have h4mod : ∀ n : ℕ, 4 ^ n % 3 = 1 := fun n => by
        induction n with
        | zero => rfl
        | succ j ihj => rw [pow_succ, Nat.mul_mod, ihj]
      have h1 := h4mod m; omega
    have h4step : (4 ^ (m + 1) - 1) / 3 = 4 * ((4 ^ m - 1) / 3) + 1 := by
      have hpow : 4 ^ (m + 1) = 4 * 4 ^ m := pow_succ' 4 m
      have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
      omega
    rw [h4step, pow_succ']
    push_cast; ring

private lemma four_pow_sub_one_div_three_mod3 :
    ∀ t : ℕ, ((4 ^ t - 1) / 3) % 3 = t % 3 := by
  intro t
  induction t with
  | zero => rfl
  | succ m ih =>
    have h3dvd : 3 ∣ 4 ^ m - 1 := by
      have h4mod : ∀ n : ℕ, 4 ^ n % 3 = 1 := fun n => by
        induction n with
        | zero => rfl
        | succ j ihj => rw [pow_succ, Nat.mul_mod, ihj]
      have h1 := h4mod m; omega
    have h4step : (4 ^ (m + 1) - 1) / 3 = 4 * ((4 ^ m - 1) / 3) + 1 := by
      have hpow : 4 ^ (m + 1) = 4 * 4 ^ m := pow_succ' 4 m
      have h1 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
      omega
    rw [h4step]; omega

/-- **Exact `k = 1` Closed-Form Identity on `W_L` (Barrier `#66` — Single-Fiber Dipoles)**:
For EVERY `p ∈ (0, 1)`, `v_min`, `L`, `x` (`h_L(x) > 0`), and `i ≠ j : Fin 3`,
`‖M_L e_{x, i, j}‖_{L^1} / ‖e_{x, i, j}‖_{L^1} = (1 - ρ^2) / (1 + ρ + ρ^2) ≥ 1 - 3 (1 - p)^{2 · 3^L}`! -/
private lemma barrier66_k1_fiberDipole_exact {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (x : ZMod (3 ^ L)) (hx : 0 < syrDens3 p v_min L x) {i j : Fin 3} (hij : i ≠ j) :
    let r := 1 - p
    let ρ := r ^ (2 * 3 ^ L)
    normL1 p v_min (L + 1) (applyML p v_min L (fiberDipole L x i j)) /
      normL1 p v_min L (fiberDipole L x i j) = (1 - ρ ^ 2) / (1 + ρ + ρ ^ 2) ∧
    1 - normL1 p v_min (L + 1) (applyML p v_min L (fiberDipole L x i j)) /
      normL1 p v_min L (fiberDipole L x i j) ≤ 3 * ρ := by
  intro r ρ
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hρ0 : 0 < ρ := pow_pos hr0 _
  have hρ1 : ρ < 1 := by
    have hpos : 0 < 2 * 3 ^ L := by have := Nat.pow_pos (a := 3) (n := L) (by decide); omega
    have h1ρ : 0 < 1 - ρ := one_sub_pow_pos (le_of_lt hr0) hr1 hpos
    linarith
  have h1ρ3 : 1 - r ^ (2 * 3 ^ (L + 1)) = (1 - ρ) * (1 + ρ + ρ ^ 2) := by
    have hp : r ^ (2 * 3 ^ (L + 1)) = ρ ^ 3 := by dsimp only [ρ]; rw [← pow_mul, pow_succ']; ring
    rw [hp]; ring
  set u_i := lift3 L x i
  set u_j := lift3 L x j
  set d : ℕ := (j.val + 3 - i.val) % 3
  have hd_cases : d = 1 ∨ d = 2 := by
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    dsimp only [d]; omega
  have hu_shift : aff4Iter (L + 1) (d * 3 ^ L) u_i = u_j := by
    rw [aff4Iter_fiber_shift_mul]
    apply ZMod.val_injective
    have hc : u_i + ((d * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) =
        ((x.val + (i.val + d) * 3 ^ L : ℕ) : ZMod (3 ^ (L + 1))) := by
      dsimp only [u_i]; unfold lift3; push_cast; ring
    rw [hc, lift3_val, ZMod.val_natCast]
    have hmod3 : (i.val + d) % 3 = j.val := by dsimp only [d]; omega
    have hdm : x.val + (i.val + d) * 3 ^ L = 3 ^ (L + 1) * ((i.val + d) / 3) + (x.val + j.val * 3 ^ L) := by
      have hp : 3 ^ (L + 1) = 3 * 3 ^ L := pow_succ' 3 L
      calc x.val + (i.val + d) * 3 ^ L
          = x.val + (3 * ((i.val + d) / 3) + (i.val + d) % 3) * 3 ^ L := by rw [Nat.div_add_mod (i.val + d) 3]
        _ = 3 * 3 ^ L * ((i.val + d) / 3) + (x.val + j.val * 3 ^ L) := by rw [hmod3]; ring
        _ = 3 ^ (L + 1) * ((i.val + d) / 3) + (x.val + j.val * 3 ^ L) := by rw [← hp]
    have hlt : x.val + j.val * 3 ^ L < 3 ^ (L + 1) := by
      have hx' := x.val_lt; have hj' := j.isLt; rw [pow_succ']; nlinarith
    rw [hdm, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  -- Bijection (s, m) : Fin 3 × Fin (3^L) ↦ aff4InvIter (L + 1) (s.val * 3^L + m.val) u_i
  let idx : Fin 3 × Fin (3 ^ L) → Fin (3 ^ (L + 1)) := fun p =>
    ⟨p.1.val * 3 ^ L + p.2.val, by have := p.1.isLt; have := p.2.isLt; rw [pow_succ']; nlinarith⟩
  have hidx_bij : Function.Bijective idx := by
    have hinj : Function.Injective idx := fun a b hab => by
      have hv := congrArg Fin.val hab; dsimp only [idx] at hv
      have hm : a.2.val = b.2.val := by
        have h1 := congrArg (· % 3 ^ L) hv
        rw [add_comm (a.1.val * 3 ^ L), add_comm (b.1.val * 3 ^ L),
          Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt a.2.isLt, Nat.mod_eq_of_lt b.2.isLt] at h1; exact h1
      have hs : a.1.val = b.1.val :=
        Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (a := 3) (n := L) (by decide)) (by omega)
      exact Prod.ext (Fin.ext hs) (Fin.ext hm)
    exact (Fintype.bijective_iff_injective_and_card idx).mpr
      ⟨hinj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, pow_succ']⟩
  have hinv_bij : Function.Bijective (fun t : Fin (3 ^ (L + 1)) => aff4InvIter (L + 1) t.val u_i) := by
    have hinj : Function.Injective (fun t : Fin (3 ^ (L + 1)) => aff4InvIter (L + 1) t.val u_i) := fun a b hab => by
      dsimp only at hab
      have h1 := congrArg (fun w => (cycleIdx (L + 1) w).val) (aff4InvIter_right (L + 1) a.val u_i)
      have h2 : (cycleIdx (L + 1) (aff4Iter (L + 1) b.val (aff4InvIter (L + 1) a.val u_i))).val =
          (cycleIdx (L + 1) u_i).val := by rw [hab, aff4InvIter_right]
      rw [cycleIdx_aff4Iter_val] at h1 h2
      have hmod : (a.val + (cycleIdx (L + 1) (aff4InvIter (L + 1) a.val u_i)).val) % 3 ^ (L + 1) =
          (b.val + (cycleIdx (L + 1) (aff4InvIter (L + 1) a.val u_i)).val) % 3 ^ (L + 1) := h1.trans h2.symm
      have heq := Nat.ModEq.add_right_cancel' (cycleIdx (L + 1) (aff4InvIter (L + 1) a.val u_i)).val hmod
      rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at heq
      exact Fin.ext heq
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, ZMod.card]⟩
  -- Evaluate res4 at y = aff4InvIter (L+1) (idx (s, m)).val u_i
  set F : ZMod (3 ^ (L + 1)) → ℝ :=
    res4 (L + 1) r (fun z => syrDens3 p v_min L (proj3Step L z) * fiberDipole L x i j z)
  have hF_eval : ∀ (s : Fin 3) (m : Fin (3 ^ L)),
      F (aff4InvIter (L + 1) (idx (s, m)).val u_i) =
        (1 - r ^ (2 * 3 ^ (L + 1)))⁻¹ * syrDens3 p v_min L x * r ^ (2 * m.val) *
          (ρ ^ s.val - ρ ^ ((s.val + d) % 3)) := fun s m => by
    set y := aff4InvIter (L + 1) (idx (s, m)).val u_i
    set t1 : Fin (3 ^ (L + 1)) := idx (s, m)
    set t2 : Fin (3 ^ (L + 1)) := idx (⟨(s.val + d) % 3, Nat.mod_lt _ (by decide)⟩, m)
    have ht1_hit : aff4Iter (L + 1) t1.val y = u_i := aff4InvIter_right (L + 1) t1.val u_i
    have ht2_hit : aff4Iter (L + 1) t2.val y = u_j := by
      have hmod : t2.val = (d * 3 ^ L + t1.val) % 3 ^ (L + 1) := by
        dsimp only [t1, t2, idx]
        have hdm : d * 3 ^ L + (s.val * 3 ^ L + m.val) =
            3 ^ (L + 1) * ((s.val + d) / 3) + (((s.val + d) % 3) * 3 ^ L + m.val) := by
          have hp : 3 ^ (L + 1) = 3 * 3 ^ L := pow_succ' 3 L
          calc d * 3 ^ L + (s.val * 3 ^ L + m.val)
              = (s.val + d) * 3 ^ L + m.val := by ring
            _ = (3 * ((s.val + d) / 3) + (s.val + d) % 3) * 3 ^ L + m.val := by rw [Nat.div_add_mod (s.val + d) 3]
            _ = 3 * 3 ^ L * ((s.val + d) / 3) + (((s.val + d) % 3) * 3 ^ L + m.val) := by ring
            _ = 3 ^ (L + 1) * ((s.val + d) / 3) + (((s.val + d) % 3) * 3 ^ L + m.val) := by rw [← hp]
        have hlt : ((s.val + d) % 3) * 3 ^ L + m.val < 3 ^ (L + 1) := by
          have h1 := Nat.mod_lt (s.val + d) (by decide : 0 < 3); have h2 := m.isLt; rw [pow_succ']; nlinarith
        rw [hdm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hmod, ← aff4Iter_mod_period, aff4Iter_add, ht1_hit, hu_shift]
    have ht1_ne_t2 : t1 ≠ t2 := fun h => by
      have hv := congrArg Fin.val h; dsimp only [t1, t2, idx] at hv
      have hs := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (a := 3) (n := L) (by decide))
        (by omega : s.val * 3 ^ L = ((s.val + d) % 3) * 3 ^ L)
      rcases hd_cases with hd1 | hd2 <;> omega
    have huniq : ∀ (t : Fin (3 ^ (L + 1))) (w : ZMod (3 ^ (L + 1))),
        aff4Iter (L + 1) t.val y = w → ∀ t' : Fin (3 ^ (L + 1)), aff4Iter (L + 1) t'.val y = w → t = t' := fun t w ht t' ht' => by
      have h1 := congrArg (fun z => (cycleIdx (L + 1) z).val) (ht.trans ht'.symm)
      rw [cycleIdx_aff4Iter_val, cycleIdx_aff4Iter_val] at h1
      have heq := Nat.ModEq.add_right_cancel' (cycleIdx (L + 1) y).val h1
      rw [Nat.ModEq, Nat.mod_eq_of_lt t.isLt, Nat.mod_eq_of_lt t'.isLt] at heq
      exact Fin.ext heq
    have hzero : ∀ t : Fin (3 ^ (L + 1)), t ≠ t1 → t ≠ t2 →
        r ^ (2 * t.val) * (syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) t.val y)) *
          fiberDipole L x i j (aff4Iter (L + 1) t.val y)) = 0 := fun t h1 h2 => by
      unfold fiberDipole
      have hn1 : aff4Iter (L + 1) t.val y ≠ u_i := fun h => h1 (huniq t u_i h t1 ht1_hit)
      have hn2 : aff4Iter (L + 1) t.val y ≠ u_j := fun h => h2 (huniq t u_j h t2 ht2_hit)
      simp [u_i, u_j] at hn1 hn2
      simp [hn1, hn2]
    dsimp only [F]; unfold res4
    have hpair : ∑ t ∈ ({t1, t2} : Finset (Fin (3 ^ (L + 1)))),
        r ^ (2 * t.val) * (syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) t.val y)) *
          fiberDipole L x i j (aff4Iter (L + 1) t.val y)) =
        ∑ t : Fin (3 ^ (L + 1)),
        r ^ (2 * t.val) * (syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) t.val y)) *
          fiberDipole L x i j (aff4Iter (L + 1) t.val y)) :=
      Finset.sum_subset (Finset.subset_univ _) (fun t _ ht => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
        exact hzero t ht.1 ht.2)
    rw [← hpair, Finset.sum_pair ht1_ne_t2, ht1_hit, ht2_hit]
    have hd1 : fiberDipole L x i j u_i = 1 := by unfold fiberDipole; simp [u_i]
    have hd2 : fiberDipole L x i j u_j = -1 := by
      unfold fiberDipole
      have hne : lift3 L x j ≠ lift3 L x i := fun h => hij (lift3_inj L x h).symm
      simp [u_j, hne]
    have hp1' : proj3Step L u_i = x := proj3Step_lift3 L x i
    have hp2' : proj3Step L u_j = x := proj3Step_lift3 L x j
    have hpow1 : r ^ (2 * t1.val) = r ^ (2 * m.val) * ρ ^ s.val := by
      dsimp only [t1, idx, ρ]
      rw [show 2 * (s.val * 3 ^ L + m.val) = 2 * m.val + (2 * 3 ^ L) * s.val by ring, pow_add, pow_mul r (2 * 3 ^ L) s.val]
    have hpow2 : r ^ (2 * t2.val) = r ^ (2 * m.val) * ρ ^ ((s.val + d) % 3) := by
      dsimp only [t2, idx, ρ]
      rw [show 2 * (((s.val + d) % 3) * 3 ^ L + m.val) = 2 * m.val + (2 * 3 ^ L) * ((s.val + d) % 3) by ring,
        pow_add, pow_mul r (2 * 3 ^ L) ((s.val + d) % 3)]
    rw [hd1, hd2, hp1', hp2', hpow1, hpow2]; ring
  have hsum_F : ∑ y : ZMod (3 ^ (L + 1)), |F y| =
      (1 - r ^ (2 * 3 ^ (L + 1)))⁻¹ * syrDens3 p v_min L x * ((1 - ρ) / (1 - r ^ 2)) * (2 * (1 - ρ ^ 2)) := by
    rw [← Fintype.sum_bijective (fun t : Fin (3 ^ (L + 1)) => aff4InvIter (L + 1) t.val u_i) hinv_bij _ _ (fun _ => rfl),
      ← Fintype.sum_bijective idx hidx_bij _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hden_pos : 0 < 1 - r ^ (2 * 3 ^ (L + 1)) :=
      one_sub_pow_pos (le_of_lt hr0) hr1 (by have := Nat.pow_pos (a := 3) (n := L + 1) (by decide); omega)
    have hinner : ∀ s : Fin 3,
        ∑ m : Fin (3 ^ L), |F (aff4InvIter (L + 1) (idx (s, m)).val u_i)| =
        (1 - r ^ (2 * 3 ^ (L + 1)))⁻¹ * syrDens3 p v_min L x * ((1 - ρ) / (1 - r ^ 2)) *
          |ρ ^ s.val - ρ ^ ((s.val + d) % 3)| := fun s => by
      have hterm : ∀ m : Fin (3 ^ L),
          |F (aff4InvIter (L + 1) (idx (s, m)).val u_i)| =
          ((1 - r ^ (2 * 3 ^ (L + 1)))⁻¹ * syrDens3 p v_min L x * |ρ ^ s.val - ρ ^ ((s.val + d) % 3)|) *
            (r ^ 2) ^ m.val := fun m => by
        rw [hF_eval s m, abs_mul, abs_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hden_pos), abs_of_pos hx, abs_of_pos (pow_pos hr0 _), pow_mul r 2 m.val]
        ring
      rw [Finset.sum_congr rfl (fun m _ => hterm m), ← Finset.mul_sum,
        Fin.sum_univ_eq_sum_range (fun k => (r ^ 2) ^ k) (3 ^ L)]
      have hgeom : ∑ k ∈ Finset.range (3 ^ L), (r ^ 2) ^ k = (1 - ρ) / (1 - r ^ 2) := by
        have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith
        have hg := mul_geom_sum (r ^ 2) (3 ^ L)
        have hp : (r ^ 2) ^ (3 ^ L) = ρ := by dsimp only [ρ]; rw [← pow_mul]
        rw [hp] at hg; rw [eq_div_iff h1r2]; linarith
      rw [hgeom]; ring
    rw [Finset.sum_congr rfl (fun s _ => hinner s), ← Finset.mul_sum, Fin.sum_univ_three]
    have hsum3 : |ρ ^ (0 : Fin 3).val - ρ ^ (((0 : Fin 3).val + d) % 3)| +
        |ρ ^ (1 : Fin 3).val - ρ ^ (((1 : Fin 3).val + d) % 3)| +
        |ρ ^ (2 : Fin 3).val - ρ ^ (((2 : Fin 3).val + d) % 3)| = 2 * (1 - ρ ^ 2) := by
      have h1m : 0 ≤ 1 - ρ := by linarith
      have h1m2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
      have hpm : 0 ≤ ρ - ρ ^ 2 := by nlinarith
      rcases hd_cases with hd1 | hd2
      · rw [hd1]; norm_num
        rw [abs_of_nonneg h1m, abs_of_nonneg hpm, abs_of_nonpos (by linarith : ρ ^ 2 - 1 ≤ 0)]; ring
      · rw [hd2]; norm_num
        rw [abs_of_nonneg h1m2, abs_of_nonpos (by linarith : ρ - 1 ≤ 0), abs_of_nonpos (by linarith : ρ ^ 2 - ρ ≤ 0)]; ring
    rw [hsum3]
  have hL1_M := applyML_normL1_eq_res4 hp0 hp1 v_min L (fiberDipole L x i j)
  have hL1_0 := (fiberDipole_props p v_min L x hij).2
  have hrat : normL1 p v_min (L + 1) (applyML p v_min L (fiberDipole L x i j)) /
      normL1 p v_min L (fiberDipole L x i j) = (1 - ρ ^ 2) / (1 + ρ + ρ ^ 2) := by
    rw [hL1_M, hL1_0]
    change (((1 - r ^ 2) / (3 ^ (L + 1) : ℝ)) * ∑ y : ZMod (3 ^ (L + 1)), |F y|) / _ = _
    rw [hsum_F, h1ρ3]
    have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith
    have h1ρ : 1 - ρ ≠ 0 := by linarith
    have h1pρ : 1 + ρ + ρ ^ 2 ≠ 0 := by positivity
    have h3ne : (3 ^ (L + 1) : ℝ) ≠ 0 := by positivity
    have hxne : syrDens3 p v_min L x ≠ 0 := ne_of_gt hx
    field_simp
  refine ⟨hrat, ?_⟩
  rw [hrat]
  have h1pρ_pos : 0 < 1 + ρ + ρ ^ 2 := by positivity
  have hsub : 1 - (1 - ρ ^ 2) / (1 + ρ + ρ ^ 2) = ρ * (1 + 2 * ρ) / (1 + ρ + ρ ^ 2) := by
    field_simp; ring
  rw [hsub, div_le_iff₀ h1pρ_pos]
  nlinarith

/-- Explicit algebraic witness `x0 ∈ ZMod (3^(L+1))` in Stratum 2 with `A^{3^L + r_minor}(x0) = 2 x0`. -/
private lemma exists_double_shift_base (v_min L : ℕ) (hL : 1 ≤ L) :
    let r_minor : ℕ := if (2 ^ v_min) % 3 = 1 then 2 else 1
    let t0 : ℕ := 3 ^ L + r_minor
    ∃ x0 : ZMod (3 ^ (L + 1)),
      x0.val % 3 = r_minor ∧
      x0.val % 3 ≠ 0 ∧
      (2 ^ v_min * x0.val) % 3 ≠ 1 ∧
      aff4Iter (L + 1) t0 x0 = 2 * x0 := by
  intro r_minor t0
  have hr_cases : r_minor = 1 ∨ r_minor = 2 := by dsimp only [r_minor]; split_ifs <;> simp
  set c : ℕ := (4 ^ t0 - 1) / 3
  have h3dvd : 3 ∣ 4 ^ t0 - 1 := by
    have h1 : 4 ^ t0 % 3 = 1 := by
      induction t0 with
      | zero => rfl
      | succ j ihj => rw [pow_succ, Nat.mul_mod, ihj]
    omega
  have h4eq : 4 ^ t0 = 1 + 3 * c := by
    have h1 : 1 ≤ 4 ^ t0 := Nat.one_le_pow t0 4 (by decide)
    omega
  -- Construct exact inverse of (4^t0 - 2) = 3 * c - 1 in ZMod (3^(L+1))
  let invA : ZMod (3 ^ (L + 1)) := - ∑ j ∈ Finset.range (L + 1), ((3 * c : ℕ) : ZMod (3 ^ (L + 1))) ^ j
  have hA_eq : (4 : ZMod (3 ^ (L + 1))) ^ t0 - 2 = ((3 * c : ℕ) : ZMod (3 ^ (L + 1))) - 1 := by
    have hc : ((4 ^ t0 : ℕ) : ZMod (3 ^ (L + 1))) = (4 : ZMod (3 ^ (L + 1))) ^ t0 := by push_cast; rfl
    rw [← hc, h4eq, Nat.cast_add, Nat.cast_one]; ring
  have hA_inv : ((4 : ZMod (3 ^ (L + 1))) ^ t0 - 2) * invA = 1 := by
    rw [hA_eq]; dsimp only [invA]
    set z : ZMod (3 ^ (L + 1)) := ((3 * c : ℕ) : ZMod (3 ^ (L + 1)))
    have hgeom : (z - 1) * (- ∑ j ∈ Finset.range (L + 1), z ^ j) = 1 - z ^ (L + 1) := by
      have := mul_geom_sum z (L + 1); linear_combination -this
    rw [hgeom]
    have hzpow : z ^ (L + 1) = 0 := by
      dsimp only [z]; rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
      have h3 : (3 : ZMod (3 ^ (L + 1))) ^ (L + 1) = 0 := by
        have hc : ((3 ^ (L + 1) : ℕ) : ZMod (3 ^ (L + 1))) = (3 : ZMod (3 ^ (L + 1))) ^ (L + 1) := by
          push_cast; rfl
        rw [← hc, ZMod.natCast_self]
      rw [h3, zero_mul]
    rw [hzpow, sub_zero]
  set x0 : ZMod (3 ^ (L + 1)) := invA * (-(c : ZMod (3 ^ (L + 1))))
  have hx0_eq : ((4 : ZMod (3 ^ (L + 1))) ^ t0 - 2) * x0 = -(c : ZMod (3 ^ (L + 1))) := by
    dsimp only [x0]; rw [← mul_assoc, hA_inv, one_mul]
  have haff : aff4Iter (L + 1) t0 x0 = 2 * x0 := by
    rw [aff4Iter_closed_form]; change (4 : ZMod (3 ^ (L + 1))) ^ t0 * x0 + (c : ZMod (3 ^ (L + 1))) = 2 * x0
    linear_combination hx0_eq
  have hmod3 : x0.val % 3 = r_minor := by
    have hπ := congrArg (proj3 1 (L + 1) (by omega)) hx0_eq
    have hc_mod : c % 3 = r_minor := by
      dsimp only [c]; rw [four_pow_sub_one_div_three_mod3]
      dsimp only [t0]
      have h3L : 3 ^ L % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 3 (by omega))
      rw [Nat.add_mod, h3L, zero_add, Nat.mod_mod]
      rcases hr_cases with h | h <;> rw [h]
    have h4_mod : (proj3 1 (L + 1) (by omega)) ((4 : ZMod (3 ^ (L + 1))) ^ t0 - 2) = 2 := by
      rw [map_sub, map_pow, map_ofNat, map_ofNat]
      have h41 : (4 : ZMod (3 ^ 1)) = 1 := by decide
      rw [h41, one_pow]; decide
    have hc_proj : (proj3 1 (L + 1) (by omega)) (-(c : ZMod (3 ^ (L + 1)))) = 2 * (r_minor : ZMod (3 ^ 1)) := by
      rw [map_neg, map_natCast]
      have hcm : (c : ZMod (3 ^ 1)) = ((c % 3 : ℕ) : ZMod (3 ^ 1)) := by
        have hdm := Nat.div_add_mod c 3
        conv_lhs => rw [← hdm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          show (3 : ZMod (3 ^ 1)) = 0 by decide, zero_mul, zero_add]
      rw [hcm, hc_mod]
      rcases hr_cases with h | h <;> rw [h] <;> decide
    rw [map_mul, h4_mod, hc_proj] at hπ
    have hπ_eq : proj3 1 (L + 1) (by omega) x0 = (r_minor : ZMod (3 ^ 1)) := by
      have h := congrArg (2 * ·) hπ
      have h22 : (2 : ZMod (3 ^ 1)) * 2 = 1 := by decide
      simpa [← mul_assoc, h22] using h
    have hv := congrArg ZMod.val hπ_eq
    have hval_proj : (proj3 1 (L + 1) (by omega) x0).val = x0.val % 3 := by
      unfold proj3
      conv_lhs => rw [← ZMod.natCast_zmod_val x0]
      rw [map_natCast, ZMod.val_natCast, pow_one]
    have hrm_lt : r_minor < 3 := by rcases hr_cases with h | h <;> omega
    rw [hval_proj, ZMod.val_natCast, pow_one, Nat.mod_eq_of_lt hrm_lt] at hv
    exact hv
  have hx0_ne0 : x0.val % 3 ≠ 0 := by rw [hmod3]; rcases hr_cases with h | h <;> omega
  have hx0_s2 : (2 ^ v_min * x0.val) % 3 ≠ 1 := by
    rw [Nat.mul_mod, hmod3]; dsimp only [r_minor]
    rcases two_pow_mod3 v_min with h | h <;> simp [h]
  exact ⟨x0, hmod3, hx0_ne0, hx0_s2, haff⟩

/-- **Barrier `#66` (`k = 1` Super-Exponential Collapse on `W_{L+1}^{dbl}`)**:
For EVERY `L ≥ 1`, `p ∈ (0, 1)`, `v_min`, there exists a paired doubling dipole `d ∈ W_{L+1}^{dbl}` with
`0 < ‖d‖_{L^1}` and `1 - ‖M_{L+1} d‖_{L^1} / ‖d‖_{L^1} ≤ 4 (1 - p)^{2 · 3^L}`! -/
private lemma barrier66_k1_dblDipole_superexp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (hL : 1 ≤ L) :
    ∃ (x0 : ZMod (3 ^ (L + 1))),
      x0.val % 3 ≠ 0 ∧ (2 ^ v_min * x0.val) % 3 ≠ 1 ∧
      InDoublingWaveletSpace v_min (L + 1) (dblDipole L x0 0 1) ∧
      0 < normL1 p v_min (L + 1) (dblDipole L x0 0 1) ∧
      1 - normL1 p v_min (L + 2) (applyML p v_min (L + 1) (dblDipole L x0 0 1)) /
          normL1 p v_min (L + 1) (dblDipole L x0 0 1) ≤ 4 * (1 - p) ^ (2 * 3 ^ L) := by
  set r := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  set r_minor : ℕ := if (2 ^ v_min) % 3 = 1 then 2 else 1
  set t0 : ℕ := 3 ^ L + r_minor
  have hr_cases : r_minor = 1 ∨ r_minor = 2 := by dsimp only [r_minor]; split_ifs <;> simp
  rcases exists_double_shift_base v_min L hL with ⟨x0, hmod3, hx0_ne0, hx0_s2, haff⟩
  have hdip := dblDipole_props hp0 hp1 v_min L x0 hx0_ne0 hx0_s2 (by decide : (0 : Fin 3) ≠ 1)
  refine ⟨x0, hx0_ne0, hx0_s2, hdip.1, hdip.2.2, ?_⟩
  set d := dblDipole L x0 0 1
  set u0 := lift3 (L + 1) x0 0
  set u1 := lift3 (L + 1) x0 1
  set v0 := (2 : ZMod (3 ^ (L + 2))) * u0
  set v1 := (2 : ZMod (3 ^ (L + 2))) * u1
  have hproj_u0 : proj3Step (L + 1) u0 = x0 := proj3Step_lift3 (L + 1) x0 0
  have hproj_u1 : proj3Step (L + 1) u1 = x0 := proj3Step_lift3 (L + 1) x0 1
  have hproj_v0 : proj3Step (L + 1) v0 = 2 * x0 := by dsimp only [v0]; rw [map_mul, map_ofNat, hproj_u0]
  have hproj_v1 : proj3Step (L + 1) v1 = 2 * x0 := by dsimp only [v1]; rw [map_mul, map_ofNat, hproj_u1]
  have hx_ne_2x : x0 ≠ 2 * x0 := fun h => by
    have hv := congrArg (fun z : ZMod (3 ^ (L + 1)) => z.val % 3) h
    rw [two_mul_val_mod3] at hv; omega
  have hdistinct_S : u0 ≠ u1 ∧ u0 ≠ v0 ∧ u0 ≠ v1 ∧ u1 ≠ v0 ∧ u1 ≠ v1 ∧ v0 ≠ v1 := by
    refine ⟨fun h => by exact absurd (lift3_inj (L + 1) x0 h) (by decide),
      fun h => hx_ne_2x (by have := congrArg (proj3Step (L + 1)) h; rw [hproj_u0, hproj_v0] at this; exact this),
      fun h => hx_ne_2x (by have := congrArg (proj3Step (L + 1)) h; rw [hproj_u0, hproj_v1] at this; exact this),
      fun h => hx_ne_2x (by have := congrArg (proj3Step (L + 1)) h; rw [hproj_u1, hproj_v0] at this; exact this),
      fun h => hx_ne_2x (by have := congrArg (proj3Step (L + 1)) h; rw [hproj_u1, hproj_v1] at this; exact this),
      fun h => by exact absurd (lift3_inj (L + 1) x0 (mul_two_injective (L + 2) h)) (by decide)⟩
  let S : Finset (ZMod (3 ^ (L + 2))) := {u0, u1, v0, v1}
  -- Crucial cyclic separation: for ANY w1, w2 ∈ S with w1 ≠ w2, aff4Iter (L+2) k w1 ≠ w2 for all 0 < k < 3^L!
  have hsep : ∀ w1 ∈ S, ∀ w2 ∈ S, ∀ k : ℕ, 0 < k → k < 3 ^ L → aff4Iter (L + 2) k w1 ≠ w2 := by
    have h3L_ge3 : 3 ≤ 3 ^ L := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hL; simpa using this
    have h3Lp1 : 3 ^ (L + 1) = 3 * 3 ^ L := pow_succ' 3 L
    have hno_self : ∀ (z : ZMod (3 ^ (L + 1))) (k : ℕ), 0 < k → k < 3 ^ (L + 1) → aff4Iter (L + 1) k z ≠ z := fun z k hk0 hkl h => by
      have hc := congrArg (fun q => (cycleIdx (L + 1) q).val) h
      rw [cycleIdx_aff4Iter_val] at hc
      have heq := Nat.ModEq.add_right_cancel' (cycleIdx (L + 1) z).val (by simpa [Nat.ModEq, Nat.mod_eq_of_lt (cycleIdx (L + 1) z).isLt] using hc : (k + (cycleIdx (L + 1) z).val) % 3 ^ (L + 1) = (0 + (cycleIdx (L + 1) z).val) % 3 ^ (L + 1))
      rw [Nat.ModEq, Nat.mod_eq_of_lt hkl, Nat.zero_mod] at heq; omega
    have hno_x_to_2x : ∀ k : ℕ, 0 < k → k < 3 ^ L → aff4Iter (L + 1) k x0 ≠ 2 * x0 := fun k hk0 hkl h => by
      have h2 : aff4Iter (L + 1) k x0 = aff4Iter (L + 1) t0 x0 := h.trans haff.symm
      have hc := congrArg (fun q => (cycleIdx (L + 1) q).val) h2
      rw [cycleIdx_aff4Iter_val, cycleIdx_aff4Iter_val] at hc
      have heq := Nat.ModEq.add_right_cancel' (cycleIdx (L + 1) x0).val hc
      have ht0_lt : t0 < 3 ^ (L + 1) := by dsimp only [t0]; rcases hr_cases with hr | hr <;> omega
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : k < 3 ^ (L + 1)), Nat.mod_eq_of_lt ht0_lt] at heq
      dsimp only [t0] at heq; rcases hr_cases with hr | hr <;> omega
    have hno_2x_to_x : ∀ k : ℕ, 0 < k → k < 3 ^ L → aff4Iter (L + 1) k (2 * x0) ≠ x0 := fun k hk0 hkl h => by
      rw [← haff, ← aff4Iter_add] at h
      have hsum_lt : k + t0 < 3 ^ (L + 1) := by dsimp only [t0]; rcases hr_cases with hr | hr <;> omega
      exact hno_self x0 (k + t0) (by omega) hsum_lt h
    intro w1 hw1 w2 hw2 k hk0 hkl hhit
    have hproj := congrArg (proj3Step (L + 1)) hhit
    rw [proj3Step_aff4Iter] at hproj
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
    rcases hw1 with rfl | rfl | rfl | rfl <;> rcases hw2 with rfl | rfl | rfl | rfl <;>
      simp only [hproj_u0, hproj_u1, hproj_v0, hproj_v1] at hproj
    all_goals first
      | exact hno_self x0 k hk0 (by omega) hproj
      | exact hno_self (2 * x0) k hk0 (by omega) hproj
      | exact hno_x_to_2x k hk0 hkl hproj
      | exact hno_2x_to_x k hk0 hkl hproj
  -- Map (w, m) ∈ S × Fin (3^L) ↦ aff4InvIter (L+2) m.val w is INJECTIVE!
  let Φ : {w // w ∈ S} × Fin (3 ^ L) → ZMod (3 ^ (L + 2)) := fun q => aff4InvIter (L + 2) q.2.val q.1.1
  have hΦ_inj : Function.Injective Φ := by
    intro a b hab
    dsimp only [Φ] at hab
    rcases lt_trichotomy a.2.val b.2.val with hlt | heq | hgt
    · have hhit : aff4Iter (L + 2) (b.2.val - a.2.val) a.1.1 = b.1.1 := by
        have h1 := congrArg (aff4Iter (L + 2) b.2.val) hab
        rw [aff4InvIter_right, show b.2.val = (b.2.val - a.2.val) + a.2.val by omega,
          aff4Iter_add, aff4InvIter_right] at h1; exact h1
      exact absurd hhit (hsep a.1.1 a.1.2 b.1.1 b.1.2 (b.2.val - a.2.val) (by omega) (by omega))
    · have hm : a.2 = b.2 := Fin.ext heq
      have hw : a.1.1 = b.1.1 := by
        have h1 := congrArg (aff4Iter (L + 2) a.2.val) hab
        rw [aff4InvIter_right, ← heq, aff4InvIter_right] at h1; exact h1
      exact Prod.ext (Subtype.ext hw) hm
    · have hhit : aff4Iter (L + 2) (a.2.val - b.2.val) b.1.1 = a.1.1 := by
        have h1 := congrArg (aff4Iter (L + 2) a.2.val) hab
        rw [aff4InvIter_right, show a.2.val = (a.2.val - b.2.val) + b.2.val by omega,
          aff4Iter_add, aff4InvIter_right] at h1; exact h1.symm
      exact absurd hhit (hsep b.1.1 b.1.2 a.1.1 a.1.2 (a.2.val - b.2.val) (by omega) (by omega))
  -- Lower bound |F (Φ (w, m))| for every w ∈ S and m : Fin (3^L)
  set F : ZMod (3 ^ (L + 2)) → ℝ :=
    res4 (L + 2) r (fun z => syrDens3 p v_min (L + 1) (proj3Step (L + 1) z) * d z)
  have hd_supp : ∀ z : ZMod (3 ^ (L + 2)), z ∉ S → d z = 0 := fun z hz => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    dsimp only [d]; unfold dblDipole
    simp [u0, u1, v0, v1] at hz
    simp [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]
  have hd_abs : ∀ w ∈ S, |d w| = 1 := fun w hw => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    dsimp only [d]; unfold dblDipole
    rcases hw with rfl | rfl | rfl | rfl
    · simp [u0]
    · simp [u0, u1, v0, hdistinct_S.1.symm, hdistinct_S.2.2.2.1]
    · simp [v0, u0]
    · simp [u0, u1, v0, v1, hdistinct_S.2.2.1.symm, hdistinct_S.2.2.2.2.2.symm]
  have hden_pos : 0 < 1 - r ^ (2 * 3 ^ (L + 2)) :=
    one_sub_pow_pos (le_of_lt hr0) hr1 (by have := Nat.pow_pos (a := 3) (n := L + 2) (by decide); omega)
  have hden_le1 : 1 - r ^ (2 * 3 ^ (L + 2)) ≤ 1 := by
    linarith [pow_nonneg (le_of_lt hr0) (2 * 3 ^ (L + 2))]
  have hinv_ge1 : 1 ≤ (1 - r ^ (2 * 3 ^ (L + 2)))⁻¹ := (one_le_inv₀ hden_pos).mpr hden_le1
  have hF_low : ∀ (w : {w // w ∈ S}) (m : Fin (3 ^ L)),
      r ^ (2 * m.val) * syrDens3 p v_min (L + 1) (proj3Step (L + 1) w.1) -
        r ^ (2 * (m.val + 3 ^ L)) * ∑ w' ∈ S.erase w.1, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w') ≤
      |F (Φ (w, m))| := fun w m => by
    set y := Φ (w, m)
    set tm : Fin (3 ^ (L + 2)) := ⟨m.val, lt_trans m.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩
    have htm_hit : aff4Iter (L + 2) tm.val y = w.1 := aff4InvIter_right (L + 2) m.val w.1
    -- Split res4 sum into t = tm and t ≠ tm
    have hsum_split : ∑ t : Fin (3 ^ (L + 2)),
        r ^ (2 * t.val) * (syrDens3 p v_min (L + 1) (proj3Step (L + 1) (aff4Iter (L + 2) t.val y)) *
          d (aff4Iter (L + 2) t.val y)) =
        r ^ (2 * m.val) * (syrDens3 p v_min (L + 1) (proj3Step (L + 1) w.1) * d w.1) +
        ∑ t ∈ Finset.univ.erase tm,
          r ^ (2 * t.val) * (syrDens3 p v_min (L + 1) (proj3Step (L + 1) (aff4Iter (L + 2) t.val y)) *
            d (aff4Iter (L + 2) t.val y)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tm), htm_hit]
    -- Bound the tail sum over t ≠ tm! Every t ≠ tm hitting S must have t.val ≥ m.val + 3^L!
    have htail_bd : |∑ t ∈ Finset.univ.erase tm,
        r ^ (2 * t.val) * (syrDens3 p v_min (L + 1) (proj3Step (L + 1) (aff4Iter (L + 2) t.val y)) *
          d (aff4Iter (L + 2) t.val y))| ≤
        r ^ (2 * (m.val + 3 ^ L)) * ∑ w' ∈ S.erase w.1, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w') := by
      have hterm_bd : ∀ t ∈ Finset.univ.erase tm,
          |r ^ (2 * t.val) * (syrDens3 p v_min (L + 1) (proj3Step (L + 1) (aff4Iter (L + 2) t.val y)) *
            d (aff4Iter (L + 2) t.val y))| ≤
          if aff4Iter (L + 2) t.val y ∈ S.erase w.1 then
            r ^ (2 * (m.val + 3 ^ L)) * syrDens3 p v_min (L + 1) (proj3Step (L + 1) (aff4Iter (L + 2) t.val y))
          else 0 := fun t ht => by
        rw [Finset.mem_erase] at ht
        set z := aff4Iter (L + 2) t.val y
        by_cases hzS : z ∈ S
        · have hzne : z ≠ w.1 := fun h => by
            have h1 := congrArg (fun q => (cycleIdx (L + 2) q).val) (h.trans htm_hit.symm)
            rw [cycleIdx_aff4Iter_val, cycleIdx_aff4Iter_val] at h1
            have heq := Nat.ModEq.add_right_cancel' (cycleIdx (L + 2) y).val h1
            rw [Nat.ModEq, Nat.mod_eq_of_lt t.isLt, Nat.mod_eq_of_lt tm.isLt] at heq
            exact ht.1 (Fin.ext heq)
          have hmem : z ∈ S.erase w.1 := Finset.mem_erase.mpr ⟨hzne, hzS⟩
          simp only [hmem, ↓reduceIte]
          -- Prove m.val + 3^L ≤ t.val!
          have ht_ge : m.val + 3 ^ L ≤ t.val := by
            by_contra hlt
            have ht_lt : t.val < m.val + 3 ^ L := lt_of_not_ge hlt
            have htm_val : tm.val = m.val := rfl
            have hmlt : m.val < 3 ^ L := m.isLt
            rcases lt_or_gt_of_ne (fun h => ht.1 (Fin.ext (h.trans htm_val.symm))) with hltm | hgtm
            · -- t.val < m.val: aff4Iter (m.val - t.val) z = w.1 with 0 < m.val - t.val < 3^L!
              have hhit : aff4Iter (L + 2) (m.val - t.val) z = w.1 := by
                dsimp only [z]; rw [← aff4Iter_add, show m.val - t.val + t.val = tm.val by omega]; exact htm_hit
              exact hsep z hzS w.1 w.2 (m.val - t.val) (by omega) (by omega) hhit
            · -- m.val < t.val < m.val + 3^L: aff4Iter (t.val - m.val) w.1 = z!
              have hhit : aff4Iter (L + 2) (t.val - m.val) w.1 = z := by
                rw [← htm_hit, ← aff4Iter_add, show t.val - m.val + tm.val = t.val by omega]
              exact hsep w.1 w.2 z hzS (t.val - m.val) (by omega) (by omega) hhit
          rw [abs_mul, abs_mul, abs_of_pos (pow_pos hr0 _), abs_of_nonneg (syrDens3_nonneg hp0 hp1 v_min (L + 1) _),
            hd_abs z hzS, mul_one]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) (by omega))
            (syrDens3_nonneg hp0 hp1 v_min (L + 1) _)
        · have hz0 : d z = 0 := hd_supp z hzS
          have hnmem : z ∉ S.erase w.1 := fun h => hzS (Finset.mem_of_mem_erase h)
          simp [hz0, hnmem]
      -- Each w' ∈ S.erase w.1 is hit by at most one t ∈ Finset.univ.erase tm
      have huniq_t : ∀ t1 ∈ Finset.univ.erase tm, ∀ t2 ∈ Finset.univ.erase tm,
          aff4Iter (L + 2) t1.val y = aff4Iter (L + 2) t2.val y → t1 = t2 := fun t1 _ t2 _ h => by
        have h1 := congrArg (fun q => (cycleIdx (L + 2) q).val) h
        rw [cycleIdx_aff4Iter_val, cycleIdx_aff4Iter_val] at h1
        have heq := Nat.ModEq.add_right_cancel' (cycleIdx (L + 2) y).val h1
        rw [Nat.ModEq, Nat.mod_eq_of_lt t1.isLt, Nat.mod_eq_of_lt t2.isLt] at heq
        exact Fin.ext heq
      calc |∑ t ∈ Finset.univ.erase tm, _|
          ≤ ∑ t ∈ Finset.univ.erase tm, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t ∈ Finset.univ.erase tm,
              if aff4Iter (L + 2) t.val y ∈ S.erase w.1 then
                r ^ (2 * (m.val + 3 ^ L)) * syrDens3 p v_min (L + 1) (proj3Step (L + 1) (aff4Iter (L + 2) t.val y))
              else 0 := Finset.sum_le_sum hterm_bd
        _ = ∑ t ∈ (Finset.univ.erase tm).filter (fun t => aff4Iter (L + 2) t.val y ∈ S.erase w.1),
              r ^ (2 * (m.val + 3 ^ L)) * syrDens3 p v_min (L + 1) (proj3Step (L + 1) (aff4Iter (L + 2) t.val y)) := by
            rw [Finset.sum_filter]
        _ = ∑ w' ∈ ((Finset.univ.erase tm).filter (fun t => aff4Iter (L + 2) t.val y ∈ S.erase w.1)).image
              (fun t => aff4Iter (L + 2) t.val y),
              r ^ (2 * (m.val + 3 ^ L)) * syrDens3 p v_min (L + 1) (proj3Step (L + 1) w') := by
            rw [Finset.sum_image (fun t1 h1 t2 h2 h => huniq_t t1 (Finset.mem_filter.mp h1).1 t2 (Finset.mem_filter.mp h2).1 h)]
        _ ≤ ∑ w' ∈ S.erase w.1, r ^ (2 * (m.val + 3 ^ L)) * syrDens3 p v_min (L + 1) (proj3Step (L + 1) w') := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w' _ _ =>
              mul_nonneg (pow_nonneg (le_of_lt hr0) _) (syrDens3_nonneg hp0 hp1 v_min (L + 1) _))
            intro w' hw'
            rcases Finset.mem_image.mp hw' with ⟨t, ht, rfl⟩
            exact (Finset.mem_filter.mp ht).2
        _ = r ^ (2 * (m.val + 3 ^ L)) * ∑ w' ∈ S.erase w.1, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w') := by
            rw [← Finset.mul_sum]
    dsimp only [F]; unfold res4
    rw [abs_mul, abs_of_pos (inv_pos.mpr hden_pos), hsum_split]
    have hmain : |r ^ (2 * m.val) * (syrDens3 p v_min (L + 1) (proj3Step (L + 1) w.1) * d w.1)| =
        r ^ (2 * m.val) * syrDens3 p v_min (L + 1) (proj3Step (L + 1) w.1) := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hr0 _), abs_of_nonneg (syrDens3_nonneg hp0 hp1 v_min (L + 1) _),
        hd_abs w.1 w.2, mul_one]
    have hrev : |r ^ (2 * m.val) * (syrDens3 p v_min (L + 1) (proj3Step (L + 1) w.1) * d w.1)| -
        |∑ t ∈ Finset.univ.erase tm,
          r ^ (2 * t.val) * (syrDens3 p v_min (L + 1) (proj3Step (L + 1) (aff4Iter (L + 2) t.val y)) *
            d (aff4Iter (L + 2) t.val y))| ≤
        |r ^ (2 * m.val) * (syrDens3 p v_min (L + 1) (proj3Step (L + 1) w.1) * d w.1) +
         ∑ t ∈ Finset.univ.erase tm,
          r ^ (2 * t.val) * (syrDens3 p v_min (L + 1) (proj3Step (L + 1) (aff4Iter (L + 2) t.val y)) *
            d (aff4Iter (L + 2) t.val y))| := by
      have := abs_sub_abs_le_abs_add (r ^ (2 * m.val) * (syrDens3 p v_min (L + 1) (proj3Step (L + 1) w.1) * d w.1))
        (∑ t ∈ Finset.univ.erase tm,
          r ^ (2 * t.val) * (syrDens3 p v_min (L + 1) (proj3Step (L + 1) (aff4Iter (L + 2) t.val y)) *
            d (aff4Iter (L + 2) t.val y)))
      linarith
    have hge_inner : r ^ (2 * m.val) * syrDens3 p v_min (L + 1) (proj3Step (L + 1) w.1) -
        r ^ (2 * (m.val + 3 ^ L)) * ∑ w' ∈ S.erase w.1, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w') ≤
        |r ^ (2 * m.val) * (syrDens3 p v_min (L + 1) (proj3Step (L + 1) w.1) * d w.1) +
         ∑ t ∈ Finset.univ.erase tm,
          r ^ (2 * t.val) * (syrDens3 p v_min (L + 1) (proj3Step (L + 1) (aff4Iter (L + 2) t.val y)) *
            d (aff4Iter (L + 2) t.val y))| := by linarith
    have hmul_ge : |r ^ (2 * m.val) * (syrDens3 p v_min (L + 1) (proj3Step (L + 1) w.1) * d w.1) +
         ∑ t ∈ Finset.univ.erase tm,
          r ^ (2 * t.val) * (syrDens3 p v_min (L + 1) (proj3Step (L + 1) (aff4Iter (L + 2) t.val y)) *
            d (aff4Iter (L + 2) t.val y))| ≤
        (1 - r ^ (2 * 3 ^ (L + 2)))⁻¹ *
          |r ^ (2 * m.val) * (syrDens3 p v_min (L + 1) (proj3Step (L + 1) w.1) * d w.1) +
           ∑ t ∈ Finset.univ.erase tm,
            r ^ (2 * t.val) * (syrDens3 p v_min (L + 1) (proj3Step (L + 1) (aff4Iter (L + 2) t.val y)) *
              d (aff4Iter (L + 2) t.val y))| := by
      have := mul_le_mul_of_nonneg_right hinv_ge1 (abs_nonneg (r ^ (2 * m.val) *
        (syrDens3 p v_min (L + 1) (proj3Step (L + 1) w.1) * d w.1) +
        ∑ t ∈ Finset.univ.erase tm, r ^ (2 * t.val) *
          (syrDens3 p v_min (L + 1) (proj3Step (L + 1) (aff4Iter (L + 2) t.val y)) * d (aff4Iter (L + 2) t.val y))))
      linarith
    linarith
  -- Sum |F| over the injective image of S × Fin (3^L)
  have hsum_F_low :
      ((1 - r ^ (2 * 3 ^ L)) / (1 - r ^ 2)) * (1 - 3 * r ^ (2 * 3 ^ L)) *
        (∑ w ∈ S, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w)) ≤
      ∑ y : ZMod (3 ^ (L + 2)), |F y| := by
    have hsub_le : ∑ q : {w // w ∈ S} × Fin (3 ^ L), |F (Φ q)| ≤ ∑ y : ZMod (3 ^ (L + 2)), |F y| := by
      rw [← Finset.sum_image (f := fun y => |F y|) (g := Φ) (fun a _ b _ h => hΦ_inj h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
    have hgeom : ∑ m : Fin (3 ^ L), r ^ (2 * m.val) = (1 - r ^ (2 * 3 ^ L)) / (1 - r ^ 2) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => r ^ (2 * k)) (3 ^ L)]
      have h1 : ∑ k ∈ Finset.range (3 ^ L), r ^ (2 * k) = ∑ k ∈ Finset.range (3 ^ L), (r ^ 2) ^ k :=
        Finset.sum_congr rfl (fun k _ => pow_mul r 2 k)
      rw [h1]
      have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith
      have hg := mul_geom_sum (r ^ 2) (3 ^ L)
      rw [← pow_mul] at hg; rw [eq_div_iff h1r2]; linarith
    have hsum_low : ∑ q : {w // w ∈ S} × Fin (3 ^ L),
        (r ^ (2 * q.2.val) * syrDens3 p v_min (L + 1) (proj3Step (L + 1) q.1.1) -
          r ^ (2 * (q.2.val + 3 ^ L)) * ∑ w' ∈ S.erase q.1.1, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w')) =
        ((1 - r ^ (2 * 3 ^ L)) / (1 - r ^ 2)) * (1 - 3 * r ^ (2 * 3 ^ L)) *
          (∑ w ∈ S, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w)) := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ w : {w // w ∈ S},
          ∑ m : Fin (3 ^ L),
            (r ^ (2 * m.val) * syrDens3 p v_min (L + 1) (proj3Step (L + 1) w.1) -
              r ^ (2 * (m.val + 3 ^ L)) * ∑ w' ∈ S.erase w.1, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w')) =
          ((1 - r ^ (2 * 3 ^ L)) / (1 - r ^ 2)) *
            (syrDens3 p v_min (L + 1) (proj3Step (L + 1) w.1) -
              r ^ (2 * 3 ^ L) * ∑ w' ∈ S.erase w.1, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w')) := fun w => by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hgeom]
        have hpull : ∑ m : Fin (3 ^ L),
            r ^ (2 * (m.val + 3 ^ L)) * ∑ w' ∈ S.erase w.1, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w') =
            (∑ m : Fin (3 ^ L), r ^ (2 * m.val)) *
              (r ^ (2 * 3 ^ L) * ∑ w' ∈ S.erase w.1, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w')) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun m _ => by
            rw [show 2 * (m.val + 3 ^ L) = 2 * m.val + 2 * 3 ^ L by ring, pow_add]; ring)
        rw [hpull, hgeom]; ring
      rw [Finset.sum_congr rfl (fun w _ => hinner w), ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      have hsub1 : ∑ w : {w // w ∈ S}, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w.1) =
          ∑ w ∈ S, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w) :=
        Finset.sum_coe_sort S (fun w => syrDens3 p v_min (L + 1) (proj3Step (L + 1) w))
      have hcardS : S.card = 4 := by
        dsimp only [S]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hdistinct_S.2.2.2.2.2]
        · simp [hdistinct_S.2.2.2.1, hdistinct_S.2.2.2.2.1]
        · simp [hdistinct_S.1, hdistinct_S.2.1, hdistinct_S.2.2.1]
      have hsub2 : ∑ w : {w // w ∈ S}, ∑ w' ∈ S.erase w.1, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w') =
          3 * ∑ w ∈ S, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w) := by
        rw [Finset.sum_coe_sort S (fun w => ∑ w' ∈ S.erase w, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w'))]
        have heq : ∀ w ∈ S, ∑ w' ∈ S.erase w, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w') =
            (∑ w' ∈ S, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w')) -
            syrDens3 p v_min (L + 1) (proj3Step (L + 1) w) := fun w hw => by
          have := Finset.add_sum_erase S (fun w' => syrDens3 p v_min (L + 1) (proj3Step (L + 1) w')) hw
          linarith
        rw [Finset.sum_congr rfl heq, Finset.sum_sub_distrib, Finset.sum_const, hcardS, nsmul_eq_mul]
        norm_num; ring
      rw [hsub1, hsub2]; ring
    calc ((1 - r ^ (2 * 3 ^ L)) / (1 - r ^ 2)) * (1 - 3 * r ^ (2 * 3 ^ L)) *
          (∑ w ∈ S, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w))
        = ∑ q : {w // w ∈ S} × Fin (3 ^ L), _ := hsum_low.symm
      _ ≤ ∑ q : {w // w ∈ S} × Fin (3 ^ L), |F (Φ q)| := Finset.sum_le_sum (fun q _ => hF_low q.1 q.2)
      _ ≤ ∑ y : ZMod (3 ^ (L + 2)), |F y| := hsub_le
  -- Connect ∑_{w ∈ S} h_{L+1}(π w) = 3^{L+2} * ‖d‖_{L^1}
  have hsum_S_eq : ∑ w ∈ S, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w) =
      (3 ^ (L + 2) : ℝ) * normL1 p v_min (L + 1) d := by
    rw [hdip.2.1]
    have h4 : ∑ w ∈ S, syrDens3 p v_min (L + 1) (proj3Step (L + 1) w) =
        2 * (syrDens3 p v_min (L + 1) x0 + syrDens3 p v_min (L + 1) (2 * x0)) := by
      dsimp only [S]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · rw [hproj_u0, hproj_u1, hproj_v0, hproj_v1]; ring
      · simp [hdistinct_S.2.2.2.2.2]
      · simp [hdistinct_S.2.2.2.1, hdistinct_S.2.2.2.2.1]
      · simp [hdistinct_S.1, hdistinct_S.2.1, hdistinct_S.2.2.1]
    rw [h4]
    have h3ne : (3 ^ (L + 2) : ℝ) ≠ 0 := by positivity
    field_simp
  have hL1_M := applyML_normL1_eq_res4 hp0 hp1 v_min (L + 1) d
  have hlow : (1 - 4 * r ^ (2 * 3 ^ L)) * normL1 p v_min (L + 1) d ≤
      normL1 p v_min (L + 2) (applyML p v_min (L + 1) d) := by
    rw [hL1_M]
    change _ ≤ ((1 - r ^ 2) / (3 ^ (L + 2) : ℝ)) * ∑ y : ZMod (3 ^ (L + 2)), |F y|
    have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
    have h1r2_ne : 1 - r ^ 2 ≠ 0 := ne_of_gt h1r2_pos
    have h3ne : (3 ^ (L + 2) : ℝ) ≠ 0 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum_F_low (div_nonneg (le_of_lt h1r2_pos) (by positivity) :
      0 ≤ (1 - r ^ 2) / (3 ^ (L + 2) : ℝ))
    rw [hsum_S_eq] at hmul
    have hsimp : (1 - r ^ 2) / (3 ^ (L + 2) : ℝ) *
        ((1 - r ^ (2 * 3 ^ L)) / (1 - r ^ 2) * (1 - 3 * r ^ (2 * 3 ^ L)) * ((3 ^ (L + 2) : ℝ) * normL1 p v_min (L + 1) d)) =
        (1 - r ^ (2 * 3 ^ L)) * (1 - 3 * r ^ (2 * 3 ^ L)) * normL1 p v_min (L + 1) d := by field_simp
    have hquad : 1 - 4 * r ^ (2 * 3 ^ L) ≤ (1 - r ^ (2 * 3 ^ L)) * (1 - 3 * r ^ (2 * 3 ^ L)) := by
      have : (1 - r ^ (2 * 3 ^ L)) * (1 - 3 * r ^ (2 * 3 ^ L)) - (1 - 4 * r ^ (2 * 3 ^ L)) =
          3 * (r ^ (2 * 3 ^ L)) ^ 2 := by ring
      nlinarith [sq_nonneg (r ^ (2 * 3 ^ L))]
    have h1 : (1 - 4 * r ^ (2 * 3 ^ L)) * normL1 p v_min (L + 1) d ≤
        (1 - r ^ (2 * 3 ^ L)) * (1 - 3 * r ^ (2 * 3 ^ L)) * normL1 p v_min (L + 1) d :=
      mul_le_mul_of_nonneg_right hquad (le_of_lt hdip.2.2)
    linarith
  have hd_pos : 0 < normL1 p v_min (L + 1) d := hdip.2.2
  have hdiv : 1 - 4 * r ^ (2 * 3 ^ L) ≤
      normL1 p v_min (L + 2) (applyML p v_min (L + 1) d) / normL1 p v_min (L + 1) d :=
    (le_div_iff₀ hd_pos).mpr hlow
  linarith

/-! ### Full Unconditional All-`k` (`∀ k ≥ 1`) `L^1` / Dobrushin Non-Contraction on `W_{L+1}^{dbl}` (Barrier `#66`) -/

/-- `T`-truncated `1`-step Doob-`h` operator keeping only `t.val < T`. -/
noncomputable def applyMLTrunc (T : ℕ) (p : ℝ) (v_min L : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ)
    (u : ZMod (3 ^ (L + 2))) : ℝ :=
  ∑ t : Fin (3 ^ (L + 1)),
    if t.val < T then mlWeight p v_min L u t * g (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u))
    else 0

/-- `T`-tail `1`-step Doob-`h` operator keeping only `T ≤ t.val`. -/
noncomputable def applyMLTail (T : ℕ) (p : ℝ) (v_min L : ℕ) (g : ZMod (3 ^ (L + 1)) → ℝ)
    (u : ZMod (3 ^ (L + 2))) : ℝ :=
  ∑ t : Fin (3 ^ (L + 1)),
    if T ≤ t.val then mlWeight p v_min L u t * g (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u))
    else 0

/-- Iterated `k`-step `T`-truncated operator `M_{< T}^{(k)}`. -/
noncomputable def applyMLTruncIter (T : ℕ) (p : ℝ) (v_min L : ℕ) :
    (k : ℕ) → (ZMod (3 ^ (L + 1)) → ℝ) → (ZMod (3 ^ (L + k + 1)) → ℝ)
  | 0, g => g
  | k + 1, g => applyMLTrunc T p v_min (L + k) (applyMLTruncIter T p v_min L k g)

private lemma applyML_eq_trunc_add_tail {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (T v_min L : ℕ)
    (g : ZMod (3 ^ (L + 1)) → ℝ) (u : ZMod (3 ^ (L + 2))) :
    applyML p v_min L g u = applyMLTrunc T p v_min L g u + applyMLTail T p v_min L g u := by
  rw [applyML_eq_weighted_sum hp0 hp1]; unfold applyMLTrunc applyMLTail
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun t _ => by by_cases h : t.val < T <;> simp [h, show ¬ (T ≤ t.val) ↔ t.val < T by omega])

private lemma applyMLTrunc_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (T v_min L : ℕ)
    {g : ZMod (3 ^ (L + 1)) → ℝ} (hg : ∀ y, 0 ≤ g y) (u : ZMod (3 ^ (L + 2))) :
    0 ≤ applyMLTrunc T p v_min L g u := by
  unfold applyMLTrunc
  exact Finset.sum_nonneg (fun t _ => by split_ifs; exact mul_nonneg (mlWeight_nonneg hp0 hp1 v_min L u t) (hg _); exact le_refl 0)

private lemma applyMLTail_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (T v_min L : ℕ)
    {g : ZMod (3 ^ (L + 1)) → ℝ} (hg : ∀ y, 0 ≤ g y) (u : ZMod (3 ^ (L + 2))) :
    0 ≤ applyMLTail T p v_min L g u := by
  unfold applyMLTail
  exact Finset.sum_nonneg (fun t _ => by split_ifs; exact mul_nonneg (mlWeight_nonneg hp0 hp1 v_min L u t) (hg _); exact le_refl 0)

private lemma applyMLTrunc_le_applyML {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (T v_min L : ℕ)
    {g : ZMod (3 ^ (L + 1)) → ℝ} (hg : ∀ y, 0 ≤ g y) (u : ZMod (3 ^ (L + 2))) :
    applyMLTrunc T p v_min L g u ≤ applyML p v_min L g u := by
  rw [applyML_eq_trunc_add_tail hp0 hp1 T]; linarith [applyMLTail_nonneg hp0 hp1 T v_min L hg u]

private lemma applyMLTrunc_mono {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (T v_min L : ℕ)
    {g1 g2 : ZMod (3 ^ (L + 1)) → ℝ} (h : ∀ y, g1 y ≤ g2 y) (u : ZMod (3 ^ (L + 2))) :
    applyMLTrunc T p v_min L g1 u ≤ applyMLTrunc T p v_min L g2 u := by
  unfold applyMLTrunc
  refine Finset.sum_le_sum (fun t _ => ?_)
  split_ifs
  · exact mul_le_mul_of_nonneg_left (h _) (mlWeight_nonneg hp0 hp1 v_min L u t)
  · exact le_refl 0

private lemma applyMLTrunc_sub {T : ℕ} (p : ℝ) (v_min L : ℕ)
    (g1 g2 : ZMod (3 ^ (L + 1)) → ℝ) (u : ZMod (3 ^ (L + 2))) :
    applyMLTrunc T p v_min L (fun y => g1 y - g2 y) u =
      applyMLTrunc T p v_min L g1 u - applyMLTrunc T p v_min L g2 u := by
  unfold applyMLTrunc; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun t _ => by split_ifs <;> ring)

private lemma applyMLTrunc_normL1_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (T v_min L : ℕ)
    {g : ZMod (3 ^ (L + 1)) → ℝ} (hg : ∀ y, 0 ≤ g y) :
    normL1 p v_min (L + 1) (applyMLTrunc T p v_min L g) ≤ normL1 p v_min L g := by
  have h1 : normL1 p v_min (L + 1) (applyMLTrunc T p v_min L g) ≤
      normL1 p v_min (L + 1) (applyML p v_min L g) := by
    unfold normL1
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ => ?_)) (by positivity)
    rw [abs_of_nonneg (applyMLTrunc_nonneg hp0 hp1 T v_min L hg u),
      abs_of_nonneg (applyML_nonneg hp0 hp1 v_min L hg u)]
    exact mul_le_mul_of_nonneg_left (applyMLTrunc_le_applyML hp0 hp1 T v_min L hg u)
      (syrDens3_nonneg hp0 hp1 v_min (L + 1) _)
  exact le_trans h1 (applyML_normL1_le hp0 hp1 v_min L g)

/-- **Exact `L^1` Tail Bound**: for EVERY `f ≥ 0` and EVERY `T : ℕ`,
`‖M_{≥ T} f‖_{L^1} ≤ (1 - p)^{2 T} ‖f‖_{L^1}`! -/
private lemma applyMLTail_normL1_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (T v_min L : ℕ)
    {f : ZMod (3 ^ (L + 1)) → ℝ} (hf : ∀ y, 0 ≤ f y) :
    normL1 p v_min (L + 1) (applyMLTail T p v_min L f) ≤ (1 - p) ^ (2 * T) * normL1 p v_min L f := by
  set r := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  set G : ZMod (3 ^ (L + 1)) → ℝ := fun y =>
    (1 - r ^ (2 * 3 ^ (L + 1)))⁻¹ * ∑ t : Fin (3 ^ (L + 1)),
      if T ≤ t.val then r ^ (2 * t.val) * (syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) t.val y)) *
        f (aff4Iter (L + 1) t.val y)) else 0
  have hsplit : ∀ u : ZMod (3 ^ (L + 2)),
      syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) * |applyMLTail T p v_min L f u| =
        (if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 = 1 then 3 * p * G (phi3 (L + 1) v_min u) else 0) +
        (if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1 then 3 * p * r * G (phi3 (L + 1) (v_min + 1) u) else 0) := fun u => by
    rw [abs_of_nonneg (applyMLTail_nonneg hp0 hp1 T v_min L hf u)]
    by_cases hu0 : u.val % 3 = 0
    · simp [applyMLTail, mlWeight, hu0]
    · have hπ0 : (proj3Step (L + 1) u).val % 3 ≠ 0 := by rw [proj3Step_mod3 (L + 1) (by omega)]; exact hu0
      have hπ_mod : (2 ^ v_min * (proj3Step (L + 1) u).val) % 3 = (2 ^ v_min * u.val) % 3 := by
        rw [Nat.mul_mod, proj3Step_mod3 (L + 1) (by omega), ← Nat.mul_mod]
      have hf0 : (u.val % 3 = 0) ↔ False := iff_false_intro hu0
      have hfπ : ((proj3Step (L + 1) u).val % 3 = 0) ↔ False := iff_false_intro hπ0
      have htail_eq : applyMLTail T p v_min L f u =
          G (phi3 (L + 1) (v0Mod3 v_min u.val) u) /
          res4 L r (syrDens3 p v_min L) (phi3 L (v0Mod3 v_min u.val) (proj3Step (L + 1) u)) := by
        unfold applyMLTail mlWeight; dsimp only [G]
        rw [← proj3Step_phi3 L (v0Mod3 v_min u.val) u (v0Mod3_cond v_min u.val hu0)]
        simp only [hf0, ↓reduceIte, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl (fun t _ => by split_ifs <;> (dsimp only [r]; ring))
      rw [htail_eq]
      have hres_ne : res4 L r (syrDens3 p v_min L) (phi3 L (v0Mod3 v_min u.val) (proj3Step (L + 1) u)) ≠ 0 :=
        ne_of_gt (res4_syrDens3_pos hp0 hp1 v_min L _)
      by_cases h1 : (2 ^ v_min * u.val) % 3 = 1
      · have ht1 : ((2 ^ v_min * u.val) % 3 = 1) ↔ True := iff_true_intro h1
        have ht1π : ((2 ^ v_min * (proj3Step (L + 1) u).val) % 3 = 1) ↔ True := iff_true_intro (by rw [hπ_mod]; exact h1)
        have hv0 : v0Mod3 v_min u.val = v_min := by unfold v0Mod3; simp only [ht1, ↓reduceIte]
        rw [hv0] at hres_ne ⊢
        have hd : syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) =
            3 * p * res4 L r (syrDens3 p v_min L) (phi3 L v_min (proj3Step (L + 1) u)) := by
          simp only [syrDens3, hfπ, ht1π, ↓reduceIte]; rfl
        have hc1 : (u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 = 1) ↔ True := iff_true_intro ⟨hu0, h1⟩
        have hc2 : (u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1) ↔ False := iff_false_intro (fun h => h.2 h1)
        simp only [hc1, hc2, ↓reduceIte, add_zero]; rw [hd]; field_simp
      · have hf1 : ((2 ^ v_min * u.val) % 3 = 1) ↔ False := iff_false_intro h1
        have hf1π : ((2 ^ v_min * (proj3Step (L + 1) u).val) % 3 = 1) ↔ False := iff_false_intro (by rw [hπ_mod]; exact h1)
        have hv0 : v0Mod3 v_min u.val = v_min + 1 := by unfold v0Mod3; simp only [hf1, ↓reduceIte]
        rw [hv0] at hres_ne ⊢
        have hd : syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) =
            3 * p * r * res4 L r (syrDens3 p v_min L) (phi3 L (v_min + 1) (proj3Step (L + 1) u)) := by
          simp only [syrDens3, hfπ, hf1π, ↓reduceIte]; rfl
        have hc1 : (u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 = 1) ↔ False := iff_false_intro (fun h => h1 h.2)
        have hc2 : (u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1) ↔ True := iff_true_intro ⟨hu0, h1⟩
        simp only [hc1, hc2, ↓reduceIte, zero_add]; rw [hd]; field_simp
  have hsumG : ∑ y : ZMod (3 ^ (L + 1)), G y =
      (1 - r ^ (2 * 3 ^ (L + 1)))⁻¹ *
        (∑ t : Fin (3 ^ (L + 1)), if T ≤ t.val then r ^ (2 * t.val) else 0) *
        (3 ^ (L + 1) : ℝ) * normL1 p v_min L f := by
    dsimp only [G]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ t : Fin (3 ^ (L + 1)),
        ∑ y : ZMod (3 ^ (L + 1)),
          (if T ≤ t.val then r ^ (2 * t.val) * (syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) t.val y)) *
            f (aff4Iter (L + 1) t.val y)) else 0) =
        (if T ≤ t.val then r ^ (2 * t.val) else 0) * ((3 ^ (L + 1) : ℝ) * normL1 p v_min L f) := fun t => by
      by_cases ht : T ≤ t.val
      · simp only [ht, ↓reduceIte, ← Finset.mul_sum]
        rw [Fintype.sum_bijective (aff4Iter (L + 1) t.val) (aff4Iter_bijective (L + 1) t.val)
          _ (fun z => syrDens3 p v_min L (proj3Step L z) * f z) (fun _ => rfl)]
        unfold normL1
        have h3ne : (3 ^ (L + 1) : ℝ) ≠ 0 := by positivity
        have habs : ∑ z : ZMod (3 ^ (L + 1)), syrDens3 p v_min L (proj3Step L z) * |f z| =
            ∑ z : ZMod (3 ^ (L + 1)), syrDens3 p v_min L (proj3Step L z) * f z :=
          Finset.sum_congr rfl (fun z _ => by rw [abs_of_nonneg (hf z)])
        rw [habs]; field_simp
      · simp [ht]
    rw [Finset.sum_congr rfl (fun t _ => hinner t), ← Finset.sum_mul]; ring
  have htail_ratio : (1 - r ^ 2) * (1 - r ^ (2 * 3 ^ (L + 1)))⁻¹ *
      (∑ t : Fin (3 ^ (L + 1)), if T ≤ t.val then r ^ (2 * t.val) else 0) ≤ r ^ (2 * T) := by
    have hden_pos : 0 < 1 - r ^ (2 * 3 ^ (L + 1)) :=
      one_sub_pow_pos (le_of_lt hr0) hr1 (by have := Nat.pow_pos (a := 3) (n := L + 1) (by decide); omega)
    by_cases hT : 3 ^ (L + 1) ≤ T
    · have h0 : ∑ t : Fin (3 ^ (L + 1)), (if T ≤ t.val then r ^ (2 * t.val) else 0) = 0 :=
        Finset.sum_eq_zero (fun t _ => by have := t.isLt; simp [show ¬ (T ≤ t.val) by omega])
      rw [h0, mul_zero]; positivity
    · have hTlt : T < 3 ^ (L + 1) := lt_of_not_ge hT
      have hgeom : (1 - r ^ 2) * ∑ t : Fin (3 ^ (L + 1)), (if T ≤ t.val then r ^ (2 * t.val) else 0) =
          r ^ (2 * T) - r ^ (2 * 3 ^ (L + 1)) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => if T ≤ k then r ^ (2 * k) else 0) (3 ^ (L + 1)),
          show Finset.range (3 ^ (L + 1)) = Finset.range (T + (3 ^ (L + 1) - T)) by congr 1; omega,
          Finset.sum_range_add]
        have h0 : ∑ k ∈ Finset.range T, (if T ≤ k then r ^ (2 * k) else 0) = 0 :=
          Finset.sum_eq_zero (fun k hk => by rw [Finset.mem_range] at hk; simp [show ¬ (T ≤ k) by omega])
        rw [h0, zero_add]
        have h1 : ∑ k ∈ Finset.range (3 ^ (L + 1) - T), (if T ≤ T + k then r ^ (2 * (T + k)) else 0) =
            r ^ (2 * T) * ∑ k ∈ Finset.range (3 ^ (L + 1) - T), (r ^ 2) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => by
            simp only [show (T ≤ T + k) ↔ True from iff_true_intro (by omega), ↓reduceIte,
              show 2 * (T + k) = 2 * T + 2 * k by ring, pow_add, pow_mul r 2 k])
        rw [h1]
        have hg := mul_geom_sum (r ^ 2) (3 ^ (L + 1) - T)
        have hmul : (1 - r ^ 2) * (r ^ (2 * T) * ∑ k ∈ Finset.range (3 ^ (L + 1) - T), (r ^ 2) ^ k) =
            r ^ (2 * T) * (1 - (r ^ 2) ^ (3 ^ (L + 1) - T)) := by
          have : (1 - r ^ 2) * ∑ k ∈ Finset.range (3 ^ (L + 1) - T), (r ^ 2) ^ k =
              1 - (r ^ 2) ^ (3 ^ (L + 1) - T) := by linarith
          calc _ = r ^ (2 * T) * ((1 - r ^ 2) * ∑ k ∈ Finset.range (3 ^ (L + 1) - T), (r ^ 2) ^ k) := by ring
            _ = r ^ (2 * T) * (1 - (r ^ 2) ^ (3 ^ (L + 1) - T)) := by rw [this]
        rw [hmul, mul_sub, mul_one, ← pow_mul, ← pow_add, show 2 * T + 2 * (3 ^ (L + 1) - T) = 2 * 3 ^ (L + 1) by omega]
      have hle : (1 - r ^ 2) * ∑ t : Fin (3 ^ (L + 1)), (if T ≤ t.val then r ^ (2 * t.val) else 0) ≤
          r ^ (2 * T) * (1 - r ^ (2 * 3 ^ (L + 1))) := by
        rw [hgeom]
        have hrT_le1 : r ^ (2 * T) ≤ 1 := pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1)
        nlinarith [pow_nonneg (le_of_lt hr0) (2 * 3 ^ (L + 1))]
      calc (1 - r ^ 2) * (1 - r ^ (2 * 3 ^ (L + 1)))⁻¹ *
            (∑ t : Fin (3 ^ (L + 1)), if T ≤ t.val then r ^ (2 * t.val) else 0)
          = ((1 - r ^ 2) * ∑ t : Fin (3 ^ (L + 1)), if T ≤ t.val then r ^ (2 * t.val) else 0) *
              (1 - r ^ (2 * 3 ^ (L + 1)))⁻¹ := by ring
        _ ≤ (r ^ (2 * T) * (1 - r ^ (2 * 3 ^ (L + 1)))) * (1 - r ^ (2 * 3 ^ (L + 1)))⁻¹ :=
              mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (le_of_lt hden_pos))
        _ = r ^ (2 * T) := by rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hden_pos), mul_one]
  unfold normL1
  rw [Finset.sum_congr rfl (fun u _ => hsplit u), Finset.sum_add_distrib,
    stratum_sum_eq (L + 1) v_min (fun y => 3 * p * G y),
    stratum2_sum_eq (L + 1) v_min (fun y => 3 * p * r * G y)]
  have hpull1 : ∑ y : ZMod (3 ^ (L + 1)), 3 * p * G y = 3 * p * ∑ y : ZMod (3 ^ (L + 1)), G y :=
    (Finset.mul_sum ..).symm
  have hpull2 : ∑ y : ZMod (3 ^ (L + 1)), 3 * p * r * G y = 3 * p * r * ∑ y : ZMod (3 ^ (L + 1)), G y :=
    (Finset.mul_sum ..).symm
  rw [hpull1, hpull2, ← add_mul, hsumG]
  have hpr : 3 * p + 3 * p * r = 3 * (1 - r ^ 2) := by dsimp only [r]; ring
  have h3p : (3 ^ (L + 2) : ℝ) = 3 * (3 ^ (L + 1) : ℝ) := by rw [pow_succ']
  have h3ne : (3 ^ (L + 1) : ℝ) ≠ 0 := by positivity
  have hsimp : 1 / (3 ^ (L + 2) : ℝ) *
      ((3 * p + 3 * p * r) * ((1 - r ^ (2 * 3 ^ (L + 1)))⁻¹ *
        (∑ t : Fin (3 ^ (L + 1)), if T ≤ t.val then r ^ (2 * t.val) else 0) *
        (3 ^ (L + 1) : ℝ) * normL1 p v_min L f)) =
      ((1 - r ^ 2) * (1 - r ^ (2 * 3 ^ (L + 1)))⁻¹ *
        (∑ t : Fin (3 ^ (L + 1)), if T ≤ t.val then r ^ (2 * t.val) else 0)) * normL1 p v_min L f := by
    rw [hpr, h3p]; field_simp
  rw [hsimp]
  exact mul_le_mul_of_nonneg_right htail_ratio (normL1_nonneg hp0 hp1 v_min L f)

private lemma applyMLIter_sub_trunc_normL1_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (T v_min L : ℕ) :
    ∀ (k : ℕ) {f : ZMod (3 ^ (L + 1)) → ℝ}, (∀ y, 0 ≤ f y) →
      (∀ u, 0 ≤ applyMLTruncIter T p v_min L k f u) ∧
      (∀ u, applyMLTruncIter T p v_min L k f u ≤ applyMLIter p v_min L k f u) ∧
      normL1 p v_min (L + k) (fun u => applyMLIter p v_min L k f u - applyMLTruncIter T p v_min L k f u) ≤
        (k : ℝ) * (1 - p) ^ (2 * T) * normL1 p v_min L f := by
  intro k
  induction k with
  | zero =>
    intro f hf
    refine ⟨hf, fun u => le_refl _, ?_⟩
    simp [applyMLIter, applyMLTruncIter, normL1]
  | succ m ih =>
    intro f hf
    rcases ih hf with ⟨hnn, hle, hdiff⟩
    have hnn' : ∀ u, 0 ≤ applyMLTruncIter T p v_min L (m + 1) f u := fun u =>
      applyMLTrunc_nonneg hp0 hp1 T v_min (L + m) hnn u
    have hle' : ∀ u, applyMLTruncIter T p v_min L (m + 1) f u ≤ applyMLIter p v_min L (m + 1) f u := fun u =>
      le_trans (applyMLTrunc_mono hp0 hp1 T v_min (L + m) hle u)
        (applyMLTrunc_le_applyML hp0 hp1 T v_min (L + m) (applyMLIter_nonneg hp0 hp1 v_min L m hf) u)
    refine ⟨hnn', hle', ?_⟩
    have hdecomp : (fun u => applyMLIter p v_min L (m + 1) f u - applyMLTruncIter T p v_min L (m + 1) f u) =
        fun u => applyMLTail T p v_min (L + m) (applyMLIter p v_min L m f) u +
          applyMLTrunc T p v_min (L + m) (fun y => applyMLIter p v_min L m f y - applyMLTruncIter T p v_min L m f y) u := by
      funext u
      change applyML p v_min (L + m) (applyMLIter p v_min L m f) u -
        applyMLTrunc T p v_min (L + m) (applyMLTruncIter T p v_min L m f) u = _
      rw [applyML_eq_trunc_add_tail hp0 hp1 T, applyMLTrunc_sub]; ring
    rw [hdecomp]
    have h1 := applyMLTail_normL1_le hp0 hp1 T v_min (L + m) (applyMLIter_nonneg hp0 hp1 v_min L m hf)
    have h1' : normL1 p v_min (L + m + 1) (applyMLTail T p v_min (L + m) (applyMLIter p v_min L m f)) ≤
        (1 - p) ^ (2 * T) * normL1 p v_min L f :=
      le_trans h1 (mul_le_mul_of_nonneg_left (applyMLIter_normL1_le hp0 hp1 v_min L m f) (pow_nonneg (by linarith) _))
    have h2 : normL1 p v_min (L + m + 1)
        (applyMLTrunc T p v_min (L + m) (fun y => applyMLIter p v_min L m f y - applyMLTruncIter T p v_min L m f y)) ≤
        (m : ℝ) * (1 - p) ^ (2 * T) * normL1 p v_min L f :=
      le_trans (applyMLTrunc_normL1_le hp0 hp1 T v_min (L + m) (fun y => sub_nonneg.mpr (hle y))) hdiff
    have hadd := normL1_add_le hp0 hp1 v_min (L + m + 1)
      (applyMLTail T p v_min (L + m) (applyMLIter p v_min L m f))
      (applyMLTrunc T p v_min (L + m) (fun y => applyMLIter p v_min L m f y - applyMLTruncIter T p v_min L m f y))
    change normL1 p v_min (L + m + 1) _ ≤ _
    push_cast; linarith

/-- Backward `k`-step truncated path sequence `(b_j, t_j) ∈ Bool × Fin T` (`b_j` encodes `v_min + b_j`). -/
abbrev PathSeq (k T : ℕ) := Fin k → Bool × Fin T

/-- Total `2`-exponent `S(a) = ∑ (v_min + b_j + 2 t_j)` along a backward `k`-step path `a`. -/
def pathExp (v_min : ℕ) : {k T : ℕ} → PathSeq k T → ℕ
  | 0, _, _ => 0
  | _ + 1, _, a =>
      pathExp v_min (fun i => a i.succ) + (v_min + (if (a 0).1 then 1 else 0) + 2 * (a 0).2.val)

/-- Exact integer carry `C(a)` satisfying `3^k y_k + C(a) ≡ 2^{S(a)} u (mod 3^{n + k + 1})`. -/
def pathCarry (v_min : ℕ) : {k T : ℕ} → PathSeq k T → ℕ
  | 0, _, _ => 0
  | _ + 1, _, a => 3 * pathCarry v_min (fun i => a i.succ) + 2 ^ (pathExp v_min (fun i => a i.succ))

private lemma pathExp_le (v_min : ℕ) : ∀ {k T : ℕ} (a : PathSeq k T),
    pathExp v_min a ≤ k * (v_min + 1 + 2 * T) := by
  intro k
  induction k with
  | zero => intro T a; simp [pathExp]
  | succ m ih =>
    intro T a
    simp only [pathExp]
    have htail := ih (fun i => a i.succ)
    have ht : (a 0).2.val < T := (a 0).2.isLt
    have hb : (if (a 0).1 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hmul : (m + 1) * (v_min + 1 + 2 * T) = m * (v_min + 1 + 2 * T) + (v_min + 1 + 2 * T) := by ring
    omega

private lemma pathCarry_le_pred (v_min : ℕ) : ∀ {k T : ℕ} (a : PathSeq k T),
    pathCarry v_min a ≤ (3 ^ k - 1) * 2 ^ (pathExp v_min a) := by
  intro k
  induction k with
  | zero => intro T a; simp [pathCarry]
  | succ m ih =>
    intro T a
    simp only [pathCarry, pathExp]
    have htail := ih (fun i => a i.succ)
    have h3m : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    have hstep : 3 * pathCarry v_min (fun i => a i.succ) + 2 ^ pathExp v_min (fun i => a i.succ) ≤
        (3 ^ (m + 1) - 1) * 2 ^ pathExp v_min (fun i => a i.succ) := by
      have h1 : 3 * ((3 ^ m - 1) * 2 ^ pathExp v_min (fun i => a i.succ)) + 2 ^ pathExp v_min (fun i => a i.succ) =
          (3 * 3 ^ m - 2) * 2 ^ pathExp v_min (fun i => a i.succ) := by
        zify [h3m, show 2 ≤ 3 * 3 ^ m by omega]; ring
      have h2 : 3 * 3 ^ m - 2 ≤ 3 ^ (m + 1) - 1 := by omega
      have h3 := Nat.mul_le_mul_right (2 ^ pathExp v_min (fun i => a i.succ)) h2
      linarith
    have hpow : 2 ^ pathExp v_min (fun i => a i.succ) ≤
        2 ^ (pathExp v_min (fun i => a i.succ) + (v_min + (if (a 0).1 then 1 else 0) + 2 * (a 0).2.val)) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    exact le_trans hstep (Nat.mul_le_mul_left _ hpow)

private lemma pathCarry_lt' (v_min : ℕ) {k T : ℕ} (a : PathSeq k T) :
    pathCarry v_min a < 3 ^ k * 2 ^ (pathExp v_min a) := by
  have hle := pathCarry_le_pred v_min a
  have h3k : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  have h2p : 1 ≤ 2 ^ pathExp v_min a := Nat.one_le_pow _ 2 (by decide)
  have hlt : (3 ^ k - 1) * 2 ^ pathExp v_min a < 3 ^ k * 2 ^ pathExp v_min a :=
    Nat.mul_lt_mul_of_pos_right (by omega) h2p
  omega

/-- **Exact Backward-Path Congruence Support Lemma**:
If `M_{< T}^{(k)} f u ≠ 0`, then `u` is linked to some `y ∈ supp(f)` by an exact `k`-step congruence
`3^k y.val + C(a) ≡ 2^{S(a)} u (mod 3^{n + k + 1})`! -/
private lemma applyMLTruncIter_support (T : ℕ) (p : ℝ) (v_min n : ℕ) :
    ∀ (k : ℕ) (f : ZMod (3 ^ (n + 1)) → ℝ) (u : ZMod (3 ^ (n + k + 1))),
      applyMLTruncIter T p v_min n k f u ≠ 0 →
      ∃ (a : PathSeq k T) (y : ZMod (3 ^ (n + 1))),
        f y ≠ 0 ∧
        ((3 ^ k * y.val + pathCarry v_min a : ℕ) : ZMod (3 ^ (n + k + 1))) =
          (2 : ZMod (3 ^ (n + k + 1))) ^ (pathExp v_min a) * u := by
  intro k
  induction k with
  | zero =>
    intro f u hne
    refine ⟨fun i => i.elim0, u, hne, ?_⟩
    simp [pathCarry, pathExp]
  | succ m ih =>
    intro f u hne
    change applyMLTrunc T p v_min (n + m) (applyMLTruncIter T p v_min n m f) u ≠ 0 at hne
    unfold applyMLTrunc at hne
    have hex : ∃ t : Fin (3 ^ (n + m + 1)),
        (if t.val < T then mlWeight p v_min (n + m) u t *
          applyMLTruncIter T p v_min n m f (aff4Iter (n + m + 1) t.val (phi3 (n + m + 1) (v0Mod3 v_min u.val) u))
        else 0) ≠ 0 := by
      by_contra hall
      have h0 : ∀ t : Fin (3 ^ (n + m + 1)),
          (if t.val < T then mlWeight p v_min (n + m) u t *
            applyMLTruncIter T p v_min n m f (aff4Iter (n + m + 1) t.val (phi3 (n + m + 1) (v0Mod3 v_min u.val) u))
          else 0) = 0 := fun t => by_contra (fun h => hall ⟨t, h⟩)
      exact hne (Finset.sum_eq_zero (fun t _ => h0 t))
    rcases hex with ⟨t, htne⟩
    have ht_lt : t.val < T := by
      by_contra h; exact htne (by simp [h])
    simp only [ht_lt, ↓reduceIte] at htne
    have hw_ne : mlWeight p v_min (n + m) u t ≠ 0 := left_ne_zero_of_mul htne
    have hf_ne : applyMLTruncIter T p v_min n m f (aff4Iter (n + m + 1) t.val (phi3 (n + m + 1) (v0Mod3 v_min u.val) u)) ≠ 0 :=
      right_ne_zero_of_mul htne
    have hu0 : u.val % 3 ≠ 0 := fun h0 => hw_ne (by simp [mlWeight, h0])
    set y1 : ZMod (3 ^ (n + m + 1)) := aff4Iter (n + m + 1) t.val (phi3 (n + m + 1) (v0Mod3 v_min u.val) u)
    rcases ih f y1 hf_ne with ⟨a', y, hfy, hcong⟩
    -- Head step congruence: 3 * y1.val + 1 ≡ 2^{v0 + 2*t} * u (mod 3^{n + m + 2})
    have hhead : qLift3 (n + m + 1) y1 =
        (2 : ZMod (3 ^ (n + m + 2))) ^ (v0Mod3 v_min u.val + 2 * t.val) * u := by
      dsimp only [y1]
      rw [qLift3_aff4Iter, qLift3_phi3 (n + m + 1) _ u (v0Mod3_cond v_min u.val hu0),
        pow_add (2 : ZMod (3 ^ (n + m + 2))), pow_mul (2 : ZMod (3 ^ (n + m + 2))) 2 t.val,
        show (2 : ZMod (3 ^ (n + m + 2))) ^ 2 = 4 by norm_num]; ring
    -- Lift hcong from ZMod (3^{n+m+1}) to ZMod (3^{n+m+2}) by multiplying by 3
    have hlift : ((3 * (3 ^ m * y.val + pathCarry v_min a') : ℕ) : ZMod (3 ^ (n + m + 2))) =
        (2 : ZMod (3 ^ (n + m + 2))) ^ (pathExp v_min a') * ((3 * y1.val : ℕ) : ZMod (3 ^ (n + m + 2))) := by
      -- Both sides are 3 * (lhs/rhs of hcong), which agree mod 3^{n+m+1}, hence 3 * diff ≡ 0 mod 3^{n+m+2}!
      have hcast_eq : ((3 ^ m * y.val + pathCarry v_min a' : ℕ) : ZMod (3 ^ (n + m + 1))) =
          ((2 ^ (pathExp v_min a') * y1.val : ℕ) : ZMod (3 ^ (n + m + 1))) := by
        rw [hcong]; simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]
      have hmod : (3 ^ m * y.val + pathCarry v_min a') % 3 ^ (n + m + 1) =
          (2 ^ (pathExp v_min a') * y1.val) % 3 ^ (n + m + 1) := by
        have hv := congrArg ZMod.val hcast_eq
        rw [ZMod.val_natCast, ZMod.val_natCast] at hv
        exact hv
      set A := 3 ^ m * y.val + pathCarry v_min a'
      set B := 2 ^ (pathExp v_min a') * y1.val
      have hdmA := Nat.div_add_mod A (3 ^ (n + m + 1))
      have hdmB := Nat.div_add_mod B (3 ^ (n + m + 1))
      have h3A : 3 * A = 3 ^ (n + m + 2) * (A / 3 ^ (n + m + 1)) + 3 * (A % 3 ^ (n + m + 1)) := by
        have hp : 3 ^ (n + m + 2) = 3 * 3 ^ (n + m + 1) := pow_succ' 3 (n + m + 1)
        calc 3 * A = 3 * (3 ^ (n + m + 1) * (A / 3 ^ (n + m + 1)) + A % 3 ^ (n + m + 1)) := by rw [hdmA]
          _ = 3 * 3 ^ (n + m + 1) * (A / 3 ^ (n + m + 1)) + 3 * (A % 3 ^ (n + m + 1)) := by ring
          _ = 3 ^ (n + m + 2) * (A / 3 ^ (n + m + 1)) + 3 * (A % 3 ^ (n + m + 1)) := by rw [← hp]
      have h3B : 3 * B = 3 ^ (n + m + 2) * (B / 3 ^ (n + m + 1)) + 3 * (B % 3 ^ (n + m + 1)) := by
        have hp : 3 ^ (n + m + 2) = 3 * 3 ^ (n + m + 1) := pow_succ' 3 (n + m + 1)
        calc 3 * B = 3 * (3 ^ (n + m + 1) * (B / 3 ^ (n + m + 1)) + B % 3 ^ (n + m + 1)) := by rw [hdmB]
          _ = 3 * 3 ^ (n + m + 1) * (B / 3 ^ (n + m + 1)) + 3 * (B % 3 ^ (n + m + 1)) := by ring
          _ = 3 ^ (n + m + 2) * (B / 3 ^ (n + m + 1)) + 3 * (B % 3 ^ (n + m + 1)) := by rw [← hp]
      have hz : ((3 ^ (n + m + 2) : ℕ) : ZMod (3 ^ (n + m + 2))) = 0 := ZMod.natCast_self (3 ^ (n + m + 2))
      have hAB : ((3 * A : ℕ) : ZMod (3 ^ (n + m + 2))) = ((3 * B : ℕ) : ZMod (3 ^ (n + m + 2))) := by
        simp only [h3A, h3B, hmod, Nat.cast_add, Nat.cast_mul, hz, zero_mul, zero_add]
      rw [hAB]; dsimp only [B]; push_cast; ring
    let b0 : Bool := decide ((2 ^ v_min * u.val) % 3 ≠ 1)
    have hv0_eq : v0Mod3 v_min u.val = v_min + (if b0 then 1 else 0) := by
      unfold v0Mod3; dsimp only [b0]
      by_cases h1 : (2 ^ v_min * u.val) % 3 = 1 <;> simp [h1]
    let a : PathSeq (m + 1) T := Fin.cons (b0, ⟨t.val, ht_lt⟩) a'
    refine ⟨a, y, hfy, ?_⟩
    have ha0 : a 0 = (b0, ⟨t.val, ht_lt⟩) := rfl
    have hasucc : (fun i : Fin m => a i.succ) = a' := by funext i; rfl
    have hE : pathExp v_min a = pathExp v_min a' + (v0Mod3 v_min u.val + 2 * t.val) := by
      simp only [pathExp, ha0, hasucc, hv0_eq]
    have hC : pathCarry v_min a = 3 * pathCarry v_min a' + 2 ^ pathExp v_min a' := by
      simp only [pathCarry, hasucc]
    have h3y1 : ((3 * y1.val : ℕ) : ZMod (3 ^ (n + m + 2))) =
        (2 : ZMod (3 ^ (n + m + 2))) ^ (v0Mod3 v_min u.val + 2 * t.val) * u - 1 := by
      have hq : qLift3 (n + m + 1) y1 = ((3 * y1.val : ℕ) : ZMod (3 ^ (n + m + 2))) + 1 := by
        unfold qLift3; push_cast; ring
      linear_combination -hq + hhead
    rw [hE, hC, show 3 ^ (m + 1) * y.val + (3 * pathCarry v_min a' + 2 ^ pathExp v_min a') =
        3 * (3 ^ m * y.val + pathCarry v_min a') + 2 ^ pathExp v_min a' by rw [pow_succ']; ring,
      Nat.cast_add, hlift, h3y1, Nat.cast_pow, Nat.cast_ofNat, pow_add (2 : ZMod (3 ^ (n + m + 2)))]
    ring

/-- **5-Line Counting Lemma**: for `M ≥ 1`, `d > 0`, `rhs : ZMod M`, at most `d` elements `x : ZMod M` satisfy `d * x = rhs`. -/
private lemma card_zmod_mul_eq_le {M : ℕ} [NeZero M] {d : ℕ} (hd : 0 < d) (rhs : ZMod M) :
    (Finset.univ.filter (fun x : ZMod M => (d : ZMod M) * x = rhs)).card ≤ d := by
  set A := Finset.univ.filter (fun x : ZMod M => (d : ZMod M) * x = rhs)
  by_cases hne : A.Nonempty
  · rcases hne with ⟨x0, hx0⟩
    have hx0_eq : (d : ZMod M) * x0 = rhs := (Finset.mem_filter.mp hx0).2
    let ψ : ZMod M → Fin d := fun x =>
      ⟨d * (x - x0).val / M, Nat.div_lt_of_lt_mul (by
        have hlt := (x - x0).val_lt
        rw [mul_comm M d]; exact Nat.mul_lt_mul_of_pos_left hlt hd)⟩
    have hψ_inj : Set.InjOn ψ A := by
      intro x1 hx1 x2 hx2 hψ
      have h1 : (d : ZMod M) * (x1 - x0) = 0 := by
        rw [mul_sub, (Finset.mem_filter.mp hx1).2, hx0_eq, sub_self]
      have h2 : (d : ZMod M) * (x2 - x0) = 0 := by
        rw [mul_sub, (Finset.mem_filter.mp hx2).2, hx0_eq, sub_self]
      have hm1 : (d * (x1 - x0).val) % M = 0 := by
        have hc : ((d * (x1 - x0).val : ℕ) : ZMod M) = 0 := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact h1
        have hv := congrArg ZMod.val hc
        rw [ZMod.val_natCast, ZMod.val_zero] at hv; exact hv
      have hm2 : (d * (x2 - x0).val) % M = 0 := by
        have hc : ((d * (x2 - x0).val : ℕ) : ZMod M) = 0 := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]; exact h2
        have hv := congrArg ZMod.val hc
        rw [ZMod.val_natCast, ZMod.val_zero] at hv; exact hv
      have hq : d * (x1 - x0).val / M = d * (x2 - x0).val / M := congrArg Fin.val hψ
      have hdm1 := Nat.div_add_mod (d * (x1 - x0).val) M
      have hdm2 := Nat.div_add_mod (d * (x2 - x0).val) M
      have hmul : d * (x1 - x0).val = d * (x2 - x0).val := by rw [← hdm1, ← hdm2, hm1, hm2, hq]
      have hv_eq : (x1 - x0).val = (x2 - x0).val := Nat.eq_of_mul_eq_mul_left hd hmul
      have hsub : x1 - x0 = x2 - x0 := ZMod.val_injective M hv_eq
      exact sub_left_inj.mp hsub
    calc A.card = (A.image ψ).card := (Finset.card_image_of_injOn hψ_inj).symm
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = d := Fintype.card_fin d
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

/-- **Existence of Truncated-Disjoint Paired Doubling Dipole for Arbitrary `k ≥ 1`, `T ≥ 1`**:
Whenever `L` is large enough relative to `(k, T, v_min)`, pigeonhole over the `3^L` Stratum-2 fibers produces
`x` such that `M_{< T}^{(k)} d_+` and `M_{< T}^{(k)} d_-` have 100% disjoint supports! -/
private lemma exists_disjoint_trunc_dblDipole (p : ℝ) (v_min k T L : ℕ) (_hT : 1 ≤ T)
    (hL_C : 2 ^ (2 * k * (v_min + 1 + 2 * T)) < 3 ^ (L + 1))
    (hL_cnt : 4 * (2 * T) ^ (2 * k) * 2 ^ (k * (v_min + 1 + 2 * T) + 1) < 3 ^ L) :
    ∃ x : ZMod (3 ^ (L + 1)),
      x.val % 3 ≠ 0 ∧ (2 ^ v_min * x.val) % 3 ≠ 1 ∧
      ∀ u : ZMod (3 ^ (L + 1 + k + 1)),
        applyMLTruncIter T p v_min (L + 1) k (fun y => max (dblDipole L x 0 1 y) 0) u = 0 ∨
        applyMLTruncIter T p v_min (L + 1) k (fun y => max (-(dblDipole L x 0 1 y)) 0) u = 0 := by
  let S2 : Finset (ZMod (3 ^ (L + 1))) :=
    Finset.univ.filter (fun x : ZMod (3 ^ (L + 1)) => x.val % 3 ≠ 0 ∧ (2 ^ v_min * x.val) % 3 ≠ 1)
  have hcard_S2 : S2.card = 3 ^ L := by
    have hsum := stratum2_sum_eq L v_min (fun _ : ZMod (3 ^ L) => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hsum
    have hfilt : ∑ u : ZMod (3 ^ (L + 1)), (if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1 then (1 : ℝ) else 0) =
        (S2.card : ℝ) := by
      rw [← Finset.sum_filter]; simp [S2]
    rw [hfilt] at hsum; exact_mod_cast hsum
  -- Define bad set of x ∈ S2 where a collision congruence holds for some (α+, α-, a, a')
  let P := PathSeq k T
  let Tuple := Bool × Bool × P × P
  let badOf : Tuple → Finset (ZMod (3 ^ (L + 1))) := fun τ =>
    let b1 := τ.1; let b2 := τ.2.1; let a := τ.2.2.1; let a' := τ.2.2.2
    let e1 := pathExp v_min a' + (if b1 then 1 else 0)
    let e2 := pathExp v_min a + (if b2 then 1 else 0)
    if e1 = e2 then ∅
    else if e2 < e1 then
      let D := 2 ^ e1 - 2 ^ e2
      Finset.univ.filter (fun x : ZMod (3 ^ (L + 1)) =>
        ((3 ^ k * D * x.val : ℕ) : ZMod (3 ^ (L + k + 1))) =
          ((2 ^ pathExp v_min a * pathCarry v_min a' : ℕ) : ZMod (3 ^ (L + k + 1))) -
          ((2 ^ pathExp v_min a' * pathCarry v_min a : ℕ) : ZMod (3 ^ (L + k + 1))))
    else
      let D := 2 ^ e2 - 2 ^ e1
      Finset.univ.filter (fun x : ZMod (3 ^ (L + 1)) =>
        ((3 ^ k * D * x.val : ℕ) : ZMod (3 ^ (L + k + 1))) =
          ((2 ^ pathExp v_min a' * pathCarry v_min a : ℕ) : ZMod (3 ^ (L + k + 1))) -
          ((2 ^ pathExp v_min a * pathCarry v_min a' : ℕ) : ZMod (3 ^ (L + k + 1))))
  -- Bound card (badOf τ) ≤ 2^{k*(v_min + 1 + 2*T) + 1} for EVERY τ : Tuple!
  have hbad_card : ∀ τ : Tuple, (badOf τ).card ≤ 2 ^ (k * (v_min + 1 + 2 * T) + 1) := fun τ => by
    dsimp only [badOf]
    set e1 := pathExp v_min τ.2.2.2 + (if τ.1 then 1 else 0)
    set e2 := pathExp v_min τ.2.2.1 + (if τ.2.1 then 1 else 0)
    have hdiv3k : ∀ (D : ℕ) (R : ZMod (3 ^ (L + k + 1))), 0 < D →
        (Finset.univ.filter (fun x : ZMod (3 ^ (L + 1)) =>
          ((3 ^ k * D * x.val : ℕ) : ZMod (3 ^ (L + k + 1))) = R)).card ≤ D := fun D R hD => by
      by_cases hne : (Finset.univ.filter (fun x : ZMod (3 ^ (L + 1)) =>
          ((3 ^ k * D * x.val : ℕ) : ZMod (3 ^ (L + k + 1))) = R)).Nonempty
      · rcases hne with ⟨x0, hx0⟩
        have hsub : Finset.univ.filter (fun x : ZMod (3 ^ (L + 1)) =>
              ((3 ^ k * D * x.val : ℕ) : ZMod (3 ^ (L + k + 1))) = R) ⊆
            Finset.univ.filter (fun x : ZMod (3 ^ (L + 1)) =>
              (D : ZMod (3 ^ (L + 1))) * x = (D : ZMod (3 ^ (L + 1))) * x0) := by
          intro x hx
          rw [Finset.mem_filter] at hx hx0 ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have heq : ((3 ^ k * (D * x.val) : ℕ) : ZMod (3 ^ (L + k + 1))) =
              ((3 ^ k * (D * x0.val) : ℕ) : ZMod (3 ^ (L + k + 1))) := by
            rw [← mul_assoc, ← mul_assoc, hx.2, hx0.2]
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast, ZMod.val_natCast] at hv
          have hpow : 3 ^ (L + k + 1) = 3 ^ k * 3 ^ (L + 1) := by rw [← pow_add]; congr 1; omega
          rw [hpow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hv
          have hmod : (D * x.val) % 3 ^ (L + 1) = (D * x0.val) % 3 ^ (L + 1) :=
            Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hv
          apply ZMod.val_injective
          have hc1 : (D : ZMod (3 ^ (L + 1))) * x = ((D * x.val : ℕ) : ZMod (3 ^ (L + 1))) := by
            rw [Nat.cast_mul, ZMod.natCast_zmod_val]
          have hc2 : (D : ZMod (3 ^ (L + 1))) * x0 = ((D * x0.val : ℕ) : ZMod (3 ^ (L + 1))) := by
            rw [Nat.cast_mul, ZMod.natCast_zmod_val]
          rw [hc1, hc2, ZMod.val_natCast, ZMod.val_natCast]; exact hmod
        exact le_trans (Finset.card_le_card hsub) (card_zmod_mul_eq_le hD _)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
    split_ifs with h1 h2
    · simp
    · have hDpos : 0 < 2 ^ e1 - 2 ^ e2 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) h2)
      have he1_le : e1 ≤ k * (v_min + 1 + 2 * T) + 1 := by
        have := pathExp_le v_min τ.2.2.2; dsimp only [e1]; split_ifs <;> omega
      have hDle : 2 ^ e1 - 2 ^ e2 ≤ 2 ^ (k * (v_min + 1 + 2 * T) + 1) :=
        le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) he1_le)
      exact le_trans (hdiv3k _ _ hDpos) hDle
    · have hlt : e1 < e2 := by omega
      have hDpos : 0 < 2 ^ e2 - 2 ^ e1 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) hlt)
      have he2_le : e2 ≤ k * (v_min + 1 + 2 * T) + 1 := by
        have := pathExp_le v_min τ.2.2.1; dsimp only [e2]; split_ifs <;> omega
      have hDle : 2 ^ e2 - 2 ^ e1 ≤ 2 ^ (k * (v_min + 1 + 2 * T) + 1) :=
        le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) he2_le)
      exact le_trans (hdiv3k _ _ hDpos) hDle
  let Bad : Finset (ZMod (3 ^ (L + 1))) := Finset.univ.biUnion badOf
  have hBad_card : Bad.card < S2.card := by
    have hcardT : Fintype.card Tuple = 4 * (2 * T) ^ (2 * k) := by
      simp only [Tuple, P, PathSeq, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [show (2 * T) ^ (2 * k) = (2 * T) ^ k * (2 * T) ^ k by rw [← pow_add]; congr 1; omega]; ring
    calc Bad.card
        ≤ ∑ τ : Tuple, (badOf τ).card := Finset.card_biUnion_le
      _ ≤ ∑ _τ : Tuple, 2 ^ (k * (v_min + 1 + 2 * T) + 1) := Finset.sum_le_sum (fun τ _ => hbad_card τ)
      _ = Fintype.card Tuple * 2 ^ (k * (v_min + 1 + 2 * T) + 1) := by simp
      _ = 4 * (2 * T) ^ (2 * k) * 2 ^ (k * (v_min + 1 + 2 * T) + 1) := by rw [hcardT]
      _ < S2.card := by rw [hcard_S2]; exact hL_cnt
  -- Pick x ∈ S2 \ Bad!
  have hnonempty : (S2 \ Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : S2 ⊆ Bad := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have := Finset.card_le_card hsub; omega
  rcases hnonempty with ⟨x, hx⟩
  rw [Finset.mem_sdiff, Finset.mem_filter] at hx
  rcases hx with ⟨⟨_, hx0, hx2⟩, hx_not_bad⟩
  refine ⟨x, hx0, hx2, fun u => ?_⟩
  by_contra hboth
  have hne1 : applyMLTruncIter T p v_min (L + 1) k (fun y => max (dblDipole L x 0 1 y) 0) u ≠ 0 :=
    fun h => hboth (Or.inl h)
  have hne2 : applyMLTruncIter T p v_min (L + 1) k (fun y => max (-(dblDipole L x 0 1 y)) 0) u ≠ 0 :=
    fun h => hboth (Or.inr h)
  rcases applyMLTruncIter_support T p v_min (L + 1) k _ u hne1 with ⟨a, yp, hyp_ne, hcong1⟩
  rcases applyMLTruncIter_support T p v_min (L + 1) k _ u hne2 with ⟨a', ym, hym_ne, hcong2⟩
  -- Identify yp ∈ {lift3 (L+1) x 0, 2 * lift3 (L+1) x 0} and ym ∈ {lift3 (L+1) x 1, 2 * lift3 (L+1) x 1}
  set u0 := lift3 (L + 1) x 0
  set u1 := lift3 (L + 1) x 1
  have hyp_cases : yp = u0 ∨ yp = 2 * u0 := by
    by_contra h
    have h1 : yp ≠ u0 := fun h0 => h (Or.inl h0)
    have h2 : yp ≠ 2 * u0 := fun h0 => h (Or.inr h0)
    have hd_le0 : dblDipole L x 0 1 yp ≤ 0 := by
      unfold dblDipole; simp only [u0] at h1 h2; simp only [iff_false_intro h1, iff_false_intro h2, or_self, ↓reduceIte]
      split_ifs <;> norm_num
    exact hyp_ne (max_eq_right hd_le0)
  have hym_cases : ym = u1 ∨ ym = 2 * u1 := by
    by_contra h
    have h1 : ym ≠ u1 := fun h0 => h (Or.inl h0)
    have h2 : ym ≠ 2 * u1 := fun h0 => h (Or.inr h0)
    have hd_ge0 : 0 ≤ dblDipole L x 0 1 ym := by
      unfold dblDipole; simp only [u1] at h1 h2
      simp only [iff_false_intro h1, iff_false_intro h2, or_self, ↓reduceIte]
      split_ifs <;> norm_num
    exact hym_ne (max_eq_right (by linarith))
  -- Eliminate u in ZMod (3^{L + 1 + k + 1}): 2^{S(a')} * (3^k * yp + C(a)) = 2^{S(a)} * (3^k * ym + C(a'))
  have helim : (2 : ZMod (3 ^ (L + 1 + k + 1))) ^ pathExp v_min a' *
        ((3 ^ k * yp.val + pathCarry v_min a : ℕ) : ZMod (3 ^ (L + 1 + k + 1))) =
      (2 : ZMod (3 ^ (L + 1 + k + 1))) ^ pathExp v_min a *
        ((3 ^ k * ym.val + pathCarry v_min a' : ℕ) : ZMod (3 ^ (L + 1 + k + 1))) := by
    rw [hcong1, hcong2]; ring
  have hcast_yp : ∃ b1 : Bool,
      ((3 ^ k * yp.val : ℕ) : ZMod (3 ^ (L + 1 + k + 1))) =
        (2 : ZMod (3 ^ (L + 1 + k + 1))) ^ (if b1 then 1 else 0) * ((3 ^ k * u0.val : ℕ) : ZMod (3 ^ (L + 1 + k + 1))) ∧
      ((3 ^ k * yp.val : ℕ) : ZMod (3 ^ (L + k + 1))) =
        (2 : ZMod (3 ^ (L + k + 1))) ^ (if b1 then 1 else 0) * ((3 ^ k * x.val : ℕ) : ZMod (3 ^ (L + k + 1))) := by
    have hu0_val : u0.val = x.val := by dsimp only [u0]; rw [lift3_val]; simp
    rcases hyp_cases with rfl | rfl
    · refine ⟨false, ?_, ?_⟩ <;> simp [hu0_val]
    · refine ⟨true, ?_, ?_⟩
      · have h2u : (2 * u0).val = (2 * u0.val) % 3 ^ (L + 2) := by
          have hc : (2 * u0 : ZMod (3 ^ (L + 2))) = ((2 * u0.val : ℕ) : ZMod (3 ^ (L + 2))) := by
            simp only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
          rw [hc, ZMod.val_natCast]
        rw [h2u]
        have hdm := Nat.div_add_mod (2 * u0.val) (3 ^ (L + 2))
        have hpow : 3 ^ (L + 1 + k + 1) = 3 ^ k * 3 ^ (L + 2) := by rw [← pow_add]; congr 1; omega
        have hnat : 3 ^ k * (2 * u0.val) = 3 ^ (L + 1 + k + 1) * ((2 * u0.val) / 3 ^ (L + 2)) + 3 ^ k * ((2 * u0.val) % 3 ^ (L + 2)) := by
          calc 3 ^ k * (2 * u0.val) = 3 ^ k * (3 ^ (L + 2) * ((2 * u0.val) / 3 ^ (L + 2)) + (2 * u0.val) % 3 ^ (L + 2)) := by rw [hdm]
            _ = 3 ^ k * 3 ^ (L + 2) * ((2 * u0.val) / 3 ^ (L + 2)) + 3 ^ k * ((2 * u0.val) % 3 ^ (L + 2)) := by ring
            _ = _ := by rw [← hpow]
        have hz : ((3 ^ (L + 1 + k + 1) : ℕ) : ZMod (3 ^ (L + 1 + k + 1))) = 0 := ZMod.natCast_self _
        have hc : ((3 ^ k * (2 * u0.val) : ℕ) : ZMod (3 ^ (L + 1 + k + 1))) =
            ((3 ^ k * ((2 * u0.val) % 3 ^ (L + 2)) : ℕ) : ZMod (3 ^ (L + 1 + k + 1))) := by
          rw [hnat, Nat.cast_add, Nat.cast_mul, hz, zero_mul, zero_add]
        rw [← hc]; simp; ring
      · have h2u : (2 * u0).val = (2 * u0.val) % 3 ^ (L + 2) := by
          have hc : (2 * u0 : ZMod (3 ^ (L + 2))) = ((2 * u0.val : ℕ) : ZMod (3 ^ (L + 2))) := by
            simp only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
          rw [hc, ZMod.val_natCast]
        rw [h2u, hu0_val]
        have hdm := Nat.div_add_mod (2 * x.val) (3 ^ (L + 2))
        have hpow : 3 ^ (L + k + 1) * 3 = 3 ^ k * 3 ^ (L + 2) := by rw [← pow_succ, ← pow_add]; congr 1; omega
        have hnat : 3 ^ k * (2 * x.val) = 3 ^ (L + k + 1) * (3 * ((2 * x.val) / 3 ^ (L + 2))) + 3 ^ k * ((2 * x.val) % 3 ^ (L + 2)) := by
          calc 3 ^ k * (2 * x.val) = 3 ^ k * (3 ^ (L + 2) * ((2 * x.val) / 3 ^ (L + 2)) + (2 * x.val) % 3 ^ (L + 2)) := by rw [hdm]
            _ = (3 ^ k * 3 ^ (L + 2)) * ((2 * x.val) / 3 ^ (L + 2)) + 3 ^ k * ((2 * x.val) % 3 ^ (L + 2)) := by ring
            _ = _ := by rw [← hpow]; ring
        have hz : ((3 ^ (L + k + 1) : ℕ) : ZMod (3 ^ (L + k + 1))) = 0 := ZMod.natCast_self _
        have hc : ((3 ^ k * (2 * x.val) : ℕ) : ZMod (3 ^ (L + k + 1))) =
            ((3 ^ k * ((2 * x.val) % 3 ^ (L + 2)) : ℕ) : ZMod (3 ^ (L + k + 1))) := by
          rw [hnat, Nat.cast_add, Nat.cast_mul, hz, zero_mul, zero_add]
        rw [← hc]; simp; ring
  have hcast_ym : ∃ b2 : Bool,
      ((3 ^ k * ym.val : ℕ) : ZMod (3 ^ (L + 1 + k + 1))) =
        (2 : ZMod (3 ^ (L + 1 + k + 1))) ^ (if b2 then 1 else 0) * ((3 ^ k * u1.val : ℕ) : ZMod (3 ^ (L + 1 + k + 1))) ∧
      ((3 ^ k * ym.val : ℕ) : ZMod (3 ^ (L + k + 1))) =
        (2 : ZMod (3 ^ (L + k + 1))) ^ (if b2 then 1 else 0) * ((3 ^ k * x.val : ℕ) : ZMod (3 ^ (L + k + 1))) := by
    have hu1_val : u1.val = x.val + 3 ^ (L + 1) := by dsimp only [u1]; rw [lift3_val]; simp
    have hu1_mod : ((3 ^ k * u1.val : ℕ) : ZMod (3 ^ (L + k + 1))) = ((3 ^ k * x.val : ℕ) : ZMod (3 ^ (L + k + 1))) := by
      rw [hu1_val, mul_add, show 3 ^ k * 3 ^ (L + 1) = 3 ^ (L + k + 1) by rw [← pow_add]; congr 1; omega,
        Nat.cast_add, ZMod.natCast_self, add_zero]
    rcases hym_cases with rfl | rfl
    · refine ⟨false, by simp, by simp [hu1_mod]⟩
    · refine ⟨true, ?_, ?_⟩
      · have h2u : (2 * u1).val = (2 * u1.val) % 3 ^ (L + 2) := by
          have hc : (2 * u1 : ZMod (3 ^ (L + 2))) = ((2 * u1.val : ℕ) : ZMod (3 ^ (L + 2))) := by
            simp only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
          rw [hc, ZMod.val_natCast]
        rw [h2u]
        have hdm := Nat.div_add_mod (2 * u1.val) (3 ^ (L + 2))
        have hpow : 3 ^ (L + 1 + k + 1) = 3 ^ k * 3 ^ (L + 2) := by rw [← pow_add]; congr 1; omega
        have hnat : 3 ^ k * (2 * u1.val) = 3 ^ (L + 1 + k + 1) * ((2 * u1.val) / 3 ^ (L + 2)) + 3 ^ k * ((2 * u1.val) % 3 ^ (L + 2)) := by
          calc 3 ^ k * (2 * u1.val) = 3 ^ k * (3 ^ (L + 2) * ((2 * u1.val) / 3 ^ (L + 2)) + (2 * u1.val) % 3 ^ (L + 2)) := by rw [hdm]
            _ = 3 ^ k * 3 ^ (L + 2) * ((2 * u1.val) / 3 ^ (L + 2)) + 3 ^ k * ((2 * u1.val) % 3 ^ (L + 2)) := by ring
            _ = _ := by rw [← hpow]
        have hz : ((3 ^ (L + 1 + k + 1) : ℕ) : ZMod (3 ^ (L + 1 + k + 1))) = 0 := ZMod.natCast_self _
        have hc : ((3 ^ k * (2 * u1.val) : ℕ) : ZMod (3 ^ (L + 1 + k + 1))) =
            ((3 ^ k * ((2 * u1.val) % 3 ^ (L + 2)) : ℕ) : ZMod (3 ^ (L + 1 + k + 1))) := by
          rw [hnat, Nat.cast_add, Nat.cast_mul, hz, zero_mul, zero_add]
        rw [← hc]; simp; ring
      · have h2u : (2 * u1).val = (2 * u1.val) % 3 ^ (L + 2) := by
          have hc : (2 * u1 : ZMod (3 ^ (L + 2))) = ((2 * u1.val : ℕ) : ZMod (3 ^ (L + 2))) := by
            simp only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
          rw [hc, ZMod.val_natCast]
        rw [h2u]
        have hdm := Nat.div_add_mod (2 * u1.val) (3 ^ (L + 2))
        have hpow : 3 ^ (L + k + 1) * 3 = 3 ^ k * 3 ^ (L + 2) := by rw [← pow_succ, ← pow_add]; congr 1; omega
        have hnat : 3 ^ k * (2 * u1.val) = 3 ^ (L + k + 1) * (3 * ((2 * u1.val) / 3 ^ (L + 2))) + 3 ^ k * ((2 * u1.val) % 3 ^ (L + 2)) := by
          calc 3 ^ k * (2 * u1.val) = 3 ^ k * (3 ^ (L + 2) * ((2 * u1.val) / 3 ^ (L + 2)) + (2 * u1.val) % 3 ^ (L + 2)) := by rw [hdm]
            _ = (3 ^ k * 3 ^ (L + 2)) * ((2 * u1.val) / 3 ^ (L + 2)) + 3 ^ k * ((2 * u1.val) % 3 ^ (L + 2)) := by ring
            _ = _ := by rw [← hpow]; ring
        have hz : ((3 ^ (L + k + 1) : ℕ) : ZMod (3 ^ (L + k + 1))) = 0 := ZMod.natCast_self _
        have hc : ((3 ^ k * (2 * u1.val) : ℕ) : ZMod (3 ^ (L + k + 1))) =
            ((3 ^ k * ((2 * u1.val) % 3 ^ (L + 2)) : ℕ) : ZMod (3 ^ (L + k + 1))) := by
          rw [hnat, Nat.cast_add, Nat.cast_mul, hz, zero_mul, zero_add]
        rw [← hc, show 3 ^ k * (2 * u1.val) = 2 * (3 ^ k * u1.val) by ring, Nat.cast_mul, hu1_mod]; simp
  rcases hcast_yp with ⟨b1, hyp_hi, hyp_lo⟩
  rcases hcast_ym with ⟨b2, hym_hi, hym_lo⟩
  -- Reduce helim modulo 3^{L + k + 1} via proj3
  have helim_lo := congrArg (proj3 (L + k + 1) (L + 1 + k + 1) (by omega)) helim
  simp only [map_mul, map_add, map_pow, map_ofNat, map_natCast, Nat.cast_add] at helim_lo
  rw [hyp_lo, hym_lo] at helim_lo
  set e1 := pathExp v_min a' + (if b1 then 1 else 0)
  set e2 := pathExp v_min a + (if b2 then 1 else 0)
  by_cases heq : e1 = e2
  · -- Case e1 = e2: forces 2^{S(a')} * C(a) = 2^{S(a)} * C(a') in ℕ, hence 3^k u0 ≡ 3^k u1 (mod 3^{L+1+k+1}), contradiction!
    have hcarry_mod : ((2 ^ pathExp v_min a' * pathCarry v_min a : ℕ) : ZMod (3 ^ (L + k + 1))) =
        ((2 ^ pathExp v_min a * pathCarry v_min a' : ℕ) : ZMod (3 ^ (L + k + 1))) := by
      have h1 : (2 : ZMod (3 ^ (L + k + 1))) ^ pathExp v_min a' *
          ((2 : ZMod (3 ^ (L + k + 1))) ^ (if b1 then 1 else 0) * ((3 ^ k * x.val : ℕ) : ZMod (3 ^ (L + k + 1)))) =
          (2 : ZMod (3 ^ (L + k + 1))) ^ e1 * ((3 ^ k * x.val : ℕ) : ZMod (3 ^ (L + k + 1))) := by
        dsimp only [e1]; rw [← mul_assoc, ← pow_add]
      have h2 : (2 : ZMod (3 ^ (L + k + 1))) ^ pathExp v_min a *
          ((2 : ZMod (3 ^ (L + k + 1))) ^ (if b2 then 1 else 0) * ((3 ^ k * x.val : ℕ) : ZMod (3 ^ (L + k + 1)))) =
          (2 : ZMod (3 ^ (L + k + 1))) ^ e2 * ((3 ^ k * x.val : ℕ) : ZMod (3 ^ (L + k + 1))) := by
        dsimp only [e2]; rw [← mul_assoc, ← pow_add]
      rw [mul_add, mul_add, h1, h2, heq] at helim_lo
      have hsub := add_left_cancel helim_lo
      simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hsub
    have hlt1 : 2 ^ pathExp v_min a' * pathCarry v_min a < 3 ^ (L + k + 1) := by
      have hc := pathCarry_lt' v_min a
      have hs1 := pathExp_le v_min a; have hs2 := pathExp_le v_min a'
      have hlin : 2 * k * (v_min + 1 + 2 * T) = k * (v_min + 1 + 2 * T) + k * (v_min + 1 + 2 * T) := by ring
      have hpow_le : 2 ^ (pathExp v_min a' + pathExp v_min a) ≤ 2 ^ (2 * k * (v_min + 1 + 2 * T)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      calc 2 ^ pathExp v_min a' * pathCarry v_min a
          < 2 ^ pathExp v_min a' * (3 ^ k * 2 ^ pathExp v_min a) := Nat.mul_lt_mul_of_pos_left hc (Nat.pow_pos (by decide))
        _ = 3 ^ k * 2 ^ (pathExp v_min a' + pathExp v_min a) := by rw [pow_add]; ring
        _ ≤ 3 ^ k * 2 ^ (2 * k * (v_min + 1 + 2 * T)) := Nat.mul_le_mul_left _ hpow_le
        _ < 3 ^ k * 3 ^ (L + 1) := Nat.mul_lt_mul_of_pos_left hL_C (Nat.pow_pos (by decide))
        _ = 3 ^ (L + k + 1) := by rw [← pow_add]; congr 1; omega
    have hlt2 : 2 ^ pathExp v_min a * pathCarry v_min a' < 3 ^ (L + k + 1) := by
      have hc := pathCarry_lt' v_min a'
      have hs1 := pathExp_le v_min a; have hs2 := pathExp_le v_min a'
      have hlin : 2 * k * (v_min + 1 + 2 * T) = k * (v_min + 1 + 2 * T) + k * (v_min + 1 + 2 * T) := by ring
      have hpow_le : 2 ^ (pathExp v_min a + pathExp v_min a') ≤ 2 ^ (2 * k * (v_min + 1 + 2 * T)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      calc 2 ^ pathExp v_min a * pathCarry v_min a'
          < 2 ^ pathExp v_min a * (3 ^ k * 2 ^ pathExp v_min a') := Nat.mul_lt_mul_of_pos_left hc (Nat.pow_pos (by decide))
        _ = 3 ^ k * 2 ^ (pathExp v_min a + pathExp v_min a') := by rw [pow_add]; ring
        _ ≤ 3 ^ k * 2 ^ (2 * k * (v_min + 1 + 2 * T)) := Nat.mul_le_mul_left _ hpow_le
        _ < 3 ^ k * 3 ^ (L + 1) := Nat.mul_lt_mul_of_pos_left hL_C (Nat.pow_pos (by decide))
        _ = 3 ^ (L + k + 1) := by rw [← pow_add]; congr 1; omega
    have hcarry_eq : 2 ^ pathExp v_min a' * pathCarry v_min a = 2 ^ pathExp v_min a * pathCarry v_min a' := by
      have hv := congrArg ZMod.val hcarry_mod
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv; exact hv
    -- Plug hcarry_eq back into helim (mod 3^{L+1+k+1})!
    rw [Nat.cast_add, Nat.cast_add, hyp_hi, hym_hi, mul_add, mul_add] at helim
    have hc_hi : (2 : ZMod (3 ^ (L + 1 + k + 1))) ^ pathExp v_min a' * (pathCarry v_min a : ZMod (3 ^ (L + 1 + k + 1))) =
        (2 : ZMod (3 ^ (L + 1 + k + 1))) ^ pathExp v_min a * (pathCarry v_min a' : ZMod (3 ^ (L + 1 + k + 1))) := by
      have := congrArg (fun n : ℕ => (n : ZMod (3 ^ (L + 1 + k + 1)))) hcarry_eq
      simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
    rw [hc_hi] at helim
    have hcancel := add_right_cancel helim
    have h1 : (2 : ZMod (3 ^ (L + 1 + k + 1))) ^ pathExp v_min a' *
        ((2 : ZMod (3 ^ (L + 1 + k + 1))) ^ (if b1 then 1 else 0) * ((3 ^ k * u0.val : ℕ) : ZMod (3 ^ (L + 1 + k + 1)))) =
        (2 : ZMod (3 ^ (L + 1 + k + 1))) ^ e1 * ((3 ^ k * u0.val : ℕ) : ZMod (3 ^ (L + 1 + k + 1))) := by
      dsimp only [e1]; rw [← mul_assoc, ← pow_add]
    have h2 : (2 : ZMod (3 ^ (L + 1 + k + 1))) ^ pathExp v_min a *
        ((2 : ZMod (3 ^ (L + 1 + k + 1))) ^ (if b2 then 1 else 0) * ((3 ^ k * u1.val : ℕ) : ZMod (3 ^ (L + 1 + k + 1)))) =
        (2 : ZMod (3 ^ (L + 1 + k + 1))) ^ e2 * ((3 ^ k * u1.val : ℕ) : ZMod (3 ^ (L + 1 + k + 1))) := by
      dsimp only [e2]; rw [← mul_assoc, ← pow_add]
    rw [h1, h2, heq] at hcancel
    have hu_hi : ((3 ^ k * u0.val : ℕ) : ZMod (3 ^ (L + 1 + k + 1))) =
        ((3 ^ k * u1.val : ℕ) : ZMod (3 ^ (L + 1 + k + 1))) := by
      have := congrArg ((inv2_3 (L + 1 + k + 1)) ^ e2 * ·) hcancel
      simpa [← mul_assoc, inv2_3_pow_mul_two_pow] using this
    have hv := congrArg ZMod.val hu_hi
    rw [ZMod.val_natCast, ZMod.val_natCast] at hv
    have hpow : 3 ^ (L + 1 + k + 1) = 3 ^ k * 3 ^ (L + 2) := by rw [← pow_add]; congr 1; omega
    rw [hpow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hv
    have hu_eq : u0.val = u1.val := by
      have h1 := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) hv
      rw [Nat.mod_eq_of_lt u0.val_lt, Nat.mod_eq_of_lt u1.val_lt] at h1; exact h1
    have := ZMod.val_injective (3 ^ (L + 2)) hu_eq
    exact absurd (lift3_inj (L + 1) x this) (by decide)
  · -- Case e1 ≠ e2: x ∈ badOf (b1, b2, a, a') ⊆ Bad, contradicting hx_not_bad!
    apply hx_not_bad
    rw [Finset.mem_biUnion]
    refine ⟨(b1, b2, a, a'), Finset.mem_univ _, ?_⟩
    dsimp only [badOf]
    have hf : (e1 = e2) ↔ False := iff_false_intro heq
    change x ∈ if e1 = e2 then ∅ else _
    simp only [hf, ↓reduceIte]
    have h1 : (2 : ZMod (3 ^ (L + k + 1))) ^ pathExp v_min a' *
        ((2 : ZMod (3 ^ (L + k + 1))) ^ (if b1 then 1 else 0) * ((3 ^ k * x.val : ℕ) : ZMod (3 ^ (L + k + 1)))) =
        (2 : ZMod (3 ^ (L + k + 1))) ^ e1 * ((3 ^ k * x.val : ℕ) : ZMod (3 ^ (L + k + 1))) := by
      dsimp only [e1]; rw [← mul_assoc, ← pow_add]
    have h2 : (2 : ZMod (3 ^ (L + k + 1))) ^ pathExp v_min a *
        ((2 : ZMod (3 ^ (L + k + 1))) ^ (if b2 then 1 else 0) * ((3 ^ k * x.val : ℕ) : ZMod (3 ^ (L + k + 1)))) =
        (2 : ZMod (3 ^ (L + k + 1))) ^ e2 * ((3 ^ k * x.val : ℕ) : ZMod (3 ^ (L + k + 1))) := by
      dsimp only [e2]; rw [← mul_assoc, ← pow_add]
    rw [mul_add, mul_add, h1, h2] at helim_lo
    by_cases hlt : e2 < e1
    · have ht : (e2 < e1) ↔ True := iff_true_intro hlt
      change x ∈ if e2 < e1 then _ else _
      simp only [ht, ↓reduceIte, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hle : 2 ^ e2 ≤ 2 ^ e1 := Nat.pow_le_pow_right (by decide) (le_of_lt hlt)
      have hsub : ((2 ^ e1 - 2 ^ e2 : ℕ) : ZMod (3 ^ (L + k + 1))) =
          (2 : ZMod (3 ^ (L + k + 1))) ^ e1 - (2 : ZMod (3 ^ (L + k + 1))) ^ e2 := by
        rw [Nat.cast_sub hle]; simp
      rw [show 3 ^ k * (2 ^ e1 - 2 ^ e2) * x.val = (2 ^ e1 - 2 ^ e2) * (3 ^ k * x.val) by ring,
        Nat.cast_mul, hsub]
      conv_rhs => simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      linear_combination helim_lo
    · have hgt : e1 < e2 := by omega
      have hf2 : (e2 < e1) ↔ False := iff_false_intro hlt
      change x ∈ if e2 < e1 then _ else _
      simp only [hf2, ↓reduceIte, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hle : 2 ^ e1 ≤ 2 ^ e2 := Nat.pow_le_pow_right (by decide) (le_of_lt hgt)
      have hsub : ((2 ^ e2 - 2 ^ e1 : ℕ) : ZMod (3 ^ (L + k + 1))) =
          (2 : ZMod (3 ^ (L + k + 1))) ^ e2 - (2 : ZMod (3 ^ (L + k + 1))) ^ e1 := by
        rw [Nat.cast_sub hle]; simp
      rw [show 3 ^ k * (2 ^ e2 - 2 ^ e1) * x.val = (2 ^ e2 - 2 ^ e1) * (3 ^ k * x.val) by ring,
        Nat.cast_mul, hsub]
      conv_rhs => simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      linear_combination -helim_lo

/-- **Barrier `#66` (Full Unconditional All-`k` `L^1` / Dobrushin Non-Contraction on `W_{L+1}^{dbl}`)**:
For EVERY `p ∈ (0, 1)` (both supercritical `3p > 1` AND subcritical `3p < 1`!), EVERY `v_min : ℕ`,
EVERY `k ≥ 1`, and EVERY `ε > 0`, there exists `L0` such that for ALL `L ≥ L0`, some nonzero
paired doubling dipole `d ∈ W_{L+1}^{dbl}` satisfies `(1 - ε) ‖d‖_{L^1} ≤ ‖M_{L+1}^{(k)} d‖_{L^1}`! -/
private lemma barrier66_all_k_Wdbl_noncontraction {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (v_min k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L →
      ∃ d : ZMod (3 ^ (L + 2)) → ℝ,
        InDoublingWaveletSpace v_min (L + 1) d ∧
        0 < normL1 p v_min (L + 1) d ∧
        (1 - ε) * normL1 p v_min (L + 1) d ≤
          normL1 p v_min (L + 1 + k) (applyMLIter p v_min (L + 1) k d) := by
  set r := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  -- Choose T ≥ 1 such that 2 * k * r^{2 * T} < ε
  have hexT : ∃ T : ℕ, 1 ≤ T ∧ 2 * (k : ℝ) * r ^ (2 * T) ≤ ε := by
    have hr2pos : 0 < r ^ 2 := sq_pos_of_pos hr0
    have hr2lt1 : r ^ 2 < 1 := by nlinarith
    set δ := (r ^ 2)⁻¹ - 1
    have hδ : 0 < δ := by
      dsimp only [δ]; have : 1 < (r ^ 2)⁻¹ := (one_lt_inv₀ hr2pos).mpr hr2lt1; linarith
    obtain ⟨T0, hT0⟩ := exists_nat_gt (2 * (k : ℝ) / (ε * δ))
    refine ⟨T0 + 1, by omega, ?_⟩
    have hpow : r ^ (2 * (T0 + 1)) = (r ^ 2) ^ (T0 + 1) := by rw [pow_mul]
    rw [hpow]
    have hbern : 1 + ((T0 + 1 : ℕ) : ℝ) * δ ≤ (1 + δ) ^ (T0 + 1) := one_add_mul_le_pow (by linarith) (T0 + 1)
    have h1d : 1 + δ = (r ^ 2)⁻¹ := by dsimp only [δ]; ring
    rw [h1d, inv_pow] at hbern
    have hle : (r ^ 2) ^ (T0 + 1) ≤ (1 + ((T0 + 1 : ℕ) : ℝ) * δ)⁻¹ :=
      (le_inv_comm₀ (pow_pos hr2pos _) (by positivity)).mpr hbern
    have hlt : 2 * (k : ℝ) * (1 + ((T0 + 1 : ℕ) : ℝ) * δ)⁻¹ < ε := by
      rw [mul_inv_lt_iff₀ (by positivity)]
      have hmul : 2 * (k : ℝ) < ε * ((T0 : ℝ) * δ) := by
        have := (div_lt_iff₀ (mul_pos hε hδ)).mp hT0; linarith
      push_cast; nlinarith
    exact le_of_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by positivity)) hlt)
  rcases hexT with ⟨T, hT1, hT_eps⟩
  -- Pick L0 so that 3^L exceeds both constants for all L ≥ L0
  set B1 := 2 ^ (2 * k * (v_min + 1 + 2 * T))
  set B2 := 4 * (2 * T) ^ (2 * k) * 2 ^ (k * (v_min + 1 + 2 * T) + 1)
  have h3ge : ∀ n : ℕ, n < 3 ^ n := fun n => by
    induction n with
    | zero => norm_num
    | succ m ih => rw [pow_succ']; omega
  refine ⟨max B1 B2 + 1, fun L hL => ?_⟩
  have hL_C : B1 < 3 ^ (L + 1) := lt_of_le_of_lt (by omega : B1 ≤ L + 1) (h3ge (L + 1))
  have hL_cnt : B2 < 3 ^ L := lt_of_le_of_lt (by omega : B2 ≤ L) (h3ge L)
  rcases exists_disjoint_trunc_dblDipole p v_min k T L hT1 hL_C hL_cnt with ⟨x, hx0, hx2, hdisj⟩
  set d := dblDipole L x 0 1
  have hdip := dblDipole_props hp0 hp1 v_min L x hx0 hx2 (by decide : (0 : Fin 3) ≠ 1)
  refine ⟨d, hdip.1, hdip.2.2, ?_⟩
  set dp : ZMod (3 ^ (L + 2)) → ℝ := fun y => max (d y) 0
  set dm : ZMod (3 ^ (L + 2)) → ℝ := fun y => max (-d y) 0
  have hdp_nn : ∀ y, 0 ≤ dp y := fun y => le_max_right _ _
  have hdm_nn : ∀ y, 0 ≤ dm y := fun y => le_max_right _ _
  have hnorm_sum : normL1 p v_min (L + 1) dp + normL1 p v_min (L + 1) dm = normL1 p v_min (L + 1) d := by
    unfold normL1; rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [abs_of_nonneg (hdp_nn y), abs_of_nonneg (hdm_nn y), ← mul_add]
    congr 1; dsimp only [dp, dm]
    rcases le_or_gt 0 (d y) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [abs_of_neg h, max_eq_right (le_of_lt h), max_eq_left (by linarith)]; ring
  rcases applyMLIter_sub_trunc_normL1_le hp0 hp1 T v_min (L + 1) k hdp_nn with ⟨hp_nn, hp_le, hp_err⟩
  rcases applyMLIter_sub_trunc_normL1_le hp0 hp1 T v_min (L + 1) k hdm_nn with ⟨hm_nn, hm_le, hm_err⟩
  -- Overlap bound: min(M^k dp, M^k dm) ≤ (M^k dp - M_{<T}^k dp) + (M^k dm - M_{<T}^k dm) at EVERY u!
  have hov : ∀ u : ZMod (3 ^ (L + 1 + k + 1)),
      min (applyMLIter p v_min (L + 1) k dp u) (applyMLIter p v_min (L + 1) k dm u) ≤
        (applyMLIter p v_min (L + 1) k dp u - applyMLTruncIter T p v_min (L + 1) k dp u) +
        (applyMLIter p v_min (L + 1) k dm u - applyMLTruncIter T p v_min (L + 1) k dm u) := fun u => by
    rcases hdisj u with h0 | h0
    · have h1 := min_le_left (applyMLIter p v_min (L + 1) k dp u) (applyMLIter p v_min (L + 1) k dm u)
      have h2 := hm_le u
      linarith
    · have h1 := min_le_right (applyMLIter p v_min (L + 1) k dp u) (applyMLIter p v_min (L + 1) k dm u)
      have h2 := hp_le u
      linarith
  have hov_exp : (1 / (3 ^ (L + 1 + k + 1) : ℝ)) * ∑ u : ZMod (3 ^ (L + 1 + k + 1)),
      syrDens3 p v_min (L + 1 + k) (proj3Step (L + 1 + k) u) *
        min (applyMLIter p v_min (L + 1) k dp u) (applyMLIter p v_min (L + 1) k dm u) ≤
      (k : ℝ) * r ^ (2 * T) * normL1 p v_min (L + 1) d := by
    have hsum_le : (1 / (3 ^ (L + 1 + k + 1) : ℝ)) * ∑ u : ZMod (3 ^ (L + 1 + k + 1)),
        syrDens3 p v_min (L + 1 + k) (proj3Step (L + 1 + k) u) *
          min (applyMLIter p v_min (L + 1) k dp u) (applyMLIter p v_min (L + 1) k dm u) ≤
        normL1 p v_min (L + 1 + k) (fun u => applyMLIter p v_min (L + 1) k dp u - applyMLTruncIter T p v_min (L + 1) k dp u) +
        normL1 p v_min (L + 1 + k) (fun u => applyMLIter p v_min (L + 1) k dm u - applyMLTruncIter T p v_min (L + 1) k dm u) := by
      unfold normL1; rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ => ?_)) (by positivity)
      rw [abs_of_nonneg (sub_nonneg.mpr (hp_le u)), abs_of_nonneg (sub_nonneg.mpr (hm_le u)), ← mul_add]
      exact mul_le_mul_of_nonneg_left (hov u) (syrDens3_nonneg hp0 hp1 v_min (L + 1 + k) _)
    calc _ ≤ (k : ℝ) * r ^ (2 * T) * normL1 p v_min (L + 1) dp +
              (k : ℝ) * r ^ (2 * T) * normL1 p v_min (L + 1) dm := by linarith
      _ = (k : ℝ) * r ^ (2 * T) * normL1 p v_min (L + 1) d := by rw [← mul_add, hnorm_sum]
  have hoverlap := applyMLIter_normL1_overlap hp0 hp1 v_min (L + 1) k d
  have heps_mul : 2 * ((k : ℝ) * r ^ (2 * T) * normL1 p v_min (L + 1) d) ≤ ε * normL1 p v_min (L + 1) d := by
    have := mul_le_mul_of_nonneg_right hT_eps (le_of_lt hdip.2.2); linarith
  linarith

/-- **Flagship Theorem 2 (`[ND3A]` — FORMAL BARRIER `#66`: Exact `k = 1` Super-Exponential `L^1` Collapse
on `W_L` & `W_{L+1}^{dbl}` AND Full Unconditional All-`k` (`∀ k ≥ 1`) `L^1` / Dobrushin Non-Contraction
on `W_{L+1}^{dbl}` Across ALL `p ∈ (0, 1)`, BOTH Supercritical `3p > 1` AND Subcritical `3p < 1`!)**. -/
theorem formal_barrier_66_superexponential_l1_dobrushin_collapse_all_k :
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ) (x : ZMod (3 ^ L)) (i j : Fin 3),
      0 < syrDens3 p v_min L x → i ≠ j →
      let ρ := (1 - p) ^ (2 * 3 ^ L)
      normL1 p v_min (L + 1) (applyML p v_min L (fiberDipole L x i j)) /
        normL1 p v_min L (fiberDipole L x i j) = (1 - ρ ^ 2) / (1 + ρ + ρ ^ 2) ∧
      1 - normL1 p v_min (L + 1) (applyML p v_min L (fiberDipole L x i j)) /
        normL1 p v_min L (fiberDipole L x i j) ≤ 3 * ρ) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ), 1 ≤ L →
      ∃ (x0 : ZMod (3 ^ (L + 1))),
        InDoublingWaveletSpace v_min (L + 1) (dblDipole L x0 0 1) ∧
        0 < normL1 p v_min (L + 1) (dblDipole L x0 0 1) ∧
        1 - normL1 p v_min (L + 2) (applyML p v_min (L + 1) (dblDipole L x0 0 1)) /
            normL1 p v_min (L + 1) (dblDipole L x0 0 1) ≤ 4 * (1 - p) ^ (2 * 3 ^ L)) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min k : ℕ), 1 ≤ k → ∀ (ε : ℝ), 0 < ε →
      ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L →
        ∃ d : ZMod (3 ^ (L + 2)) → ℝ,
          InDoublingWaveletSpace v_min (L + 1) d ∧
          0 < normL1 p v_min (L + 1) d ∧
          (1 - ε) * normL1 p v_min (L + 1) d ≤
            normL1 p v_min (L + 1 + k) (applyMLIter p v_min (L + 1) k d)) := by
  refine ⟨fun p hp0 hp1 v_min L x i j hx hij => barrier66_k1_fiberDipole_exact hp0 hp1 v_min L x hx hij,
    fun p hp0 hp1 v_min L hL => ?_,
    fun p hp0 hp1 v_min k hk ε hε => barrier66_all_k_Wdbl_noncontraction hp0 hp1 v_min k hk hε⟩
  rcases barrier66_k1_dblDipole_superexp hp0 hp1 v_min L hL with ⟨x0, _, _, hW, hpos, hbd⟩
  exact ⟨x0, hW, hpos, hbd⟩


/-!
## Section 3 (`[NC3A]`): FORMAL BARRIER `#65` — Exact `(64x + 21)` Single-Cycle Algebra, Closed-Form Analytic Witness `wave64 ∈ W_{L+1}^{dbl}` with Exact Crest Factor `√2 ≤ 2`, Exact `O(3^{-L})` Shift Variation, & `mod 3` `mlWeight` Zero-Interference Law
-/

/-- The `(64x + 21)` map `B(x) = 64 x + 21 = A^3(x)` on `ZMod (3^L)`. -/
def aff64 (L : ℕ) (x : ZMod (3 ^ L)) : ZMod (3 ^ L) :=
  64 * x + 21

/-- Iterated `(64x + 21)` shift `B^m(x) = A^{3 m}(x)` on `ZMod (3^L)`. -/
def aff64Iter (L : ℕ) (m : ℕ) (x : ZMod (3 ^ L)) : ZMod (3 ^ L) :=
  aff4Iter L (3 * m) x

/-- Explicit closed-form Barrier `#65` `(64x + 21)`-cycle analytic witness `g_* ∈ W_{L+1}^{dbl}`
with exact `L^2` norm `1 / 2` and exact crest factor `√2 ≤ 2` (`[NC3A]`). -/
noncomputable def wave64 (v_min L : ℕ) (u : ZMod (3 ^ (L + 2))) : ℝ :=
  if u.val % 3 = 0 then 0
  else if (2 ^ v_min * u.val) % 3 = 1 then
    Real.cos (2 * Real.pi * (((cycleIdx (L + 2) u).val / 3 : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ))
  else
    Real.cos (2 * Real.pi * (((cycleIdx (L + 2) (2 * u)).val / 3 : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ))

private lemma aff64_eq_aff4Iter3 (L : ℕ) (x : ZMod (3 ^ L)) :
    aff64 L x = aff4Iter L 3 x := by
  change (64 : ZMod (3 ^ L)) * x + 21 = 4 * (4 * (4 * x + 1) + 1) + 1; ring

private lemma aff4_val_mod3 (L : ℕ) (x : ZMod (3 ^ (L + 1))) :
    (aff4 (L + 1) x).val % 3 = (x.val + 1) % 3 := by
  unfold aff4
  have hc : (4 * x + 1 : ZMod (3 ^ (L + 1))) = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ (L + 1))) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero L))]; omega

private lemma aff4Iter_val_mod3 (L t : ℕ) (x : ZMod (3 ^ (L + 1))) :
    (aff4Iter (L + 1) t x).val % 3 = (x.val + t) % 3 := by
  induction t with
  | zero => simp [aff4Iter]
  | succ k ih =>
    change (aff4 (L + 1) (aff4Iter (L + 1) k x)).val % 3 = _
    rw [aff4_val_mod3, Nat.add_mod, ih, ← Nat.add_mod, add_assoc]

private lemma cycleIdx_val_mod3 (L : ℕ) (y : ZMod (3 ^ (L + 1))) :
    (cycleIdx (L + 1) y).val % 3 = y.val % 3 := by
  have h := congrArg (fun z : ZMod (3 ^ (L + 1)) => z.val % 3) (aff4Iter_cycleIdx (L + 1) y)
  rw [aff4Iter_val_mod3, ZMod.val_zero, zero_add] at h
  exact h

theorem aff64Iter_val_mod3 (L m : ℕ) (x : ZMod (3 ^ (L + 1))) :
    (aff64Iter (L + 1) m x).val % 3 = x.val % 3 := by
  unfold aff64Iter; rw [aff4Iter_val_mod3]; omega

private lemma aff64Iter_period (L : ℕ) (x : ZMod (3 ^ (L + 1))) :
    aff64Iter (L + 1) (3 ^ L) x = x := by
  unfold aff64Iter; rw [← pow_succ', aff4Iter_period]

private lemma aff64Iter_fiber_shift (L : ℕ) (x : ZMod (3 ^ (L + 2))) :
    aff64Iter (L + 2) (3 ^ L) x = x + ((3 ^ (L + 1) : ℕ) : ZMod (3 ^ (L + 2))) := by
  unfold aff64Iter; rw [← pow_succ', aff4Iter_fiber_shift]

/-- **Exact Single `3^L`-Cycle Bijection of `(64x + 21)` on Each Stratum `{x : x.val % 3 = r}` (`r ∈ {1, 2}`)**: -/
private lemma aff64Iter_stratum_bijective (L : ℕ) (x0 : ZMod (3 ^ (L + 1))) :
    Function.Bijective (fun t : Fin (3 ^ L) =>
      (⟨aff64Iter (L + 1) t.val x0, aff64Iter_val_mod3 L t.val x0⟩ :
        {x : ZMod (3 ^ (L + 1)) // x.val % 3 = x0.val % 3})) := by
  constructor
  · intro a b hab
    have heq : aff4Iter (L + 1) (3 * a.val) x0 = aff4Iter (L + 1) (3 * b.val) x0 := congrArg Subtype.val hab
    have hc := congrArg (fun z => (cycleIdx (L + 1) z).val) heq
    rw [cycleIdx_aff4Iter_val, cycleIdx_aff4Iter_val] at hc
    have hmod := Nat.ModEq.add_right_cancel' (cycleIdx (L + 1) x0).val hc
    have ha_lt : 3 * a.val < 3 ^ (L + 1) := by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left a.isLt (by decide)
    have hb_lt : 3 * b.val < 3 ^ (L + 1) := by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left b.isLt (by decide)
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod
    exact Fin.ext (by omega)
  · rintro ⟨y, hy⟩
    set τ0 := (cycleIdx (L + 1) x0).val
    set τy := (cycleIdx (L + 1) y).val
    set d := (τy + 3 ^ (L + 1) - τ0) % 3 ^ (L + 1)
    have hd_mod3 : d % 3 = 0 := by
      have h1 : τy % 3 = τ0 % 3 := by dsimp only [τy, τ0]; rw [cycleIdx_val_mod3, cycleIdx_val_mod3, hy]
      have h3dvd : 3 ∣ 3 ^ (L + 1) := dvd_pow_self 3 (Nat.succ_ne_zero L)
      have h3m : 3 ^ (L + 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3dvd
      dsimp only [d]; rw [Nat.mod_mod_of_dvd _ h3dvd]
      have hlt0 := (cycleIdx (L + 1) x0).isLt; omega
    have hd_lt : d / 3 < 3 ^ L := by
      have hlt : d < 3 ^ (L + 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hp : 3 ^ (L + 1) = 3 * 3 ^ L := pow_succ' 3 L; omega
    refine ⟨⟨d / 3, hd_lt⟩, Subtype.ext ?_⟩
    dsimp only [aff64Iter]
    have h3d : 3 * (d / 3) = d := by omega
    rw [h3d]
    apply (aff4CycleEquiv (L + 1)).symm.injective
    change cycleIdx (L + 1) (aff4Iter (L + 1) d x0) = cycleIdx (L + 1) y
    ext; rw [cycleIdx_aff4Iter_val]
    have hlt0 := (cycleIdx (L + 1) x0).isLt
    have hlty := (cycleIdx (L + 1) y).isLt
    have hmod : (d + τ0) % 3 ^ (L + 1) = (τy + 3 ^ (L + 1)) % 3 ^ (L + 1) := by
      dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt hlty]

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
    cos_four_pi_div_three, sin_four_pi_div_three]; ring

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
    rw [abs_le]; refine ⟨?_, Real.sin_le hy⟩
    by_cases hy1 : y ≤ 1
    · have h0 : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy (le_trans hy1 (by linarith [Real.two_le_pi]))
      linarith
    · linarith [Real.neg_one_le_sin y, lt_of_not_ge hy1]
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact hnonneg x hx
  · rw [abs_of_neg hx, ← abs_neg (Real.sin x), ← Real.sin_neg]; exact hnonneg (-x) (by linarith)

private lemma abs_cos_sub_cos_le_abs (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  rw [Real.cos_sub_cos]
  have h1 : |(-2 : ℝ) * Real.sin ((a + b) / 2) * Real.sin ((a - b) / 2)| =
      2 * |Real.sin ((a + b) / 2)| * |Real.sin ((a - b) / 2)| := by
    rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  rw [h1]
  have hs1 : |Real.sin ((a + b) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have hs2 : |Real.sin ((a - b) / 2)| ≤ |a - b| / 2 := by
    have := abs_sin_le_abs_self ((a - b) / 2)
    rwa [abs_div, show |(2 : ℝ)| = 2 by norm_num] at this
  nlinarith [abs_nonneg (Real.sin ((a - b) / 2))]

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

private lemma mod_mul_three_div_three (N M : ℕ) (hM : 0 < M) :
    (N % (3 * M)) / 3 = (N / 3) % M := by
  set q := N / (3 * M)
  set r := N % (3 * M)
  have hdm : N = 3 * M * q + r := (Nat.div_add_mod N (3 * M)).symm
  have hr_lt : r < 3 * M := Nat.mod_lt N (by omega)
  have hdiv : N / 3 = M * q + r / 3 := by
    have : N = 3 * (M * q) + r := by linarith
    rw [this, Nat.mul_add_div (by decide : 0 < 3)]
  rw [hdiv, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : r / 3 < M)]

/-- **Barrier `#65` Closed-Form Analytic Witness Properties (`[NC3A]`, `100%` Unconditional)**:
`wave64 v_min L` lies EXACTLY in `W_{L+1}^{dbl}`, has exact `L^2` norm `1 / 2`, exact crest factor `√2 ≤ 2`
(attained at `1`), `1 / 2 ≤ ‖wave64‖_{L^1} ≤ √(1 / 2)`, and exact `O(3^{-L})` shift Lipschitz along `(64x + 21)^m`! -/
private lemma wave64_props {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ) :
    InDoublingWaveletSpace v_min (L + 1) (wave64 v_min L) ∧
    normSqL p v_min (L + 1) (wave64 v_min L) = 1 / 2 ∧
    (∀ u : ZMod (3 ^ (L + 2)), |wave64 v_min L u| ≤ 1 ∧
      |wave64 v_min L u| ≤ Real.sqrt 2 * Real.sqrt (normSqL p v_min (L + 1) (wave64 v_min L)) ∧
      |wave64 v_min L u| ≤ 2 * Real.sqrt (normSqL p v_min (L + 1) (wave64 v_min L))) ∧
    (∃ u : ZMod (3 ^ (L + 2)), wave64 v_min L u = 1) ∧
    (1 / 2 : ℝ) ≤ normL1 p v_min (L + 1) (wave64 v_min L) ∧
    normL1 p v_min (L + 1) (wave64 v_min L) ≤ Real.sqrt (1 / 2) ∧
    (∀ (u : ZMod (3 ^ (L + 2))) (m : ℕ),
      u.val % 3 ≠ 0 → (2 ^ v_min * u.val) % 3 = 1 →
      |wave64 v_min L (aff64Iter (L + 2) m u) - wave64 v_min L u| ≤
        2 * Real.pi * (m : ℝ) / (3 ^ (L + 1) : ℝ)) := by
  -- Helper: on any Stratum 1 fiber x, the 3 lifts give angles θ, θ + 2π/3, θ + 4π/3
  have hlift_s1 : ∀ (x : ZMod (3 ^ (L + 1))) (s : Fin 3),
      x.val % 3 ≠ 0 → (2 ^ v_min * x.val) % 3 = 1 →
      wave64 v_min L (lift3 (L + 1) x s) =
        Real.cos (2 * Real.pi * (((cycleIdx (L + 2) (lift3 (L + 1) x 0)).val / 3 : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ) +
          (s.val : ℝ) * (2 * Real.pi / 3)) := fun x s hx0 hx1 => by
    unfold wave64
    have h0f : ((lift3 (L + 1) x s).val % 3 = 0) ↔ False := iff_false_intro (by rw [lift3_mod3]; exact hx0)
    have h1t : ((2 ^ v_min * (lift3 (L + 1) x s).val) % 3 = 1) ↔ True :=
      iff_true_intro (by rw [Nat.mul_mod, lift3_mod3, ← Nat.mul_mod]; exact hx1)
    simp only [h0f, h1t, ↓reduceIte]
    have hl : lift3 (L + 1) x s = lift3 (L + 1) x 0 + ((s.val * 3 ^ (L + 1) : ℕ) : ZMod (3 ^ (L + 2))) := by
      apply ZMod.val_injective; rw [lift3_val]
      have hc : lift3 (L + 1) x 0 + ((s.val * 3 ^ (L + 1) : ℕ) : ZMod (3 ^ (L + 2))) =
          ((x.val + s.val * 3 ^ (L + 1) : ℕ) : ZMod (3 ^ (L + 2))) := by
        unfold lift3; simp only [Fin.val_zero, zero_mul, add_zero, Nat.cast_add]
      rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt]
      have hx' := x.val_lt; have hs' := s.isLt
      have hp : 3 ^ (L + 2) = 3 * 3 ^ (L + 1) := pow_succ' 3 (L + 1)
      nlinarith
    have hdiv : (cycleIdx (L + 2) (lift3 (L + 1) x s)).val / 3 =
        (s.val * 3 ^ L + (cycleIdx (L + 2) (lift3 (L + 1) x 0)).val / 3) % 3 ^ (L + 1) := by
      have hmod3 : ∀ N, (N % 3 ^ (L + 2)) / 3 = (N / 3) % 3 ^ (L + 1) := fun N => by
        rw [show 3 ^ (L + 2) = 3 * 3 ^ (L + 1) from pow_succ' 3 (L + 1)]
        exact mod_mul_three_div_three N (3 ^ (L + 1)) (Nat.pow_pos (by decide))
      rw [hl, cycleIdx_fiber_shift_val, hmod3]
      have hmul3 : s.val * 3 ^ (L + 1) = 3 * (s.val * 3 ^ L) := by rw [pow_succ' 3 L]; ring
      rw [hmul3, Nat.mul_add_div (by decide : 0 < 3)]
    have h3c : (3 ^ (L + 1) : ℝ) = ((3 ^ (L + 1) : ℕ) : ℝ) := by push_cast; rfl
    rw [hdiv, h3c, cos_two_pi_mod _ (3 ^ (L + 1)) (Nat.pow_pos (by decide))]
    congr 1
    have h3ne : (3 ^ L : ℝ) ≠ 0 := by positivity
    push_cast; rw [pow_succ' (3 : ℝ) L]; field_simp; ring
  have hD : InDoublingSpace v_min (L + 1) (wave64 v_min L) := by
    intro u hu0 hu2
    have h2u_mod := two_mul_val_mod3 (L + 1) u
    have h2u_ne0 : (2 * u).val % 3 ≠ 0 := by rw [h2u_mod]; omega
    have h2u_eq1 : (2 ^ v_min * (2 * u).val) % 3 = 1 := by
      have h2v := two_pow_mod3 v_min
      have hne0 : (2 ^ v_min * u.val) % 3 ≠ 0 := by rw [Nat.mul_mod]; rcases h2v with h | h <;> rw [h] <;> omega
      have h2 : (2 ^ v_min * u.val) % 3 = 2 := by omega
      rw [Nat.mul_mod, h2u_mod, ← Nat.mul_mod, ← mul_assoc, mul_comm (2 ^ v_min) 2, mul_assoc, Nat.mul_mod, h2]
    unfold wave64
    simp only [iff_false_intro hu0, iff_false_intro hu2, iff_false_intro h2u_ne0, iff_true_intro h2u_eq1, ↓reduceIte]
  have hfib_sum : ∀ x : ZMod (3 ^ (L + 1)),
      (∑ s : Fin 3, wave64 v_min L (lift3 (L + 1) x s) = 0) ∧
      (x.val % 3 ≠ 0 → ∑ s : Fin 3, (wave64 v_min L (lift3 (L + 1) x s)) ^ 2 = 3 / 2) := fun x => by
    by_cases hx0 : x.val % 3 = 0
    · refine ⟨Finset.sum_eq_zero (fun s _ => by unfold wave64; rw [lift3_mod3, hx0]; simp),
        fun h => absurd hx0 h⟩
    · by_cases hx1 : (2 ^ v_min * x.val) % 3 = 1
      · refine ⟨?_, fun _ => ?_⟩
        · rw [Fin.sum_univ_three, hlift_s1 x 0 hx0 hx1, hlift_s1 x 1 hx0 hx1, hlift_s1 x 2 hx0 hx1]
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
            zero_mul, add_zero, one_mul, show (2 : ℝ) * (2 * Real.pi / 3) = 4 * Real.pi / 3 by ring]
          exact cos_sum_three_thirds _
        · rw [Fin.sum_univ_three, hlift_s1 x 0 hx0 hx1, hlift_s1 x 1 hx0 hx1, hlift_s1 x 2 hx0 hx1]
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
            zero_mul, add_zero, one_mul, show (2 : ℝ) * (2 * Real.pi / 3) = 4 * Real.pi / 3 by ring]
          exact cos_sq_sum_three_thirds _
      · -- Stratum 2: transport to Stratum 1 fiber 2 * x via bijection s ↦ 2 * lift3 x s
        have h2x0 : (2 * x).val % 3 ≠ 0 := by rw [two_mul_val_mod3]; omega
        have h2x1 : (2 ^ v_min * (2 * x).val) % 3 = 1 := by
          have h2v := two_pow_mod3 v_min
          have hne0 : (2 ^ v_min * x.val) % 3 ≠ 0 := by rw [Nat.mul_mod]; rcases h2v with h | h <;> rw [h] <;> omega
          have h2 : (2 ^ v_min * x.val) % 3 = 2 := by omega
          rw [Nat.mul_mod, two_mul_val_mod3, ← Nat.mul_mod, ← mul_assoc, mul_comm (2 ^ v_min) 2, mul_assoc, Nat.mul_mod, h2]
        let σ : Fin 3 → Fin 3 := fun s =>
          ⟨(2 * lift3 (L + 1) x s).val / 3 ^ (L + 1), val_div_three_pow_lt (L + 1) _⟩
        have hσ_eq : ∀ s : Fin 3, 2 * lift3 (L + 1) x s = lift3 (L + 1) (2 * x) (σ s) := fun s => by
          rw [eq_lift3_proj (L + 1) (2 * lift3 (L + 1) x s), map_mul, map_ofNat, proj3Step_lift3]
        have hσ_inj : Function.Injective σ := fun s1 s2 hs => by
          have h1 : 2 * lift3 (L + 1) x s1 = 2 * lift3 (L + 1) x s2 := by rw [hσ_eq s1, hσ_eq s2, hs]
          exact lift3_inj (L + 1) x (mul_two_injective (L + 2) h1)
        have hσ_bij : Function.Bijective σ := (Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩
        have hw_dbl : ∀ s : Fin 3, wave64 v_min L (lift3 (L + 1) x s) = wave64 v_min L (lift3 (L + 1) (2 * x) (σ s)) := fun s => by
          rw [← hσ_eq s]
          exact (hD (lift3 (L + 1) x s) (by rw [lift3_mod3]; exact hx0)
            (by rw [Nat.mul_mod, lift3_mod3, ← Nat.mul_mod]; exact hx1)).symm
        refine ⟨?_, fun _ => ?_⟩
        · rw [Finset.sum_congr rfl (fun s _ => hw_dbl s),
            Fintype.sum_bijective σ hσ_bij _ (fun t => wave64 v_min L (lift3 (L + 1) (2 * x) t)) (fun _ => rfl),
            Fin.sum_univ_three, hlift_s1 (2 * x) 0 h2x0 h2x1, hlift_s1 (2 * x) 1 h2x0 h2x1, hlift_s1 (2 * x) 2 h2x0 h2x1]
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
            zero_mul, add_zero, one_mul, show (2 : ℝ) * (2 * Real.pi / 3) = 4 * Real.pi / 3 by ring]
          exact cos_sum_three_thirds _
        · rw [Finset.sum_congr rfl (fun s _ => by rw [hw_dbl s]),
            Fintype.sum_bijective σ hσ_bij _ (fun t => (wave64 v_min L (lift3 (L + 1) (2 * x) t)) ^ 2) (fun _ => rfl),
            Fin.sum_univ_three, hlift_s1 (2 * x) 0 h2x0 h2x1, hlift_s1 (2 * x) 1 h2x0 h2x1, hlift_s1 (2 * x) 2 h2x0 h2x1]
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
            zero_mul, add_zero, one_mul, show (2 : ℝ) * (2 * Real.pi / 3) = 4 * Real.pi / 3 by ring]
          exact cos_sq_sum_three_thirds _
  have hW : InWaveletSpace (L + 1) (wave64 v_min L) := fun x => (hfib_sum x).1
  have hnorm2 : normSqL p v_min (L + 1) (wave64 v_min L) = 1 / 2 := by
    unfold normSqL; rw [sum_zmod_fibers (L + 1)]
    have hfib : ∀ x : ZMod (3 ^ (L + 1)),
        ∑ s : Fin 3, syrDens3 p v_min (L + 1) (proj3Step (L + 1) (lift3 (L + 1) x s)) *
          (wave64 v_min L (lift3 (L + 1) x s)) ^ 2 = (3 / 2 : ℝ) * syrDens3 p v_min (L + 1) x := fun x => by
      simp only [proj3Step_lift3, ← Finset.mul_sum]
      by_cases hx0 : x.val % 3 = 0
      · rw [syrDens3_zero_of_mod3 v_min L x hx0]; ring
      · rw [(hfib_sum x).2 hx0]; ring
    rw [Finset.sum_congr rfl (fun x _ => hfib x), ← Finset.mul_sum, syrDens3_sum hp0 hp1, pow_succ']
    have h3ne : (3 ^ (L + 1) : ℝ) ≠ 0 := by positivity
    field_simp
  have hbd1 : ∀ u : ZMod (3 ^ (L + 2)), |wave64 v_min L u| ≤ 1 := fun u => by
    unfold wave64; split_ifs
    · norm_num
    · exact Real.abs_cos_le_one _
    · exact Real.abs_cos_le_one _
  have hcrest : ∀ u : ZMod (3 ^ (L + 2)),
      |wave64 v_min L u| ≤ 1 ∧
      |wave64 v_min L u| ≤ Real.sqrt 2 * Real.sqrt (normSqL p v_min (L + 1) (wave64 v_min L)) ∧
      |wave64 v_min L u| ≤ 2 * Real.sqrt (normSqL p v_min (L + 1) (wave64 v_min L)) := fun u => by
    rw [hnorm2]
    have hsq1 : Real.sqrt 2 * Real.sqrt (1 / 2 : ℝ) = 1 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hsq2 : (1 : ℝ) ≤ 2 * Real.sqrt (1 / 2 : ℝ) := by
      have h2 : (1 : ℝ) ^ 2 ≤ (2 * Real.sqrt (1 / 2 : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ)]
    exact ⟨hbd1 u, by rw [hsq1]; exact hbd1 u, le_trans (hbd1 u) hsq2⟩
  have hatt : ∃ u : ZMod (3 ^ (L + 2)), wave64 v_min L u = 1 := by
    set r_maj : ℕ := if (2 ^ v_min) % 3 = 1 then 1 else 2
    have hrm_lt : r_maj < 3 ^ (L + 2) := by
      have hge : 9 ≤ 3 ^ (L + 2) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 2 ≤ L + 2); simpa using this
      dsimp only [r_maj]; split_ifs <;> omega
    set u0 := aff4Iter (L + 2) r_maj 0
    refine ⟨u0, ?_⟩
    have hidx : (cycleIdx (L + 2) u0).val = r_maj := by
      have := cycleIdx_aff4Iter_zero (L + 2) ⟨r_maj, hrm_lt⟩
      exact congrArg Fin.val this
    have hu0_mod : u0.val % 3 = r_maj := by
      have h1 := cycleIdx_val_mod3 (L + 1) u0; rw [hidx] at h1
      dsimp only [r_maj] at h1 ⊢; split_ifs at h1 ⊢ <;> omega
    have hu0_ne0 : u0.val % 3 ≠ 0 := by rw [hu0_mod]; dsimp only [r_maj]; split_ifs <;> omega
    have hu0_s1 : (2 ^ v_min * u0.val) % 3 = 1 := by
      rw [Nat.mul_mod, hu0_mod]; dsimp only [r_maj]
      rcases two_pow_mod3 v_min with h | h <;> simp [h]
    unfold wave64
    simp only [iff_false_intro hu0_ne0, iff_true_intro hu0_s1, ↓reduceIte, hidx]
    have hdiv0 : r_maj / 3 = 0 := by dsimp only [r_maj]; split_ifs <;> decide
    rw [hdiv0]; simp
  have hL1_lo : (1 / 2 : ℝ) ≤ normL1 p v_min (L + 1) (wave64 v_min L) := by
    rw [← hnorm2]; unfold normSqL normL1
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ => ?_)) (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (syrDens3_nonneg hp0 hp1 v_min (L + 1) _)
    rw [← sq_abs]
    have h1 := hbd1 u; have h0 := abs_nonneg (wave64 v_min L u)
    nlinarith
  have hL1_hi : normL1 p v_min (L + 1) (wave64 v_min L) ≤ Real.sqrt (1 / 2) := by
    have hsq : (normL1 p v_min (L + 1) (wave64 v_min L)) ^ 2 ≤ normSqL p v_min (L + 1) (wave64 v_min L) := by
      -- Cauchy-Schwarz: (∑ w_u |g_u|)^2 ≤ (∑ w_u) * (∑ w_u g_u^2) = 1 * normSqL!
      have hcs : (∑ u : ZMod (3 ^ (L + 2)),
            Real.sqrt (syrDens3 p v_min (L + 1) (proj3Step (L + 1) u)) *
              (Real.sqrt (syrDens3 p v_min (L + 1) (proj3Step (L + 1) u)) * |wave64 v_min L u|)) ^ 2 ≤
          (∑ u : ZMod (3 ^ (L + 2)), (Real.sqrt (syrDens3 p v_min (L + 1) (proj3Step (L + 1) u))) ^ 2) *
          (∑ u : ZMod (3 ^ (L + 2)),
            (Real.sqrt (syrDens3 p v_min (L + 1) (proj3Step (L + 1) u)) * |wave64 v_min L u|) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      have hlhs : ∑ u : ZMod (3 ^ (L + 2)),
          Real.sqrt (syrDens3 p v_min (L + 1) (proj3Step (L + 1) u)) *
            (Real.sqrt (syrDens3 p v_min (L + 1) (proj3Step (L + 1) u)) * |wave64 v_min L u|) =
          (3 ^ (L + 2) : ℝ) * normL1 p v_min (L + 1) (wave64 v_min L) := by
        unfold normL1; have h3ne : (3 ^ (L + 2) : ℝ) ≠ 0 := by positivity
        rw [← mul_assoc, mul_one_div_cancel h3ne, one_mul]
        refine Finset.sum_congr rfl (fun u _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (syrDens3_nonneg hp0 hp1 v_min (L + 1) _)])
      have hrhs1 : ∑ u : ZMod (3 ^ (L + 2)),
          (Real.sqrt (syrDens3 p v_min (L + 1) (proj3Step (L + 1) u))) ^ 2 = (3 ^ (L + 2) : ℝ) := by
        rw [Finset.sum_congr rfl (fun u _ => Real.sq_sqrt (syrDens3_nonneg hp0 hp1 v_min (L + 1) _)),
          sum_zmod_fibers (L + 1)]
        simp only [proj3Step_lift3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat, ← Finset.mul_sum, syrDens3_sum hp0 hp1, pow_succ']
      have hrhs2 : ∑ u : ZMod (3 ^ (L + 2)),
          (Real.sqrt (syrDens3 p v_min (L + 1) (proj3Step (L + 1) u)) * |wave64 v_min L u|) ^ 2 =
          (3 ^ (L + 2) : ℝ) * normSqL p v_min (L + 1) (wave64 v_min L) := by
        unfold normSqL; have h3ne : (3 ^ (L + 2) : ℝ) ≠ 0 := by positivity
        rw [← mul_assoc, mul_one_div_cancel h3ne, one_mul]
        refine Finset.sum_congr rfl (fun u _ => by
          rw [mul_pow, Real.sq_sqrt (syrDens3_nonneg hp0 hp1 v_min (L + 1) _), sq_abs])
      rw [hlhs, hrhs1, hrhs2, mul_pow] at hcs
      have h3sq : (0 : ℝ) < (3 ^ (L + 2) : ℝ) ^ 2 := by positivity
      nlinarith
    rw [hnorm2] at hsq
    rw [← Real.sqrt_sq (normL1_nonneg hp0 hp1 v_min (L + 1) (wave64 v_min L))]
    exact Real.sqrt_le_sqrt hsq
  have hlip : ∀ (u : ZMod (3 ^ (L + 2))) (m : ℕ),
      u.val % 3 ≠ 0 → (2 ^ v_min * u.val) % 3 = 1 →
      |wave64 v_min L (aff64Iter (L + 2) m u) - wave64 v_min L u| ≤
        2 * Real.pi * (m : ℝ) / (3 ^ (L + 1) : ℝ) := fun u m hu0 hu1 => by
    have hmod_m : (aff64Iter (L + 2) m u).val % 3 = u.val % 3 := aff64Iter_val_mod3 (L + 1) m u
    unfold wave64
    simp only [iff_false_intro hu0, iff_true_intro hu1,
      iff_false_intro (by rw [hmod_m]; exact hu0 : (aff64Iter (L + 2) m u).val % 3 ≠ 0),
      iff_true_intro (by rw [Nat.mul_mod, hmod_m, ← Nat.mul_mod]; exact hu1 : (2 ^ v_min * (aff64Iter (L + 2) m u).val) % 3 = 1),
      ↓reduceIte]
    have hdiv : (cycleIdx (L + 2) (aff64Iter (L + 2) m u)).val / 3 =
        (m + (cycleIdx (L + 2) u).val / 3) % 3 ^ (L + 1) := by
      have hmod3 : ∀ N, (N % 3 ^ (L + 2)) / 3 = (N / 3) % 3 ^ (L + 1) := fun N => by
        rw [show 3 ^ (L + 2) = 3 * 3 ^ (L + 1) from pow_succ' 3 (L + 1)]
        exact mod_mul_three_div_three N (3 ^ (L + 1)) (Nat.pow_pos (by decide))
      unfold aff64Iter
      rw [cycleIdx_aff4Iter_val, hmod3, Nat.mul_add_div (by decide : 0 < 3)]
    have h3c : (3 ^ (L + 1) : ℝ) = ((3 ^ (L + 1) : ℕ) : ℝ) := by push_cast; rfl
    rw [hdiv, h3c, cos_two_pi_mod _ (3 ^ (L + 1)) (Nat.pow_pos (by decide)), ← h3c]
    have hle := abs_cos_sub_cos_le_abs
      (2 * Real.pi * ((m + (cycleIdx (L + 2) u).val / 3 : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ))
      (2 * Real.pi * (((cycleIdx (L + 2) u).val / 3 : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ))
    have hsub : 2 * Real.pi * ((m + (cycleIdx (L + 2) u).val / 3 : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ) -
        2 * Real.pi * (((cycleIdx (L + 2) u).val / 3 : ℕ) : ℝ) / (3 ^ (L + 1) : ℝ) =
        2 * Real.pi * (m : ℝ) / (3 ^ (L + 1) : ℝ) := by push_cast; ring
    have hpi : 0 < Real.pi := Real.pi_pos
    have hnn : 0 ≤ 2 * Real.pi * (m : ℝ) / (3 ^ (L + 1) : ℝ) := by positivity
    rw [hsub, abs_of_nonneg hnn] at hle; exact hle
  exact ⟨⟨hW, hD⟩, hnorm2, hcrest, hatt, hL1_lo, hL1_hi, hlip⟩

/-- **Exact `mod 3` `mlWeight` Zero-Interference Law**:
Whenever `(y.val + t.val) % 3 = 0` (`y = φ_{v_0}(u)`), `mlWeight p v_min (L + 1) u t = 0` identically!
In particular, on `y ≡ 2 (mod 3)` the `t = 1` (`t ≡ 1 mod 3`) transition vanishes identically! -/
private lemma mlWeight_mod3_zero_interference (p : ℝ) (v_min L : ℕ)
    (u : ZMod (3 ^ (L + 3))) (t : Fin (3 ^ (L + 2)))
    (h0 : ((phi3 (L + 2) (v0Mod3 v_min u.val) u).val + t.val) % 3 = 0) :
    mlWeight p v_min (L + 1) u t = 0 := by
  unfold mlWeight
  split_ifs with hu0
  · rfl
  · have hmod : (proj3Step (L + 1) (aff4Iter (L + 2) t.val (phi3 (L + 2) (v0Mod3 v_min u.val) u))).val % 3 = 0 := by
      rw [proj3Step_mod3 (L + 1) (by omega), aff4Iter_val_mod3]; exact h0
    dsimp only; rw [syrDens3_zero_of_mod3 v_min L _ hmod]; simp

/-- **Flagship Theorem 3 (`[NC3A]` — FORMAL BARRIER `#65`: Exact `(64x + 21)` Single-Cycle Algebra,
Closed-Form Analytic Witness `wave64 ∈ W_{L+1}^{dbl}` with Exact Crest Factor `√2 ≤ 2`, Exact `O(3^{-L})`
Shift Lipschitz, & Exact `mod 3` `mlWeight` Zero-Interference Law)**. -/
theorem formal_barrier_65_sixtyfour_x_plus_21_analytic_witness_and_zero_interference :
    (∀ (L : ℕ) (x0 : ZMod (3 ^ (L + 1))),
      aff64 (L + 1) x0 = aff4Iter (L + 1) 3 x0 ∧
      aff64Iter (L + 1) (3 ^ L) x0 = x0 ∧
      Function.Bijective (fun t : Fin (3 ^ L) =>
        (⟨aff64Iter (L + 1) t.val x0, aff64Iter_val_mod3 L t.val x0⟩ :
          {x : ZMod (3 ^ (L + 1)) // x.val % 3 = x0.val % 3}))) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ),
      InDoublingWaveletSpace v_min (L + 1) (wave64 v_min L) ∧
      normSqL p v_min (L + 1) (wave64 v_min L) = 1 / 2 ∧
      (∀ u : ZMod (3 ^ (L + 2)), |wave64 v_min L u| ≤ 1 ∧
        |wave64 v_min L u| ≤ Real.sqrt 2 * Real.sqrt (normSqL p v_min (L + 1) (wave64 v_min L)) ∧
        |wave64 v_min L u| ≤ 2 * Real.sqrt (normSqL p v_min (L + 1) (wave64 v_min L))) ∧
      (∃ u : ZMod (3 ^ (L + 2)), wave64 v_min L u = 1) ∧
      (1 / 2 : ℝ) ≤ normL1 p v_min (L + 1) (wave64 v_min L) ∧
      normL1 p v_min (L + 1) (wave64 v_min L) ≤ Real.sqrt (1 / 2) ∧
      (∀ (u : ZMod (3 ^ (L + 2))) (m : ℕ),
        u.val % 3 ≠ 0 → (2 ^ v_min * u.val) % 3 = 1 →
        |wave64 v_min L (aff64Iter (L + 2) m u) - wave64 v_min L u| ≤
          2 * Real.pi * (m : ℝ) / (3 ^ (L + 1) : ℝ))) ∧
    (∀ (p : ℝ) (v_min L : ℕ) (u : ZMod (3 ^ (L + 3))) (t : Fin (3 ^ (L + 2))),
      ((phi3 (L + 2) (v0Mod3 v_min u.val) u).val + t.val) % 3 = 0 →
      mlWeight p v_min (L + 1) u t = 0) := by
  exact ⟨fun L x0 => ⟨aff64_eq_aff4Iter3 (L + 1) x0, aff64Iter_period L x0, aff64Iter_stratum_bijective L x0⟩,
    fun p hp0 hp1 v_min L => wave64_props hp0 hp1 v_min L,
    mlWeight_mod3_zero_interference⟩


/-!
## Section 4: Pure-Algebra 4-Divergence Wall-1 Hierarchy (`TV_cond^2 ≤ H²_cond ≤ min(2 TV_cond, D_KL) ≤ χ²_cond`), `TV_cond` DPI, `r : 1` Stratum Law, & Exact `L = 1` Closed Form
-/

/-- General conditional `f`-divergence `D_f(L + 1) = (1/3^{L+1}) ∑ h_L(π u) * f(R_{L+1}(u))`. -/
noncomputable def condFDiv3 (f : ℝ → ℝ) (p : ℝ) (v_min L : ℕ) : ℝ :=
  (1 / (3 ^ (L + 1) : ℝ)) * ∑ u : ZMod (3 ^ (L + 1)),
    syrDens3 p v_min L (proj3Step L u) * f (condRatio3 p v_min L u)

/-- Conditional Total-Variation distance `TV_cond(L + 1) = (1/2) ‖R_{L+1} - 1‖_{L^1(ν_L)}`. -/
noncomputable def tvCond3 (p : ℝ) (v_min L : ℕ) : ℝ :=
  (1 / 2 : ℝ) * normL1 p v_min L (physWavelet3 p v_min L)

/-- Conditional squared Hellinger divergence `H²_cond(L + 1) = E[(√R_{L+1} - 1)^2]`. -/
noncomputable def hellSqCond3 (p : ℝ) (v_min L : ℕ) : ℝ :=
  condFDiv3 (fun x => (Real.sqrt x - 1) ^ 2) p v_min L

/-- Conditional KL divergence `D_KL(L + 1) = E[R_{L+1} log R_{L+1} - (R_{L+1} - 1)]`. -/
noncomputable def klCond3 (p : ℝ) (v_min L : ℕ) : ℝ :=
  condFDiv3 (fun x => x * Real.log x - (x - 1)) p v_min L

/-- Conditional chi-square divergence `χ²_cond(L + 1) = E[(R_{L+1} - 1)^2]`. -/
noncomputable def chiSqCond3 (p : ℝ) (v_min L : ℕ) : ℝ :=
  condFDiv3 (fun x => (x - 1) ^ 2) p v_min L

/-- Stratum `1` share of `tvCond3`. -/
noncomputable def tvCond3Stratum1 (p : ℝ) (v_min L : ℕ) : ℝ :=
  (1 / (2 * (3 ^ (L + 1) : ℝ))) * ∑ u : ZMod (3 ^ (L + 1)),
    if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 = 1 then
      syrDens3 p v_min L (proj3Step L u) * |physWavelet3 p v_min L u|
    else 0

/-- Stratum `2` share of `tvCond3`. -/
noncomputable def tvCond3Stratum2 (p : ℝ) (v_min L : ℕ) : ℝ :=
  (1 / (2 * (3 ^ (L + 1) : ℝ))) * ∑ u : ZMod (3 ^ (L + 1)),
    if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1 then
      syrDens3 p v_min L (proj3Step L u) * |physWavelet3 p v_min L u|
    else 0

private lemma condRatio3_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (u : ZMod (3 ^ (L + 1))) :
    0 ≤ condRatio3 p v_min L u := by
  unfold condRatio3; split_ifs
  · exact le_refl 0
  · exact div_nonneg (syrDens3_nonneg hp0 hp1 v_min (L + 1) u) (syrDens3_nonneg hp0 hp1 v_min L _)

private lemma applyML_condRatio3 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (u : ZMod (3 ^ (L + 2))) :
    applyML p v_min L (condRatio3 p v_min L) u = condRatio3 p v_min (L + 1) u := by
  have hfg : (fun y : ZMod (3 ^ (L + 1)) =>
      syrDens3 p v_min L (proj3Step L y) * condRatio3 p v_min L y) =
      syrDens3 p v_min (L + 1) := by
    funext y; unfold condRatio3
    by_cases hx : syrDens3 p v_min L (proj3Step L y) = 0
    · simp only [hx, ↓reduceIte, mul_zero]
      set x := proj3Step L y
      set s0 : Fin 3 := ⟨y.val / 3 ^ L, val_div_three_pow_lt L y⟩
      have hy_eq : y = lift3 L x s0 := eq_lift3_proj L y
      have hsum0 : ∑ s : Fin 3, syrDens3 p v_min (L + 1) (lift3 L x s) = 0 := by
        have := syrDens3_projective hp0 hp1 v_min L x; linarith
      have hle := Finset.single_le_sum (f := fun s : Fin 3 => syrDens3 p v_min (L + 1) (lift3 L x s))
        (fun s _ => syrDens3_nonneg hp0 hp1 v_min (L + 1) _) (Finset.mem_univ s0)
      have hge := syrDens3_nonneg hp0 hp1 v_min (L + 1) y
      rw [← hy_eq] at hle; linarith
    · simp only [iff_false_intro hx, ↓reduceIte, mul_div_cancel₀ _ hx]
  unfold applyML; rw [hfg]; unfold condRatio3
  by_cases hu0 : u.val % 3 = 0
  · have hd0 : syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) = 0 :=
      syrDens3_zero_of_mod3 v_min L _ (by rw [proj3Step_mod3 (L + 1) (by omega)]; exact hu0)
    simp [hu0, hd0]
  · have hpos := syrDens3_proj_pos hp0 hp1 v_min L u hu0
    have hf0 : (u.val % 3 = 0) ↔ False := iff_false_intro hu0
    have hfd : (syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) = 0) ↔ False := iff_false_intro (ne_of_gt hpos)
    simp only [hf0, hfd, ↓reduceIte]
    by_cases h1 : (2 ^ v_min * u.val) % 3 = 1
    · simp only [iff_true_intro h1, ↓reduceIte, syrDens3, hf0]
    · simp only [iff_false_intro h1, ↓reduceIte, syrDens3, hf0]

private lemma applyML_physWavelet3 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (v_min L : ℕ)
    (u : ZMod (3 ^ (L + 2))) :
    applyML p v_min L (physWavelet3 p v_min L) u = physWavelet3 p v_min (L + 1) u := by
  rw [applyML_eq_weighted_sum hp0 hp1]
  by_cases hu0 : u.val % 3 = 0
  · have hd0 : syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) = 0 :=
      syrDens3_zero_of_mod3 v_min L _ (by rw [proj3Step_mod3 (L + 1) (by omega)]; exact hu0)
    simp [mlWeight, physWavelet3, hu0, hd0]
  · have hpos := syrDens3_proj_pos hp0 hp1 v_min L u hu0
    have hfd : (syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) = 0) ↔ False := iff_false_intro (ne_of_gt hpos)
    have hsub : ∀ t : Fin (3 ^ (L + 1)),
        mlWeight p v_min L u t * physWavelet3 p v_min L (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u)) =
        mlWeight p v_min L u t * condRatio3 p v_min L (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u)) -
        mlWeight p v_min L u t := fun t => by
      unfold mlWeight physWavelet3
      simp only [iff_false_intro hu0, ↓reduceIte]
      by_cases hx : syrDens3 p v_min L (proj3Step L (aff4Iter (L + 1) t.val (phi3 (L + 1) (v0Mod3 v_min u.val) u))) = 0
      · simp [hx]
      · simp only [iff_false_intro hx, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl (fun t _ => hsub t), Finset.sum_sub_distrib,
      ← applyML_eq_weighted_sum hp0 hp1, applyML_condRatio3 hp0 hp1, mlWeight_sum_one hp0 hp1 v_min L u hu0]
    unfold physWavelet3; simp only [hfd, ↓reduceIte]

private lemma hell_sq_le_mul_log_sub {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x - 1) ^ 2 ≤ x * Real.log x - (x - 1) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  · have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
    have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
    have hlog : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx
    have hinv : 1 - (Real.sqrt x)⁻¹ ≤ Real.log (Real.sqrt x) := by
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr hspos)
      rw [Real.log_inv] at this; linarith
    have hmul : Real.sqrt x * (1 - (Real.sqrt x)⁻¹) ≤ Real.sqrt x * Real.log (Real.sqrt x) :=
      mul_le_mul_of_nonneg_left hinv (le_of_lt hspos)
    have hmul2 : x * (1 - (Real.sqrt x)⁻¹) ≤ x * Real.log (Real.sqrt x) :=
      mul_le_mul_of_nonneg_left hinv (le_of_lt hxpos)
    have hsimp : x * (Real.sqrt x)⁻¹ = Real.sqrt x := by
      field_simp [ne_of_gt hspos]; exact hsq.symm
    rw [mul_sub, mul_one, hsimp, hlog] at hmul2
    nlinarith

private lemma mul_log_sub_le_sq {x : ℝ} (hx : 0 ≤ x) :
    x * Real.log x - (x - 1) ≤ (x - 1) ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  · have h1 := Real.log_le_sub_one_of_pos hxpos
    nlinarith

private lemma sum_zmod3_pow1 (F : ZMod (3 ^ 1) → ℝ) :
    ∑ u : ZMod (3 ^ 1), F u = F 0 + F 1 + F 2 := by
  have hu : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring

/-- **Flagship Theorem 4 (Exact Pure-Algebra 4-Divergence Wall-1 Hierarchy, `TV_cond` DPI,
`TV_cond` Exact `r : 1` Stratum Law, & Exact `L = 1` Closed Form `TV_cond(1) = max (1/3) ((1+p)/(3(2-p)))`)**:
Locks ALL FOUR Wall-1 divergences together with ZERO calculus:
`0 ≤ TV_cond(L)^2 ≤ H²_cond(L) ≤ min(2 TV_cond(L), D_KL(L)) ≤ χ²_cond(L)`! -/
theorem wall_one_four_divergence_tv_hellinger_kl_chi_sq_hierarchy :
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ),
      0 ≤ tvCond3 p v_min L ∧
      tvCond3 p v_min L ≤ 1 ∧
      (tvCond3 p v_min L) ^ 2 ≤ hellSqCond3 p v_min L ∧
      hellSqCond3 p v_min L ≤ 2 * tvCond3 p v_min L ∧
      hellSqCond3 p v_min L ≤ klCond3 p v_min L ∧
      klCond3 p v_min L ≤ chiSqCond3 p v_min L ∧
      (2 * tvCond3 p v_min L) ^ 2 ≤ chiSqCond3 p v_min L) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ),
      tvCond3 p v_min (L + 1) ≤ tvCond3 p v_min L ∧
      tvCond3Stratum2 p v_min (L + 1) = (1 - p) * tvCond3Stratum1 p v_min (L + 1) ∧
      tvCond3 p v_min (L + 1) = tvCond3Stratum1 p v_min (L + 1) + tvCond3Stratum2 p v_min (L + 1)) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ v_min : ℕ,
      tvCond3 p v_min 0 = max (1 / 3 : ℝ) ((1 + p) / (3 * (2 - p)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp0 hp1 v_min L
    have htv_nn : 0 ≤ tvCond3 p v_min L := mul_nonneg (by norm_num) (normL1_nonneg hp0 hp1 v_min L _)
    have hsum_h : ∑ u : ZMod (3 ^ (L + 1)), syrDens3 p v_min L (proj3Step L u) = (3 ^ (L + 1) : ℝ) := by
      rw [sum_zmod_fibers L]
      simp only [proj3Step_lift3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, ← Finset.mul_sum, syrDens3_sum hp0 hp1, pow_succ']
    have hsum_hR : ∑ u : ZMod (3 ^ (L + 1)), syrDens3 p v_min L (proj3Step L u) * condRatio3 p v_min L u =
        (3 ^ (L + 1) : ℝ) := by
      have heq : ∀ u : ZMod (3 ^ (L + 1)),
          syrDens3 p v_min L (proj3Step L u) * condRatio3 p v_min L u = syrDens3 p v_min (L + 1) u := fun u => by
        unfold condRatio3
        by_cases hx : syrDens3 p v_min L (proj3Step L u) = 0
        · simp only [hx, ↓reduceIte, mul_zero]
          set x := proj3Step L u; set s0 : Fin 3 := ⟨u.val / 3 ^ L, val_div_three_pow_lt L u⟩
          have hu_eq : u = lift3 L x s0 := eq_lift3_proj L u
          have hsum0 : ∑ s : Fin 3, syrDens3 p v_min (L + 1) (lift3 L x s) = 0 := by
            have := syrDens3_projective hp0 hp1 v_min L x; linarith
          have hle := Finset.single_le_sum (f := fun s : Fin 3 => syrDens3 p v_min (L + 1) (lift3 L x s))
            (fun s _ => syrDens3_nonneg hp0 hp1 v_min (L + 1) _) (Finset.mem_univ s0)
          have hge := syrDens3_nonneg hp0 hp1 v_min (L + 1) u
          rw [← hu_eq] at hle; linarith
        · simp only [iff_false_intro hx, ↓reduceIte, mul_div_cancel₀ _ hx]
      rw [Finset.sum_congr rfl (fun u _ => heq u), syrDens3_sum hp0 hp1]
    have htv_eq_cond : 2 * tvCond3 p v_min L = condFDiv3 (fun x => |x - 1|) p v_min L := by
      unfold tvCond3 normL1 condFDiv3
      have hhalf : (2 : ℝ) * (1 / 2 * (1 / (3 ^ (L + 1) : ℝ) *
          ∑ u : ZMod (3 ^ (L + 1)), syrDens3 p v_min L (proj3Step L u) * |physWavelet3 p v_min L u|)) =
          1 / (3 ^ (L + 1) : ℝ) *
          ∑ u : ZMod (3 ^ (L + 1)), syrDens3 p v_min L (proj3Step L u) * |physWavelet3 p v_min L u| := by ring
      rw [hhalf]; congr 1; refine Finset.sum_congr rfl (fun u _ => ?_)
      unfold physWavelet3
      by_cases hx : syrDens3 p v_min L (proj3Step L u) = 0
      · simp [hx]
      · simp only [iff_false_intro hx, ↓reduceIte]
    have htv_le1 : tvCond3 p v_min L ≤ 1 := by
      have h2 : 2 * tvCond3 p v_min L ≤ 2 := by
        rw [htv_eq_cond]; unfold condFDiv3
        have hpt : ∀ u : ZMod (3 ^ (L + 1)),
            syrDens3 p v_min L (proj3Step L u) * |condRatio3 p v_min L u - 1| ≤
              syrDens3 p v_min L (proj3Step L u) * condRatio3 p v_min L u +
              syrDens3 p v_min L (proj3Step L u) := fun u => by
          have h1 : |condRatio3 p v_min L u - 1| ≤ condRatio3 p v_min L u + 1 := by
            have := abs_sub (condRatio3 p v_min L u) 1
            rw [abs_of_nonneg (condRatio3_nonneg hp0 hp1 v_min L u), abs_one] at this; exact this
          have := mul_le_mul_of_nonneg_left h1 (syrDens3_nonneg hp0 hp1 v_min L (proj3Step L u))
          linarith
        calc (1 / (3 ^ (L + 1) : ℝ)) * ∑ u : ZMod (3 ^ (L + 1)), syrDens3 p v_min L (proj3Step L u) * |condRatio3 p v_min L u - 1|
            ≤ (1 / (3 ^ (L + 1) : ℝ)) * ∑ u : ZMod (3 ^ (L + 1)),
                (syrDens3 p v_min L (proj3Step L u) * condRatio3 p v_min L u + syrDens3 p v_min L (proj3Step L u)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ => hpt u)) (by positivity)
          _ = (1 / (3 ^ (L + 1) : ℝ)) * ((3 ^ (L + 1) : ℝ) + (3 ^ (L + 1) : ℝ)) := by
              rw [Finset.sum_add_distrib, hsum_hR, hsum_h]
          _ = 2 := by
              have h3ne : (3 ^ (L + 1) : ℝ) ≠ 0 := by positivity
              field_simp; ring
      linarith
    -- Le Cam / Cauchy-Schwarz: (2 TV)^2 ≤ 4 H²_cond  (hence TV^2 ≤ H²_cond)!
    have htv_sq_le_hell : (tvCond3 p v_min L) ^ 2 ≤ hellSqCond3 p v_min L := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (3 ^ (L + 1))))
        (fun u => Real.sqrt (syrDens3 p v_min L (proj3Step L u)) * |Real.sqrt (condRatio3 p v_min L u) - 1|)
        (fun u => Real.sqrt (syrDens3 p v_min L (proj3Step L u)) * (Real.sqrt (condRatio3 p v_min L u) + 1))
      have hlhs : ∑ u : ZMod (3 ^ (L + 1)),
          (Real.sqrt (syrDens3 p v_min L (proj3Step L u)) * |Real.sqrt (condRatio3 p v_min L u) - 1|) *
          (Real.sqrt (syrDens3 p v_min L (proj3Step L u)) * (Real.sqrt (condRatio3 p v_min L u) + 1)) =
          (3 ^ (L + 1) : ℝ) * (2 * tvCond3 p v_min L) := by
        rw [htv_eq_cond]; unfold condFDiv3
        have h3ne : (3 ^ (L + 1) : ℝ) ≠ 0 := by positivity
        rw [← mul_assoc, mul_one_div_cancel h3ne, one_mul]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        have hR0 := condRatio3_nonneg hp0 hp1 v_min L u
        have hprod : |Real.sqrt (condRatio3 p v_min L u) - 1| * (Real.sqrt (condRatio3 p v_min L u) + 1) =
            |condRatio3 p v_min L u - 1| := by
          rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (condRatio3 p v_min L u) + 1), ← abs_mul]
          congr 1; have := Real.sq_sqrt hR0; nlinarith
        calc (Real.sqrt (syrDens3 p v_min L (proj3Step L u)) * |Real.sqrt (condRatio3 p v_min L u) - 1|) *
              (Real.sqrt (syrDens3 p v_min L (proj3Step L u)) * (Real.sqrt (condRatio3 p v_min L u) + 1))
            = (Real.sqrt (syrDens3 p v_min L (proj3Step L u)) * Real.sqrt (syrDens3 p v_min L (proj3Step L u))) *
                (|Real.sqrt (condRatio3 p v_min L u) - 1| * (Real.sqrt (condRatio3 p v_min L u) + 1)) := by ring
          _ = syrDens3 p v_min L (proj3Step L u) * |condRatio3 p v_min L u - 1| := by
                rw [Real.mul_self_sqrt (syrDens3_nonneg hp0 hp1 v_min L _), hprod]
      have hrhs1 : ∑ u : ZMod (3 ^ (L + 1)),
          (Real.sqrt (syrDens3 p v_min L (proj3Step L u)) * |Real.sqrt (condRatio3 p v_min L u) - 1|) ^ 2 =
          (3 ^ (L + 1) : ℝ) * hellSqCond3 p v_min L := by
        unfold hellSqCond3 condFDiv3
        have h3ne : (3 ^ (L + 1) : ℝ) ≠ 0 := by positivity
        rw [← mul_assoc, mul_one_div_cancel h3ne, one_mul]
        refine Finset.sum_congr rfl (fun u _ => by
          rw [mul_pow, Real.sq_sqrt (syrDens3_nonneg hp0 hp1 v_min L _), sq_abs])
      have hrhs2 : ∑ u : ZMod (3 ^ (L + 1)),
          (Real.sqrt (syrDens3 p v_min L (proj3Step L u)) * (Real.sqrt (condRatio3 p v_min L u) + 1)) ^ 2 ≤
          4 * (3 ^ (L + 1) : ℝ) := by
        have hpt : ∀ u : ZMod (3 ^ (L + 1)),
            (Real.sqrt (syrDens3 p v_min L (proj3Step L u)) * (Real.sqrt (condRatio3 p v_min L u) + 1)) ^ 2 ≤
              2 * (syrDens3 p v_min L (proj3Step L u) * condRatio3 p v_min L u +
                syrDens3 p v_min L (proj3Step L u)) := fun u => by
          rw [mul_pow, Real.sq_sqrt (syrDens3_nonneg hp0 hp1 v_min L _)]
          have h1 : (Real.sqrt (condRatio3 p v_min L u) + 1) ^ 2 ≤ 2 * (condRatio3 p v_min L u + 1) := by
            have := sq_nonneg (Real.sqrt (condRatio3 p v_min L u) - 1)
            have := Real.sq_sqrt (condRatio3_nonneg hp0 hp1 v_min L u); nlinarith
          have := mul_le_mul_of_nonneg_left h1 (syrDens3_nonneg hp0 hp1 v_min L (proj3Step L u))
          linarith
        calc ∑ u, _ ≤ ∑ u, 2 * (syrDens3 p v_min L (proj3Step L u) * condRatio3 p v_min L u +
              syrDens3 p v_min L (proj3Step L u)) := Finset.sum_le_sum (fun u _ => hpt u)
          _ = 2 * ((3 ^ (L + 1) : ℝ) + (3 ^ (L + 1) : ℝ)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_hR, hsum_h]
          _ = 4 * (3 ^ (L + 1) : ℝ) := by ring
      rw [hlhs, hrhs1, mul_pow] at hcs
      have hhell_nn : 0 ≤ hellSqCond3 p v_min L := by
        unfold hellSqCond3 condFDiv3
        exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun u _ =>
          mul_nonneg (syrDens3_nonneg hp0 hp1 v_min L _) (sq_nonneg _)))
      have hmul_le : (3 ^ (L + 1) : ℝ) * hellSqCond3 p v_min L *
          (∑ u : ZMod (3 ^ (L + 1)),
            (Real.sqrt (syrDens3 p v_min L (proj3Step L u)) * (Real.sqrt (condRatio3 p v_min L u) + 1)) ^ 2) ≤
          (3 ^ (L + 1) : ℝ) * hellSqCond3 p v_min L * (4 * (3 ^ (L + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left hrhs2 (mul_nonneg (by positivity) hhell_nn)
      have h3sq : (0 : ℝ) < (3 ^ (L + 1) : ℝ) ^ 2 := by positivity
      nlinarith
    have hhell_le_tv : hellSqCond3 p v_min L ≤ 2 * tvCond3 p v_min L := by
      rw [htv_eq_cond]; unfold hellSqCond3 condFDiv3
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ => ?_)) (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ (syrDens3_nonneg hp0 hp1 v_min L _)
      have hR0 := condRatio3_nonneg hp0 hp1 v_min L u
      have h1 : (Real.sqrt (condRatio3 p v_min L u) - 1) ^ 2 =
          |Real.sqrt (condRatio3 p v_min L u) - 1| * |Real.sqrt (condRatio3 p v_min L u) - 1| := by
        rw [← sq, sq_abs]
      have h2 : |Real.sqrt (condRatio3 p v_min L u) - 1| ≤ Real.sqrt (condRatio3 p v_min L u) + 1 := by
        have := abs_sub (Real.sqrt (condRatio3 p v_min L u)) 1
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_one] at this; exact this
      have h3 : |Real.sqrt (condRatio3 p v_min L u) - 1| * (Real.sqrt (condRatio3 p v_min L u) + 1) =
          |condRatio3 p v_min L u - 1| := by
        rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (condRatio3 p v_min L u) + 1), ← abs_mul]
        congr 1; have := Real.sq_sqrt hR0; nlinarith
      dsimp only; rw [h1, ← h3]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    have hhell_le_kl : hellSqCond3 p v_min L ≤ klCond3 p v_min L := by
      unfold hellSqCond3 klCond3 condFDiv3
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ =>
        mul_le_mul_of_nonneg_left (hell_sq_le_mul_log_sub (condRatio3_nonneg hp0 hp1 v_min L u))
          (syrDens3_nonneg hp0 hp1 v_min L _))) (by positivity)
    have hkl_le_chi : klCond3 p v_min L ≤ chiSqCond3 p v_min L := by
      unfold klCond3 chiSqCond3 condFDiv3
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ =>
        mul_le_mul_of_nonneg_left (mul_log_sub_le_sq (condRatio3_nonneg hp0 hp1 v_min L u))
          (syrDens3_nonneg hp0 hp1 v_min L _))) (by positivity)
    have h2tv_sq_le_chi : (2 * tvCond3 p v_min L) ^ 2 ≤ chiSqCond3 p v_min L := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (3 ^ (L + 1))))
        (fun u => Real.sqrt (syrDens3 p v_min L (proj3Step L u)))
        (fun u => Real.sqrt (syrDens3 p v_min L (proj3Step L u)) * |condRatio3 p v_min L u - 1|)
      have hlhs : ∑ u : ZMod (3 ^ (L + 1)),
          Real.sqrt (syrDens3 p v_min L (proj3Step L u)) *
            (Real.sqrt (syrDens3 p v_min L (proj3Step L u)) * |condRatio3 p v_min L u - 1|) =
          (3 ^ (L + 1) : ℝ) * (2 * tvCond3 p v_min L) := by
        rw [htv_eq_cond]; unfold condFDiv3
        have h3ne : (3 ^ (L + 1) : ℝ) ≠ 0 := by positivity
        rw [← mul_assoc, mul_one_div_cancel h3ne, one_mul]
        refine Finset.sum_congr rfl (fun u _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (syrDens3_nonneg hp0 hp1 v_min L _)])
      have hrhs1 : ∑ u : ZMod (3 ^ (L + 1)), (Real.sqrt (syrDens3 p v_min L (proj3Step L u))) ^ 2 =
          (3 ^ (L + 1) : ℝ) := by
        rw [Finset.sum_congr rfl (fun u _ => Real.sq_sqrt (syrDens3_nonneg hp0 hp1 v_min L _)), hsum_h]
      have hrhs2 : ∑ u : ZMod (3 ^ (L + 1)),
          (Real.sqrt (syrDens3 p v_min L (proj3Step L u)) * |condRatio3 p v_min L u - 1|) ^ 2 =
          (3 ^ (L + 1) : ℝ) * chiSqCond3 p v_min L := by
        unfold chiSqCond3 condFDiv3
        have h3ne : (3 ^ (L + 1) : ℝ) ≠ 0 := by positivity
        rw [← mul_assoc, mul_one_div_cancel h3ne, one_mul]
        refine Finset.sum_congr rfl (fun u _ => by
          rw [mul_pow, Real.sq_sqrt (syrDens3_nonneg hp0 hp1 v_min L _), sq_abs])
      rw [hlhs, hrhs1, hrhs2, mul_pow] at hcs
      have h3sq : (0 : ℝ) < (3 ^ (L + 1) : ℝ) ^ 2 := by positivity
      nlinarith
    exact ⟨htv_nn, htv_le1, htv_sq_le_hell, hhell_le_tv, hhell_le_kl, hkl_le_chi, h2tv_sq_le_chi⟩
  · intro p hp0 hp1 v_min L
    have hdpi : tvCond3 p v_min (L + 1) ≤ tvCond3 p v_min L := by
      unfold tvCond3
      rw [show physWavelet3 p v_min (L + 1) = applyML p v_min L (physWavelet3 p v_min L) from
        (funext (applyML_physWavelet3 hp0 hp1 v_min L)).symm]
      exact mul_le_mul_of_nonneg_left (applyML_normL1_le hp0 hp1 v_min L _) (by norm_num)
    have hbij2 : Function.Bijective (fun u : ZMod (3 ^ (L + 2)) => (2 : ZMod (3 ^ (L + 2))) * u) :=
      Function.bijective_iff_has_inverse.mpr ⟨fun u => inv2_3 (L + 2) * u,
        fun u => by dsimp only; rw [← mul_assoc, inv2_3_mul_two, one_mul],
        fun u => by dsimp only; rw [← mul_assoc, two_mul_inv2_3, one_mul]⟩
    have h2v := two_pow_mod3 v_min
    have hiff : ∀ u : ZMod (3 ^ (L + 2)),
        (u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1) ↔
        ((2 * u).val % 3 ≠ 0 ∧ (2 ^ v_min * (2 * u).val) % 3 = 1) := fun u => by
      have hm : (2 ^ v_min * (2 * u).val) % 3 = (2 * ((2 ^ v_min * u.val) % 3)) % 3 := by
        rw [Nat.mul_mod, two_mul_val_mod3, ← Nat.mul_mod, ← mul_assoc, mul_comm (2 ^ v_min) 2, mul_assoc, Nat.mul_mod]
      rw [two_mul_val_mod3, hm]
      constructor
      · rintro ⟨hu0, hne1⟩; refine ⟨by omega, ?_⟩
        have hne0 : (2 ^ v_min * u.val) % 3 ≠ 0 := by rw [Nat.mul_mod]; rcases h2v with h | h <;> rw [h] <;> omega
        have h2 : (2 ^ v_min * u.val) % 3 = 2 := by omega
        rw [h2]
      · rintro ⟨h20, h1⟩; refine ⟨by omega, fun heq => by rw [heq] at h1; omega⟩
    have hphys_dbl : ∀ u : ZMod (3 ^ (L + 2)), u.val % 3 ≠ 0 → (2 ^ v_min * u.val) % 3 ≠ 1 →
        physWavelet3 p v_min (L + 1) (2 * u) = physWavelet3 p v_min (L + 1) u := fun u hu0 hu2 => by
      have hπ0 : (proj3Step (L + 1) u).val % 3 ≠ 0 := by rw [proj3Step_mod3 (L + 1) (by omega)]; exact hu0
      have hπ2 : (2 ^ v_min * (proj3Step (L + 1) u).val) % 3 ≠ 1 := by
        rw [Nat.mul_mod, proj3Step_mod3 (L + 1) (by omega), ← Nat.mul_mod]; exact hu2
      have h2u_ne0 : (2 * u).val % 3 ≠ 0 := by rw [two_mul_val_mod3]; omega
      have hp1' := syrDens3_proj_pos hp0 hp1 v_min L u hu0
      have hp2' := syrDens3_proj_pos hp0 hp1 v_min L (2 * u) h2u_ne0
      unfold physWavelet3 condRatio3
      simp only [iff_false_intro (ne_of_gt hp1'), iff_false_intro (ne_of_gt hp2'), ↓reduceIte]
      rw [syrDens3_mod3_symmetry p v_min (L + 1) u hu0 hu2,
        syrDens3_mod3_symmetry p v_min L (proj3Step (L + 1) u) hπ0 hπ2,
        show proj3Step (L + 1) (2 * u) = 2 * proj3Step (L + 1) u by rw [map_mul, map_ofNat]]
      have hr_ne : (1 - p : ℝ) ≠ 0 := by linarith
      field_simp
    have hrat : tvCond3Stratum2 p v_min (L + 1) = (1 - p) * tvCond3Stratum1 p v_min (L + 1) := by
      unfold tvCond3Stratum2 tvCond3Stratum1
      conv_rhs => rw [← mul_assoc, mul_comm (1 - p), mul_assoc, Finset.mul_sum]
      congr 1
      let g1 : ZMod (3 ^ (L + 2)) → ℝ := fun u =>
        (1 - p) * if u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 = 1 then
          syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) * |physWavelet3 p v_min (L + 1) u| else 0
      have hbij_sum : ∑ u : ZMod (3 ^ (L + 2)), g1 (2 * u) = ∑ u : ZMod (3 ^ (L + 2)), g1 u :=
        Fintype.sum_bijective (fun u : ZMod (3 ^ (L + 2)) => (2 : ZMod (3 ^ (L + 2))) * u) hbij2 _ _ (fun _ => rfl)
      change _ = ∑ u : ZMod (3 ^ (L + 2)), g1 u
      rw [← hbij_sum]; refine Finset.sum_congr rfl (fun u _ => ?_); dsimp only [g1]
      by_cases hc : u.val % 3 ≠ 0 ∧ (2 ^ v_min * u.val) % 3 ≠ 1
      · have hc2 := (hiff u).mp hc
        simp only [iff_true_intro hc, iff_true_intro hc2, ↓reduceIte]
        have hπ0 : (proj3Step (L + 1) u).val % 3 ≠ 0 := by rw [proj3Step_mod3 (L + 1) (by omega)]; exact hc.1
        have hπ2 : (2 ^ v_min * (proj3Step (L + 1) u).val) % 3 ≠ 1 := by
          rw [Nat.mul_mod, proj3Step_mod3 (L + 1) (by omega), ← Nat.mul_mod]; exact hc.2
        rw [syrDens3_mod3_symmetry p v_min L (proj3Step (L + 1) u) hπ0 hπ2,
          show proj3Step (L + 1) (2 * u) = 2 * proj3Step (L + 1) u by rw [map_mul, map_ofNat],
          hphys_dbl u hc.1 hc.2]; ring
      · have hc2 : ¬ ((2 * u).val % 3 ≠ 0 ∧ (2 ^ v_min * (2 * u).val) % 3 = 1) := fun h => hc ((hiff u).mpr h)
        simp only [iff_false_intro hc, iff_false_intro hc2, ↓reduceIte, mul_zero]
    have hsum : tvCond3 p v_min (L + 1) = tvCond3Stratum1 p v_min (L + 1) + tvCond3Stratum2 p v_min (L + 1) := by
      unfold tvCond3 normL1 tvCond3Stratum1 tvCond3Stratum2
      rw [← mul_add, ← Finset.sum_add_distrib, ← mul_assoc,
        show (1 / 2 : ℝ) * (1 / (3 ^ (L + 2) : ℝ)) = 1 / (2 * (3 ^ (L + 2) : ℝ)) by ring]
      congr 1; refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hu0 : u.val % 3 = 0
      · have hd0 : syrDens3 p v_min (L + 1) (proj3Step (L + 1) u) = 0 :=
          syrDens3_zero_of_mod3 v_min L _ (by rw [proj3Step_mod3 (L + 1) (by omega)]; exact hu0)
        simp [hu0, hd0]
      · by_cases hu1 : (2 ^ v_min * u.val) % 3 = 1 <;> simp [hu0, hu1]
    exact ⟨hdpi, hrat, hsum⟩
  · -- Exact L = 1 closed form: TV_cond(1) = max (1/3) ((1 + p) / (3 * (2 - p)))
    intro p hp0 hp1 v_min
    set r := 1 - p
    have hr0 : 0 < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hres0 : ∀ y : ZMod (3 ^ 0), res4 0 r (syrDens3 p v_min 0) y = (1 - r ^ 2)⁻¹ := fun y => by
      rw [zmod_three_pow_zero_eq y]; unfold res4; simp [syrDens3]
    have h1r : 1 - r ^ 2 = p * (1 + r) := by dsimp only [r]; ring
    have hfac1 : 3 * p * (1 - r ^ 2)⁻¹ = 3 / (1 + r) := by
      rw [h1r]
      have hpne : p ≠ 0 := ne_of_gt hp0
      have h1rne : 1 + r ≠ 0 := by linarith
      field_simp
    have hfac2 : 3 * p * r * (1 - r ^ 2)⁻¹ = 3 * r / (1 + r) := by
      rw [h1r]
      have hpne : p ≠ 0 := ne_of_gt hp0
      have h1rne : 1 + r ≠ 0 := by linarith
      field_simp
    have hval0 : syrDens3 p v_min 1 (0 : ZMod (3 ^ 1)) = 0 := syrDens3_zero_of_mod3 v_min 0 0 (by decide)
    have hvals12 :
        (syrDens3 p v_min 1 (1 : ZMod (3 ^ 1)) = 3 / (1 + r) ∧ syrDens3 p v_min 1 (2 : ZMod (3 ^ 1)) = 3 * r / (1 + r)) ∨
        (syrDens3 p v_min 1 (1 : ZMod (3 ^ 1)) = 3 * r / (1 + r) ∧ syrDens3 p v_min 1 (2 : ZMod (3 ^ 1)) = 3 / (1 + r)) := by
      have hv1 : ((1 : ZMod (3 ^ 1)).val) = 1 := by decide
      have hv2 : ((2 : ZMod (3 ^ 1)).val) = 2 := by decide
      rcases two_pow_mod3 v_min with h | h
      · left; refine ⟨?_, ?_⟩
        · simp only [syrDens3, hv1, Nat.one_mod, mul_one, h, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
          change 3 * p * res4 0 r (syrDens3 p v_min 0) _ = _; rw [hres0]; exact hfac1
        · simp only [syrDens3, hv2, show (2 : ℕ) % 3 = 2 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
          have hm2 : (2 ^ v_min * 2) % 3 = 2 := by rw [Nat.mul_mod, h]
          simp only [hm2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
          change 3 * p * r * res4 0 r (syrDens3 p v_min 0) _ = _; rw [hres0]; exact hfac2
      · right; refine ⟨?_, ?_⟩
        · simp only [syrDens3, hv1, Nat.one_mod, mul_one, h, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
          change 3 * p * r * res4 0 r (syrDens3 p v_min 0) _ = _; rw [hres0]; exact hfac2
        · simp only [syrDens3, hv2, show (2 : ℕ) % 3 = 2 by decide, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
          have hm2 : (2 ^ v_min * 2) % 3 = 1 := by rw [Nat.mul_mod, h]
          simp only [hm2, ↓reduceIte]
          change 3 * p * res4 0 r (syrDens3 p v_min 0) _ = _; rw [hres0]; exact hfac1
    unfold tvCond3 normL1 physWavelet3 condRatio3
    rw [sum_zmod3_pow1]
    have hs0 : syrDens3 p v_min 0 (proj3Step 0 (0 : ZMod (3 ^ 1))) = 1 := rfl
    have hs1 : syrDens3 p v_min 0 (proj3Step 0 (1 : ZMod (3 ^ 1))) = 1 := rfl
    have hs2 : syrDens3 p v_min 0 (proj3Step 0 (2 : ZMod (3 ^ 1))) = 1 := rfl
    rw [hs0, hs1, hs2, hval0]
    simp only [one_ne_zero, ↓reduceIte, div_one, zero_sub, abs_neg, abs_one, one_mul,
      show (3 ^ (0 + 1) : ℝ) = 3 by norm_num]
    have h1r_pos : 0 < 1 + r := by linarith
    have h2p_eq : 1 + r = 2 - p := by dsimp only [r]; ring
    have ha1 : |3 / (1 + r) - 1| = (2 - r) / (1 + r) := by
      have hsub : 3 / (1 + r) - 1 = (2 - r) / (1 + r) := by field_simp; ring
      rw [hsub, abs_of_pos (div_pos (by linarith) h1r_pos)]
    have hsym : 1 / 2 * (1 / 3 * (1 + |3 / (1 + r) - 1| + |3 * r / (1 + r) - 1|)) =
        max (1 / 3 : ℝ) ((1 + p) / (3 * (2 - p))) := by
      rw [ha1]
      by_cases hp12 : p ≤ 1 / 2
      · have hr12 : 1 / 2 ≤ r := by dsimp only [r]; linarith
        have ha2 : |3 * r / (1 + r) - 1| = (2 * r - 1) / (1 + r) := by
          have hsub : 3 * r / (1 + r) - 1 = (2 * r - 1) / (1 + r) := by field_simp; ring
          rw [hsub, abs_of_nonneg (div_nonneg (by linarith) (le_of_lt h1r_pos))]
        rw [ha2]
        have hmax : max (1 / 3 : ℝ) ((1 + p) / (3 * (2 - p))) = 1 / 3 := by
          apply max_eq_left; rw [div_le_iff₀ (by linarith : (0 : ℝ) < 3 * (2 - p))]; linarith
        rw [hmax]; field_simp; ring
      · have hr12 : r < 1 / 2 := by dsimp only [r]; linarith
        have ha2 : |3 * r / (1 + r) - 1| = (1 - 2 * r) / (1 + r) := by
          have hsub : 3 * r / (1 + r) - 1 = -((1 - 2 * r) / (1 + r)) := by field_simp; ring
          rw [hsub, abs_neg, abs_of_pos (div_pos (by linarith) h1r_pos)]
        rw [ha2]
        have hmax : max (1 / 3 : ℝ) ((1 + p) / (3 * (2 - p))) = (1 + p) / (3 * (2 - p)) := by
          apply max_eq_right; rw [le_div_iff₀ (by linarith : (0 : ℝ) < 3 * (2 - p))]; linarith
        rw [hmax, ← h2p_eq]; dsimp only [r]; field_simp; ring
    rcases hvals12 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]; exact hsym
    · rw [ha, hb]; rw [show 1 + |3 * r / (1 + r) - 1| + |3 / (1 + r) - 1| =
        1 + |3 / (1 + r) - 1| + |3 * r / (1 + r) - 1| by ring]; exact hsym


/-!
## Section 5: Unified Wave 37 Master Capstone (`[NC3A / ND3A]`)
-/

/-- **Wave 37 Grand Master Capstone (`[NC3A / ND3A]` — Formal Barriers `#65` & `#66`,
Exact `L^1` / Dobrushin Extreme-Point Theorems on `W_L` and `W_{L+1}^{dbl}`,
Super-Exponential `k = 1` & Unconditional All-`k` Dobrushin Collapse,
Closed-Form `(64x + 21)`-Cycle Analytic Witness `wave64 ∈ W_{L+1}^{dbl}` with Exact Crest Factor `√2 ≤ 2`,
& Universal Pure-Algebra 4-Divergence Wall-1 Hierarchy)**:
Unifies ALL four flagship pure-theory theorems of Wave 37 into a single zero-table,
zero-`Collatz/`-dependency, zero-`ℂ` master theorem. -/
theorem wall_one_wave37_barriers_65_66_sixtyfour_x_plus_21_and_l1_dobrushin_collapse_master :
    -- (1) Exact L^1 / Dobrushin Extreme-Point Theorem on W_{L+1}^{dbl} + Markov Non-Expansiveness:
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L k : ℕ) (θ : ℝ), 0 ≤ θ →
      ((∀ g : ZMod (3 ^ (L + 2)) → ℝ, InDoublingWaveletSpace v_min (L + 1) g →
          normL1 p v_min (L + 1 + k) (applyMLIter p v_min (L + 1) k g) ≤ θ * normL1 p v_min (L + 1) g) ↔
        (∀ (x : ZMod (3 ^ (L + 1))) (i j : Fin 3),
          x.val % 3 ≠ 0 → (2 ^ v_min * x.val) % 3 ≠ 1 → i ≠ j →
          normL1 p v_min (L + 1 + k) (applyMLIter p v_min (L + 1) k (dblDipole L x i j)) ≤
            θ * normL1 p v_min (L + 1) (dblDipole L x i j)))) ∧
    -- (2) FORMAL BARRIER #66: k = 1 super-exponential O((1-p)^{2*3^L}) collapse on W_L & W_{L+1}^{dbl}
    --     AND full unconditional all-k (∀ k ≥ 1, ∀ p ∈ (0, 1)) L^1 / Dobrushin non-contraction on W_{L+1}^{dbl}:
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ), 1 ≤ L →
      ∃ (x0 : ZMod (3 ^ (L + 1))),
        InDoublingWaveletSpace v_min (L + 1) (dblDipole L x0 0 1) ∧
        0 < normL1 p v_min (L + 1) (dblDipole L x0 0 1) ∧
        1 - normL1 p v_min (L + 2) (applyML p v_min (L + 1) (dblDipole L x0 0 1)) /
            normL1 p v_min (L + 1) (dblDipole L x0 0 1) ≤ 4 * (1 - p) ^ (2 * 3 ^ L)) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min k : ℕ), 1 ≤ k → ∀ (ε : ℝ), 0 < ε →
      ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L →
        ∃ d : ZMod (3 ^ (L + 2)) → ℝ,
          InDoublingWaveletSpace v_min (L + 1) d ∧
          0 < normL1 p v_min (L + 1) d ∧
          (1 - ε) * normL1 p v_min (L + 1) d ≤
            normL1 p v_min (L + 1 + k) (applyMLIter p v_min (L + 1) k d)) ∧
    -- (3) FORMAL BARRIER #65: Exact (64x + 21) single-cycle witness wave64 ∈ W_{L+1}^{dbl}
    --     with exact L^2 norm 1/2, exact crest factor √2 ≤ 2, & exact mod-3 mlWeight zero-interference:
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ),
      InDoublingWaveletSpace v_min (L + 1) (wave64 v_min L) ∧
      normSqL p v_min (L + 1) (wave64 v_min L) = 1 / 2 ∧
      (∀ u : ZMod (3 ^ (L + 2)), |wave64 v_min L u| ≤ 1 ∧
        |wave64 v_min L u| ≤ Real.sqrt 2 * Real.sqrt (normSqL p v_min (L + 1) (wave64 v_min L))) ∧
      (∃ u : ZMod (3 ^ (L + 2)), wave64 v_min L u = 1)) ∧
    -- (4) Exact Pure-Algebra 4-Divergence Wall-1 Hierarchy & Exact L = 1 TV_cond Closed Form:
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ (v_min L : ℕ),
      (tvCond3 p v_min L) ^ 2 ≤ hellSqCond3 p v_min L ∧
      hellSqCond3 p v_min L ≤ 2 * tvCond3 p v_min L ∧
      hellSqCond3 p v_min L ≤ klCond3 p v_min L ∧
      klCond3 p v_min L ≤ chiSqCond3 p v_min L ∧
      tvCond3 p v_min (L + 1) ≤ tvCond3 p v_min L) ∧
    (∀ (p : ℝ), 0 < p → p < 1 → ∀ v_min : ℕ,
      tvCond3 p v_min 0 = max (1 / 3 : ℝ) ((1 + p) / (3 * (2 - p)))) := by
  refine ⟨fun p hp0 hp1 v_min L k θ hθ =>
      (wall_one_l1_markov_resolvent_overlap_and_extreme_point_theorems.2 p hp0 hp1 v_min L k θ hθ).2,
    formal_barrier_66_superexponential_l1_dobrushin_collapse_all_k.2.1,
    formal_barrier_66_superexponential_l1_dobrushin_collapse_all_k.2.2,
    fun p hp0 hp1 v_min L => ?_,
    fun p hp0 hp1 v_min L => ?_,
    wall_one_four_divergence_tv_hellinger_kl_chi_sq_hierarchy.2.2⟩
  · have h := formal_barrier_65_sixtyfour_x_plus_21_analytic_witness_and_zero_interference.2.1 p hp0 hp1 v_min L
    exact ⟨h.1, h.2.1, fun u => ⟨(h.2.2.1 u).1, (h.2.2.1 u).2.1⟩, h.2.2.2.1⟩
  · have h1 := wall_one_four_divergence_tv_hellinger_kl_chi_sq_hierarchy.1 p hp0 hp1 v_min L
    have h2 := wall_one_four_divergence_tv_hellinger_kl_chi_sq_hierarchy.2.1 p hp0 hp1 v_min L
    exact ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h2.1⟩

end WallOneBarriers65And66SixtyFourXPlusTwentyOneWaveAndSuperExponentialL1DobrushinCollapse

end
