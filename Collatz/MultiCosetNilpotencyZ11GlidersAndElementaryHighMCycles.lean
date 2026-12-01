module

public import Collatz.FiveAndSevenXOneTwoAndThreeCycles

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Constructive `ℤ[√-11]` Gliders vs Real Quadratic Contrasts, Multi-Coset `B_{back}` Block-Triangular
# Nilpotency (`ax ± 1`), and Elementary Zero-Baker / Zero-PNT `m`-Cycle Completeness

This standalone module formalizes four clean pure-math pillars from Reports `DM–DP`, using strictly
standard Lean foundations (`{propext, Classical.choice, Quot.sound}`), purely finite sums and
exact `ℕ`/`ℤ`/`ℚ` arithmetic, default compiler limits, and targeted `Mathlib` imports:

1. **§1 — Exact `ℤ[√-11] mod 3` (`a ≥ 11`) Glider Theorem & Real Quadratic Contrasts (`[DN3]` + `[DO2]` + `[DP3]`)**:
   - Exact ring arithmetic `mulZ11` and norm `normZ11 (a, b) = a^2 + 11 b^2` (`normZ11_mul`).
   - Exact minimal-norm `mod 3` Syracuse-type map `T_Z11` (`u = √-11 = (0, 1)`), with odd
     symmetry `T_Z11 (-z) = -T_Z11 z`.
   - Closed-form **2-Step & 4-Step Glider Expansion (`t_z11_two_step_expansion`,
     `t_z11_four_step_expansion`)**: for ALL `a : ℤ` with `11 ≤ a`, `T_Z11^[2] (a, 2) = (-a₂, -2)`
     with `9 * a₂ ≥ 11 * a - 14` (`a + 2 ≤ a₂`) and `T_Z11^[4] (a, 2) = (a₄, 2)` with
     `81 * a₄ ≥ 121 * a - 280`, zero `(3)`-division hits along `(11, 2)` (`t_z11_glider_zero_div`),
     and unbounded norm divergence **`t_z11_glider_unbounded`**.
   - Contrast with real quadratic `ℤ[√10] mod 3` and `ℤ[√11] mod 3` (`[DP3]`): certified finite
     periodic attractors even from `(11, 2)` and `(14, 2)`.

2. **§2 — Multi-Coset `B_{back}|_{(ℤ/a^m ℤ)^*}` Block-Triangular Nilpotency (`[DM3]`: General `ax ± 1`)**:
   - General `ℚ`-valued backward Syracuse matrix `BbackGen a b d m` on `(ℤ/a^m ℤ)^*` for ALL odd
     `a ≥ 3`, BOTH `b ∈ {1, -1}`, ANY `2`-order `d ≥ 1`, and ALL `m ≥ 1`.
   - Inactive coset `G_m` is `100%` Garden-of-Eden (zero inflow in `ax ± 1`, `[Sub_act, Sub_12; 0, 0]`),
     forcing constant column sum `d / a` on `(ℤ/a^m ℤ)^*`, exact `m`-step rank-`1` collapse,
     `m`-step nilpotency on zero-sum vectors, complete spectrum `{d/a (mult 1), 0}`, and exact
     `a = 7, 17, 23` coset-split / coset-flip certifications (`ax + 1` vs `ax - 1`).

3. **§3 — Elementary ZERO-Baker / ZERO-Rhin / ZERO-PNT Unbounded-`x₀` `m = 4` & `3x ± 1` Completeness (`[DO1]` + `[DP1]`)**:
   - Pure-`ℕ` Syracuse `m`-cycle definition `SyrOddCycle a b m` (`m ≥ 2` distinct odd positive
     steps, plus bridge to `compIterPM` from `FiveAndSevenXOneTwoAndThreeCycles`), exact prefix
     height bounds `2^{s_r} * min_xi^r < (a * min_xi + 1)^r` (`ax+1`) and `2^{s_r} < a^r` (`ax-1`).
   - Verified sound deterministic pure-`ℕ` backtracking checker `checkElemPrefixCycles`.
   - Complete unconditional elimination of ALL primitive `4`-cycles across ALL `20` odd moduli
     `a ∈ [3..41]` (`40` sign-cases across ALL `ℕ`), plus complete unbounded-`x₀` classification of
     `3x + 1` and `3x - 1` across `m = 2..12` (showing `{1}` for `3x+1`, `{5, 7}` at `m=2` and
     `{17, 25, 37, 55, 41, 61, 91}` at `m=7` for `3x-1`, and `EMPTY` for all other `m ≤ 12`).

4. **§4 — Master Capstone Theorem**: `multi_coset_nilpotency_z11_gliders_and_elem_cycles_master`.
-/

@[expose] public section

namespace MultiCosetNilpotencyZ11GlidersAndElementaryHighMCycles

open scoped BigOperators Classical

/-!
===============================================================================
SECTION 1: `ℤ[√-11] mod 3` (`a ≥ 11`) DIVERGENT GLIDER & REAL QUADRATIC CONTRASTS
===============================================================================
-/

section ZSqrt11GliderAndRealContrast

/-- Exact multiplication in `ℤ[√-11]` represented on `ℤ × ℤ` via `(a, b) ↦ a + b√-11`. -/
def mulZ11 (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - 11 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Exact field norm `N(a + b√-11) = a^2 + 11 b^2` on `ℤ × ℤ`. -/
def normZ11 (z : ℤ × ℤ) : ℤ :=
  z.1 ^ 2 + 11 * z.2 ^ 2

theorem normZ11_nonneg (z : ℤ × ℤ) : 0 ≤ normZ11 z := by
  unfold normZ11
  positivity

theorem normZ11_mul (x y : ℤ × ℤ) : normZ11 (mulZ11 x y) = normZ11 x * normZ11 y := by
  unfold normZ11 mulZ11
  ring

theorem mul_uZ11 (z : ℤ × ℤ) : mulZ11 (0, 1) z = (-11 * z.2, z.1) := by
  unfold mulZ11
  ext <;> ring

/-- Minimal-norm `mod 3` Syracuse-type Collatz map on `ℤ[√-11]` (`u = √-11 = (0, 1)`).
For non-`(0,0) mod 3` inputs, `(uz.1 + s₁, uz.2 + s₂) / 3 = ((uz.1 + 1) / 3, (uz.2 + 1) / 3)` in `ℤ`. -/
def T_Z11 (z : ℤ × ℤ) : ℤ × ℤ :=
  if z.1 % 3 = 0 ∧ z.2 % 3 = 0 then (z.1 / 3, z.2 / 3)
  else
    let uz := mulZ11 (0, 1) z
    ((uz.1 + 1) / 3, (uz.2 + 1) / 3)

/-- Exact odd symmetry `T_Z11 (-z) = -T_Z11 z`, handling `u = -√-11` identically. -/
theorem T_Z11_neg (z : ℤ × ℤ) :
    T_Z11 (-z.1, -z.2) = (-(T_Z11 z).1, -(T_Z11 z).2) := by
  unfold T_Z11 mulZ11
  split_ifs <;> ext <;> dsimp <;> omega

theorem T_Z11_neg_iter (k : ℕ) (z : ℤ × ℤ) :
    T_Z11^[k] (-z.1, -z.2) = (-(T_Z11^[k] z).1, -(T_Z11^[k] z).2) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, T_Z11_neg, ih]

theorem t_z11_step1_a2 (a : ℤ) :
    T_Z11 (a, 2) = (-7, (a + 1) / 3) := by
  unfold T_Z11 mulZ11
  split_ifs <;> ext <;> dsimp <;> omega

theorem t_z11_step2_neg7 (k : ℤ) :
    T_Z11 (-7, k) = (-((11 * k + 1) / 3), -2) := by
  unfold T_Z11 mulZ11
  split_ifs <;> ext <;> dsimp <;> omega

/-- **2-Step Anti-Symmetric Glider Expansion in `ℤ[√-11] mod 3` (`[DO2]`)**:
for ALL `a : ℤ` with `11 ≤ a`, `T_Z11^[2] (a, 2) = (-a₂, -2)` with `9 * a₂ ≥ 11 * a - 14`,
`a + 2 ≤ a₂`, and ZERO `(3)`-division hits. -/
theorem t_z11_two_step_expansion {a : ℤ} (ha : 11 ≤ a) :
    ∃ a₂ : ℤ, T_Z11^[2] (a, 2) = (-a₂, -2) ∧
      9 * a₂ ≥ 11 * a - 14 ∧
      a + 2 ≤ a₂ ∧
      ¬(a % 3 = 0 ∧ (2 : ℤ) % 3 = 0) ∧
      ¬((T_Z11 (a, 2)).1 % 3 = 0 ∧ (T_Z11 (a, 2)).2 % 3 = 0) := by
  let k : ℤ := (a + 1) / 3
  let a₂ : ℤ := (11 * k + 1) / 3
  refine ⟨a₂, ?_, ?_, ?_, ?_, ?_⟩
  · change T_Z11 (T_Z11 (a, 2)) = (-a₂, -2)
    rw [t_z11_step1_a2, t_z11_step2_neg7]
  · have hk : a - 1 ≤ 3 * k := by omega
    have ha2 : 11 * k - 1 ≤ 3 * a₂ := by omega
    omega
  · by_cases h11 : a = 11
    · subst h11; dsimp [a₂, k]; omega
    · by_cases h12 : a = 12
      · subst h12; dsimp [a₂, k]; omega
      · have ha13 : 13 ≤ a := by omega
        have hk : a - 1 ≤ 3 * k := by omega
        have ha2 : 11 * k - 1 ≤ 3 * a₂ := by omega
        omega
  · omega
  · rw [t_z11_step1_a2]
    omega

/-- **4-Step Positive Glider Expansion (`[DO2]`)**:
for ALL `a : ℤ` with `11 ≤ a`, `T_Z11^[4] (a, 2) = (a₄, 2)` with `81 * a₄ ≥ 121 * a - 280`
and `a + 4 ≤ a₄`. -/
theorem t_z11_four_step_expansion {a : ℤ} (ha : 11 ≤ a) :
    ∃ a₄ : ℤ, T_Z11^[4] (a, 2) = (a₄, 2) ∧
      81 * a₄ ≥ 121 * a - 280 ∧
      a + 4 ≤ a₄ := by
  rcases t_z11_two_step_expansion ha with ⟨a₂, h2, h9, ha2, _, _⟩
  rcases t_z11_two_step_expansion (by omega : 11 ≤ a₂) with ⟨a₄, h4, h9', ha4, _, _⟩
  refine ⟨a₄, ?_, ?_, by omega⟩
  · have hiter : T_Z11^[4] (a, 2) = T_Z11^[2] (T_Z11^[2] (a, 2)) := rfl
    rw [hiter, h2, T_Z11_neg_iter 2 (a₂, 2), h4]
    simp
  · nlinarith

/-- Exact `2 * n`-step `(11, 2)` glider trajectory with `11 + 2 * n ≤ a` (`(11/9)^n` drift). -/
theorem t_z11_glider_orbit (n : ℕ) :
    ∃ a : ℤ, (11 : ℤ) + 2 * n ≤ a ∧
      (9 : ℤ) ^ n * a ≥ (11 : ℤ) ^ n * 11 - 7 * ((11 : ℤ) ^ n - (9 : ℤ) ^ n) ∧
      (if n % 2 = 0 then T_Z11^[2 * n] (11, 2) = (a, 2)
       else T_Z11^[2 * n] (11, 2) = (-a, -2)) := by
  induction n with
  | zero =>
    refine ⟨11, by omega, by norm_num, by simp⟩
  | succ n ih =>
    rcases ih with ⟨a, h11, hexp, horb⟩
    rcases t_z11_two_step_expansion (by omega : 11 ≤ a) with ⟨a₂, h2, h9, ha2, _, _⟩
    refine ⟨a₂, by omega, ?_, ?_⟩
    · have h9pow : (0 : ℤ) ≤ (9 : ℤ) ^ n := pow_nonneg (by norm_num) n
      have hlhs : (9 : ℤ) ^ (n + 1) * a₂ = (9 : ℤ) ^ n * (9 * a₂) := by ring
      rw [hlhs]
      calc (9 : ℤ) ^ n * (9 * a₂)
          ≥ (9 : ℤ) ^ n * (11 * a - 14) := by gcongr
        _ = 11 * ((9 : ℤ) ^ n * a) - 14 * (9 : ℤ) ^ n := by ring
        _ ≥ 11 * ((11 : ℤ) ^ n * 11 - 7 * ((11 : ℤ) ^ n - (9 : ℤ) ^ n)) - 14 * (9 : ℤ) ^ n := by
            gcongr
        _ = (11 : ℤ) ^ (n + 1) * 11 - 7 * ((11 : ℤ) ^ (n + 1) - (9 : ℤ) ^ (n + 1)) := by ring
    · have hstep : T_Z11^[2 * (n + 1)] (11, 2) = T_Z11^[2] (T_Z11^[2 * n] (11, 2)) := by
        rw [show 2 * (n + 1) = 2 + 2 * n by omega, Function.iterate_add_apply]
      rw [hstep]
      by_cases hn : n % 2 = 0
      · have hn1 : (n + 1) % 2 ≠ 0 := by omega
        simp only [hn, ↓reduceIte] at horb
        simp only [hn1, ↓reduceIte]
        rw [horb, h2]
      · have hn1 : (n + 1) % 2 = 0 := by omega
        simp only [hn, ↓reduceIte] at horb
        simp only [hn1, ↓reduceIte]
        rw [horb, T_Z11_neg_iter 2 (a, 2), h2]
        simp

/-- The `(11, 2)` glider in `ℤ[√-11] mod 3` NEVER hits the `(3)`-division branch (`d₀ = 0`). -/
theorem t_z11_glider_zero_div (k : ℕ) :
    ¬((T_Z11^[k] (11, 2)).1 % 3 = 0 ∧ (T_Z11^[k] (11, 2)).2 % 3 = 0) := by
  rcases t_z11_glider_orbit (k / 2) with ⟨a, _, _, horb⟩
  have hr : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hr with hr0 | hr1
  · rw [show k = 2 * (k / 2) by omega]
    by_cases hp : (k / 2) % 2 = 0
    · simp only [hp, ↓reduceIte] at horb; rw [horb]; omega
    · simp only [hp, ↓reduceIte] at horb; rw [horb]; omega
  · rw [show k = 1 + 2 * (k / 2) by omega, Function.iterate_add_apply, Function.iterate_one]
    by_cases hp : (k / 2) % 2 = 0
    · simp only [hp, ↓reduceIte] at horb
      rw [horb, t_z11_step1_a2]; omega
    · simp only [hp, ↓reduceIte] at horb
      have hneg := T_Z11_neg (a, 2)
      dsimp only at hneg
      rw [horb, hneg, t_z11_step1_a2]
      omega

/-- **Unbounded Norm Divergence in `ℤ[√-11] mod 3` (`t_z11_glider_unbounded`, `[DN3]` + `[DO2]`)**:
starting from `(11, 2)`, `normZ11 (T_Z11^[k] (11, 2))` diverges to `+∞`. -/
theorem t_z11_glider_unbounded (M : ℕ) :
    ∃ k : ℕ, M < (normZ11 (T_Z11^[k] (11, 2))).natAbs := by
  refine ⟨2 * (M + 1), ?_⟩
  rcases t_z11_glider_orbit (M + 1) with ⟨a, ha, _, horb⟩
  have hnorm : normZ11 (T_Z11^[2 * (M + 1)] (11, 2)) = a ^ 2 + 44 := by
    by_cases hp : (M + 1) % 2 = 0
    · simp only [hp, ↓reduceIte] at horb; rw [horb, normZ11]; ring
    · simp only [hp, ↓reduceIte] at horb; rw [horb, normZ11]; ring
  rw [hnorm]
  have haM : (M : ℤ) + 13 ≤ a := by omega
  have hsq : ((M : ℤ) + 13) ^ 2 ≤ a ^ 2 := by nlinarith
  have hlt : (M : ℤ) < a ^ 2 + 44 := by nlinarith
  omega

/-- Exact multiplication & norm `|a^2 - d b^2|` in real quadratic `ℤ[√d]`. -/
def mulZReal (d : ℤ) (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 + d * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def normZReal (d : ℤ) (z : ℤ × ℤ) : ℤ :=
  |z.1 ^ 2 - d * z.2 ^ 2|

theorem normZReal_mul (d : ℤ) (x y : ℤ × ℤ) :
    normZReal d (mulZReal d x y) = normZReal d x * normZReal d y := by
  unfold normZReal mulZReal
  rw [← abs_mul]
  congr 1
  ring

/-- Minimal-norm `mod 3` representatives for real quadratic `ℤ[√10]` (`N = |a^2 - 10 b^2|`). -/
def repMod3Real10 (r1 r2 : ℤ) : ℤ × ℤ :=
  if r2 = 0 then (if r1 = 0 then (0, 0) else if r1 = 1 then (1, 0) else (-1, 0))
  else if r2 = 1 then (if r1 = 0 then (-3, 1) else if r1 = 1 then (-2, 1) else (2, 1))
  else (if r1 = 0 then (-3, -1) else if r1 = 1 then (-2, -1) else (2, -1))

/-- Minimal-norm `mod 3` representatives for real quadratic `ℤ[√11]` (`N = |a^2 - 11 b^2|`). -/
def repMod3Real11 (r1 r2 : ℤ) : ℤ × ℤ :=
  if r2 = 0 then (if r1 = 0 then (0, 0) else if r1 = 1 then (1, 0) else (-1, 0))
  else if r2 = 1 then (if r1 = 0 then (-3, 1) else if r1 = 1 then (4, 1) else (-4, 1))
  else (if r1 = 0 then (-3, -1) else if r1 = 1 then (4, -1) else (-4, -1))

/-- Exact minimal-norm `mod 3` Syracuse-type map in real quadratic `ℤ[√10]`. -/
def T_ZReal10 (z : ℤ × ℤ) : ℤ × ℤ :=
  if z.1 % 3 = 0 ∧ z.2 % 3 = 0 then (z.1 / 3, z.2 / 3)
  else
    let uz := mulZReal 10 (0, 1) z
    let s := repMod3Real10 ((-uz.1) % 3) ((-uz.2) % 3)
    ((uz.1 + s.1) / 3, (uz.2 + s.2) / 3)

/-- Exact minimal-norm `mod 3` Syracuse-type map in real quadratic `ℤ[√11]`. -/
def T_ZReal11 (z : ℤ × ℤ) : ℤ × ℤ :=
  if z.1 % 3 = 0 ∧ z.2 % 3 = 0 then (z.1 / 3, z.2 / 3)
  else
    let uz := mulZReal 11 (0, 1) z
    let s := repMod3Real11 ((-uz.1) % 3) ((-uz.2) % 3)
    ((uz.1 + s.1) / 3, (uz.2 + s.2) / 3)

/-- **Real Quadratic Contrast (`[DP3]`)**:
unlike the divergent `(11, 2)` and `(14, 2)` gliders in imaginary `ℤ[√-11], ℤ[√-10]`, in BOTH
real quadratic rings `ℤ[√10] mod 3` and `ℤ[√11] mod 3`, `(11, 2)` and `(14, 2)` (and units
`(1, 0)`, `(0, 1)`) collapse into tiny finite cycles! -/
theorem real_quad_10_11_mod3_finite_attractors :
    (T_ZReal10 (-1, 0) = (-1, 0) ∧
      T_ZReal10 (11, 2) = (6, 4) ∧ T_ZReal10^[2] (6, 4) = (6, 4) ∧
      T_ZReal10^[5] (14, 2) = (6, 1) ∧ T_ZReal10^[4] (6, 1) = (6, 1)) ∧
    (T_ZReal11 (-1, 0) = (-1, 0) ∧
      T_ZReal11^[2] (0, 1) = (-1, 1) ∧ T_ZReal11^[5] (-1, 1) = (-1, 1) ∧
      T_ZReal11^[7] (11, 2) = (6, 1) ∧ T_ZReal11^[2] (6, 1) = (6, 1)) := by
  decide

end ZSqrt11GliderAndRealContrast

/-!
## §2. Multi-Coset `B_{back}|_{(ℤ/a^m ℤ)^*}` Block-Triangular Nilpotency (`[DM3]`: General `ax ± 1`)
-/

section MultiCosetBackwardNilpotency

/-- `IsOrderOfTwo a d` states that `2` has multiplicative order `d` modulo `a` (`1 ≤ d`,
`(2 : ZMod a)^d = 1`, and the powers `2^1, ..., 2^d` modulo `a` are pairwise distinct). -/
def IsOrderOfTwo (a d : ℕ) : Prop :=
  1 ≤ d ∧ (2 : ZMod a) ^ d = 1 ∧
    ∀ i j : Fin d, (2 : ZMod a) ^ (i.1 + 1) = (2 : ZMod a) ^ (j.1 + 1) → i = j

instance (a d : ℕ) : Decidable (IsOrderOfTwo a d) := by
  unfold IsOrderOfTwo
  infer_instance

/-- Active `2`-coset in `(ℤ/a^m ℤ)^*` for `a * x + b = y * 2^v`: residues `y` whose `mod a` class
multiplies some power `2^s` (`1 ≤ s ≤ d`) to `b` modulo `a`. -/
def IsActiveCoset (a : ℕ) (b : ℤ) (d : ℕ) (y : ZMod (a ^ m)) : Prop :=
  ∃ s : Fin d, (y.val : ZMod a) * (2 : ZMod a) ^ (s.1 + 1) = (b : ZMod a)

instance (a : ℕ) (b : ℤ) (d m : ℕ) (y : ZMod (a ^ m)) :
    Decidable (IsActiveCoset a b d y) := by
  unfold IsActiveCoset
  infer_instance

/-- Inactive unit complement `G_m := (ℤ/a^m ℤ)^* \ A_m`. -/
def IsInactiveUnit (a : ℕ) (b : ℤ) (d : ℕ) {m : ℕ} (y : ZMod (a ^ m)) : Prop :=
  Nat.Coprime y.val a ∧ ¬ IsActiveCoset a b d y

instance (a : ℕ) (b : ℤ) (d m : ℕ) (y : ZMod (a ^ m)) :
    Decidable (IsInactiveUnit a b d y) := by
  unfold IsInactiveUnit
  infer_instance

/-- Truncated geometric weights along arithmetic progressions `v = v₀ + d * j` (`0 ≤ j < N`),
normalized identically to `∑ j < N, wGen N d j = 1`. -/
def wGen (N d j : ℕ) : ℚ :=
  (1 / 2 ^ d : ℚ) ^ j * (1 - (1 / 2 ^ d : ℚ)) / (1 - (1 / 2 ^ d : ℚ) ^ N)

theorem wGen_denom_pos (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    0 < 1 - (1 / 2 ^ d : ℚ) ^ N := by
  have hhalf : (1 / 2 ^ d : ℚ) < 1 := by
    have hp : (1 : ℚ) < (2 : ℚ) ^ d := one_lt_pow₀ (by norm_num) (by omega)
    rw [div_lt_one (by positivity)]
    exact hp
  have hlt : (1 / 2 ^ d : ℚ) ^ N < 1 :=
    pow_lt_one₀ (by positivity) hhalf (by omega)
  linarith

theorem wGen_nonneg (N d j : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) : 0 ≤ wGen N d j := by
  unfold wGen
  have hsub : 0 ≤ 1 - (1 / 2 ^ d : ℚ) := by
    have hp : (1 : ℚ) ≤ (2 : ℚ) ^ d := one_le_pow₀ (by norm_num)
    have hle : (1 / 2 ^ d : ℚ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hp
    linarith
  exact div_nonneg (mul_nonneg (by positivity) hsub) (le_of_lt (wGen_denom_pos N d hN hd))

theorem sum_wGen_eq_one (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    ∑ j ∈ Finset.range N, wGen N d j = 1 := by
  have hgeom : ∀ K : ℕ,
      ∑ j ∈ Finset.range K, (1 / 2 ^ d : ℚ) ^ j * (1 - (1 / 2 ^ d : ℚ)) =
        1 - (1 / 2 ^ d : ℚ) ^ K := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  unfold wGen
  rw [← Finset.sum_div, hgeom N]
  exact div_self (ne_of_gt (wGen_denom_pos N d hN hd))

/-- Unmasked rational backward Syracuse operator for general `(a, b, d, m, N)`.
Summing over `(s, j, ka)` produces `0` identically on every row `y ∉ A_m` (no manual zeroing needed!). -/
def BbackGenRaw (a : ℕ) (b : ℤ) (d m N : ℕ) (y x : ZMod (a ^ m)) : ℚ :=
  ∑ s : Fin d, ∑ j ∈ Finset.range N, ∑ ka ∈ Finset.range a,
    if ((y.val : ZMod a) * (2 : ZMod a) ^ (s.1 + 1) = (b : ZMod a) ∧
        ((((((y.val + ka * a ^ m : ℤ) * 2 ^ ((s.1 + 1) + d * j) - b) / (a : ℤ) : ℤ) :
          ZMod (a ^ m)) = x)))
    then wGen N d j * (1 / (a : ℚ)) else 0

/-- Restriction `B_{back}|_{(ℤ/a^m ℤ)^*}` to units modulo `a^m` (matching `[DM3]`). -/
def BbackGen (a : ℕ) (b : ℤ) (d m N : ℕ) (y x : ZMod (a ^ m)) : ℚ :=
  if Nat.Coprime y.val a ∧ Nat.Coprime x.val a then BbackGenRaw a b d m N y x else 0

theorem BbackGen_nonneg (a : ℕ) (b : ℤ) (d m N : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d)
    (y x : ZMod (a ^ m)) : 0 ≤ BbackGen a b d m N y x := by
  unfold BbackGen BbackGenRaw
  split_ifs
  · refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun ka _ => ?_
    split_ifs
    · exact mul_nonneg (wGen_nonneg N d j hN hd) (by positivity)
    · exact le_refl 0
  · exact le_refl 0

theorem BbackGen_eq_zero_of_not_unit_left (a : ℕ) (b : ℤ) (d m N : ℕ)
    {y : ZMod (a ^ m)} (hy : ¬ Nat.Coprime y.val a) (x : ZMod (a ^ m)) :
    BbackGen a b d m N y x = 0 := by
  unfold BbackGen
  simp [hy]

theorem BbackGen_eq_zero_of_not_unit_right (a : ℕ) (b : ℤ) (d m N : ℕ)
    (y : ZMod (a ^ m)) {x : ZMod (a ^ m)} (hx : ¬ Nat.Coprime x.val a) :
    BbackGen a b d m N y x = 0 := by
  unfold BbackGen
  simp [hx]

/-- **100% Garden-of-Eden Inactive Block (`[Sub_act, Sub_{12}; 0, 0]`, `[DM3]`)**:
for ANY `y` outside the active coset `A_m` (in particular ALL `y ∈ G_m`!), EVERY backward transition
weight in BOTH `BbackGenRaw` and `BbackGen` is identically `0`! -/
theorem BbackGenRaw_eq_zero_of_not_active (a : ℕ) (b : ℤ) (d m N : ℕ)
    {y : ZMod (a ^ m)} (hy : ¬ IsActiveCoset a b d y) (x : ZMod (a ^ m)) :
    BbackGenRaw a b d m N y x = 0 := by
  unfold BbackGenRaw
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun ka _ => ?_
  have hne : (y.val : ZMod a) * (2 : ZMod a) ^ (s.1 + 1) ≠ (b : ZMod a) :=
    fun heq => hy ⟨s, heq⟩
  simp [hne]

theorem BbackGen_goe_row_zero (a : ℕ) (b : ℤ) (d m N : ℕ)
    {y : ZMod (a ^ m)} (hy : ¬ IsActiveCoset a b d y) (x : ZMod (a ^ m)) :
    BbackGen a b d m N y x = 0 := by
  unfold BbackGen
  split_ifs
  · exact BbackGenRaw_eq_zero_of_not_active a b d m N hy x
  · rfl

/-- Active-coset elements are automatically units modulo `a` (hence modulo `a^m`) when `b = 1 ∨ b = -1`. -/
lemma coprime_of_isActiveCoset {a : ℕ} {b : ℤ} {d m : ℕ} (hb : b = 1 ∨ b = -1)
    {y : ZMod (a ^ m)} (hy : IsActiveCoset a b d y) : Nat.Coprime y.val a := by
  rcases hy with ⟨s, hs⟩
  have hunit : IsUnit ((y.val : ℕ) : ZMod a) := by
    refine IsUnit.of_mul_eq_one ((2 : ZMod a) ^ (s.1 + 1) * (b : ZMod a)) ?_
    calc ((y.val : ℕ) : ZMod a) * ((2 : ZMod a) ^ (s.1 + 1) * (b : ZMod a))
        = ((y.val : ZMod a) * (2 : ZMod a) ^ (s.1 + 1)) * (b : ZMod a) := by ring
      _ = (b : ZMod a) * (b : ZMod a) := by rw [hs]
      _ = 1 := by
        rcases hb with rfl | rfl
        · norm_num
        · norm_num
  rw [ZMod.isUnit_iff_coprime] at hunit
  exact hunit

/-- Finite-matrix multiplication over any finite index type `n`. -/
def matMulQ {n : Type*} [Fintype n] (A B : n → n → ℚ) (y x : n) : ℚ :=
  ∑ z : n, A y z * B z x

def matPowQ {n : Type*} [Fintype n] [DecidableEq n] (A : n → n → ℚ) : ℕ → n → n → ℚ
  | 0 => fun y x => if y = x then 1 else 0
  | k + 1 => matMulQ (matPowQ A k) A

def matVecQ {n : Type*} [Fintype n] (A : n → n → ℚ) (v : n → ℚ) (y : n) : ℚ :=
  ∑ x : n, A y x * v x

def vecMatQ {n : Type*} [Fintype n] (v : n → ℚ) (A : n → n → ℚ) (x : n) : ℚ :=
  ∑ y : n, v y * A y x

def matTransposeQ {n : Type*} (A : n → n → ℚ) (x y : n) : ℚ := A y x

theorem matMulQ_assoc {n : Type*} [Fintype n] (A B C : n → n → ℚ) :
    matMulQ (matMulQ A B) C = matMulQ A (matMulQ B C) := by
  funext y x
  unfold matMulQ
  calc ∑ z : n, (∑ w : n, A y w * B w z) * C z x
      = ∑ z : n, ∑ w : n, (A y w * B w z) * C z x := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ w : n, ∑ z : n, A y w * (B w z * C z x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => by ring
    _ = ∑ w : n, A y w * ∑ z : n, B w z * C z x := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Finset.mul_sum]

theorem matPowQ_one {n : Type*} [Fintype n] [DecidableEq n] (A : n → n → ℚ) :
    matPowQ A 1 = A := by
  funext y x
  simp [matPowQ, matMulQ]

theorem matPowQ_succ_left {n : Type*} [Fintype n] [DecidableEq n] (A : n → n → ℚ) (k : ℕ) :
    matPowQ A (k + 1) = matMulQ A (matPowQ A k) := by
  induction k with
  | zero =>
    rw [matPowQ_one]
    funext y x
    simp [matPowQ, matMulQ]
  | succ k ih =>
    calc matPowQ A (k + 2)
        = matMulQ (matPowQ A (k + 1)) A := rfl
      _ = matMulQ (matMulQ A (matPowQ A k)) A := by rw [ih]
      _ = matMulQ A (matMulQ (matPowQ A k) A) := matMulQ_assoc A (matPowQ A k) A
      _ = matMulQ A (matPowQ A (k + 1)) := rfl

theorem matPowQ_transpose {n : Type*} [Fintype n] [DecidableEq n] (A : n → n → ℚ) (k : ℕ) :
    matPowQ (matTransposeQ A) k = matTransposeQ (matPowQ A k) := by
  induction k with
  | zero =>
    funext x y
    simp only [matPowQ, matTransposeQ]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  | succ k ih =>
    funext x y
    calc matPowQ (matTransposeQ A) (k + 1) x y
        = matMulQ (matTransposeQ A) (matPowQ (matTransposeQ A) k) x y := by
            rw [matPowQ_succ_left]
      _ = ∑ z : n, matPowQ A k y z * A z x := by
            unfold matMulQ
            rw [ih]
            refine Finset.sum_congr rfl fun z _ => ?_
            unfold matTransposeQ
            ring
      _ = matPowQ A (k + 1) y x := rfl

theorem bbackGen_pow_goe_row_zero (a : ℕ) [NeZero a] (b : ℤ) (d m N k : ℕ) (hk : 1 ≤ k)
    {y : ZMod (a ^ m)} (hy : ¬ IsActiveCoset a b d y) (x : ZMod (a ^ m)) :
    matPowQ (BbackGen a b d m N) k y x = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [matPowQ_succ_left]
    unfold matMulQ
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [BbackGen_goe_row_zero a b d m N hy z, zero_mul]

theorem bbackGen_pow_eq_zero_left (a : ℕ) [NeZero a] (b : ℤ) (d m N k : ℕ) (hk : 1 ≤ k)
    {y : ZMod (a ^ m)} (hy : ¬ Nat.Coprime y.val a) (x : ZMod (a ^ m)) :
    matPowQ (BbackGen a b d m N) k y x = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [matPowQ_succ_left]
    unfold matMulQ
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [BbackGen_eq_zero_of_not_unit_left a b d m N hy z, zero_mul]

theorem bbackGen_pow_eq_zero_right (a : ℕ) [NeZero a] (b : ℤ) (d m N k : ℕ) (hk : 1 ≤ k)
    (y : ZMod (a ^ m)) {x : ZMod (a ^ m)} (hx : ¬ Nat.Coprime x.val a) :
    matPowQ (BbackGen a b d m N) k y x = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    unfold matPowQ matMulQ
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [BbackGen_eq_zero_of_not_unit_right a b d m N z hx, mul_zero]

/-- Exact `a`-adic digit-lift bijection `ZMod (a^m) × Fin a ≃ ZMod (a^{m+1})` for all `a ≥ 1`. -/
def zmodSplitEquivGen (a m : ℕ) (ha : 1 ≤ a) : ZMod (a ^ m) × Fin a ≃ ZMod (a ^ (m + 1)) where
  toFun p := ((p.1.val + p.2.1 * a ^ m : ℕ) : ZMod (a ^ (m + 1)))
  invFun z :=
    (((z.val : ℕ) : ZMod (a ^ m)),
      ⟨z.val / a ^ m,
        Nat.div_lt_of_lt_mul (by
          have h2 : NeZero (a ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by omega)⟩
          calc z.val < a ^ (m + 1) := @ZMod.val_lt _ h2 z
            _ = a ^ m * a := by ring)⟩)
  left_inv p := by
    rcases p with ⟨y, ka⟩
    have h1 : NeZero (a ^ m) := ⟨pow_ne_zero m (by omega)⟩
    have hy : y.val < a ^ m := @ZMod.val_lt _ h1 y
    have hka : ka.1 < a := ka.2
    have hlt : y.val + ka.1 * a ^ m < a ^ (m + 1) := by
      have : a ^ (m + 1) = a * a ^ m := by ring
      nlinarith
    have hval : ((y.val + ka.1 * a ^ m : ℕ) : ZMod (a ^ (m + 1))).val = y.val + ka.1 * a ^ m := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    ext
    · dsimp
      rw [hval, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      exact @ZMod.natCast_zmod_val _ h1 y
    · dsimp
      rw [hval]
      have hpos : 0 < a ^ m := pow_pos (by omega) m
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hy, zero_add]
  right_inv z := by
    have h2 : NeZero (a ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by omega)⟩
    have hmod : (((z.val : ℕ) : ZMod (a ^ m))).val = z.val % a ^ m := ZMod.val_natCast _ _
    dsimp
    rw [hmod, mul_comm (z.val / a ^ m), Nat.mod_add_div]
    exact @ZMod.natCast_zmod_val _ h2 z

/-- Natural projection `ZMod (a^{m+1}) →+* ZMod (a^m)`. -/
def projModGen (a m : ℕ) : ZMod (a ^ (m + 1)) →+* ZMod (a ^ m) :=
  ZMod.castHom (Nat.pow_dvd_pow a (Nat.le_succ m)) (ZMod (a ^ m))

private lemma projModGen_split (a m : ℕ) (ha : 1 ≤ a) (p : ZMod (a ^ m) × Fin a) :
    projModGen a m (zmodSplitEquivGen a m ha p) = p.1 := by
  have h1 : NeZero (a ^ m) := ⟨pow_ne_zero m (by omega)⟩
  dsimp [zmodSplitEquivGen]
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  exact @ZMod.natCast_zmod_val _ h1 p.1

private lemma zmodSplitGen_val (a m : ℕ) (ha : 1 ≤ a) (p : ZMod (a ^ m) × Fin a) :
    (zmodSplitEquivGen a m ha p).val = p.1.val + p.2.1 * a ^ m := by
  have h1 : NeZero (a ^ m) := ⟨pow_ne_zero m (by omega)⟩
  have hp : p.1.val < a ^ m := @ZMod.val_lt _ h1 p.1
  have hk : p.2.1 < a := p.2.2
  have hlt : p.1.val + p.2.1 * a ^ m < a ^ (m + 1) := by
    have : a ^ (m + 1) = a * a ^ m := by ring
    nlinarith
  dsimp [zmodSplitEquivGen]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private lemma zmod_gen_eq_b_plus_a_mul_iff (a : ℕ) (b : ℤ) (d m : ℕ)
    (ha : 3 ≤ a) (hm : 1 ≤ m) (hd2 : (2 : ZMod a) ^ d = 1)
    (z : ZMod (a ^ (m + 1))) (x : ZMod (a ^ m)) (s : Fin d) (j : ℕ) :
    ((((projModGen a m z).val : ZMod a) * (2 : ZMod a) ^ (s.1 + 1) = (b : ZMod a)) ∧
        ((((((z.val : ℤ) * 2 ^ ((s.1 + 1) + d * j) - b) / (a : ℤ) : ℤ) : ZMod (a ^ m)) = x))) ↔
      z * (2 : ZMod (a ^ (m + 1))) ^ ((s.1 + 1) + d * j) =
        (a : ZMod (a ^ (m + 1))) * (x.val : ZMod (a ^ (m + 1))) + (b : ZMod (a ^ (m + 1))) := by
  have h1 : NeZero (a ^ m) := ⟨pow_ne_zero m (by omega)⟩
  have h2 : NeZero (a ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by omega)⟩
  have h_am : a ∣ a ^ m := dvd_pow_self a (by omega)
  let π1 : ZMod (a ^ m) →+* ZMod a := ZMod.castHom h_am (ZMod a)
  have hproj_a : ((projModGen a m z).val : ZMod a) = ((z.val : ℕ) : ZMod a) := by
    have hp : projModGen a m z = ((z.val : ℕ) : ZMod (a ^ m)) := by
      calc projModGen a m z = projModGen a m ((z.val : ℕ) : ZMod (a ^ (m + 1))) := by
            rw [@ZMod.natCast_zmod_val _ h2 z]
        _ = ((z.val : ℕ) : ZMod (a ^ m)) := map_natCast _ _
    have hπ := congrArg π1 hp
    rw [map_natCast] at hπ
    have hπ' : π1 (projModGen a m z) = (((projModGen a m z).val : ℕ) : ZMod a) := by
      calc π1 (projModGen a m z) = π1 (((projModGen a m z).val : ℕ) : ZMod (a ^ m)) := by
            rw [@ZMod.natCast_zmod_val _ h1 (projModGen a m z)]
        _ = (((projModGen a m z).val : ℕ) : ZMod a) := map_natCast _ _
    exact hπ'.symm.trans hπ
  have h2pow : (2 : ZMod a) ^ ((s.1 + 1) + d * j) = (2 : ZMod a) ^ (s.1 + 1) := by
    rw [pow_add, pow_mul, hd2, one_pow, mul_one]
  set r := (s.1 + 1) + d * j
  let π2 : ZMod (a ^ (m + 1)) →+* ZMod a :=
    ZMod.castHom (dvd_pow_self a (Nat.succ_ne_zero m)) (ZMod a)
  constructor
  · rintro ⟨hys, hqx⟩
    have hzdvd : (a : ℤ) ∣ ((z.val : ℤ) * 2 ^ r - b) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [← hproj_a, h2pow, hys, sub_self]
    rcases hzdvd with ⟨q, hq⟩
    have hqx' : (q : ZMod (a ^ m)) = x := by
      have hdiv : ((z.val : ℤ) * 2 ^ r - b) / (a : ℤ) = q := by
        rw [hq, mul_comm (a : ℤ) q, Int.mul_ediv_cancel _ (by omega)]
      rwa [hdiv] at hqx
    have hq_sub : ((q - (x.val : ℤ) : ℤ) : ZMod (a ^ m)) = 0 := by
      simp only [Int.cast_sub, Int.cast_natCast, hqx', @ZMod.natCast_zmod_val _ h1 x, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hq_sub
    rcases hq_sub with ⟨t, ht⟩
    have hz_int : (z.val : ℤ) * 2 ^ r - ((a : ℤ) * (x.val : ℤ) + b) =
        ((a ^ (m + 1) : ℕ) : ℤ) * t := by
      have hq' : q - (x.val : ℤ) = ((a ^ m : ℕ) : ℤ) * t := ht
      calc (z.val : ℤ) * 2 ^ r - ((a : ℤ) * (x.val : ℤ) + b)
          = ((z.val : ℤ) * 2 ^ r - b) - (a : ℤ) * (x.val : ℤ) := by ring
        _ = (a : ℤ) * (q - (x.val : ℤ)) := by rw [hq]; ring
        _ = (a : ℤ) * (((a ^ m : ℕ) : ℤ) * t) := by rw [hq']
        _ = ((a ^ (m + 1) : ℕ) : ℤ) * t := by push_cast; ring
    have hmod : (((z.val : ℤ) * 2 ^ r - ((a : ℤ) * (x.val : ℤ) + b) : ℤ) :
        ZMod (a ^ (m + 1))) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨t, hz_int⟩
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat,
      Int.cast_add] at hmod
    rw [@ZMod.natCast_zmod_val _ h2 z] at hmod
    exact sub_eq_zero.mp hmod
  · intro hz
    have hmod_a := congrArg π2 hz
    simp only [map_mul, map_add, map_pow, map_natCast, map_intCast, map_ofNat] at hmod_a
    have hπz : π2 z = ((z.val : ℕ) : ZMod a) := by
      calc π2 z = π2 ((z.val : ℕ) : ZMod (a ^ (m + 1))) := by
            rw [@ZMod.natCast_zmod_val _ h2 z]
        _ = ((z.val : ℕ) : ZMod a) := map_natCast _ _
    have hπa : ((a : ℕ) : ZMod a) = 0 := ZMod.natCast_self a
    rw [hπz, hπa, zero_mul, zero_add] at hmod_a
    have hys : ((projModGen a m z).val : ZMod a) * (2 : ZMod a) ^ (s.1 + 1) = (b : ZMod a) := by
      rw [hproj_a, ← h2pow]
      exact hmod_a
    refine ⟨hys, ?_⟩
    have hcast_eq : (((z.val : ℤ) * 2 ^ r - ((a : ℤ) * (x.val : ℤ) + b) : ℤ) :
        ZMod (a ^ (m + 1))) = 0 := by
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat,
        Int.cast_add]
      rw [@ZMod.natCast_zmod_val _ h2 z, hz, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcast_eq
    rcases hcast_eq with ⟨t, ht⟩
    have hzdvd : (a : ℤ) ∣ ((z.val : ℤ) * 2 ^ r - b) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [← hproj_a, h2pow, hys, sub_self]
    rcases hzdvd with ⟨q, hq⟩
    have hdiv : ((z.val : ℤ) * 2 ^ r - b) / (a : ℤ) = q := by
      rw [hq, mul_comm (a : ℤ) q, Int.mul_ediv_cancel _ (by omega)]
    rw [hdiv]
    have ha_mul : (a : ℤ) * (q - (x.val : ℤ)) = (a : ℤ) * (((a ^ m : ℕ) : ℤ) * t) := by
      have hq' : (z.val : ℤ) * 2 ^ r - b = (a : ℤ) * q := hq
      calc (a : ℤ) * (q - (x.val : ℤ))
          = (a : ℤ) * q - (a : ℤ) * (x.val : ℤ) := by ring
        _ = ((z.val : ℤ) * 2 ^ r - b) - (a : ℤ) * (x.val : ℤ) := by rw [← hq']
        _ = (z.val : ℤ) * 2 ^ r - ((a : ℤ) * (x.val : ℤ) + b) := by ring
        _ = ((a ^ (m + 1) : ℕ) : ℤ) * t := ht
        _ = (a : ℤ) * (((a ^ m : ℕ) : ℤ) * t) := by push_cast; ring
    have hcancel : q - (x.val : ℤ) = ((a ^ m : ℕ) : ℤ) * t :=
      mul_left_cancel₀ (by omega : (a : ℤ) ≠ 0) ha_mul
    have hq_mod : ((q - (x.val : ℤ) : ℤ) : ZMod (a ^ m)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨t, hcancel⟩
    simp only [Int.cast_sub, Int.cast_natCast, @ZMod.natCast_zmod_val _ h1 x] at hq_mod
    exact sub_eq_zero.mp hq_mod

/-- Unique preimage in `ZMod (a^{m+1})` solving `z * 2^r = a * x.val + b`. -/
def preZGen (a : ℕ) (b : ℤ) (m r : ℕ) (x : ZMod (a ^ m)) : ZMod (a ^ (m + 1)) :=
  ((a : ZMod (a ^ (m + 1))) * (x.val : ZMod (a ^ (m + 1))) + (b : ZMod (a ^ (m + 1)))) *
    ((2 : ZMod (a ^ (m + 1)))⁻¹) ^ r

private lemma zmod_two_mul_inv_pow {a n : ℕ} (ha_odd : a % 2 = 1) :
    (2 : ZMod (a ^ n)) * (2 : ZMod (a ^ n))⁻¹ = 1 := by
  have hcop : Nat.Coprime 2 a := by
    rw [Nat.coprime_comm]
    exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ha_odd)
  exact ZMod.coe_mul_inv_eq_one 2 (Nat.Coprime.pow_right n hcop)

private lemma preZGen_unique_eq (a : ℕ) (ha_odd : a % 2 = 1) (b : ℤ) (m r : ℕ)
    (x : ZMod (a ^ m)) (z : ZMod (a ^ (m + 1))) :
    (z * (2 : ZMod (a ^ (m + 1))) ^ r =
        (a : ZMod (a ^ (m + 1))) * (x.val : ZMod (a ^ (m + 1))) + (b : ZMod (a ^ (m + 1)))) ↔
      z = preZGen a b m r x := by
  have h2 : (2 : ZMod (a ^ (m + 1))) ^ r * ((2 : ZMod (a ^ (m + 1)))⁻¹) ^ r = 1 := by
    rw [← mul_pow, zmod_two_mul_inv_pow ha_odd, one_pow]
  constructor
  · intro hz
    have hmul := congrArg (· * ((2 : ZMod (a ^ (m + 1)))⁻¹) ^ r) hz
    rw [mul_assoc, h2, mul_one] at hmul
    exact hmul
  · intro hz
    rw [hz, preZGen, mul_assoc, mul_comm (((2 : ZMod (a ^ (m + 1)))⁻¹) ^ r), h2, mul_one]

/-- Every lifted preimage projects into the active coset `A_m` (and hence is a unit mod `a^m`). -/
lemma projModGen_preZGen_active (a : ℕ) (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (b : ℤ)
    (d m : ℕ) (hm : 1 ≤ m) (hd2 : (2 : ZMod a) ^ d = 1)
    (s : Fin d) (j : ℕ) (x : ZMod (a ^ m)) :
    IsActiveCoset a b d (projModGen a m (preZGen a b m ((s.1 + 1) + d * j) x)) := by
  have hiff := zmod_gen_eq_b_plus_a_mul_iff a b d m ha hm hd2
    (preZGen a b m ((s.1 + 1) + d * j) x) x s j
  have huniq := (preZGen_unique_eq a ha_odd b m ((s.1 + 1) + d * j) x
    (preZGen a b m ((s.1 + 1) + d * j) x)).mpr rfl
  exact ⟨s, (hiff.mpr huniq).1⟩

/-- **Core Collapsed Left-Action Formula for General `(a, b, d, m, N)`**:
for ANY odd `a ≥ 3`, `b ∈ {1, -1}`, `d ≥ 1` with `(2 : ZMod a)^d = 1`, and ANY unit
`x ∈ (ℤ/a^m ℤ)^*`, summing `f y * BbackGen a b d m N y x` collapses via `zmodSplitEquivGen`
to `∑ s : Fin d, ∑ j < N, f (projModGen (preZGen ...)) * (wGen N d j / a)`. -/
theorem vecMat_BbackGen_eq (a : ℕ) [NeZero a] (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (b : ℤ)
    (hb : b = 1 ∨ b = -1) (d m N : ℕ) (hm : 1 ≤ m) (_hd : 1 ≤ d) (hd2 : (2 : ZMod a) ^ d = 1)
    (f : ZMod (a ^ m) → ℚ) {x : ZMod (a ^ m)} (hx : Nat.Coprime x.val a) :
    vecMatQ f (BbackGen a b d m N) x =
      ∑ s : Fin d, ∑ j ∈ Finset.range N,
        f (projModGen a m (preZGen a b m ((s.1 + 1) + d * j) x)) *
          (wGen N d j * (1 / (a : ℚ))) := by
  have h_act : ∀ (y : ZMod (a ^ m)) (s : Fin d),
      (y.val : ZMod a) * (2 : ZMod a) ^ (s.1 + 1) = (b : ZMod a) → Nat.Coprime y.val a :=
    fun y s hys => coprime_of_isActiveCoset hb ⟨s, hys⟩
  unfold vecMatQ BbackGen BbackGenRaw
  have hterm : ∀ y : ZMod (a ^ m),
      f y * (if Nat.Coprime y.val a ∧ Nat.Coprime x.val a then
          ∑ s : Fin d, ∑ j ∈ Finset.range N, ∑ ka ∈ Finset.range a,
            if ((y.val : ZMod a) * (2 : ZMod a) ^ (s.1 + 1) = (b : ZMod a) ∧
                ((((((y.val + ka * a ^ m : ℤ) * 2 ^ ((s.1 + 1) + d * j) - b) / (a : ℤ) : ℤ) :
                  ZMod (a ^ m)) = x)))
            then wGen N d j * (1 / (a : ℚ)) else 0
        else 0) =
      ∑ s : Fin d, ∑ j ∈ Finset.range N, ∑ ka : Fin a,
        if ((y.val : ZMod a) * (2 : ZMod a) ^ (s.1 + 1) = (b : ZMod a) ∧
            ((((((y.val + ka.1 * a ^ m : ℤ) * 2 ^ ((s.1 + 1) + d * j) - b) / (a : ℤ) : ℤ) :
              ZMod (a ^ m)) = x)))
        then f y * (wGen N d j * (1 / (a : ℚ))) else 0 := by
    intro y
    by_cases hy : Nat.Coprime y.val a
    · split_ifs with hc
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun ka _ => ?_
        split_ifs <;> ring
      · exact absurd ⟨hy, hx⟩ hc
    · split_ifs with hc
      · exact absurd hc.1 hy
      · rw [mul_zero]
        symm
        refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun j _ =>
          Finset.sum_eq_zero fun ka _ => ?_
        split_ifs with h
        · exact absurd (h_act y s h.1) hy
        · rfl
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fintype.sum_prod_type']
  rw [Fintype.sum_equiv (zmodSplitEquivGen a m (by omega))
    (fun p : ZMod (a ^ m) × Fin a =>
      if ((p.1.val : ZMod a) * (2 : ZMod a) ^ (s.1 + 1) = (b : ZMod a) ∧
          ((((((p.1.val + p.2.1 * a ^ m : ℤ) * 2 ^ ((s.1 + 1) + d * j) - b) / (a : ℤ) : ℤ) :
            ZMod (a ^ m)) = x)))
      then f p.1 * (wGen N d j * (1 / (a : ℚ))) else 0)
    (fun z : ZMod (a ^ (m + 1)) =>
      if z = preZGen a b m ((s.1 + 1) + d * j) x
      then f (projModGen a m z) * (wGen N d j * (1 / (a : ℚ))) else 0)
    (fun p => by
      have hp := projModGen_split a m (by omega) p
      have hv := zmodSplitGen_val a m (by omega) p
      have hiff := zmod_gen_eq_b_plus_a_mul_iff a b d m ha hm hd2
        (zmodSplitEquivGen a m (by omega) p) x s j
      have huniq := preZGen_unique_eq a ha_odd b m ((s.1 + 1) + d * j) x
        (zmodSplitEquivGen a m (by omega) p)
      rw [hp] at hiff ⊢
      have hcast : ((p.1.val + p.2.1 * a ^ m : ℕ) : ℤ) = (p.1.val : ℤ) + (p.2.1 : ℤ) * (a ^ m : ℤ) := by
        push_cast; ring
      rw [hv] at hiff
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hiff
      simp_rw [hiff, huniq])]
  simp

/-- **Constant Unit Column Sum `d / a` (`[DM3]`)**:
for ALL odd `a ≥ 3`, `b ∈ {1, -1}`, order `d ≥ 1`, `m ≥ 1`, `N ≥ 1`, and ALL units `x ∈ (ℤ/a^m ℤ)^*`
(BOTH active and inactive units!), `∑ y, BbackGen a b d m N y x = d / a`. -/
theorem bbackGen_col_sum (a : ℕ) [NeZero a] (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (b : ℤ)
    (hb : b = 1 ∨ b = -1) (d m N : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hd2 : (2 : ZMod a) ^ d = 1) {x : ZMod (a ^ m)} (hx : Nat.Coprime x.val a) :
    ∑ y : ZMod (a ^ m), BbackGen a b d m N y x = (d : ℚ) / (a : ℚ) := by
  have hvec := vecMat_BbackGen_eq a ha ha_odd b hb d m N hm hd hd2 (fun _ => (1 : ℚ)) hx
  unfold vecMatQ at hvec
  simp only [one_mul] at hvec
  rw [hvec]
  have hw : ∀ s : Fin d, ∑ j ∈ Finset.range N, wGen N d j * (1 / (a : ℚ)) = (1 / (a : ℚ)) := by
    intro s
    rw [← Finset.sum_mul, sum_wGen_eq_one N d hN hd, one_mul]
  calc ∑ s : Fin d, ∑ j ∈ Finset.range N, wGen N d j * (1 / (a : ℚ))
      = ∑ _s : Fin d, (1 / (a : ℚ)) := Finset.sum_congr rfl fun s _ => hw s
    _ = (d : ℚ) / (a : ℚ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem bbackGen_pow_col_sum (a : ℕ) [NeZero a] (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (b : ℤ)
    (hb : b = 1 ∨ b = -1) (d m N k : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hd2 : (2 : ZMod a) ^ d = 1) {x : ZMod (a ^ m)} (hx : Nat.Coprime x.val a) :
    ∑ y : ZMod (a ^ m), matPowQ (BbackGen a b d m N) k y x = ((d : ℚ) / (a : ℚ)) ^ k := by
  induction k generalizing x with
  | zero =>
    simp [matPowQ]
  | succ k ih =>
    calc ∑ y : ZMod (a ^ m), matPowQ (BbackGen a b d m N) (k + 1) y x
        = ∑ y : ZMod (a ^ m), ∑ z : ZMod (a ^ m),
            matPowQ (BbackGen a b d m N) k y z * BbackGen a b d m N z x := rfl
      _ = ∑ z : ZMod (a ^ m), (∑ y : ZMod (a ^ m),
            matPowQ (BbackGen a b d m N) k y z) * BbackGen a b d m N z x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ z : ZMod (a ^ m), ((d : ℚ) / (a : ℚ)) ^ k * BbackGen a b d m N z x := by
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : Nat.Coprime z.val a
          · rw [ih hz]
          · rw [BbackGen_eq_zero_of_not_unit_left a b d m N hz x, mul_zero, mul_zero]
      _ = ((d : ℚ) / (a : ℚ)) ^ k * ∑ z : ZMod (a ^ m), BbackGen a b d m N z x := by
          rw [← Finset.mul_sum]
      _ = ((d : ℚ) / (a : ℚ)) ^ (k + 1) := by
          rw [bbackGen_col_sum a ha ha_odd b hb d m N hm hd hN hd2 hx, pow_succ]

/-- `PeriodicModGen a m k f` asserts that `f` depends on unit arguments `x ∈ (ℤ/a^m ℤ)^*` only
through `x.val % a^k`. -/
def PeriodicModGen (a m k : ℕ) (f : ZMod (a ^ m) → ℚ) : Prop :=
  ∀ x₁ x₂ : ZMod (a ^ m), Nat.Coprime x₁.val a → Nat.Coprime x₂.val a →
    x₁.val % a ^ k = x₂.val % a ^ k → f x₁ = f x₂

private lemma preZGen_projModGen_mod_pow (a : ℕ) (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (b : ℤ)
    (hb : b = 1 ∨ b = -1) (d m k : ℕ) (_hd : 1 ≤ d) (hd2 : (2 : ZMod a) ^ d = 1)
    (hk : k + 1 ≤ m) (s : Fin d) (j : ℕ) {x₁ x₂ : ZMod (a ^ m)}
    (hmod : x₁.val % a ^ k = x₂.val % a ^ k) :
    Nat.Coprime (projModGen a m (preZGen a b m ((s.1 + 1) + d * j) x₁)).val a ∧
      Nat.Coprime (projModGen a m (preZGen a b m ((s.1 + 1) + d * j) x₂)).val a ∧
      (projModGen a m (preZGen a b m ((s.1 + 1) + d * j) x₁)).val % a ^ (k + 1) =
        (projModGen a m (preZGen a b m ((s.1 + 1) + d * j) x₂)).val % a ^ (k + 1) := by
  have hm : 1 ≤ m := by omega
  have h1 : NeZero (a ^ m) := ⟨pow_ne_zero m (by omega)⟩
  have h2 : NeZero (a ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by omega)⟩
  have h_d : a ^ (k + 1) ∣ a ^ (m + 1) := Nat.pow_dvd_pow a (by omega)
  have h_m : a ^ (k + 1) ∣ a ^ m := Nat.pow_dvd_pow a hk
  have hc1 : Nat.Coprime (projModGen a m (preZGen a b m ((s.1 + 1) + d * j) x₁)).val a :=
    coprime_of_isActiveCoset hb (projModGen_preZGen_active a ha ha_odd b d m hm hd2 s j x₁)
  have hc2 : Nat.Coprime (projModGen a m (preZGen a b m ((s.1 + 1) + d * j) x₂)).val a :=
    coprime_of_isActiveCoset hb (projModGen_preZGen_active a ha ha_odd b d m hm hd2 s j x₂)
  refine ⟨hc1, hc2, ?_⟩
  have hcast : ∀ x : ZMod (a ^ m),
      (projModGen a m (preZGen a b m ((s.1 + 1) + d * j) x)).val % a ^ (k + 1) =
        (preZGen a b m ((s.1 + 1) + d * j) x).val % a ^ (k + 1) := by
    intro x
    have hp : projModGen a m (preZGen a b m ((s.1 + 1) + d * j) x) =
        (((preZGen a b m ((s.1 + 1) + d * j) x).val : ℕ) : ZMod (a ^ m)) := by
      calc projModGen a m (preZGen a b m ((s.1 + 1) + d * j) x)
          = projModGen a m (((preZGen a b m ((s.1 + 1) + d * j) x).val : ℕ) : ZMod (a ^ (m + 1))) := by
              rw [@ZMod.natCast_zmod_val _ h2 (preZGen a b m ((s.1 + 1) + d * j) x)]
        _ = (((preZGen a b m ((s.1 + 1) + d * j) x).val : ℕ) : ZMod (a ^ m)) := map_natCast _ _
    rw [hp, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h_m]
  rw [hcast x₁, hcast x₂]
  let ψ : ZMod (a ^ (m + 1)) →+* ZMod (a ^ (k + 1)) :=
    ZMod.castHom h_d (ZMod (a ^ (k + 1)))
  have hax : (a : ZMod (a ^ (k + 1))) * (x₁.val : ZMod (a ^ (k + 1))) + (b : ZMod (a ^ (k + 1))) =
      (a : ZMod (a ^ (k + 1))) * (x₂.val : ZMod (a ^ (k + 1))) + (b : ZMod (a ^ (k + 1))) := by
    have hdiff : (((a : ℤ) * ((x₁.val : ℤ) - (x₂.val : ℤ)) : ℤ) : ZMod (a ^ (k + 1))) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hdiv : ((a ^ k : ℕ) : ℤ) ∣ ((x₁.val : ℤ) - (x₂.val : ℤ)) := by
        have hnat : ((x₁.val : ℤ) - (x₂.val : ℤ)) =
            ((a ^ k : ℕ) : ℤ) * ((x₁.val / a ^ k : ℕ) - (x₂.val / a ^ k : ℕ)) := by
          have h1e : x₁.val = x₁.val % a ^ k + (x₁.val / a ^ k) * a ^ k := by
            rw [mul_comm (x₁.val / a ^ k), Nat.mod_add_div]
          have h2e : x₂.val = x₂.val % a ^ k + (x₂.val / a ^ k) * a ^ k := by
            rw [mul_comm (x₂.val / a ^ k), Nat.mod_add_div]
          have hz1 : (x₁.val : ℤ) = ((x₁.val % a ^ k : ℕ) : ℤ) +
              ((x₁.val / a ^ k : ℕ) : ℤ) * ((a ^ k : ℕ) : ℤ) := by
            exact_mod_cast h1e
          have hz2 : (x₂.val : ℤ) = ((x₂.val % a ^ k : ℕ) : ℤ) +
              ((x₂.val / a ^ k : ℕ) : ℤ) * ((a ^ k : ℕ) : ℤ) := by
            exact_mod_cast h2e
          rw [hz1, hz2, hmod]
          ring
        exact ⟨_, hnat⟩
      rcases hdiv with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      calc (a : ℤ) * ((x₁.val : ℤ) - (x₂.val : ℤ))
          = (a : ℤ) * (((a ^ k : ℕ) : ℤ) * t) := by rw [ht]
        _ = ((a ^ (k + 1) : ℕ) : ℤ) * t := by push_cast; ring
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] at hdiff
    have heq : (a : ZMod (a ^ (k + 1))) * (x₁.val : ZMod (a ^ (k + 1))) =
        (a : ZMod (a ^ (k + 1))) * (x₂.val : ZMod (a ^ (k + 1))) := by
      have : (a : ZMod (a ^ (k + 1))) * ((x₁.val : ZMod (a ^ (k + 1))) -
          (x₂.val : ZMod (a ^ (k + 1)))) = 0 := hdiff
      calc (a : ZMod (a ^ (k + 1))) * (x₁.val : ZMod (a ^ (k + 1)))
          = (a : ZMod (a ^ (k + 1))) * ((x₁.val : ZMod (a ^ (k + 1))) -
              (x₂.val : ZMod (a ^ (k + 1)))) +
            (a : ZMod (a ^ (k + 1))) * (x₂.val : ZMod (a ^ (k + 1))) := by ring
        _ = (a : ZMod (a ^ (k + 1))) * (x₂.val : ZMod (a ^ (k + 1))) := by rw [this, zero_add]
    rw [heq]
  have hψ : ψ (preZGen a b m ((s.1 + 1) + d * j) x₁) =
      ψ (preZGen a b m ((s.1 + 1) + d * j) x₂) := by
    unfold preZGen
    simp only [map_mul, map_add, map_pow, map_natCast, map_intCast]
    rw [hax]
  have hval_eq : ∀ z : ZMod (a ^ (m + 1)), (ψ z).val = z.val % a ^ (k + 1) := by
    intro z
    have hψz : ψ z = ((z.val : ℕ) : ZMod (a ^ (k + 1))) := by
      calc ψ z = ψ ((z.val : ℕ) : ZMod (a ^ (m + 1))) := by
            rw [@ZMod.natCast_zmod_val _ h2 z]
        _ = ((z.val : ℕ) : ZMod (a ^ (k + 1))) := map_natCast _ _
    rw [hψz, ZMod.val_natCast]
  have hv := congrArg ZMod.val hψ
  rwa [hval_eq, hval_eq] at hv

/-- **`a`-Adic Digit-Stripping Periodicity Reduction (`[DM3]`)**:
if `f` depends only on `x mod a^{k+1}`, then `vecMatQ f (BbackGen ...)` depends only on `x mod a^k`. -/
theorem bbackGen_step_periodicModGen (a : ℕ) [NeZero a] (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (b : ℤ)
    (hb : b = 1 ∨ b = -1) (d m N k : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hd2 : (2 : ZMod a) ^ d = 1) (hk : k + 1 ≤ m)
    {f : ZMod (a ^ m) → ℚ} (hf : PeriodicModGen a m (k + 1) f) :
    PeriodicModGen a m k (vecMatQ f (BbackGen a b d m N)) := by
  intro x₁ x₂ hx1 hx2 hmod
  rw [vecMat_BbackGen_eq a ha ha_odd b hb d m N hm hd hd2 f hx1,
    vecMat_BbackGen_eq a ha ha_odd b hb d m N hm hd hd2 f hx2]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
  have hpr := preZGen_projModGen_mod_pow a ha ha_odd b hb d m k hd hd2 hk s j hmod
  rw [hf _ _ hpr.1 hpr.2.1 hpr.2.2]

theorem bbackGen_pow_periodicModGen (a : ℕ) [NeZero a] (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (b : ℤ)
    (hb : b = 1 ∨ b = -1) (d m N s : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hd2 : (2 : ZMod a) ^ d = 1) (hs : s ≤ m) (y : ZMod (a ^ m)) :
    PeriodicModGen a m (m - s) (fun x => matPowQ (BbackGen a b d m N) s y x) := by
  induction s with
  | zero =>
    intro x₁ x₂ _ _ hmod
    have h1 : NeZero (a ^ m) := ⟨pow_ne_zero m (by omega)⟩
    have hx1lt : x₁.val < a ^ m := @ZMod.val_lt _ h1 x₁
    have hx2lt : x₂.val < a ^ m := @ZMod.val_lt _ h1 x₂
    rw [Nat.sub_zero, Nat.mod_eq_of_lt hx1lt, Nat.mod_eq_of_lt hx2lt] at hmod
    have heq : x₁ = x₂ := ZMod.val_injective _ hmod
    subst heq
    rfl
  | succ s ih =>
    have hk : (m - (s + 1)) + 1 ≤ m := by omega
    have hprev : PeriodicModGen a m ((m - (s + 1)) + 1)
        (fun z => matPowQ (BbackGen a b d m N) s y z) := by
      have : (m - (s + 1)) + 1 = m - s := by omega
      rw [this]
      exact ih (by omega)
    have hstep := bbackGen_step_periodicModGen a ha ha_odd b hb d m N (m - (s + 1)) hm hd hd2 hk hprev
    have heq : vecMatQ (fun z => matPowQ (BbackGen a b d m N) s y z) (BbackGen a b d m N) =
        fun x => matPowQ (BbackGen a b d m N) (s + 1) y x := rfl
    rwa [heq] at hstep

/-- **General Rank-1 `m`-Step Collapse Theorem (`bbackGen_pow_m_rank_one`, `[DM3]`)**:
for ALL odd `a ≥ 3`, `b ∈ {1, -1}`, order `d ≥ 1`, ALL `m ≥ 1`, ALL `N ≥ 1`, ALL rows `y`, and
ALL units `x₁, x₂ ∈ (ℤ/a^m ℤ)^*`, `(BbackGen)^m y x₁ = (BbackGen)^m y x₂`! -/
theorem bbackGen_pow_m_rank_one (a : ℕ) [NeZero a] (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (b : ℤ)
    (hb : b = 1 ∨ b = -1) (d m N : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hd2 : (2 : ZMod a) ^ d = 1) (y x₁ x₂ : ZMod (a ^ m))
    (hx1 : Nat.Coprime x₁.val a) (hx2 : Nat.Coprime x₂.val a) :
    matPowQ (BbackGen a b d m N) m y x₁ = matPowQ (BbackGen a b d m N) m y x₂ := by
  have h0 := bbackGen_pow_periodicModGen a ha ha_odd b hb d m N m hm hd hd2 (le_refl m) y
  rw [Nat.sub_self] at h0
  exact h0 x₁ x₂ hx1 hx2 (by simp [Nat.mod_one])

/-- Unique stationary unit right eigenvector `uGen(y) := (BbackGen)^m y 1`, supported inside `A_m`. -/
def uBackGen (a : ℕ) [NeZero a] (b : ℤ) (d m N : ℕ) (y : ZMod (a ^ m)) : ℚ :=
  matPowQ (BbackGen a b d m N) m y 1

private lemma zmod_one_coprime_gen {a m : ℕ} (ha : 3 ≤ a) (hm : 1 ≤ m) :
    Nat.Coprime ((1 : ZMod (a ^ m)).val) a := by
  have h1lt : 1 < a ^ m := one_lt_pow₀ (by omega) (by omega)
  have hv : (1 : ZMod (a ^ m)).val = 1 := by
    have : ((1 : ℕ) : ZMod (a ^ m)).val = 1 % a ^ m := ZMod.val_natCast _ _
    simpa [Nat.mod_eq_of_lt h1lt] using this
  rw [hv]
  exact Nat.coprime_one_left a

theorem bbackGen_uBack_eq_zero_of_inactive (a : ℕ) [NeZero a] (b : ℤ) (d m N : ℕ) (hm : 1 ≤ m)
    {y : ZMod (a ^ m)} (hy : ¬ IsActiveCoset a b d y) :
    uBackGen a b d m N y = 0 :=
  bbackGen_pow_goe_row_zero a b d m N m hm hy 1

theorem bbackGen_uBack_sum (a : ℕ) [NeZero a] (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (b : ℤ)
    (hb : b = 1 ∨ b = -1) (d m N : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hd2 : (2 : ZMod a) ^ d = 1) :
    ∑ y : ZMod (a ^ m), uBackGen a b d m N y = ((d : ℚ) / (a : ℚ)) ^ m :=
  bbackGen_pow_col_sum a ha ha_odd b hb d m N m hm hd hN hd2 (zmod_one_coprime_gen ha hm)

theorem bbackGen_uBack_eigen (a : ℕ) [NeZero a] (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (b : ℤ)
    (hb : b = 1 ∨ b = -1) (d m N : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hd2 : (2 : ZMod a) ^ d = 1) (y : ZMod (a ^ m)) :
    matVecQ (BbackGen a b d m N) (uBackGen a b d m N) y =
      ((d : ℚ) / (a : ℚ)) * uBackGen a b d m N y := by
  unfold matVecQ uBackGen
  have h1 : matPowQ (BbackGen a b d m N) (m + 1) y 1 =
      ∑ x : ZMod (a ^ m), BbackGen a b d m N y x * matPowQ (BbackGen a b d m N) m x 1 := by
    rw [matPowQ_succ_left]; rfl
  have h2 : matPowQ (BbackGen a b d m N) (m + 1) y 1 =
      ∑ z : ZMod (a ^ m), matPowQ (BbackGen a b d m N) m y z * BbackGen a b d m N z 1 := rfl
  rw [← h1, h2]
  calc ∑ z : ZMod (a ^ m), matPowQ (BbackGen a b d m N) m y z * BbackGen a b d m N z 1
      = ∑ z : ZMod (a ^ m), matPowQ (BbackGen a b d m N) m y 1 * BbackGen a b d m N z 1 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : Nat.Coprime z.val a
          · rw [bbackGen_pow_m_rank_one a ha ha_odd b hb d m N hm hd hd2 y z 1 hz
              (zmod_one_coprime_gen ha hm)]
          · rw [BbackGen_eq_zero_of_not_unit_left a b d m N hz 1, mul_zero, mul_zero]
    _ = matPowQ (BbackGen a b d m N) m y 1 * ∑ z : ZMod (a ^ m), BbackGen a b d m N z 1 := by
          rw [← Finset.mul_sum]
    _ = ((d : ℚ) / (a : ℚ)) * matPowQ (BbackGen a b d m N) m y 1 := by
          rw [bbackGen_col_sum a ha ha_odd b hb d m N hm hd hN hd2 (zmod_one_coprime_gen ha hm),
            mul_comm]

/-- Zero-sum hyperplane `{w | ∑_{x ∈ U_m} w x = 0}` is invariant under `BbackGen` and
annihilated identically in `m` steps (`(BbackGen)^m *ᵥ w = 0`)! -/
theorem bbackGen_zero_sum_nilpotent (a : ℕ) [NeZero a] (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (b : ℤ)
    (hb : b = 1 ∨ b = -1) (d m N : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hd2 : (2 : ZMod a) ^ d = 1) (w : ZMod (a ^ m) → ℚ)
    (hw_supp : ∀ x, ¬ Nat.Coprime x.val a → w x = 0)
    (hw_sum : ∑ x : ZMod (a ^ m), w x = 0) :
    (∑ y : ZMod (a ^ m), matVecQ (BbackGen a b d m N) w y = 0) ∧
      (∀ y : ZMod (a ^ m), matVecQ (matPowQ (BbackGen a b d m N) m) w y = 0) := by
  constructor
  · unfold matVecQ
    calc ∑ y : ZMod (a ^ m), ∑ x : ZMod (a ^ m), BbackGen a b d m N y x * w x
        = ∑ x : ZMod (a ^ m), (∑ y : ZMod (a ^ m), BbackGen a b d m N y x) * w x := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
      _ = ∑ x : ZMod (a ^ m), ((d : ℚ) / (a : ℚ)) * w x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : Nat.Coprime x.val a
            · rw [bbackGen_col_sum a ha ha_odd b hb d m N hm hd hN hd2 hx]
            · rw [hw_supp x hx, mul_zero, mul_zero]
      _ = ((d : ℚ) / (a : ℚ)) * ∑ x : ZMod (a ^ m), w x := by rw [← Finset.mul_sum]
      _ = 0 := by rw [hw_sum, mul_zero]
  · intro y
    unfold matVecQ
    calc ∑ x : ZMod (a ^ m), matPowQ (BbackGen a b d m N) m y x * w x
        = ∑ x : ZMod (a ^ m), matPowQ (BbackGen a b d m N) m y 1 * w x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : Nat.Coprime x.val a
            · rw [bbackGen_pow_m_rank_one a ha ha_odd b hb d m N hm hd hd2 y x 1 hx
                (zmod_one_coprime_gen ha hm)]
            · rw [hw_supp x hx, mul_zero, mul_zero]
      _ = matPowQ (BbackGen a b d m N) m y 1 * ∑ x : ZMod (a ^ m), w x := by rw [← Finset.mul_sum]
      _ = 0 := by rw [hw_sum, mul_zero]

private theorem matVecQ_matPowQ_succ_left {n : Type*} [Fintype n] [DecidableEq n]
    (A : n → n → ℚ) (k : ℕ) (v : n → ℚ) :
    matVecQ (matPowQ A (k + 1)) v = matVecQ A (matVecQ (matPowQ A k) v) := by
  rw [matPowQ_succ_left]
  funext y
  unfold matVecQ matMulQ
  calc ∑ x : n, (∑ z : n, A y z * matPowQ A k z x) * v x
      = ∑ z : n, A y z * ∑ x : n, matPowQ A k z x * v x := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => by ring

/-- **Complete Exact Spectrum `{d / a (simple), 0 (nilpotent index ≤ m)}` (`[DM3]`)**:
1) EVERY eigenvalue `lam : ℚ` of `BbackGen` satisfies `lam = d / a ∨ lam = 0`.
2) `d / a` is achieved (`uBackGen ≠ 0`).
3) `0` is achieved explicitly whenever `1 ≠ -1` mod `a^m` (valid for ALL `a ≥ 3, m ≥ 1`) and
every `y ∈ G_m` (when nonempty) immediately gives an explicit unit `0`-vector annihilated in `1` step! -/
theorem bbackGen_eigenvalue_dichotomy (a : ℕ) [NeZero a] (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (b : ℤ)
    (hb : b = 1 ∨ b = -1) (d m N : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hd2 : (2 : ZMod a) ^ d = 1) :
    (∀ (lam : ℚ) (v : ZMod (a ^ m) → ℚ), (∃ y, v y ≠ 0) →
        (∀ y, matVecQ (BbackGen a b d m N) v y = lam * v y) →
        lam = (d : ℚ) / (a : ℚ) ∨ lam = 0) ∧
      ((∃ y, uBackGen a b d m N y ≠ 0) ∧
        ∀ y, matVecQ (BbackGen a b d m N) (uBackGen a b d m N) y =
          ((d : ℚ) / (a : ℚ)) * uBackGen a b d m N y) ∧
      (∃ w : ZMod (a ^ m) → ℚ, (∃ y, w y ≠ 0) ∧
        (∀ y, ¬ Nat.Coprime y.val a → w y = 0) ∧
        (∀ y, matVecQ (matPowQ (BbackGen a b d m N) m) w y = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam v ⟨y₀, hy₀⟩ hv
    have hpow : ∀ k : ℕ, ∀ y, matVecQ (matPowQ (BbackGen a b d m N) k) v y = lam ^ k * v y := by
      intro k
      induction k with
      | zero =>
        intro y
        simp [matVecQ, matPowQ]
      | succ k ih =>
        intro y
        rw [matVecQ_matPowQ_succ_left]
        calc ∑ x : ZMod (a ^ m), BbackGen a b d m N y x *
                matVecQ (matPowQ (BbackGen a b d m N) k) v x
            = ∑ x : ZMod (a ^ m), BbackGen a b d m N y x * (lam ^ k * v x) := by
                refine Finset.sum_congr rfl fun x _ => by rw [ih x]
          _ = lam ^ k * ∑ x : ZMod (a ^ m), BbackGen a b d m N y x * v x := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => by ring
          _ = lam ^ k * matVecQ (BbackGen a b d m N) v y := rfl
          _ = lam ^ k * (lam * v y) := by rw [hv y]
          _ = lam ^ (k + 1) * v y := by rw [pow_succ]; ring
    by_cases hlam0 : lam = 0
    · exact Or.inr hlam0
    · left
      have hsupp : ∀ y : ZMod (a ^ m), ¬ Nat.Coprime y.val a → v y = 0 := by
        intro y hy
        have hzero : matVecQ (BbackGen a b d m N) v y = 0 := by
          unfold matVecQ
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [BbackGen_eq_zero_of_not_unit_left a b d m N hy x, zero_mul]
        rw [hv y] at hzero
        exact (mul_eq_zero.mp hzero).resolve_left hlam0
      have hsum_v : ∑ y : ZMod (a ^ m), v y ≠ 0 := by
        intro hsum0
        have hnilp := (bbackGen_zero_sum_nilpotent a ha ha_odd b hb d m N hm hd hN hd2 v
          hsupp hsum0).2 y₀
        rw [hpow m y₀] at hnilp
        have hpow_ne : lam ^ m ≠ 0 := pow_ne_zero m hlam0
        exact hy₀ ((mul_eq_zero.mp hnilp).resolve_left hpow_ne)
      have hsum_eq : ∑ y : ZMod (a ^ m), matVecQ (BbackGen a b d m N) v y =
          ∑ y : ZMod (a ^ m), lam * v y :=
        Finset.sum_congr rfl fun y _ => hv y
      have hL : ∑ y : ZMod (a ^ m), matVecQ (BbackGen a b d m N) v y =
          ((d : ℚ) / (a : ℚ)) * ∑ x : ZMod (a ^ m), v x := by
        unfold matVecQ
        calc ∑ y : ZMod (a ^ m), ∑ x : ZMod (a ^ m), BbackGen a b d m N y x * v x
            = ∑ x : ZMod (a ^ m), (∑ y : ZMod (a ^ m), BbackGen a b d m N y x) * v x := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
          _ = ∑ x : ZMod (a ^ m), ((d : ℚ) / (a : ℚ)) * v x := by
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hx : Nat.Coprime x.val a
                · rw [bbackGen_col_sum a ha ha_odd b hb d m N hm hd hN hd2 hx]
                · rw [hsupp x hx, mul_zero, mul_zero]
          _ = ((d : ℚ) / (a : ℚ)) * ∑ x : ZMod (a ^ m), v x := by rw [← Finset.mul_sum]
      have hR : ∑ y : ZMod (a ^ m), lam * v y = lam * ∑ y : ZMod (a ^ m), v y := by
        rw [← Finset.mul_sum]
      rw [hL, hR] at hsum_eq
      exact (mul_right_cancel₀ hsum_v hsum_eq).symm
  · refine ⟨?_, fun y => bbackGen_uBack_eigen a ha ha_odd b hb d m N hm hd hN hd2 y⟩
    by_contra hnone
    have hall : ∀ y : ZMod (a ^ m), uBackGen a b d m N y = 0 := by
      intro y
      by_contra hne
      exact hnone ⟨y, hne⟩
    have hsum0 : ∑ y : ZMod (a ^ m), uBackGen a b d m N y = 0 :=
      Finset.sum_eq_zero fun y _ => hall y
    rw [bbackGen_uBack_sum a ha ha_odd b hb d m N hm hd hN hd2] at hsum0
    have hpos : (0 : ℚ) < ((d : ℚ) / (a : ℚ)) ^ m :=
      pow_pos (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))) m
    linarith
  · have h_1_ne_neg1 : (1 : ZMod (a ^ m)) ≠ (-1 : ZMod (a ^ m)) := by
      intro heq
      have h2_0 : ((2 : ℕ) : ZMod (a ^ m)) = 0 := by
        calc ((2 : ℕ) : ZMod (a ^ m))
            = (1 : ZMod (a ^ m)) + 1 := by norm_num
          _ = (-1 : ZMod (a ^ m)) + 1 := by rw [← heq]
          _ = 0 := neg_add_cancel 1
      have hdvd : a ^ m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (a ^ m)).mp h2_0
      have hle : a ^ m ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      have hpow : 3 ≤ a ^ m := calc
        3 ≤ a := ha
        _ = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ m := Nat.pow_le_pow_right (by omega) hm
      omega
    have hc_neg1 : Nat.Coprime ((-1 : ZMod (a ^ m)).val) a := by
      have hunit : IsUnit ((-1 : ZMod (a ^ m)).val : ZMod a) := by
        have h_am : a ∣ a ^ m := dvd_pow_self a (by omega)
        let π1 : ZMod (a ^ m) →+* ZMod a := ZMod.castHom h_am (ZMod a)
        have h1 : NeZero (a ^ m) := ⟨pow_ne_zero m (by omega)⟩
        have hcast : (((-1 : ZMod (a ^ m)).val : ℕ) : ZMod a) = (-1 : ZMod a) := by
          calc (((-1 : ZMod (a ^ m)).val : ℕ) : ZMod a)
              = π1 (((-1 : ZMod (a ^ m)).val : ℕ) : ZMod (a ^ m)) := (map_natCast _ _).symm
            _ = π1 (-1 : ZMod (a ^ m)) := by rw [@ZMod.natCast_zmod_val _ h1 (-1)]
            _ = (-1 : ZMod a) := by rw [map_neg, map_one]
        rw [hcast]
        exact isUnit_one.neg
      rw [ZMod.isUnit_iff_coprime] at hunit
      exact hunit
    let w : ZMod (a ^ m) → ℚ := fun x =>
      if x = 1 then 1 else if x = (-1 : ZMod (a ^ m)) then -1 else 0
    refine ⟨w, ⟨1, by simp [w]⟩, ?_, ?_⟩
    · intro y hy
      by_cases hy1 : y = 1
      · subst hy1; exact absurd (zmod_one_coprime_gen ha hm) hy
      · by_cases hy2 : y = (-1 : ZMod (a ^ m))
        · subst hy2; exact absurd hc_neg1 hy
        · simp [w, hy1, hy2]
    · have hsum0 : ∑ x : ZMod (a ^ m), w x = 0 := by
        have hw_eq : ∀ x : ZMod (a ^ m),
            w x = (if x = 1 then (1 : ℚ) else 0) + (if x = (-1 : ZMod (a ^ m)) then (-1 : ℚ) else 0) := by
          intro x
          dsimp [w]
          split_ifs with h1 h2
          · subst h1; exact absurd h2 h_1_ne_neg1
          · ring
          · ring
          · ring
        simp_rw [hw_eq, Finset.sum_add_distrib]
        simp
      exact (bbackGen_zero_sum_nilpotent a ha ha_odd b hb d m N hm hd hN hd2 w
        (fun y hy => by
          by_cases hy1 : y = 1
          · subst hy1; exact absurd (zmod_one_coprime_gen ha hm) hy
          · by_cases hy2 : y = (-1 : ZMod (a ^ m))
            · subst hy2; exact absurd hc_neg1 hy
            · simp [w, hy1, hy2])
        hsum0).2

/-- **Backward Transpose Convergence to Uniform on Active Coset / Units (`[DM3]`)**:
for ANY vector `p` supported on `(ℤ/a^m ℤ)^*` (or specifically on `A_m`), `(BbackGen^T)^m *ᵥ p`
takes the constant value `∑ y, p y * uBackGen a b d m N y` on ALL units `x ∈ (ℤ/a^m ℤ)^*`
(hence is constant on `A_m` and normalized identically to `Unif_{A_m}` on `A_m`)! -/
theorem bbackGen_transpose_pow_m_uniform (a : ℕ) [NeZero a] (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (b : ℤ)
    (hb : b = 1 ∨ b = -1) (d m N : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hd2 : (2 : ZMod a) ^ d = 1) (p : ZMod (a ^ m) → ℚ)
    (x : ZMod (a ^ m)) (hx : Nat.Coprime x.val a) :
    matVecQ (matPowQ (matTransposeQ (BbackGen a b d m N)) m) p x =
      ∑ y : ZMod (a ^ m), uBackGen a b d m N y * p y := by
  rw [matPowQ_transpose]
  unfold matVecQ matTransposeQ uBackGen
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [bbackGen_pow_m_rank_one a ha ha_odd b hb d m N hm hd hd2 y x 1 hx
    (zmod_one_coprime_gen ha hm)]

/-- **Exact Small-Modulus & `ax ± 1` Coset-Flip / Invariance Certifications (`[DM3]`)**:
- `a = 7` (`d = 3`, `2` cosets of size `3`): `-1 ∉ ⟨2⟩`, so `7x + 1` and `7x - 1` swap `A_1` and `G_1`!
- `a = 17` (`d = 8`, `2` cosets of size `8`): `-1 ∈ ⟨2⟩` (`2^4 = 16 ≡ -1`), so `17x + 1` and
  `17x - 1` share the EXACT same active coset `A_1`!
- `a = 23` (`d = 11`, `2` cosets of size `11`): `-1 ∉ ⟨2⟩`, so `23x + 1` and `23x - 1` swap `A_1` and `G_1`!
- Concrete `a = 7, m = 1` check: GoE inactive rows vanish (`0`) while unit column sum = `3 / 7`. -/
theorem multicoset_a7_a17_a23_certifications :
    (IsOrderOfTwo 7 3 ∧ IsOrderOfTwo 17 8 ∧ IsOrderOfTwo 23 11) ∧
    ((Finset.univ.filter (fun y : ZMod (7 ^ 1) => IsActiveCoset 7 1 3 y)).card = 3 ∧
      (Finset.univ.filter (fun y : ZMod (7 ^ 1) => IsInactiveUnit 7 1 3 y)).card = 3 ∧
      ∀ y : ZMod (7 ^ 1), IsActiveCoset 7 (-1) 3 y ↔ IsInactiveUnit 7 1 3 y) ∧
    ((Finset.univ.filter (fun y : ZMod (17 ^ 1) => IsActiveCoset 17 1 8 y)).card = 8 ∧
      (Finset.univ.filter (fun y : ZMod (17 ^ 1) => IsInactiveUnit 17 1 8 y)).card = 8 ∧
      ∀ y : ZMod (17 ^ 1), IsActiveCoset 17 (-1) 8 y ↔ IsActiveCoset 17 1 8 y) ∧
    ((Finset.univ.filter (fun y : ZMod (23 ^ 1) => IsActiveCoset 23 1 11 y)).card = 11 ∧
      (Finset.univ.filter (fun y : ZMod (23 ^ 1) => IsInactiveUnit 23 1 11 y)).card = 11 ∧
      ∀ y : ZMod (23 ^ 1), IsActiveCoset 23 (-1) 11 y ↔ IsInactiveUnit 23 1 11 y) ∧
    (BbackGen 7 1 3 1 1 3 1 = 0 ∧ BbackGen 7 1 3 1 1 5 1 = 0 ∧ BbackGen 7 1 3 1 1 6 1 = 0 ∧
      BbackGen 7 (-1) 3 1 1 1 1 = 0 ∧ BbackGen 7 (-1) 3 1 1 2 1 = 0 ∧ BbackGen 7 (-1) 3 1 1 4 1 = 0 ∧
      ∑ y : ZMod (7 ^ 1), BbackGen 7 1 3 1 1 y 1 = (3 / 7 : ℚ)) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  refine ⟨BbackGen_goe_row_zero 7 1 3 1 1 (y := 3) (by decide) 1,
    BbackGen_goe_row_zero 7 1 3 1 1 (y := 5) (by decide) 1,
    BbackGen_goe_row_zero 7 1 3 1 1 (y := 6) (by decide) 1,
    BbackGen_goe_row_zero 7 (-1) 3 1 1 (y := 1) (by decide) 1,
    BbackGen_goe_row_zero 7 (-1) 3 1 1 (y := 2) (by decide) 1,
    BbackGen_goe_row_zero 7 (-1) 3 1 1 (y := 4) (by decide) 1, ?_⟩
  simpa using bbackGen_col_sum 7 (by decide) (by decide) 1 (Or.inl rfl) 3 1 1
    (by decide) (by decide) (by decide) (by decide) (x := 1) (by decide)

end MultiCosetBackwardNilpotency

/-!
## §3. Elementary ZERO-Baker / ZERO-Rhin / ZERO-PNT Unbounded-`x₀` `m = 4` & `3x ± 1` Completeness (`[DO1]` + `[DP1]`)
-/

section ElementaryZeroBakerCycles

open FiveAndSevenXOneTwoAndThreeCycles

/-- Odd-step Syracuse `m`-cycle (`m ≥ 2` distinct odd positive integers `x₀, ..., x_{m-1}`) for
`a * x + b` (`b ∈ {1, -1}`): `(a : ℤ) * x_i + b = 2^{v_i} * x_{i+1}` with `v_i ≥ 1`. -/
structure SyrOddCycle (a : ℕ) (b : ℤ) (m : ℕ) where
  hm : 2 ≤ m
  x : Fin m → ℕ
  v : Fin m → ℕ
  hx_pos : ∀ i, 1 ≤ x i
  hx_odd : ∀ i, x i % 2 = 1
  hx_inj : Function.Injective x
  hv_pos : ∀ i, 1 ≤ v i
  hstep : ∀ i, (a : ℤ) * (x i : ℤ) + b =
    ((2 ^ v i * x (nextIdx (by omega) i) : ℕ) : ℤ)

/-- Pure-`ℕ` `2`-valuation stripping with fuel `fuel`. -/
def oddPartAux : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 = 0 then oddPartAux fuel (n / 2) else n

/-- Pure-`ℕ` Syracuse step `n ↦ (a * n ± 1) / 2^{v₂(a*n ± 1)}` for odd `n ≥ 1`. -/
def syrStepNat (a : ℕ) (isPlus : Bool) (n : ℕ) : ℕ :=
  let y := if isPlus then a * n + 1 else a * n - 1
  oddPartAux y y

theorem oddPartAux_pow_two_mul :
    ∀ k fuel x : ℕ, k ≤ fuel → x % 2 = 1 → oddPartAux fuel (2 ^ k * x) = x := by
  intro k
  induction k with
  | zero =>
    intro fuel x _ hx
    cases fuel with
    | zero => simp [oddPartAux]
    | succ fuel =>
      unfold oddPartAux
      rw [pow_zero, one_mul]
      have hnot : x % 2 ≠ 0 := by omega
      simp [hnot]
  | succ k ih =>
    intro fuel x hkf hx
    cases fuel with
    | zero => omega
    | succ fuel =>
      unfold oddPartAux
      have hev : (2 ^ (k + 1) * x) % 2 = 0 := by
        rw [pow_succ', mul_assoc]
        exact Nat.mul_mod_right 2 (2 ^ k * x)
      have hdiv : (2 ^ (k + 1) * x) / 2 = 2 ^ k * x := by
        rw [pow_succ', mul_assoc]
        exact Nat.mul_div_right (2 ^ k * x) (by decide)
      simp only [hev, ↓reduceIte, hdiv]
      exact ih fuel x (by omega) hx

theorem compIterPM_two_pow_mul (a : ℕ) (b : ℤ) :
    ∀ k x : ℕ, compIterPM a b k (2 ^ k * x) = x := by
  intro k
  induction k with
  | zero =>
    intro x
    simp [compIterPM]
  | succ k ih =>
    intro x
    have h1 : compIterPM a b (k + 1) (2 ^ (k + 1) * x) =
        compIterPM a b k (compStepPM a b (2 ^ (k + 1) * x)) := by
      simp only [compIterPM, Function.iterate_succ_apply]
    have hev : (2 ^ (k + 1) * x) % 2 = 0 := by
      rw [pow_succ', mul_assoc]
      exact Nat.mul_mod_right 2 (2 ^ k * x)
    have hstep : compStepPM a b (2 ^ (k + 1) * x) = 2 ^ k * x := by
      rw [compStepPM_even b hev, pow_succ', mul_assoc]
      exact Nat.mul_div_right (2 ^ k * x) (by decide)
    rw [h1, hstep]
    exact ih x

/-- **Cycle Bridge (`SyrOddCycle` ↔ `compIterPM` & `syrStepNat`)**:
every step of `c : SyrOddCycle a b m` equals `compIterPM a b (c.v i)` AND `syrStepNat`. -/
theorem syrOddCycle_step_compIterPM {a m : ℕ} {b : ℤ} (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (c : SyrOddCycle a b m) (i : Fin m) :
    compIterPM a b (c.v i) (c.x i) = c.x (nextIdx (Nat.le_trans (by decide) c.hm) i) := by
  have hm1 : 1 ≤ m := by have := c.hm; omega
  have hv : 1 ≤ c.v i := c.hv_pos i
  obtain ⟨k, hk⟩ : ∃ k, c.v i = k + 1 := ⟨c.v i - 1, by omega⟩
  rw [hk]
  have hiter : compIterPM a b (k + 1) (c.x i) =
      compIterPM a b k (compStepPM a b (c.x i)) := by
    simp only [compIterPM, Function.iterate_succ_apply]
  have hstep_int := compStepPM_odd_int (q := a) (n := c.x i) (ε := b) ha_odd (c.hx_odd i) hb
  have hcyc := c.hstep i
  rw [hk, pow_succ'] at hcyc
  have hcomp_eq : compStepPM a b (c.x i) = 2 ^ k * c.x (nextIdx hm1 i) := by
    have h2 : (2 : ℤ) * (compStepPM a b (c.x i) : ℤ) =
        (2 : ℤ) * ((2 ^ k * c.x (nextIdx hm1 i) : ℕ) : ℤ) := by
      calc (2 : ℤ) * (compStepPM a b (c.x i) : ℤ)
          = (a : ℤ) * (c.x i : ℤ) + b := hstep_int
        _ = (((2 * 2 ^ k) * c.x (nextIdx hm1 i) : ℕ) : ℤ) := hcyc
        _ = (2 : ℤ) * ((2 ^ k * c.x (nextIdx hm1 i) : ℕ) : ℤ) := by push_cast; ring
    have hz : (compStepPM a b (c.x i) : ℤ) = ((2 ^ k * c.x (nextIdx hm1 i) : ℕ) : ℤ) :=
      mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h2
    exact_mod_cast hz
  rw [hiter, hcomp_eq]
  exact compIterPM_two_pow_mul a b k (c.x (nextIdx hm1 i))

theorem syrOddCycle_step_syrStepNat {a m : ℕ} {b : ℤ} (_ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (c : SyrOddCycle a b m) (i : Fin m) :
    syrStepNat a (decide (b = 1)) (c.x i) = c.x (nextIdx (Nat.le_trans (by decide) c.hm) i) := by
  have hm1 : 1 ≤ m := by have := c.hm; omega
  unfold syrStepNat
  have hcyc := c.hstep i
  have hxpos : 1 ≤ c.x i := c.hx_pos i
  have hy_eq : (if decide (b = 1) then a * c.x i + 1 else a * c.x i - 1) =
      2 ^ c.v i * c.x (nextIdx hm1 i) := by
    rcases hb with rfl | rfl
    · simp only [decide_true, ↓reduceIte]
      have hz : ((a * c.x i + 1 : ℕ) : ℤ) =
          ((2 ^ c.v i * c.x (nextIdx hm1 i) : ℕ) : ℤ) := by
        push_cast; exact hcyc
      exact_mod_cast hz
    · have hdec : decide ((-1 : ℤ) = 1) = false := by decide
      simp only [hdec, Bool.false_eq_true, ↓reduceIte]
      have hge1 : 1 ≤ a * c.x i := by nlinarith
      have hz : ((a * c.x i - 1 : ℕ) : ℤ) =
          ((2 ^ c.v i * c.x (nextIdx hm1 i) : ℕ) : ℤ) := by
        have hsub : ((a * c.x i - 1 : ℕ) : ℤ) = (a : ℤ) * (c.x i : ℤ) + (-1 : ℤ) := by omega
        rw [hsub]
        exact hcyc
      exact_mod_cast hz
  rw [hy_eq]
  have hle : c.v i ≤ 2 ^ c.v i * c.x (nextIdx hm1 i) := by
    have hv_pow : c.v i < 2 ^ c.v i := Nat.lt_two_pow_self
    have hnext : 1 ≤ c.x (nextIdx hm1 i) := c.hx_pos _
    nlinarith
  exact oddPartAux_pow_two_mul (c.v i) _ _ hle (c.hx_odd _)

/-- Index-free periodic sequence `xSeq c r` (`r % m`). -/
def xSeq {a m : ℕ} {b : ℤ} (c : SyrOddCycle a b m) (r : ℕ) : ℕ :=
  c.x ⟨r % m, Nat.mod_lt _ (by have := c.hm; omega)⟩

/-- Index-free periodic valuation `vSeq c r` (`r % m`). -/
def vSeq {a m : ℕ} {b : ℤ} (c : SyrOddCycle a b m) (r : ℕ) : ℕ :=
  c.v ⟨r % m, Nat.mod_lt _ (by have := c.hm; omega)⟩

def sSum {a m : ℕ} {b : ℤ} (c : SyrOddCycle a b m) (r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, vSeq c j

def uSeq (a : ℕ) {m : ℕ} {b : ℤ} (c : SyrOddCycle a b m) : ℕ → ℕ
  | 0 => 0
  | r + 1 => a * uSeq a c r + 2 ^ sSum c r

private lemma uSeq_pos (a : ℕ) {m : ℕ} {b : ℤ} (c : SyrOddCycle a b m) {r : ℕ} (hr : 1 ≤ r) :
    1 ≤ uSeq a c r := by
  cases r with
  | zero => omega
  | succ r =>
    unfold uSeq
    exact le_trans Nat.one_le_two_pow (Nat.le_add_left _ _)

private lemma uSeq_succ_step (a : ℕ) {m : ℕ} {b : ℤ} (c : SyrOddCycle a b m) {r : ℕ}
    (hr : 1 ≤ r) : a * uSeq a c (r - 1) + 2 ^ sSum c (r - 1) = uSeq a c r := by
  cases r with
  | zero => omega
  | succ r => rfl

/-- **Full-Period `compIterPM` Bridge**: every `c : SyrOddCycle a b m` returns to `c.x ⟨0, _⟩` after
`S = ∑ i, c.v i` steps of `compStepPM a b`. -/
theorem syrOddCycle_compIterPM_period {a m : ℕ} {b : ℤ} (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (c : SyrOddCycle a b m) :
    compIterPM a b (∑ i : Fin m, c.v i) (c.x ⟨0, Nat.lt_of_lt_of_le (by decide) c.hm⟩) =
      c.x ⟨0, Nat.lt_of_lt_of_le (by decide) c.hm⟩ := by
  have hm : 2 ≤ m := c.hm
  have hm1 : 1 ≤ m := by omega
  have hpref_iter : ∀ r : ℕ, compIterPM a b (sSum c r) (c.x ⟨0, Nat.lt_of_lt_of_le (by decide) hm⟩) =
      xSeq c r := by
    intro r
    induction r with
    | zero =>
      simp [sSum, compIterPM, xSeq]
    | succ r ih =>
      have hs : sSum c (r + 1) = sSum c r + vSeq c r := Finset.sum_range_succ _ _
      rw [hs, compIterPM_add, ih]
      let idx : Fin m := ⟨r % m, Nat.mod_lt _ (by omega)⟩
      have hnext : nextIdx hm1 idx = ⟨(r + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
        ext
        dsimp [nextIdx, idx]
        exact Nat.mod_add_mod r m 1
      have hst := syrOddCycle_step_compIterPM ha_odd hb c idx
      dsimp [vSeq, xSeq] at *
      rwa [hnext] at hst
  have hm_eq := hpref_iter m
  have hx0 : xSeq c m = c.x ⟨0, Nat.lt_of_lt_of_le (by decide) hm⟩ := by
    dsimp [xSeq]; congr 1; ext; exact Nat.mod_self m
  rw [hx0] at hm_eq
  have hsum : sSum c m = ∑ i : Fin m, c.v i := by
    dsimp [sSum, vSeq]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ext
    exact Nat.mod_eq_of_lt i.2
  rwa [hsum] at hm_eq

/-- Cyclic rotation of `c : SyrOddCycle a b m` to a minimal element `c'.x ⟨0, _⟩`, preserving all
cycle invariants while enforcing `c'.x ⟨0, _⟩ < c'.x r` for every `1 ≤ r < m`! -/
theorem syrOddCycle_exists_min_root {a m : ℕ} {b : ℤ} (c : SyrOddCycle a b m) :
    ∃ c' : SyrOddCycle a b m,
      (∃ i₀, c'.x ⟨0, Nat.lt_of_lt_of_le (by decide) c.hm⟩ = c.x i₀ ∧ ∀ j, c.x i₀ ≤ c.x j) ∧
      (∀ r : Fin m, r.1 ≠ 0 → c'.x ⟨0, Nat.lt_of_lt_of_le (by decide) c.hm⟩ < c'.x r) ∧
      (∀ min_xi : ℕ, (∀ i, min_xi ≤ c.x i) → ∀ i, min_xi ≤ c'.x i) := by
  have hm : 2 ≤ m := c.hm
  have hm1 : 1 ≤ m := by omega
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ c.x hne
  let x' : Fin m → ℕ := fun r => c.x (shiftIdx hm1 i₀ r.1)
  let v' : Fin m → ℕ := fun r => c.v (shiftIdx hm1 i₀ r.1)
  have hshift_inj : Function.Injective (fun r : Fin m => shiftIdx hm1 i₀ r.1) :=
    (shiftIdx_bijective hm1 i₀).injective
  let c' : SyrOddCycle a b m :=
    { hm := c.hm
      x := x'
      v := v'
      hx_pos := fun r => c.hx_pos _
      hx_odd := fun r => c.hx_odd _
      hx_inj := c.hx_inj.comp hshift_inj
      hv_pos := fun r => c.hv_pos _
      hstep := fun r => by
        have hnext : shiftIdx hm1 i₀ (nextIdx hm1 r).1 =
            nextIdx hm1 (shiftIdx hm1 i₀ r.1) := by
          ext
          dsimp [shiftIdx, nextIdx]
          rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
        dsimp [x', v']
        rw [hnext]
        exact c.hstep _ }
  refine ⟨c', ⟨i₀, ?_, fun j => hi₀_min j (Finset.mem_univ _)⟩, ?_, ?_⟩
  · dsimp [c', x']
    have h0 : shiftIdx hm1 i₀ 0 = i₀ := shiftIdx_zero hm1 i₀
    rw [h0]
  · intro r hr0
    have h0r : (⟨0, Nat.lt_of_lt_of_le (by decide) hm⟩ : Fin m) ≠ r :=
      fun h => hr0 (congrArg Fin.val h).symm
    have hne_x : c'.x ⟨0, Nat.lt_of_lt_of_le (by decide) hm⟩ ≠ c'.x r :=
      fun h => h0r (c'.hx_inj h)
    have hle : c'.x ⟨0, Nat.lt_of_lt_of_le (by decide) hm⟩ ≤ c'.x r := by
      dsimp [c', x']
      have h0 : shiftIdx hm1 i₀ 0 = i₀ := shiftIdx_zero hm1 i₀
      rw [h0]
      exact hi₀_min _ (Finset.mem_univ _)
    omega
  · intro min_xi hmin r
    exact hmin _

/-- **Automatic `x_i ≥ 5` Lower Bound for Primitive `3x ± 1` Cycles (`m ≥ 2`)**:
for BOTH `3x + 1` and `3x - 1`, any `c : SyrOddCycle 3 b m` (`b = 1 ∨ b = -1`, `m ≥ 2`)
satisfies `5 ≤ c.x i` for EVERY element `i : Fin m`! -/
theorem syrOddCycle_three_ge_five {m : ℕ} {b : ℤ} (hb : b = 1 ∨ b = -1)
    (c : SyrOddCycle 3 b m) : ∀ i : Fin m, 5 ≤ c.x i := by
  intro i
  have hm2 : 2 ≤ m := c.hm
  have hm1 : 1 ≤ m := by omega
  have hpos := c.hx_pos i
  have hodd := c.hx_odd i
  have hne1 : c.x i ≠ 1 := by
    intro h1
    have hstep := c.hstep i
    rw [h1] at hstep
    have hnext_pos := c.hx_pos (nextIdx hm1 i)
    have hpow_ge : 2 ≤ 2 ^ c.v i := by
      have : 1 ≤ c.v i := c.hv_pos i
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ c.v i := Nat.pow_le_pow_right (by decide) this
    have hnext1 : c.x (nextIdx hm1 i) = 1 := by
      rcases hb with rfl | rfl
      · have hprod : 2 ^ c.v i * c.x (nextIdx hm1 i) = 4 := by omega
        by_contra hne
        have hnext_odd := c.hx_odd (nextIdx hm1 i)
        have hge3 : 3 ≤ c.x (nextIdx hm1 i) := by omega
        nlinarith
      · have hprod : 2 ^ c.v i * c.x (nextIdx hm1 i) = 2 := by omega
        nlinarith
    have heq := c.hx_inj (h1.trans hnext1.symm)
    have hmod := congrArg Fin.val heq
    dsimp [nextIdx] at hmod
    by_cases hlt : i.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · have him : i.1 + 1 = m := by omega
      rw [him, Nat.mod_self] at hmod
      omega
  have hne3 : c.x i ≠ 3 := by
    intro h3
    let iprev : Fin m := ⟨(i.1 + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩
    have hnext_prev : nextIdx hm1 iprev = i := by
      ext
      dsimp [nextIdx, iprev]
      rw [Nat.mod_add_mod]
      have heq : i.1 + (m - 1) + 1 = i.1 + m := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    have hstep := c.hstep iprev
    rw [hnext_prev, h3] at hstep
    rcases hb with rfl | rfl <;> omega
  omega

private lemma syr_xSeq_step {a m : ℕ} {b : ℤ} (c : SyrOddCycle a b m) (r : ℕ) :
    (a : ℤ) * (xSeq c r : ℤ) + b = ((2 ^ vSeq c r * xSeq c (r + 1) : ℕ) : ℤ) := by
  have hm : 2 ≤ m := c.hm
  have hm1 : 1 ≤ m := by omega
  let idx : Fin m := ⟨r % m, Nat.mod_lt _ (by omega)⟩
  have hnext : nextIdx hm1 idx = ⟨(r + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    ext
    dsimp [nextIdx, idx]
    exact Nat.mod_add_mod r m 1
  have h := c.hstep idx
  dsimp [xSeq, vSeq] at *
  rwa [hnext] at h

private lemma syr_telescope_plus {a m : ℕ} (c : SyrOddCycle a 1 m) :
    ∀ r : ℕ, 2 ^ sSum c r * xSeq c r = a ^ r * xSeq c 0 + uSeq a c r := by
  intro r
  induction r with
  | zero =>
    simp [sSum, uSeq]
  | succ r ih =>
    have hs : sSum c (r + 1) = sSum c r + vSeq c r := Finset.sum_range_succ _ _
    have hstep := syr_xSeq_step c r
    have hstep_nat : a * xSeq c r + 1 = 2 ^ vSeq c r * xSeq c (r + 1) := by
      exact_mod_cast hstep
    have hu : uSeq a c (r + 1) = a * uSeq a c r + 2 ^ sSum c r := rfl
    calc 2 ^ sSum c (r + 1) * xSeq c (r + 1)
        = 2 ^ sSum c r * (2 ^ vSeq c r * xSeq c (r + 1)) := by rw [hs, pow_add]; ring
      _ = 2 ^ sSum c r * (a * xSeq c r + 1) := by rw [hstep_nat]
      _ = a * (2 ^ sSum c r * xSeq c r) + 2 ^ sSum c r := by ring
      _ = a * (a ^ r * xSeq c 0 + uSeq a c r) + 2 ^ sSum c r := by rw [ih]
      _ = a ^ (r + 1) * xSeq c 0 + uSeq a c (r + 1) := by
          rw [hu, pow_succ']
          ring

private lemma syr_telescope_minus {a m : ℕ} (_ha : 1 ≤ a) (c : SyrOddCycle a (-1) m) :
    ∀ r : ℕ, 2 ^ sSum c r * xSeq c r + uSeq a c r = a ^ r * xSeq c 0 := by
  intro r
  induction r with
  | zero =>
    simp [sSum, uSeq]
  | succ r ih =>
    have hs : sSum c (r + 1) = sSum c r + vSeq c r := Finset.sum_range_succ _ _
    have hstep := syr_xSeq_step c r
    have hge1 : 1 ≤ a * xSeq c r := by
      have hp : 1 ≤ xSeq c r := c.hx_pos _
      nlinarith
    have hstep_nat : a * xSeq c r = 2 ^ vSeq c r * xSeq c (r + 1) + 1 := by
      omega
    have hu : uSeq a c (r + 1) = a * uSeq a c r + 2 ^ sSum c r := rfl
    calc 2 ^ sSum c (r + 1) * xSeq c (r + 1) + uSeq a c (r + 1)
        = 2 ^ sSum c r * (2 ^ vSeq c r * xSeq c (r + 1) + 1) + a * uSeq a c r := by
            rw [hu, hs, pow_add]
            ring
      _ = 2 ^ sSum c r * (a * xSeq c r) + a * uSeq a c r := by rw [← hstep_nat]
      _ = a * (2 ^ sSum c r * xSeq c r + uSeq a c r) := by ring
      _ = a * (a ^ r * xSeq c 0) := by rw [ih]
      _ = a ^ (r + 1) * xSeq c 0 := by rw [pow_succ']; ring

private lemma syr_plus_prefix_prod {a m min_xi : ℕ} (c : SyrOddCycle a 1 m)
    (hmin : ∀ i, min_xi ≤ c.x i) :
    ∀ r : ℕ, 2 ^ sSum c r * min_xi ^ r * xSeq c r ≤ (a * min_xi + 1) ^ r * xSeq c 0 := by
  intro r
  induction r with
  | zero =>
    simp [sSum]
  | succ r ih =>
    have hs : sSum c (r + 1) = sSum c r + vSeq c r := Finset.sum_range_succ _ _
    have hstep_nat : a * xSeq c r + 1 = 2 ^ vSeq c r * xSeq c (r + 1) := by
      exact_mod_cast syr_xSeq_step c r
    have hxm : min_xi ≤ xSeq c r := hmin _
    calc 2 ^ sSum c (r + 1) * min_xi ^ (r + 1) * xSeq c (r + 1)
        = 2 ^ sSum c r * min_xi ^ r * (min_xi * (2 ^ vSeq c r * xSeq c (r + 1))) := by
            rw [hs, pow_add, pow_succ']; ring
      _ = 2 ^ sSum c r * min_xi ^ r * (a * min_xi * xSeq c r + min_xi) := by
            rw [← hstep_nat]; ring
      _ ≤ 2 ^ sSum c r * min_xi ^ r * ((a * min_xi + 1) * xSeq c r) := by
            gcongr; nlinarith
      _ = (a * min_xi + 1) * (2 ^ sSum c r * min_xi ^ r * xSeq c r) := by ring
      _ ≤ (a * min_xi + 1) * ((a * min_xi + 1) ^ r * xSeq c 0) := by
            gcongr
      _ = (a * min_xi + 1) ^ (r + 1) * xSeq c 0 := by rw [pow_succ']; ring

private lemma syr_plus_strict_step2 {a m min_xi : ℕ} (hmin_pos : 1 ≤ min_xi)
    (c : SyrOddCycle a 1 m) (hmin : ∀ i, min_xi ≤ c.x i) (h1 : xSeq c 0 < xSeq c 1) :
    ∀ r : ℕ, 2 ≤ r →
      2 ^ sSum c r * min_xi ^ r * xSeq c r < (a * min_xi + 1) ^ r * xSeq c 0 := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le hr with h2 | hgt
    · have hr1 : r = 1 := by omega
      subst hr1
      have hs : sSum c 2 = sSum c 1 + vSeq c 1 := Finset.sum_range_succ _ _
      have hstep1_nat : a * xSeq c 1 + 1 = 2 ^ vSeq c 1 * xSeq c 2 := by
        exact_mod_cast syr_xSeq_step c 1
      have hmin1 : min_xi < xSeq c 1 := lt_of_le_of_lt (hmin _) h1
      have hp1 : 0 < 2 ^ sSum c 1 * min_xi ^ 1 := by positivity
      have hlt_step : 2 ^ sSum c 1 * min_xi ^ 1 * (min_xi * (2 ^ vSeq c 1 * xSeq c 2)) <
          2 ^ sSum c 1 * min_xi ^ 1 * ((a * min_xi + 1) * xSeq c 1) := by
        rw [← hstep1_nat]
        have hlin : min_xi * (a * xSeq c 1 + 1) < (a * min_xi + 1) * xSeq c 1 := by nlinarith
        exact Nat.mul_lt_mul_of_pos_left hlin hp1
      have h1prod := syr_plus_prefix_prod c hmin 1
      calc 2 ^ sSum c 2 * min_xi ^ 2 * xSeq c 2
          = 2 ^ sSum c 1 * min_xi ^ 1 * (min_xi * (2 ^ vSeq c 1 * xSeq c 2)) := by
              rw [hs, pow_add, show (2 : ℕ) = 1 + 1 from rfl, pow_add, pow_one]; ring
        _ < 2 ^ sSum c 1 * min_xi ^ 1 * ((a * min_xi + 1) * xSeq c 1) := hlt_step
        _ = (a * min_xi + 1) * (2 ^ sSum c 1 * min_xi ^ 1 * xSeq c 1) := by ring
        _ ≤ (a * min_xi + 1) * ((a * min_xi + 1) ^ 1 * xSeq c 0) := by gcongr
        _ = (a * min_xi + 1) ^ 2 * xSeq c 0 := by ring
    · have ih' := ih (by omega)
      have hs : sSum c (r + 1) = sSum c r + vSeq c r := Finset.sum_range_succ _ _
      have hstep_nat : a * xSeq c r + 1 = 2 ^ vSeq c r * xSeq c (r + 1) := by
        exact_mod_cast syr_xSeq_step c r
      have hxm : min_xi ≤ xSeq c r := hmin _
      have ham_pos : 0 < a * min_xi + 1 := by omega
      calc 2 ^ sSum c (r + 1) * min_xi ^ (r + 1) * xSeq c (r + 1)
          = 2 ^ sSum c r * min_xi ^ r * (min_xi * (2 ^ vSeq c r * xSeq c (r + 1))) := by
              rw [hs, pow_add, pow_succ']; ring
        _ = 2 ^ sSum c r * min_xi ^ r * (a * min_xi * xSeq c r + min_xi) := by
              rw [← hstep_nat]; ring
        _ ≤ 2 ^ sSum c r * min_xi ^ r * ((a * min_xi + 1) * xSeq c r) := by
              gcongr; nlinarith
        _ = (a * min_xi + 1) * (2 ^ sSum c r * min_xi ^ r * xSeq c r) := by ring
        _ < (a * min_xi + 1) * ((a * min_xi + 1) ^ r * xSeq c 0) :=
              Nat.mul_lt_mul_of_pos_left ih' ham_pos
        _ = (a * min_xi + 1) ^ (r + 1) * xSeq c 0 := by rw [pow_succ']; ring

private lemma syr_minus_prefix_prod_upper {a m : ℕ} (ha : 1 ≤ a) (c : SyrOddCycle a (-1) m) :
    ∀ r : ℕ, 1 ≤ r → 2 ^ sSum c r * xSeq c r < a ^ r * xSeq c 0 := by
  intro r hr
  have htel := syr_telescope_minus ha c r
  have hu := uSeq_pos a c hr
  omega

private lemma syr_minus_prefix_prod_lower {a m min_xi : ℕ} (ha : 1 ≤ a) (hmin_pos : 1 ≤ min_xi)
    (c : SyrOddCycle a (-1) m) (hmin : ∀ i, min_xi ≤ c.x i) :
    ∀ r : ℕ, (a * min_xi - 1) ^ r * xSeq c 0 ≤ 2 ^ sSum c r * min_xi ^ r * xSeq c r := by
  intro r
  induction r with
  | zero =>
    simp [sSum]
  | succ r ih =>
    have hs : sSum c (r + 1) = sSum c r + vSeq c r := Finset.sum_range_succ _ _
    have hxpos : 1 ≤ xSeq c r := c.hx_pos _
    have hge1 : 1 ≤ a * xSeq c r := by nlinarith
    have hstep_nat : 2 ^ vSeq c r * xSeq c (r + 1) + 1 = a * xSeq c r := by
      have h := syr_xSeq_step c r
      omega
    have hxm : min_xi ≤ xSeq c r := hmin _
    have ham1 : 1 ≤ a * min_xi := by nlinarith
    have hsub_le : (a * min_xi - 1) * xSeq c r ≤ min_xi * (2 ^ vSeq c r * xSeq c (r + 1)) := by
      have hL : (a * min_xi - 1) * xSeq c r + xSeq c r = a * min_xi * xSeq c r := by
        zify [ham1]; ring
      have hR : min_xi * (2 ^ vSeq c r * xSeq c (r + 1)) + min_xi = a * min_xi * xSeq c r := by
        calc min_xi * (2 ^ vSeq c r * xSeq c (r + 1)) + min_xi
            = min_xi * (2 ^ vSeq c r * xSeq c (r + 1) + 1) := by ring
          _ = min_xi * (a * xSeq c r) := by rw [hstep_nat]
          _ = a * min_xi * xSeq c r := by ring
      omega
    calc (a * min_xi - 1) ^ (r + 1) * xSeq c 0
        = (a * min_xi - 1) * ((a * min_xi - 1) ^ r * xSeq c 0) := by rw [pow_succ']; ring
      _ ≤ (a * min_xi - 1) * (2 ^ sSum c r * min_xi ^ r * xSeq c r) := by gcongr
      _ = 2 ^ sSum c r * min_xi ^ r * ((a * min_xi - 1) * xSeq c r) := by ring
      _ ≤ 2 ^ sSum c r * min_xi ^ r * (min_xi * (2 ^ vSeq c r * xSeq c (r + 1))) := by gcongr
      _ = 2 ^ sSum c (r + 1) * min_xi ^ (r + 1) * xSeq c (r + 1) := by
          rw [hs, pow_add, pow_succ']; ring

/-- Minimal-orbit verifier: given seed `x0`, checks `m - 1` steps strictly exceed `x0` and the
`m`-th step returns to `x0`. -/
def isMinCycleOrbitAux (a : ℕ) (isPlus : Bool) (x0 : ℕ) : ℕ → ℕ → Bool
  | 0, cur => cur == x0
  | steps + 1, cur => decide (x0 < cur) && isMinCycleOrbitAux a isPlus x0 steps (syrStepNat a isPlus cur)

def isMinCycleOrbit (a : ℕ) (isPlus : Bool) (m x0 : ℕ) : Bool :=
  match m with
  | 0 => false
  | 1 => false
  | m' + 2 => isMinCycleOrbitAux a isPlus x0 (m' + 1) (syrStepNat a isPlus x0)

private lemma syrOddCycle_isMinCycleOrbit {a m : ℕ} {b : ℤ} (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (c : SyrOddCycle a b m)
    (hmin : ∀ r : Fin m, r.1 ≠ 0 → c.x ⟨0, Nat.lt_of_lt_of_le (by decide) c.hm⟩ < c.x r) :
    isMinCycleOrbit a (decide (b = 1)) m (c.x ⟨0, Nat.lt_of_lt_of_le (by decide) c.hm⟩) = true := by
  have hm2 : 2 ≤ m := c.hm
  rcases Nat.exists_eq_add_of_le' hm2 with ⟨m', rfl⟩
  have hm1 : 1 ≤ m' + 2 := by omega
  let zeroF : Fin (m' + 2) := ⟨0, by omega⟩
  have hcur : ∀ k : ℕ, (syrStepNat a (decide (b = 1)))^[k] (c.x zeroF) = xSeq c k := by
    intro k
    induction k with
    | zero =>
      simp [xSeq, zeroF]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      have hstep := syrOddCycle_step_syrStepNat ha hb c ⟨k % (m' + 2), Nat.mod_lt _ (by omega)⟩
      dsimp [xSeq] at hstep ⊢
      have hnext : nextIdx hm1 ⟨k % (m' + 2), Nat.mod_lt _ (by omega)⟩ =
          ⟨(k + 1) % (m' + 2), Nat.mod_lt _ (by omega)⟩ := by
        ext; exact Nat.mod_add_mod k (m' + 2) 1
      rwa [hnext] at hstep
  have haux : ∀ steps idx : ℕ, 1 ≤ idx → steps + idx = m' + 2 →
      isMinCycleOrbitAux a (decide (b = 1)) (c.x zeroF) steps (xSeq c idx) = true := by
    intro steps
    induction steps with
    | zero =>
      intro idx _ hsum
      have hidx : idx = m' + 2 := by omega
      unfold isMinCycleOrbitAux
      have hx0 : xSeq c idx = c.x zeroF := by
        rw [hidx]
        dsimp [xSeq, zeroF]
        congr 1
        ext
        exact Nat.mod_self (m' + 2)
      simp [hx0]
    | succ steps ih =>
      intro idx hidx1 hsum
      have hidx0 : idx ≠ 0 := by omega
      have hstep1 : syrStepNat a (decide (b = 1)) (xSeq c idx) = xSeq c (idx + 1) := by
        have hiter : (syrStepNat a (decide (b = 1)))^[idx + 1] (c.x zeroF) =
            syrStepNat a (decide (b = 1)) ((syrStepNat a (decide (b = 1)))^[idx] (c.x zeroF)) :=
          Function.iterate_succ_apply' (syrStepNat a (decide (b = 1))) idx (c.x zeroF)
        rw [← hcur idx, ← hiter, hcur (idx + 1)]
      unfold isMinCycleOrbitAux
      rw [hstep1]
      have hlt : c.x zeroF < xSeq c idx := by
        dsimp [xSeq]
        have hidx_lt : idx < m' + 2 := by omega
        have hmod : idx % (m' + 2) = idx := Nat.mod_eq_of_lt hidx_lt
        exact hmin ⟨idx % (m' + 2), Nat.mod_lt _ (by omega)⟩ (by simpa [hmod] using hidx0)
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlt, ih (idx + 1) (by omega) (by omega)⟩
  unfold isMinCycleOrbit
  have hs1 : syrStepNat a (decide (b = 1)) (c.x zeroF) = xSeq c 1 := by
    have h := hcur 1
    simpa only [Function.iterate_one] using h
  rw [hs1]
  exact haux (m' + 1) 1 (le_refl 1) (by omega)

/-- Leaf verifier returning `true` iff either `(U_m, K)` does not yield a valid minimal cycle
or its unique minimal element `x₀` lies in `allowed`. -/
def checkLeaf (a : ℕ) (isPlus : Bool) (min_xi m a_m two_K : ℕ) (allowed : List ℕ) (U : ℕ) : Bool :=
  if isPlus then
    if a_m < two_K then
      let denom := two_K - a_m
      if U % denom == 0 then
        let x0 := U / denom
        if decide (min_xi ≤ x0 ∧ x0 % 2 = 1) && isMinCycleOrbit a true m x0 then
          allowed.contains x0
        else true
      else true
    else true
  else
    if two_K < a_m then
      let denom := a_m - two_K
      if U % denom == 0 then
        let x0 := U / denom
        if decide (min_xi ≤ x0 ∧ x0 % 2 = 1) && isMinCycleOrbit a false m x0 then
          allowed.contains x0
        else true
      else true
    else true

/-- Pure structural recursion over `v = 1, 2, ...` (`v + fuel = rem_k + 1`). -/
def dfsLoopV (a : ℕ) (isPlus : Bool) (min_xi m : ℕ)
    (dfsNext : ℕ → ℕ → ℕ → Bool) (r_next a_next min_r lim_rhs U_next : ℕ)
    (s rem_k : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, v, p2_s_next =>
    if rem_k < v + (m - r_next) then true
    else
      let prefixOk := if isPlus then
          (p2_s_next * min_r < lim_rhs) && (p2_s_next * min_xi < a_next * min_xi + U_next)
        else
          (p2_s_next < a_next)
      if !prefixOk then true
      else
        dfsNext (s + v) (rem_k - v) p2_s_next &&
          dfsLoopV a isPlus min_xi m dfsNext r_next a_next min_r lim_rhs U_next
            s rem_k fuel (v + 1) (p2_s_next * 2)

/-- Pure structural DFS on remaining odd-step count `rem_steps = m - 1 - r`. -/
def dfsAux (a : ℕ) (isPlus : Bool) (min_xi m a_m two_K : ℕ) (allowed : List ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, rem_k, U, _, p2_s =>
    if rem_k == 0 then true
    else checkLeaf a isPlus min_xi m a_m two_K allowed (a * U + p2_s)
  | rem_steps + 1, r, s, rem_k, U, a_r, p2_s =>
    let r_next := r + 1
    let a_next := a_r * a
    let min_r := min_xi ^ r_next
    let lim_rhs := if isPlus then (a * min_xi + 1) ^ r_next else a_next * min_r
    let U_next := a * U + p2_s
    dfsLoopV a isPlus min_xi m
      (fun s' rem' p2' => dfsAux a isPlus min_xi m a_m two_K allowed
        rem_steps r_next s' rem' U_next a_next p2')
      r_next a_next min_r lim_rhs U_next s rem_k rem_k 1 (p2_s * 2)

/-- Pure structural sweep over feasible total `2`-sums `K` (`m ≤ K < (a + 1) * m`). -/
def enumKsAux (a : ℕ) (isPlus : Bool) (min_xi m : ℕ) (allowed : List ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, K, two_K =>
    let a_m := a ^ m
    let min_m := min_xi ^ m
    let upper_m := if isPlus then (a * min_xi + 1) ^ m else a_m
    let lhs := if isPlus then two_K * min_m else two_K
    if upper_m ≤ lhs then true
    else
      let lower_ok := if isPlus then a_m < two_K else (a * min_xi - 1) ^ m ≤ two_K * min_m
      let okK := if lower_ok then
          dfsAux a isPlus min_xi m a_m two_K allowed (m - 1) 0 0 K 0 1 1
        else true
      okK && enumKsAux a isPlus min_xi m allowed fuel (K + 1) (two_K * 2)

/-- Elementary ZERO-Baker / ZERO-Rhin / ZERO-PNT unbounded-`x₀` cycle verifier. -/
def checkElemPrefixCycles (a : ℕ) (isPlus : Bool) (min_xi m : ℕ) (allowed : List ℕ) : Bool :=
  if m < 2 then true
  else enumKsAux a isPlus min_xi m allowed ((a + 1) * m) m (2 ^ m)

private lemma dfsLoopV_sound {a min_xi m r_next a_next min_r lim_rhs U_next s rem_k : ℕ}
    {isPlus : Bool} {dfsNext : ℕ → ℕ → ℕ → Bool}
    (v_star : ℕ) (_hv1 : 1 ≤ v_star) (hv_rem : v_star + (m - r_next) ≤ rem_k)
    (hpref_star : (if isPlus then
        (decide (2 ^ (s + v_star) * min_r < lim_rhs)) &&
        (decide (2 ^ (s + v_star) * min_xi < a_next * min_xi + U_next))
      else
        decide (2 ^ (s + v_star) < a_next)) = true) :
    ∀ fuel v p2, 1 ≤ v → v ≤ v_star → v + fuel = rem_k + 1 → p2 = 2 ^ (s + v) →
      dfsLoopV a isPlus min_xi m dfsNext r_next a_next min_r lim_rhs U_next
        s rem_k fuel v p2 = true →
      dfsNext (s + v_star) (rem_k - v_star) (2 ^ (s + v_star)) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro v _ _ hv_le hsum _
    omega
  | succ fuel ih =>
    intro v p2 hv_pos hv_le hsum hp2 hres
    unfold dfsLoopV at hres
    have hnot_rem : ¬ (rem_k < v + (m - r_next)) := by omega
    have hpow_le : 2 ^ (s + v) ≤ 2 ^ (s + v_star) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpref_v : (if isPlus then
        (decide (p2 * min_r < lim_rhs)) && (decide (p2 * min_xi < a_next * min_xi + U_next))
      else
        decide (p2 < a_next)) = true := by
      rw [hp2]
      cases isPlus
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hpref_star ⊢
        omega
      · simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hpref_star ⊢
        have h1 : 2 ^ (s + v) * min_r ≤ 2 ^ (s + v_star) * min_r :=
          Nat.mul_le_mul_right min_r hpow_le
        have h2 : 2 ^ (s + v) * min_xi ≤ 2 ^ (s + v_star) * min_xi :=
          Nat.mul_le_mul_right min_xi hpow_le
        omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_rem)] at hres
    simp only [hpref_v, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hres
    rcases eq_or_lt_of_le hv_le with rfl | hlt
    · rw [← hp2]
      exact hres.1
    · have hp2' : p2 * 2 = 2 ^ (s + (v + 1)) := by
        rw [hp2, show s + (v + 1) = (s + v) + 1 from rfl, pow_succ]
      exact ih (v + 1) (p2 * 2) (by omega) (by omega) (by omega) hp2' hres.2

private lemma two_pow_cap_lt (a min_xi m : ℕ) (hmin_pos : 1 ≤ min_xi) :
    (a * min_xi + 1) ^ m ≤ 2 ^ ((a + 1) * m) * min_xi ^ m := by
  have h1 : a * min_xi + 1 ≤ (a + 1) * min_xi := by nlinarith
  have h2 : a + 1 ≤ 2 ^ (a + 1) := by
    have := Nat.lt_two_pow_self (n := a + 1)
    omega
  have hbase : a * min_xi + 1 ≤ 2 ^ (a + 1) * min_xi := calc
    a * min_xi + 1 ≤ (a + 1) * min_xi := h1
    _ ≤ 2 ^ (a + 1) * min_xi := Nat.mul_le_mul_right min_xi h2
  calc (a * min_xi + 1) ^ m
      ≤ (2 ^ (a + 1) * min_xi) ^ m := Nat.pow_le_pow_left hbase m
    _ = 2 ^ ((a + 1) * m) * min_xi ^ m := by rw [mul_pow, pow_mul]

private lemma enumKsAux_sound {a min_xi m K_star : ℕ} {isPlus : Bool} {allowed : List ℕ}
    (_hm : 2 ≤ m) (_hmin_pos : 1 ≤ min_xi) (_hK_ge : m ≤ K_star)
    (hupper : (if isPlus then 2 ^ K_star * min_xi ^ m < (a * min_xi + 1) ^ m else 2 ^ K_star < a ^ m))
    (hlower : (if isPlus then a ^ m < 2 ^ K_star else (a * min_xi - 1) ^ m ≤ 2 ^ K_star * min_xi ^ m)) :
    ∀ fuel K two_K, K ≤ K_star → K_star + 1 ≤ K + fuel → two_K = 2 ^ K →
      enumKsAux a isPlus min_xi m allowed fuel K two_K = true →
      dfsAux a isPlus min_xi m (a ^ m) (2 ^ K_star) allowed (m - 1) 0 0 K_star 0 1 1 = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro K _ _ _
    omega
  | succ fuel ih =>
    intro K two_K hKle hKbound h2K hres
    unfold enumKsAux at hres
    have hpow_le : 2 ^ K ≤ 2 ^ K_star := Nat.pow_le_pow_right (by decide) hKle
    have hnot_upper : ¬ ((if isPlus then (a * min_xi + 1) ^ m else a ^ m) ≤
        (if isPlus then two_K * min_xi ^ m else two_K)) := by
      rw [h2K]
      cases isPlus
      · simp only [Bool.false_eq_true, ↓reduceIte] at hupper ⊢
        omega
      · simp only [↓reduceIte] at hupper ⊢
        have hmul : 2 ^ K * min_xi ^ m ≤ 2 ^ K_star * min_xi ^ m :=
          Nat.mul_le_mul_right (min_xi ^ m) hpow_le
        omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_upper)] at hres
    simp only [Bool.and_eq_true] at hres
    rcases eq_or_lt_of_le hKle with rfl | hlt
    · rw [← h2K]
      have hlow_bool : (if isPlus then decide (a ^ m < two_K)
          else decide ((a * min_xi - 1) ^ m ≤ two_K * min_xi ^ m)) = true := by
        rw [h2K]
        cases isPlus
        · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hlower ⊢
          exact hlower
        · simp only [↓reduceIte, decide_eq_true_eq] at hlower ⊢
          exact hlower
      cases isPlus
      · simp only [Bool.false_eq_true, ↓reduceIte] at hlow_bool hres
        rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true_eq.mp hlow_bool))] at hres
        exact hres.1
      · simp only [↓reduceIte] at hlow_bool hres
        rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true_eq.mp hlow_bool))] at hres
        exact hres.1
    · have h2K' : two_K * 2 = 2 ^ (K + 1) := by rw [h2K, pow_succ]
      exact ih (K + 1) (two_K * 2) (by omega) (by omega) h2K' hres.2

/-- **Main Elementary DFS Soundness Theorem (`[DO1]` + `[DP1]`)**:
If `checkElemPrefixCycles a (decide (b = 1)) min_xi m allowed = true`, then ANY
`c : SyrOddCycle a b m` (`3 ≤ a` odd, `b ∈ {1, -1}`, `1 ≤ min_xi ≤ c.x i`) has its minimal
element `c.x i₀` listed in `allowed` (`allowed = []` proves **zero cycles exist in ALL of `ℕ`**)! -/
theorem checkElemPrefixCycles_sound {a m min_xi : ℕ} {b : ℤ} {allowed : List ℕ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hmin_pos : 1 ≤ min_xi)
    (hchk : checkElemPrefixCycles a (decide (b = 1)) min_xi m allowed = true)
    (c : SyrOddCycle a b m) (hmin_all : ∀ i, min_xi ≤ c.x i) :
    ∃ i₀ : Fin m, (∀ j : Fin m, c.x i₀ ≤ c.x j) ∧ c.x i₀ ∈ allowed := by
  have hm2 : 2 ≤ m := c.hm
  let zeroF : Fin m := ⟨0, Nat.lt_of_lt_of_le (by decide) hm2⟩
  obtain ⟨c', ⟨i₀, hi0_eq, hi0_min⟩, hmin_lt, hmin_c'⟩ := syrOddCycle_exists_min_root c
  have hmin_c'1 : ∀ i, min_xi ≤ c'.x i := hmin_c' min_xi hmin_all
  have hx0_ge : min_xi ≤ xSeq c' 0 := hmin_c'1 _
  have hx0_eq : xSeq c' 0 = c'.x zeroF := by
    simp [xSeq, zeroF]
  have hx0_pos : 1 ≤ xSeq c' 0 := c'.hx_pos _
  have hlt_seq : ∀ r : ℕ, 1 ≤ r → r < m → xSeq c' 0 < xSeq c' r := by
    intro r hr1 hrm
    rw [hx0_eq]
    dsimp [xSeq]
    have hmod : r % m = r := Nat.mod_eq_of_lt hrm
    exact hmin_lt ⟨r % m, Nat.mod_lt _ (by omega)⟩ (by simpa [hmod] using (by omega : r ≠ 0))
  have hm_lt0 : 1 < m := by omega
  have hx1_lt : xSeq c' 0 < xSeq c' 1 := hlt_seq 1 (le_refl 1) hm_lt0
  let K_star : ℕ := sSum c' m
  have hsSum_ge : ∀ r : ℕ, r ≤ sSum c' r := by
    intro r
    induction r with
    | zero => simp [sSum]
    | succ r ih =>
      rw [sSum, Finset.sum_range_succ]
      have hv : 1 ≤ vSeq c' r := c'.hv_pos _
      have hs : sSum c' r = ∑ j ∈ Finset.range r, vSeq c' j := rfl
      omega
  have hsSum_sub : ∀ r : ℕ, r ≤ m →
      (∑ j ∈ Finset.Ico r m, vSeq c' j) = K_star - sSum c' r := by
    intro r hr
    have hpart : sSum c' r + (∑ j ∈ Finset.Ico r m, vSeq c' j) = K_star := by
      dsimp [K_star, sSum]
      exact Finset.sum_range_add_sum_Ico (vSeq c') hr
    omega
  have hrem_ge : ∀ r : ℕ, r ≤ m → m - r ≤ K_star - sSum c' r := by
    intro r hr
    rw [← hsSum_sub r hr]
    calc m - r = ∑ _j ∈ Finset.Ico r m, 1 := by simp
      _ ≤ ∑ j ∈ Finset.Ico r m, vSeq c' j := Finset.sum_le_sum fun j _ => c'.hv_pos _
  have hK_ge_m : m ≤ K_star := hsSum_ge m
  let isPlus : Bool := decide (b = 1)
  have hK_upper : (if isPlus then 2 ^ K_star * min_xi ^ m < (a * min_xi + 1) ^ m
      else 2 ^ K_star < a ^ m) := by
    rcases hb with rfl | rfl
    · simp only [isPlus, decide_true, ↓reduceIte]
      have hstrict := syr_plus_strict_step2 hmin_pos c' hmin_c'1 hx1_lt m hm2
      have hxm : xSeq c' m = xSeq c' 0 := by
        dsimp [xSeq]; congr 1; ext; exact Nat.mod_self m
      rw [hxm] at hstrict
      exact Nat.lt_of_mul_lt_mul_right hstrict
    · have hdec : isPlus = false := by dsimp [isPlus]; decide
      rw [hdec]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hup := syr_minus_prefix_prod_upper (by omega : 1 ≤ a) c' m (by omega)
      have hxm : xSeq c' m = xSeq c' 0 := by
        dsimp [xSeq]; congr 1; ext; exact Nat.mod_self m
      rw [hxm] at hup
      exact Nat.lt_of_mul_lt_mul_right hup
  have hK_lower : (if isPlus then a ^ m < 2 ^ K_star
      else (a * min_xi - 1) ^ m ≤ 2 ^ K_star * min_xi ^ m) := by
    rcases hb with rfl | rfl
    · simp only [isPlus, decide_true, ↓reduceIte]
      have htel := syr_telescope_plus c' m
      have hxm : xSeq c' m = xSeq c' 0 := by
        dsimp [xSeq]; congr 1; ext; exact Nat.mod_self m
      rw [hxm] at htel
      have hu : 1 ≤ uSeq a c' m := uSeq_pos a c' (by omega)
      have hlt : a ^ m * xSeq c' 0 < 2 ^ K_star * xSeq c' 0 := by
        change a ^ m * xSeq c' 0 < 2 ^ sSum c' m * xSeq c' 0
        omega
      exact Nat.lt_of_mul_lt_mul_right hlt
    · have hdec : isPlus = false := by dsimp [isPlus]; decide
      rw [hdec]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlow := syr_minus_prefix_prod_lower (by omega : 1 ≤ a) hmin_pos c' hmin_c'1 m
      have hxm : xSeq c' m = xSeq c' 0 := by
        dsimp [xSeq]; congr 1; ext; exact Nat.mod_self m
      rw [hxm] at hlow
      exact Nat.le_of_mul_le_mul_right hlow hx0_pos
  have hK_cap : K_star < (a + 1) * m := by
    have hpow_lt : 2 ^ K_star < 2 ^ ((a + 1) * m) := by
      have hcap := two_pow_cap_lt a min_xi m hmin_pos
      rcases hb with rfl | rfl
      · simp only [isPlus, decide_true, ↓reduceIte] at hK_upper
        have hlt_mul : 2 ^ K_star * min_xi ^ m < 2 ^ ((a + 1) * m) * min_xi ^ m :=
          lt_of_lt_of_le hK_upper hcap
        exact Nat.lt_of_mul_lt_mul_right hlt_mul
      · have hdec : isPlus = false := by dsimp [isPlus]; decide
        rw [hdec] at hK_upper
        simp only [Bool.false_eq_true, ↓reduceIte] at hK_upper
        have h_am : a < 2 ^ (a + 1) := by
          have := Nat.lt_two_pow_self (n := a + 1)
          omega
        have h_pow_am : a ^ m < 2 ^ ((a + 1) * m) := by
          calc a ^ m < (2 ^ (a + 1)) ^ m := Nat.pow_lt_pow_left h_am (by omega)
            _ = 2 ^ ((a + 1) * m) := by rw [pow_mul]
        exact lt_trans hK_upper h_pow_am
    by_contra hc
    have hge : (a + 1) * m ≤ K_star := by omega
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
    omega
  have hnot_lt2 : ¬ (m < 2) := by omega
  unfold checkElemPrefixCycles at hchk
  simp only [hnot_lt2, ↓reduceIte] at hchk
  have hdfs_init := enumKsAux_sound hm2 hmin_pos hK_ge_m hK_upper hK_lower ((a + 1) * m) m (2 ^ m)
    hK_ge_m (by omega) rfl hchk
  have hdesc : ∀ r : ℕ, r ≤ m - 1 →
      dfsAux a isPlus min_xi m (a ^ m) (2 ^ K_star) allowed
        (m - 1 - r) r (sSum c' r) (K_star - sSum c' r) (uSeq a c' r) (a ^ r) (2 ^ sSum c' r) = true := by
    intro r hr
    induction r with
    | zero =>
      simpa [sSum, uSeq] using hdfs_init
    | succ r ih =>
      have ihr := ih (by omega)
      have hrem_eq : m - 1 - r = (m - 1 - (r + 1)) + 1 := by omega
      rw [hrem_eq] at ihr
      unfold dfsAux at ihr
      dsimp only at ihr
      have hr1 : 1 ≤ r + 1 := by omega
      have hrm : r + 1 < m := by omega
      have hv_star_ge1 : 1 ≤ vSeq c' r := c'.hv_pos _
      have hs_next : sSum c' r + vSeq c' r = sSum c' (r + 1) := (Finset.sum_range_succ _ _).symm
      have hv_rem : vSeq c' r + (m - (r + 1)) ≤ K_star - sSum c' r := by
        have h1 := hrem_ge (r + 1) (by omega)
        have h2 : sSum c' (r + 1) = sSum c' r + vSeq c' r := Finset.sum_range_succ _ _
        omega
      have hU_next : a * uSeq a c' r + 2 ^ sSum c' r = uSeq a c' (r + 1) := rfl
      have ha_next : a ^ r * a = a ^ (r + 1) := (pow_succ a r).symm
      have hpref : (if isPlus then
          (decide (2 ^ (sSum c' r + vSeq c' r) * min_xi ^ (r + 1) <
            (if isPlus then (a * min_xi + 1) ^ (r + 1) else a ^ r * a * min_xi ^ (r + 1)))) &&
          (decide (2 ^ (sSum c' r + vSeq c' r) * min_xi <
            a ^ r * a * min_xi + (a * uSeq a c' r + 2 ^ sSum c' r)))
        else
          decide (2 ^ (sSum c' r + vSeq c' r) < a ^ r * a)) = true := by
        rw [hs_next, ha_next, hU_next]
        rcases hb with rfl | rfl
        · simp only [isPlus, decide_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
          have hlt_x := hlt_seq (r + 1) hr1 hrm
          constructor
          · have hp := syr_plus_prefix_prod c' hmin_c'1 (r + 1)
            have hmul_lt : 2 ^ sSum c' (r + 1) * min_xi ^ (r + 1) * xSeq c' 0 <
                (a * min_xi + 1) ^ (r + 1) * xSeq c' 0 := by
              have hpos_m : 0 < 2 ^ sSum c' (r + 1) * min_xi ^ (r + 1) := by positivity
              calc 2 ^ sSum c' (r + 1) * min_xi ^ (r + 1) * xSeq c' 0
                  < 2 ^ sSum c' (r + 1) * min_xi ^ (r + 1) * xSeq c' (r + 1) :=
                      Nat.mul_lt_mul_of_pos_left hlt_x hpos_m
                _ ≤ (a * min_xi + 1) ^ (r + 1) * xSeq c' 0 := hp
            exact Nat.lt_of_mul_lt_mul_right hmul_lt
          · have htel := syr_telescope_plus c' (r + 1)
            by_cases hpow : a ^ (r + 1) ≤ 2 ^ sSum c' (r + 1)
            · have hdiff1 : (2 ^ sSum c' (r + 1) - a ^ (r + 1)) * min_xi ≤
                  (2 ^ sSum c' (r + 1) - a ^ (r + 1)) * xSeq c' 0 :=
                Nat.mul_le_mul_left _ hx0_ge
              have hdiff2 : (2 ^ sSum c' (r + 1) - a ^ (r + 1)) * xSeq c' 0 < uSeq a c' (r + 1) := by
                have hmul_lt : 2 ^ sSum c' (r + 1) * xSeq c' 0 <
                    2 ^ sSum c' (r + 1) * xSeq c' (r + 1) :=
                  Nat.mul_lt_mul_of_pos_left hlt_x (by positivity)
                zify [hpow]
                have htelz : ((2 ^ sSum c' (r + 1) * xSeq c' (r + 1) : ℕ) : ℤ) =
                    ((a ^ (r + 1) * xSeq c' 0 + uSeq a c' (r + 1) : ℕ) : ℤ) := by exact_mod_cast htel
                have hltz : ((2 ^ sSum c' (r + 1) * xSeq c' 0 : ℕ) : ℤ) <
                    ((2 ^ sSum c' (r + 1) * xSeq c' (r + 1) : ℕ) : ℤ) := by exact_mod_cast hmul_lt
                push_cast at htelz hltz
                linarith
              have hsub_lt : (2 ^ sSum c' (r + 1) - a ^ (r + 1)) * min_xi < uSeq a c' (r + 1) :=
                lt_of_le_of_lt hdiff1 hdiff2
              zify [hpow] at hsub_lt
              have hz : (2 : ℤ) ^ sSum c' (r + 1) * (min_xi : ℤ) <
                  (a : ℤ) ^ (r + 1) * (min_xi : ℤ) + (uSeq a c' (r + 1) : ℤ) := by
                linarith
              exact_mod_cast hz
            · have hlt2 : 2 ^ sSum c' (r + 1) < a ^ (r + 1) := by omega
              have h1 : 2 ^ sSum c' (r + 1) * min_xi < a ^ (r + 1) * min_xi :=
                Nat.mul_lt_mul_of_pos_right hlt2 hmin_pos
              omega
        · have hdec : isPlus = false := by dsimp [isPlus]; decide
          rw [hdec]
          simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          have hup := syr_minus_prefix_prod_upper (by omega : 1 ≤ a) c' (r + 1) hr1
          have hlt_x := hlt_seq (r + 1) hr1 hrm
          have hmul_lt : 2 ^ sSum c' (r + 1) * xSeq c' 0 < a ^ (r + 1) * xSeq c' 0 :=
            lt_trans (Nat.mul_lt_mul_of_pos_left hlt_x (by positivity)) hup
          exact Nat.lt_of_mul_lt_mul_right hmul_lt
      have hdfs_step := dfsLoopV_sound (vSeq c' r) hv_star_ge1 hv_rem hpref
        (K_star - sSum c' r) 1 (2 ^ sSum c' r * 2) (le_refl 1) hv_star_ge1 (by omega)
        (by rw [pow_succ]) ihr
      have hrem_diff : K_star - sSum c' r - vSeq c' r = K_star - sSum c' (r + 1) := by
        rw [← hs_next]; omega
      rw [hs_next, hrem_diff, hU_next, ha_next] at hdfs_step
      exact hdfs_step
  have hleaf := hdesc (m - 1) (le_refl (m - 1))
  rw [Nat.sub_self] at hleaf
  unfold dfsAux at hleaf
  have hrem_pos : 1 ≤ K_star - sSum c' (m - 1) := by
    have h1 := hrem_ge (m - 1) (by omega)
    omega
  have hrem_ne : (K_star - sSum c' (m - 1) == 0) = false := by
    simp [Nat.ne_of_gt hrem_pos]
  rw [hrem_ne] at hleaf
  simp only [Bool.false_eq_true, ↓reduceIte] at hleaf
  have hU_tot : a * uSeq a c' (m - 1) + 2 ^ sSum c' (m - 1) = uSeq a c' m :=
    uSeq_succ_step a c' (by omega)
  rw [hU_tot] at hleaf
  unfold checkLeaf at hleaf
  have hx0_odd : xSeq c' 0 % 2 = 1 := c'.hx_odd _
  have horb := syrOddCycle_isMinCycleOrbit ha hb c' hmin_lt
  change isMinCycleOrbit a (decide (b = 1)) m (c'.x zeroF) = true at horb
  rw [← hx0_eq] at horb
  rcases hb with rfl | rfl
  · simp only [isPlus, decide_true, ↓reduceIte] at hK_lower hleaf
    rw [ite_eq_left_of_eq_true _ _ (eq_true hK_lower)] at hleaf
    have htel := syr_telescope_plus c' m
    have hxm : xSeq c' m = xSeq c' 0 := by
      dsimp [xSeq]; congr 1; ext; exact Nat.mod_self m
    rw [hxm] at htel
    change 2 ^ K_star * xSeq c' 0 = a ^ m * xSeq c' 0 + uSeq a c' m at htel
    have hprod : (2 ^ K_star - a ^ m) * xSeq c' 0 = uSeq a c' m := by
      zify [le_of_lt hK_lower]
      have hz : ((2 ^ K_star * xSeq c' 0 : ℕ) : ℤ) =
          ((a ^ m * xSeq c' 0 + uSeq a c' m : ℕ) : ℤ) := by exact_mod_cast htel
      push_cast at hz
      linarith
    have hdenom_pos : 0 < 2 ^ K_star - a ^ m := by omega
    have hmod0 : (uSeq a c' m % (2 ^ K_star - a ^ m) == 0) = true := by
      rw [← hprod, Nat.mul_mod_right]
      decide
    have hdiv_eq : uSeq a c' m / (2 ^ K_star - a ^ m) = xSeq c' 0 := by
      rw [← hprod, mul_comm, Nat.mul_div_cancel _ hdenom_pos]
    simp only [hmod0, ↓reduceIte, hdiv_eq] at hleaf
    have hcond : (decide (min_xi ≤ xSeq c' 0 ∧ xSeq c' 0 % 2 = 1) &&
        isMinCycleOrbit a true m (xSeq c' 0)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hx0_ge, hx0_odd⟩, horb⟩
    simp only [hcond, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hleaf
    exact ⟨i₀, hi0_min, by rwa [← hi0_eq, ← hx0_eq]⟩
  · have hdec : isPlus = false := by dsimp [isPlus]; decide
    rw [hdec] at hK_upper hleaf
    simp only [Bool.false_eq_true, ↓reduceIte] at hK_upper hleaf
    rw [ite_eq_left_of_eq_true _ _ (eq_true hK_upper)] at hleaf
    have htel := syr_telescope_minus (by omega : 1 ≤ a) c' m
    have hxm : xSeq c' m = xSeq c' 0 := by
      dsimp [xSeq]; congr 1; ext; exact Nat.mod_self m
    rw [hxm] at htel
    change 2 ^ K_star * xSeq c' 0 + uSeq a c' m = a ^ m * xSeq c' 0 at htel
    have hprod : (a ^ m - 2 ^ K_star) * xSeq c' 0 = uSeq a c' m := by
      zify [le_of_lt hK_upper]
      have hz : ((2 ^ K_star * xSeq c' 0 + uSeq a c' m : ℕ) : ℤ) =
          ((a ^ m * xSeq c' 0 : ℕ) : ℤ) := by exact_mod_cast htel
      push_cast at hz
      linarith
    have hdenom_pos : 0 < a ^ m - 2 ^ K_star := by omega
    have hmod0 : (uSeq a c' m % (a ^ m - 2 ^ K_star) == 0) = true := by
      rw [← hprod, Nat.mul_mod_right]
      decide
    have hdiv_eq : uSeq a c' m / (a ^ m - 2 ^ K_star) = xSeq c' 0 := by
      rw [← hprod, mul_comm, Nat.mul_div_cancel _ hdenom_pos]
    simp only [hmod0, ↓reduceIte, hdiv_eq] at hleaf
    have hcond : (decide (min_xi ≤ xSeq c' 0 ∧ xSeq c' 0 % 2 = 1) &&
        isMinCycleOrbit a false m (xSeq c' 0)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hx0_ge, hx0_odd⟩, horb⟩
    simp only [hcond, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hleaf
    exact ⟨i₀, hi0_min, by rwa [← hi0_eq, ← hx0_eq]⟩

/-- Convenient emptiness specialization (`allowed = []`): proves ZERO `SyrOddCycle a b m` exist! -/
theorem checkElemPrefixCycles_empty {a m min_xi : ℕ} {b : ℤ}
    (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1) (hmin_pos : 1 ≤ min_xi)
    (hchk : checkElemPrefixCycles a (decide (b = 1)) min_xi m [] = true)
    (c : SyrOddCycle a b m) (hmin_all : ∀ i, min_xi ≤ c.x i) : False := by
  obtain ⟨_, _, hmem⟩ := checkElemPrefixCycles_sound ha hb hmin_pos hchk c hmin_all
  simp at hmem

/-- **Unbounded-`x₀` `m = 4` Nonexistence Across ALL 20 Odd Moduli `a ∈ [3..41]` (`40` signs, `[DO1]`)**:
by pure elementary prefix inequalities (ZERO Baker, ZERO Rhin, ZERO PNT, ZERO `N₀`), NO odd-step
Syracuse `4`-cycle exists anywhere in `ℕ` for ANY `ax ± 1` with odd `a ∈ [3..41]`. -/
theorem elem_m4_zero_cycles_3_to_41 :
    ∀ k ∈ Finset.range 20, ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycle (2 * k + 3) b 4 → False := by
  have hall : (List.range 20).all
      (fun k => checkElemPrefixCycles (2 * k + 3) true 1 4 [] &&
        checkElemPrefixCycles (2 * k + 3) false 1 4 []) = true := by
    decide
  intro k hk b hb c
  have hmem : k ∈ List.range 20 := List.mem_range.mpr (Finset.mem_range.mp hk)
  have hk_all := List.all_eq_true.mp hall k hmem
  simp only [Bool.and_eq_true] at hk_all
  rcases hb with rfl | rfl
  · exact checkElemPrefixCycles_empty (by omega) (Or.inl rfl) (le_refl 1)
      hk_all.1 c c.hx_pos
  · exact checkElemPrefixCycles_empty (by omega) (Or.inr rfl) (le_refl 1)
      hk_all.2 c c.hx_pos

/-- **Unconditional Elementary `3x + 1` Cycle Nonexistence (`m = 2..13`, `[DP1]`)**:
using ONLY `5 ≤ c.x i` (automatic for `m ≥ 2`) and pure-`ℕ` prefix checking (ZERO Baker / Rhin /
PNT), NO odd-step `3x + 1` cycle of length `2 ≤ m ≤ 13` exists anywhere in `ℕ`! -/
theorem elem_three_x_plus_one_complete_le_13 :
    ∀ m : ℕ, 2 ≤ m → m ≤ 13 → SyrOddCycle 3 1 m → False := by
  have h2 : checkElemPrefixCycles 3 true 5 2 [] = true := by decide
  have h3 : checkElemPrefixCycles 3 true 5 3 [] = true := by decide
  have h4 : checkElemPrefixCycles 3 true 5 4 [] = true := by decide
  have h5 : checkElemPrefixCycles 3 true 5 5 [] = true := by decide
  have h6 : checkElemPrefixCycles 3 true 5 6 [] = true := by decide
  have h7 : checkElemPrefixCycles 3 true 5 7 [] = true := by decide
  have h8 : checkElemPrefixCycles 3 true 5 8 [] = true := by decide
  have h9 : checkElemPrefixCycles 3 true 5 9 [] = true := by decide
  have h10 : checkElemPrefixCycles 3 true 5 10 [] = true := by decide
  have h11 : checkElemPrefixCycles 3 true 5 11 [] = true := by decide
  have h12 : checkElemPrefixCycles 3 true 5 12 [] = true := by decide
  have h13 : checkElemPrefixCycles 3 true 5 13 [] = true := by decide
  intro m hm2 hm13 c
  have hmin := syrOddCycle_three_ge_five (Or.inl rfl) c
  interval_cases m
  · exact checkElemPrefixCycles_empty (by decide) (Or.inl rfl) (by decide) h2 c hmin
  · exact checkElemPrefixCycles_empty (by decide) (Or.inl rfl) (by decide) h3 c hmin
  · exact checkElemPrefixCycles_empty (by decide) (Or.inl rfl) (by decide) h4 c hmin
  · exact checkElemPrefixCycles_empty (by decide) (Or.inl rfl) (by decide) h5 c hmin
  · exact checkElemPrefixCycles_empty (by decide) (Or.inl rfl) (by decide) h6 c hmin
  · exact checkElemPrefixCycles_empty (by decide) (Or.inl rfl) (by decide) h7 c hmin
  · exact checkElemPrefixCycles_empty (by decide) (Or.inl rfl) (by decide) h8 c hmin
  · exact checkElemPrefixCycles_empty (by decide) (Or.inl rfl) (by decide) h9 c hmin
  · exact checkElemPrefixCycles_empty (by decide) (Or.inl rfl) (by decide) h10 c hmin
  · exact checkElemPrefixCycles_empty (by decide) (Or.inl rfl) (by decide) h11 c hmin
  · exact checkElemPrefixCycles_empty (by decide) (Or.inl rfl) (by decide) h12 c hmin
  · exact checkElemPrefixCycles_empty (by decide) (Or.inl rfl) (by decide) h13 c hmin

/-- **Unconditional Elementary `3x - 1` Cycle Completeness (`m = 2..13`, `[DP1]`)**:
for ALL `2 ≤ m ≤ 13`, ONLY `m = 2` (minimal element `5`, orbit `{5, 7}`) and `m = 7` (minimal
element `17`, orbit `{17, 25, 37, 55, 41, 61, 91}`) allow `SyrOddCycle 3 (-1) m`; ALL other
lengths `m ∈ {3, 4, 5, 6, 8, 9, 10, 11, 12, 13}` are completely impossible! -/
theorem elem_three_x_minus_one_complete_le_13 :
    (∀ m : ℕ, 2 ≤ m → m ≤ 13 → m ≠ 2 → m ≠ 7 → SyrOddCycle 3 (-1) m → False) ∧
    (∀ c : SyrOddCycle 3 (-1) 2, ∃ i₀, c.x i₀ = 5 ∧ ∀ j, 5 ≤ c.x j) ∧
    (∀ c : SyrOddCycle 3 (-1) 7, ∃ i₀, c.x i₀ = 17 ∧ ∀ j, 17 ≤ c.x j) := by
  have h2 : checkElemPrefixCycles 3 false 5 2 [5] = true := by decide
  have h3 : checkElemPrefixCycles 3 false 5 3 [] = true := by decide
  have h4 : checkElemPrefixCycles 3 false 5 4 [] = true := by decide
  have h5 : checkElemPrefixCycles 3 false 5 5 [] = true := by decide
  have h6 : checkElemPrefixCycles 3 false 5 6 [] = true := by decide
  have h7 : checkElemPrefixCycles 3 false 5 7 [17] = true := by decide
  have h8 : checkElemPrefixCycles 3 false 5 8 [] = true := by decide
  have h9 : checkElemPrefixCycles 3 false 5 9 [] = true := by decide
  have h10 : checkElemPrefixCycles 3 false 5 10 [] = true := by decide
  have h11 : checkElemPrefixCycles 3 false 5 11 [] = true := by decide
  have h12 : checkElemPrefixCycles 3 false 5 12 [] = true := by decide
  have h13 : checkElemPrefixCycles 3 false 5 13 [] = true := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro m hm2 hm13 hne2 hne7 c
    have hmin := syrOddCycle_three_ge_five (Or.inr rfl) c
    interval_cases m
    · exact absurd rfl hne2
    · exact checkElemPrefixCycles_empty (by decide) (Or.inr rfl) (by decide) h3 c hmin
    · exact checkElemPrefixCycles_empty (by decide) (Or.inr rfl) (by decide) h4 c hmin
    · exact checkElemPrefixCycles_empty (by decide) (Or.inr rfl) (by decide) h5 c hmin
    · exact checkElemPrefixCycles_empty (by decide) (Or.inr rfl) (by decide) h6 c hmin
    · exact absurd rfl hne7
    · exact checkElemPrefixCycles_empty (by decide) (Or.inr rfl) (by decide) h8 c hmin
    · exact checkElemPrefixCycles_empty (by decide) (Or.inr rfl) (by decide) h9 c hmin
    · exact checkElemPrefixCycles_empty (by decide) (Or.inr rfl) (by decide) h10 c hmin
    · exact checkElemPrefixCycles_empty (by decide) (Or.inr rfl) (by decide) h11 c hmin
    · exact checkElemPrefixCycles_empty (by decide) (Or.inr rfl) (by decide) h12 c hmin
    · exact checkElemPrefixCycles_empty (by decide) (Or.inr rfl) (by decide) h13 c hmin
  · intro c
    have hmin := syrOddCycle_three_ge_five (Or.inr rfl) c
    obtain ⟨i₀, hi_min, hmem⟩ := checkElemPrefixCycles_sound (by decide) (Or.inr rfl)
      (by decide) h2 c hmin
    have h5 : c.x i₀ = 5 := by simpa using hmem
    exact ⟨i₀, h5, fun j => by rw [← h5]; exact hi_min j⟩
  · intro c
    have hmin := syrOddCycle_three_ge_five (Or.inr rfl) c
    obtain ⟨i₀, hi_min, hmem⟩ := checkElemPrefixCycles_sound (by decide) (Or.inr rfl)
      (by decide) h7 c hmin
    have h17 : c.x i₀ = 17 := by simpa using hmem
    exact ⟨i₀, h17, fun j => by rw [← h17]; exact hi_min j⟩

/-- **Explicit Witness Realizations (`[DO1]` + `[DP1]`)**:
1) `3x - 1` `m = 2` cycle `{5, 7}` exists (`syrOddCycle_five_seven_3x_minus_1`).
2) `3x - 1` `m = 7` cycle `{17, 25, 37, 55, 41, 61, 91}` exists (`syrOddCycle_seventeen_3x_minus_1`).
3) `181x + 1` `m = 2` exception `{27, 611}` exists (`syrOddCycle_181_m2`). -/
def syrOddCycle_five_seven_3x_minus_1 : SyrOddCycle 3 (-1) 2 where
  hm := by decide
  x := ![5, 7]
  v := ![1, 2]
  hx_pos := fun i => by fin_cases i <;> decide
  hx_odd := fun i => by fin_cases i <;> decide
  hx_inj := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
  hv_pos := fun i => by fin_cases i <;> decide
  hstep := fun i => by fin_cases i <;> decide

def syrOddCycle_seventeen_3x_minus_1 : SyrOddCycle 3 (-1) 7 where
  hm := by decide
  x := ![17, 25, 37, 55, 41, 61, 91]
  v := ![1, 1, 1, 2, 1, 1, 4]
  hx_pos := fun i => by fin_cases i <;> decide
  hx_odd := fun i => by fin_cases i <;> decide
  hx_inj := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
  hv_pos := fun i => by fin_cases i <;> decide
  hstep := fun i => by fin_cases i <;> decide

def syrOddCycle_181_m2 : SyrOddCycle 181 1 2 where
  hm := by decide
  x := ![27, 611]
  v := ![3, 12]
  hx_pos := fun i => by fin_cases i <;> decide
  hx_odd := fun i => by fin_cases i <;> decide
  hx_inj := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
  hv_pos := fun i => by fin_cases i <;> decide
  hstep := fun i => by fin_cases i <;> decide

lemma compIterPM_even_chain (a : ℕ) (b : ℤ) (t x₀ : ℕ) :
    ∀ d : ℕ, (∀ j : ℕ, j < d → compIterPM a b (t + j) x₀ % 2 = 0) →
      compIterPM a b t x₀ = 2 ^ d * compIterPM a b (t + d) x₀ := by
  intro d
  induction d with
  | zero =>
    intro _
    simp
  | succ d ih =>
    intro hev
    have ih' := ih (fun j hj => hev j (by omega))
    have hev_d : compIterPM a b (t + d) x₀ % 2 = 0 := hev d (Nat.lt_succ_self d)
    have hstep_d : compIterPM a b (t + (d + 1)) x₀ = compIterPM a b (t + d) x₀ / 2 := by
      rw [show t + (d + 1) = (t + d) + 1 by omega, compIterPM_succ, compStepPM_even b hev_d]
    have hmul2 : compIterPM a b (t + d) x₀ = 2 * compIterPM a b (t + (d + 1)) x₀ := by omega
    rw [ih', hmul2, pow_succ']
    ring

lemma syrStep_from_compIterPM {a v t x₀ : ℕ} {b : ℤ}
    (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1) (hv : 1 ≤ v)
    (ht_odd : compIterPM a b t x₀ % 2 = 1)
    (heven : ∀ j : ℕ, 1 ≤ j → j < v → compIterPM a b (t + j) x₀ % 2 = 0) :
    (a : ℤ) * (compIterPM a b t x₀ : ℤ) + b =
      ((2 ^ v * compIterPM a b (t + v) x₀ : ℕ) : ℤ) := by
  have hchain := compIterPM_even_chain a b (t + 1) x₀ (v - 1) (fun j hj => by
    have := heven (j + 1) (by omega) (by omega)
    rwa [show t + 1 + j = t + (j + 1) by omega])
  have h1 : compIterPM a b (t + 1) x₀ = compStepPM a b (compIterPM a b t x₀) :=
    compIterPM_succ a b t x₀
  have hv_eq : t + 1 + (v - 1) = t + v := by omega
  rw [h1, hv_eq] at hchain
  have hodd := compStepPM_odd_int (q := a) (n := compIterPM a b t x₀) (ε := b) ha_odd ht_odd hb
  rw [← hodd, hchain]
  have hpow : 2 ^ v * compIterPM a b (t + v) x₀ =
      2 * (2 ^ (v - 1) * compIterPM a b (t + v) x₀) := by
    rw [← mul_assoc, ← pow_succ', show (v - 1) + 1 = v by omega]
  rw [hpow]
  push_cast
  ring

lemma minPeriod_iter_ne {a S x₀ : ℕ} {b : ℤ} (hclose : compIterPM a b S x₀ = x₀)
    (hmin : ∀ p : ℕ, 0 < p → p < S → compIterPM a b p x₀ ≠ x₀)
    {j₁ j₂ : ℕ} (hj1 : j₁ < S) (hj2 : j₂ < S) (heq : compIterPM a b j₁ x₀ = compIterPM a b j₂ x₀) :
    j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have h1 := congrArg (compIterPM a b (S - j₁)) heq
    rw [← compIterPM_add, ← compIterPM_add] at h1
    have hL : j₁ + (S - j₁) = S := by omega
    have hR : j₂ + (S - j₁) = S + (j₂ - j₁) := by omega
    rw [hL, hclose, hR, compIterPM_add, hclose] at h1
    exact absurd h1.symm (hmin (j₂ - j₁) (by omega) (by omega))
  · rfl
  · have h1 := congrArg (compIterPM a b (S - j₂)) heq.symm
    rw [← compIterPM_add, ← compIterPM_add] at h1
    have hL : j₂ + (S - j₂) = S := by omega
    have hR : j₁ + (S - j₂) = S + (j₁ - j₂) := by omega
    rw [hL, hclose, hR, compIterPM_add, hclose] at h1
    exact absurd h1.symm (hmin (j₁ - j₂) (by omega) (by omega))

/-- **Bridge A (`IsPrimitiveOneCyclePM` → `SyrOddCycle`)**:
any primitive `1`-valley cycle with `k ≥ 2` odd steps defines an exact `SyrOddCycle a b k`. -/
def isPrimitiveOneCyclePM_to_syrOddCycle {a k S x₀ : ℕ} {b : ℤ}
    (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1) (hk2 : 2 ≤ k)
    (hprim : IsPrimitiveOneCyclePM a b k S x₀) :
    SyrOddCycle a b k :=
  let h1 := hprim.1
  let hle : k ≤ S := h1.2.1
  let hodd := h1.2.2.2.1
  let heven := h1.2.2.2.2.1
  let hclose := h1.2.2.2.2.2
  { hm := hk2
    x := fun r => compIterPM a b r.1 x₀
    v := fun r => if r.1 + 1 < k then 1 else S - k + 1
    hx_pos := fun r => by
      have ho := hodd r.1 r.2
      omega
    hx_odd := fun r => hodd r.1 r.2
    hx_inj := fun r₁ r₂ h => by
      ext
      exact minPeriod_iter_ne hclose hprim.2 (by omega) (by omega) h
    hv_pos := fun r => by split_ifs <;> omega
    hstep := fun r => by
      have hm1 : 1 ≤ k := by omega
      by_cases hlt : r.1 + 1 < k
      · have hnxt : nextIdx hm1 r = ⟨r.1 + 1, hlt⟩ := by
          ext; simp [nextIdx, Nat.mod_eq_of_lt hlt]
        rw [hnxt]
        dsimp only
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        have hs := syrStep_from_compIterPM ha_odd hb (le_refl 1) (hodd r.1 r.2) (fun j hj1 hj2 => by omega)
        simpa [add_comm 1 r.1] using hs
      · have hr_eq : r.1 = k - 1 := by omega
        have hnxt : nextIdx hm1 r = ⟨0, by omega⟩ := by
          ext
          dsimp [nextIdx]
          rw [show r.1 + 1 = k by omega, Nat.mod_self]
        rw [hnxt]
        dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), compIterPM_zero]
        have hs := syrStep_from_compIterPM (a := a) (v := S - k + 1) (t := r.1) (x₀ := x₀) (b := b)
          ha_odd hb (by omega) (hodd r.1 r.2) (fun j hj1 hj2 => by
            apply heven (r.1 + j) <;> omega)
        have hsum : r.1 + (S - k + 1) = S := by omega
        rwa [hsum, hclose] at hs }

def blockStart {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) : ℕ → ℕ
  | 0 => 0
  | r + 1 =>
    let idx : Fin m := ⟨r % m, Nat.mod_lt _ (by have := C.hm; omega)⟩
    blockStart C r + (C.k idx + C.l idx)

lemma blockStart_spec {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) :
    ∀ r : ℕ, r ≤ m →
      compIterPM a b (blockStart C r) (C.t ⟨0, Nat.lt_of_lt_of_le (by decide) C.hm⟩) =
          C.t ⟨r % m, Nat.mod_lt _ (by have := C.hm; omega)⟩ ∧
        blockStart C r = ∑ j ∈ Finset.range r,
          (C.k ⟨j % m, Nat.mod_lt _ (by have := C.hm; omega)⟩ +
            C.l ⟨j % m, Nat.mod_lt _ (by have := C.hm; omega)⟩) ∧
        ((List.range (blockStart C r)).filter
          (fun j => decide (compIterPM a b j (C.t ⟨0, Nat.lt_of_lt_of_le (by decide) C.hm⟩) % 2 = 1))).length =
            ∑ j ∈ Finset.range r, C.k ⟨j % m, Nat.mod_lt _ (by have := C.hm; omega)⟩ := by
  have hm1 : 1 ≤ m := C.hm
  let zeroF : Fin m := ⟨0, Nat.lt_of_lt_of_le (by decide) hm1⟩
  let P : ℕ → Bool := fun j => decide (compIterPM a b j (C.t zeroF) % 2 = 1)
  intro r hr
  induction r with
  | zero =>
    simp [blockStart, compIterPM_zero]
  | succ r ih =>
    rcases ih (by omega) with ⟨ht, hBsum, hlen⟩
    let idx : Fin m := ⟨r % m, Nat.mod_lt _ (by omega)⟩
    have hB_eq : blockStart C (r + 1) = blockStart C r + (C.k idx + C.l idx) := rfl
    have hnext : nextIdx hm1 idx = ⟨(r + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
      ext; exact Nat.mod_add_mod r m 1
    refine ⟨?_, ?_, ?_⟩
    · rw [hB_eq, compIterPM_add, ht, C.hclose idx, hnext]
    · rw [hB_eq, hBsum, Finset.sum_range_succ]
    · have hkl : List.range (C.k idx + C.l idx) =
          List.range (C.k idx) ++ (List.range (C.l idx)).map (C.k idx + ·) := List.range_add
      have hrng : List.range (blockStart C (r + 1)) =
          List.range (blockStart C r) ++
            ((List.range (C.k idx) ++ (List.range (C.l idx)).map (C.k idx + ·)).map
              (blockStart C r + ·)) := by
        rw [hB_eq, List.range_add, hkl]
      rw [hrng, List.filter_append, List.length_append, hlen, Finset.sum_range_succ]
      congr 1
      rw [List.map_append, List.filter_append, List.length_append]
      have h_odd_keep : ((List.range (C.k idx)).map (blockStart C r + ·)).filter P =
          (List.range (C.k idx)).map (blockStart C r + ·) := by
        rw [List.filter_eq_self]
        intro j hj
        rw [List.mem_map] at hj
        rcases hj with ⟨q, hq, rfl⟩
        rw [List.mem_range] at hq
        dsimp [P]
        rw [compIterPM_add, ht, decide_eq_true_eq]
        exact C.hodd idx q hq
      have h_even_drop : (((List.range (C.l idx)).map (C.k idx + ·)).map (blockStart C r + ·)).filter P =
          [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        rw [List.mem_map] at hj
        rcases hj with ⟨q1, hq1, rfl⟩
        rw [List.mem_map] at hq1
        rcases hq1 with ⟨d, hd, rfl⟩
        rw [List.mem_range] at hd
        dsimp [P]
        rw [compIterPM_add, ht]
        have hev : compIterPM a b (C.k idx + d) (C.t ⟨r % m, Nat.mod_lt _ (by omega)⟩) % 2 = 0 :=
          C.heven idx (C.k idx + d) (Nat.le_add_right _ _) (by omega)
        rw [hev]
        decide
      rw [h_odd_keep, h_even_drop, List.length_nil, add_zero, List.length_map, List.length_range]

/-- **Bridge B (`AxbMCycle` with minimal compressed period `C.S` → `SyrOddCycle a b C.K`)**:
for ANY `m`-valley `AxbMCycle a b m` (`2 ≤ C.K`, minimal period `C.S`), the `C.K` odd iterates
along `[0 .. C.S - 1]` form an exact `SyrOddCycle a b C.K`! -/
def axbMCycle_to_syrOddCycle_of_minPeriod {a m : ℕ} {b : ℤ}
    (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m) (hK2 : 2 ≤ C.K)
    (hmin : ∀ p : ℕ, 0 < p → p < C.S →
      compIterPM a b p (C.t ⟨0, Nat.lt_of_lt_of_le (by decide) C.hm⟩) ≠
        C.t ⟨0, Nat.lt_of_lt_of_le (by decide) C.hm⟩) :
    SyrOddCycle a b C.K :=
  let hm1 : 1 ≤ m := C.hm
  let zeroF : Fin m := ⟨0, Nat.lt_of_lt_of_le (by decide) hm1⟩
  let x₀ := C.t zeroF
  let P : ℕ → Bool := fun j => decide (compIterPM a b j x₀ % 2 = 1)
  let js : List ℕ := (List.range C.S).filter P
  have hBS := blockStart_spec C m (le_refl m)
  have hS_eq : blockStart C m = C.S := by
    rw [hBS.2.1, C.S_eq_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (⟨i.1 % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := by
      ext; exact Nat.mod_eq_of_lt i.2
    rw [hi]
  have hlen : js.length = C.K := by
    dsimp [js, P, x₀, zeroF]
    rw [← hS_eq, hBS.2.2, ← Fin.sum_univ_eq_sum_range]
    unfold AxbMCycle.K
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (⟨i.1 % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := by
      ext; exact Nat.mod_eq_of_lt i.2
    rw [hi]
  have hpw : js.Pairwise (· < ·) := (List.pairwise_lt_range : List.Pairwise (· < ·) (List.range C.S)).filter P
  have hltS : ∀ idx : Fin C.K, js[idx.1]'(by omega) < C.S := by
    intro idx
    have hmem : js[idx.1]'(by omega) ∈ js := List.getElem_mem _
    exact (List.mem_range.mp (List.mem_filter.mp hmem).1)
  have hodd_js : ∀ idx : Fin C.K, compIterPM a b (js[idx.1]'(by omega)) x₀ % 2 = 1 := by
    intro idx
    have hmem : js[idx.1]'(by omega) ∈ js := List.getElem_mem _
    exact decide_eq_true_eq.mp (List.mem_filter.mp hmem).2
  have h0_mem : 0 ∈ js := by
    dsimp [js, P, x₀]
    rw [List.mem_filter, List.mem_range]
    refine ⟨by have := C.K_pos; have := C.m_le_L; unfold AxbMCycle.S; omega, ?_⟩
    rw [compIterPM_zero, decide_eq_true_eq]
    exact C.ht_odd zeroF
  have h0_eq : js[0]'(by omega) = 0 := by
    obtain ⟨k0, hk0_lt, hk0_eq⟩ := List.mem_iff_getElem.mp h0_mem
    have hle : js[0]'(by omega) ≤ js[k0] := by
      by_cases h0 : k0 = 0
      · subst h0; exact le_refl _
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hpw) 0 k0 (by omega) hk0_lt (by omega))
    omega
  have hbetween_even : ∀ a₀ b₀ : ℕ, ∀ idx : Fin C.K,
      a₀ = js[idx.1]'(by omega) →
      b₀ = (if h : idx.1 + 1 < C.K then js[idx.1 + 1]'(by omega) else C.S) →
      ∀ j : ℕ, a₀ < j → j < b₀ → compIterPM a b j x₀ % 2 = 0 := by
    intro a₀ b₀ idx ha0 hb0 j haj hjb
    have hjbS : j < C.S := by
      subst hb0
      split_ifs at hjb with h
      · exact lt_trans hjb (hltS ⟨idx.1 + 1, h⟩)
      · exact hjb
    by_contra hnot0
    have hoddj : compIterPM a b j x₀ % 2 = 1 := by omega
    have hj_mem : j ∈ js := by
      dsimp [js, P]
      rw [List.mem_filter, List.mem_range]
      exact ⟨hjbS, decide_eq_true_eq.mpr hoddj⟩
    obtain ⟨q, hq_lt, hq_eq⟩ := List.mem_iff_getElem.mp hj_mem
    have hq_gt : idx.1 < q := by
      by_contra hle
      have hq_le : q ≤ idx.1 := by omega
      have hj_le : js[q] ≤ js[idx.1]'(by omega) := by
        rcases eq_or_lt_of_le hq_le with rfl | hq_lt'
        · exact le_refl _
        · exact le_of_lt ((List.pairwise_iff_getElem.mp hpw) q idx.1 hq_lt (by omega) hq_lt')
      omega
    subst hb0
    split_ifs at hjb with hnext_lt
    · have hle_q : idx.1 + 1 ≤ q := by omega
      have hjb' : js[idx.1 + 1]'(by omega) ≤ js[q] := by
        rcases eq_or_lt_of_le hle_q with hEq | hLt
        · subst hEq; exact le_refl _
        · exact le_of_lt ((List.pairwise_iff_getElem.mp hpw) (idx.1 + 1) q (by omega) hq_lt hLt)
      omega
    · omega
  { hm := hK2
    x := fun idx => compIterPM a b (js[idx.1]'(by omega)) x₀
    v := fun idx =>
      if h : idx.1 + 1 < C.K then js[idx.1 + 1]'(by omega) - js[idx.1]'(by omega)
      else C.S - js[idx.1]'(by omega)
    hx_pos := fun idx => by have := hodd_js idx; omega
    hx_odd := hodd_js
    hx_inj := fun i₁ i₂ heq => by
      have hjeq : js[i₁.1]'(by omega) = js[i₂.1]'(by omega) :=
        minPeriod_iter_ne (C.compIterPM_S zeroF) hmin (hltS i₁) (hltS i₂) heq
      rcases lt_trichotomy i₁.1 i₂.1 with h1 | h1 | h1
      · have hlt := (List.pairwise_iff_getElem.mp hpw) i₁.1 i₂.1 (by omega) (by omega) h1
        omega
      · exact Fin.ext h1
      · have hlt := (List.pairwise_iff_getElem.mp hpw) i₂.1 i₁.1 (by omega) (by omega) h1
        omega
    hv_pos := fun idx => by
      split_ifs with h
      · have hlt := (List.pairwise_iff_getElem.mp hpw) idx.1 (idx.1 + 1) (by omega) (by omega) (by omega)
        omega
      · have := hltS idx
        omega
    hstep := fun idx => by
      have hK1 : 1 ≤ C.K := by omega
      by_cases h : idx.1 + 1 < C.K
      · have hnxt : nextIdx hK1 idx = ⟨idx.1 + 1, h⟩ := by
          ext; dsimp [nextIdx]; exact Nat.mod_eq_of_lt h
        rw [hnxt]
        dsimp only
        simp only [h, ↓reduceDIte]
        have hlt := (List.pairwise_iff_getElem.mp hpw) idx.1 (idx.1 + 1) (by omega) (by omega) (by omega)
        have hs := syrStep_from_compIterPM (a := a)
          (v := js[idx.1 + 1]'(by omega) - js[idx.1]'(by omega))
          (t := js[idx.1]'(by omega)) (x₀ := x₀) (b := b)
          ha_odd hb (by omega) (hodd_js idx)
          (fun j hj1 hj2 => by
            refine hbetween_even _ _ idx rfl rfl _ (by omega) ?_
            simp only [h, ↓reduceDIte]
            omega)
        have hsum : js[idx.1]'(by omega) + (js[idx.1 + 1]'(by omega) - js[idx.1]'(by omega)) =
            js[idx.1 + 1]'(by omega) := by omega
        rwa [hsum] at hs
      · have hnxt : nextIdx hK1 idx = ⟨0, by omega⟩ := by
          ext; dsimp [nextIdx]; rw [show idx.1 + 1 = C.K by omega, Nat.mod_self]
        rw [hnxt]
        dsimp only
        simp only [h, ↓reduceDIte]
        have hlt := hltS idx
        have hs := syrStep_from_compIterPM (a := a)
          (v := C.S - js[idx.1]'(by omega))
          (t := js[idx.1]'(by omega)) (x₀ := x₀) (b := b)
          ha_odd hb (by omega) (hodd_js idx)
          (fun j hj1 hj2 => by
            refine hbetween_even _ _ idx rfl rfl _ (by omega) ?_
            simp only [h, ↓reduceDIte]
            omega)
        have hsum : js[idx.1]'(by omega) + (C.S - js[idx.1]'(by omega)) = C.S := by omega
        have hgoal : compIterPM a b (js[idx.1]'(by omega) + (C.S - js[idx.1]'(by omega))) x₀ =
            compIterPM a b (js[0]'(by omega)) x₀ := by
          rw [hsum, C.compIterPM_S zeroF, h0_eq, compIterPM_zero]
        rwa [hgoal] at hs }

/-- **Bridge Corollaries for `AxbMCycle a b m` (`C.K` Odd Steps, `#967`)**:
1) For ALL `20` odd moduli `a ∈ [3..41]` (`40` signs), NO minimal-period `AxbMCycle a b v` with `C.K = 4` exists!
2) For `3x + 1`, NO minimal-period `AxbMCycle 3 1 v` with `2 ≤ C.K ≤ 13` exists!
3) For `3x - 1`, ANY minimal-period `AxbMCycle 3 (-1) v` with `2 ≤ C.K ≤ 13` has `C.K = 2 ∨ C.K = 7`! -/
theorem elem_axbMCycle_completeness :
    (∀ k ∈ Finset.range 20, ∀ b : ℤ, b = 1 ∨ b = -1 → ∀ v : ℕ,
      ∀ C : AxbMCycle (2 * k + 3) b v, C.K = 4 →
        (∀ p : ℕ, 0 < p → p < C.S →
          compIterPM (2 * k + 3) b p (C.t ⟨0, Nat.lt_of_lt_of_le (by decide) C.hm⟩) ≠
            C.t ⟨0, Nat.lt_of_lt_of_le (by decide) C.hm⟩) → False) ∧
    (∀ v : ℕ, ∀ C : AxbMCycle 3 1 v, 2 ≤ C.K → C.K ≤ 13 →
      (∀ p : ℕ, 0 < p → p < C.S →
        compIterPM 3 1 p (C.t ⟨0, Nat.lt_of_lt_of_le (by decide) C.hm⟩) ≠
          C.t ⟨0, Nat.lt_of_lt_of_le (by decide) C.hm⟩) → False) ∧
    (∀ v : ℕ, ∀ C : AxbMCycle 3 (-1) v, 2 ≤ C.K → C.K ≤ 13 →
      (∀ p : ℕ, 0 < p → p < C.S →
        compIterPM 3 (-1) p (C.t ⟨0, Nat.lt_of_lt_of_le (by decide) C.hm⟩) ≠
          C.t ⟨0, Nat.lt_of_lt_of_le (by decide) C.hm⟩) → C.K = 2 ∨ C.K = 7) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk b hb v C hK4 hmin
    have hodd : (2 * k + 3) % 2 = 1 := by omega
    have hSyr := axbMCycle_to_syrOddCycle_of_minPeriod hodd hb C (by omega) hmin
    rw [hK4] at hSyr
    exact elem_m4_zero_cycles_3_to_41 k hk b hb hSyr
  · intro v C hK2 hK13 hmin
    have hSyr := axbMCycle_to_syrOddCycle_of_minPeriod (by decide) (Or.inl rfl) C hK2 hmin
    exact elem_three_x_plus_one_complete_le_13 C.K hK2 hK13 hSyr
  · intro v C hK2 hK13 hmin
    by_contra hnot
    have hne2 : C.K ≠ 2 := fun h => hnot (Or.inl h)
    have hne7 : C.K ≠ 7 := fun h => hnot (Or.inr h)
    have hSyr := axbMCycle_to_syrOddCycle_of_minPeriod (by decide) (Or.inr rfl) C hK2 hmin
    exact elem_three_x_minus_one_complete_le_13.1 C.K hK2 hK13 hne2 hne7 hSyr

end ElementaryZeroBakerCycles

/-!
## §4. Master Capstone Theorem (`multi_coset_nilpotency_z11_gliders_and_elem_cycles_master`)
-/

section MasterCapstone

/-- **Master Phase 17 Capstone (`multi_coset_nilpotency_z11_gliders_and_elem_cycles_master`)**:
combines ALL 3 unconditional pillars from Reports `DM–DP`:
1. **§1 (`[DN3]` + `[DO2]` + `[DP3]`)**: `ℤ[√-11] mod 3` (`11 ≤ a`) `2`-step & `4`-step glider
   expansion, zero `(3)` hits along `(11, 2)`, unbounded norm divergence `t_z11_glider_unbounded`,
   and real-quadratic `ℤ[√10], ℤ[√11] mod 3` finite attractor contrast!
2. **§2 (`[DM3]`)**: general odd `a ≥ 3, b ∈ {1, -1}` multi-coset `BbackGen` `100%` GoE inactive
   row theorem, constant unit column sum `d / a`, `m`-step rank-`1` collapse, zero-sum
   nilpotency, exact `{d/a, 0}` spectrum, transpose uniform convergence on `A_m`, and exact
   `a = 7, 17, 23` coset-split / coset-flip certifications!
3. **§3 (`[DO1]` + `[DP1]`, ZERO Baker / ZERO Rhin / ZERO PNT)**: unconditional unbounded-`x₀`
   `m = 4` nonexistence across ALL `20` odd moduli `a ∈ [3..41]`, `3x + 1` completeness (`2 ≤ K ≤ 13`),
   `3x - 1` completeness (`2 ≤ K ≤ 13`, isolating ONLY `{5, 7}` at `K = 2` and `{17..91}` at `K = 7`),
   and exact `AxbMCycle` (`C.K = k`) + `IsPrimitiveOneCyclePM` bridges & explicit witnesses! -/
theorem multi_coset_nilpotency_z11_gliders_and_elem_cycles_master :
    (∀ a : ℤ, 11 ≤ a → ∃ a₂ : ℤ, T_Z11^[2] (a, 2) = (-a₂, -2) ∧ 9 * a₂ ≥ 11 * a - 14 ∧
      a + 2 ≤ a₂) ∧
    (∀ M : ℕ, ∃ k : ℕ, M < (normZ11 (T_Z11^[k] (11, 2))).natAbs) ∧
    (IsOrderOfTwo 7 3 ∧ IsOrderOfTwo 17 8 ∧ IsOrderOfTwo 23 11 ∧
      ∀ a : ℕ, [NeZero a] → 3 ≤ a → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      ∀ d m N : ℕ, 1 ≤ m → 1 ≤ d → 1 ≤ N → (2 : ZMod a) ^ d = 1 →
        (∀ y : ZMod (a ^ m), ¬ IsActiveCoset a b d y → ∀ x, BbackGen a b d m N y x = 0) ∧
        (∀ y x₁ x₂ : ZMod (a ^ m), Nat.Coprime x₁.val a → Nat.Coprime x₂.val a →
          matPowQ (BbackGen a b d m N) m y x₁ = matPowQ (BbackGen a b d m N) m y x₂)) ∧
    (∀ k ∈ Finset.range 20, ∀ b : ℤ, b = 1 ∨ b = -1 →
      SyrOddCycle (2 * k + 3) b 4 → False) ∧
    (∀ m : ℕ, 2 ≤ m → m ≤ 13 → SyrOddCycle 3 1 m → False) ∧
    ((∀ m : ℕ, 2 ≤ m → m ≤ 13 → m ≠ 2 → m ≠ 7 → SyrOddCycle 3 (-1) m → False) ∧
      (∀ c : SyrOddCycle 3 (-1) 2, ∃ i₀, c.x i₀ = 5 ∧ ∀ j, 5 ≤ c.x j) ∧
      (∀ c : SyrOddCycle 3 (-1) 7, ∃ i₀, c.x i₀ = 17 ∧ ∀ j, 17 ≤ c.x j)) := by
  refine ⟨?_, t_z11_glider_unbounded, ?_,
    elem_m4_zero_cycles_3_to_41, elem_three_x_plus_one_complete_le_13,
    elem_three_x_minus_one_complete_le_13⟩
  · intro a ha
    obtain ⟨a₂, h1, h2, h3, _⟩ := t_z11_two_step_expansion ha
    exact ⟨a₂, h1, h2, h3⟩
  · refine ⟨multicoset_a7_a17_a23_certifications.1.1,
      multicoset_a7_a17_a23_certifications.1.2.1,
      multicoset_a7_a17_a23_certifications.1.2.2, ?_⟩
    intro a _ ha ha_odd b hb d m N hm hd _hN hd2
    exact ⟨fun y hy x => BbackGen_goe_row_zero a b d m N hy x,
      fun y x₁ x₂ hx1 hx2 => bbackGen_pow_m_rank_one a ha ha_odd b hb d m N hm hd hd2 y x₁ x₂ hx1 hx2⟩

end MasterCapstone

end MultiCosetNilpotencyZ11GlidersAndElementaryHighMCycles

end

