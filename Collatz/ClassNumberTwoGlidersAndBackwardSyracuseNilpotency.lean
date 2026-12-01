module

public import Collatz.TaoFourier

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Class-Number-2 Constructive Quadratic Gliders, `ℤ[√-5]` Parity Obstruction,
# Exact Backward Syracuse `rank-1 + nilpotent(m)` Spectrum, and `a_crit = 4` Mellin Transition

This standalone module formalizes four exact algebraic and analytic pillars from Reports `DF–DL`,
using strictly standard Lean foundations (`{propext, Classical.choice, Quot.sound}`), purely
finite sums, default compiler limits, and targeted `Mathlib` imports:

1. **§1 — Constructive Divergent Glider in `ℤ[√-10] mod 3` (`h = 2`, `[DF2]` + `[DH3]`)**:
   - Exact ring multiplication `mulZ10`, norm `normZ10 (a, b) = a^2 + 10 b^2`, and minimal-norm
     `mod 3` Syracuse-type map `T_Z10` (`u = √-10`), with odd symmetry `T_Z10 (-z) = -T_Z10 z`.
   - Sharp `4`-cycle threshold `(13, 2)` vs **2-Step Anti-Symmetric Expansion (`t_z10_two_step_expansion`)**:
     for `14 ≤ a`, `T_Z10^[2] (a, 2) = (-a', -2)` with `9 * (a' - 13) ≥ 10 * (a - 13)` (`a + 1 ≤ a'`).
   - Proves exponential rate `(10/9)` per 2 steps, zero `(3)`-division hits along the entire orbit,
     and unbounded norm divergence **`t_z10_glider_unbounded`** starting from `(14, 2)`.

2. **§2 — Parity Coordinate-Swap & Obstruction in `ℤ[√-5] mod 2` (`h = 2`, `[DG1]` + `[DI2]` + `[DJ2]`)**:
   - Exact ring multiplication `mulZ5`, norm `normZ5 (a, b) = a^2 + 5 b^2`, and minimal-norm
     `mod 2` map `T_Z5` (`u = √-5`).
   - Exact coordinate swap `T_Z5 (a, b) = ((-5 * b) / 2, a / 2)` on non-divisible states: proves
     `|im|` immediately controls `|re|` and **no nonzero fixed-`|b|` 4-step non-dividing glider
     can persist** (`∀ b ≠ 0, |((-5 * ((-5 * b) / 2 / 2)) / 2 / 2)| > |b|`).
   - Exact cycle certifications `(0, 0)` (length `1`), `(-8, -4)` (length `14`), `(-20, -7)`
     (length `14`), exact `1/4` norm contraction on `(2)`-divisible steps, and `[DJ2]` subcritical
     Lyapunov threshold `(5/4)^3 * (1/4) = 125 / 256 < 1` (`5^3 < 4^4`).

3. **§3 — Exact `Rank-1 + Nilpotent(m)` Backward Syracuse Operator `B_{back}|_{(ℤ/3^m ℤ)^*}` (`[DK2]` + `[DL1]`)**:
   - Exact `ℚ`-valued transfer matrix `BbackMat m` on `(ℤ/3^m ℤ)^*` for ALL `m ≥ 1`.
   - Constant column sum `∑_{y ∈ U_m} BbackMat m y x = 2 / 3` (`bback_col_sum`), exact `3`-adic
     digit-stripping periodicity reduction (`PeriodicMod (k + 1) f → PeriodicMod k (f · B)`),
     proving **`bback_pow_m_rank_one`** (`(BbackMat m)^m` has identical columns across `U_m`),
     nilpotency of order `≤ m` on `{w | ∑_{x ∈ U_m} w x = 0}`, exact `1 + (n-1)` direct-sum
     decomposition, complete eigenvalue rigidity (`μ = 2/3` mult `1` or `μ = 0`), and uniform
     stationary convergence of `(BbackMat m)^T ^ m`.

4. **§4 — The `x_* = -1 / (a - 2)` Coset-Lock Identity & `a_crit = 4` Mellin Phase Transition (`[DK3]` + `[DL2]`)**:
   - Exact unique fixed point `xStar a m` in `ZMod (a^m)` for every odd `a ≥ 3` and `m ≥ 1`,
     its lifted odd integer `v = 1` Syracuse bottleneck congruence, and exact coset-lock identity
     `((a - 2) * 2^j) * xStar a m = -2^j`.
   - Exact Mellin ray symbol `mellinRay a s = a^s / (2^{1+s} - 1)`, derivative `M_a'(0) = log(a/4)`,
     and rigorous sign-flip phase transition between `a = 3` (`s^* > 0`) and `a ≥ 5` (`s^* < 0`).
-/

@[expose] public section

namespace ClassNumberTwoGlidersAndBackwardSyracuseNilpotency

open scoped BigOperators Classical

/-!
===============================================================================
SECTION 1: CONSTRUCTIVE DIVERGENT GLIDER IN `ℤ[√-10] mod 3` (`h = 2`)
===============================================================================
-/

section ZSqrtNeg10Glider

/-- Exact multiplication in `ℤ[√-10]` represented on `ℤ × ℤ` via `(a, b) ↦ a + b√-10`. -/
def mulZ10 (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - 10 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Exact field norm `N(a + b√-10) = a^2 + 10 b^2` on `ℤ × ℤ`. -/
def normZ10 (z : ℤ × ℤ) : ℤ :=
  z.1 ^ 2 + 10 * z.2 ^ 2

theorem normZ10_nonneg (z : ℤ × ℤ) : 0 ≤ normZ10 z := by
  unfold normZ10
  positivity

theorem normZ10_mul (x y : ℤ × ℤ) : normZ10 (mulZ10 x y) = normZ10 x * normZ10 y := by
  unfold normZ10 mulZ10
  ring

theorem mul_uZ10 (z : ℤ × ℤ) : mulZ10 (0, 1) z = (-10 * z.2, z.1) := by
  unfold mulZ10
  ext <;> ring

/-- Canonical minimal-norm balanced residue in `{-1, 0, 1}` modulo `3`. -/
def repMod3 (r : ℤ) : ℤ :=
  if r % 3 = 0 then 0 else if r % 3 = 1 then 1 else -1

theorem repMod3_bounds (r : ℤ) : -1 ≤ repMod3 r ∧ repMod3 r ≤ 1 := by
  unfold repMod3
  split_ifs <;> omega

theorem three_dvd_sub_repMod3 (r : ℤ) : (r - repMod3 r) % 3 = 0 := by
  unfold repMod3
  split_ifs <;> omega

theorem repMod3_neg (r : ℤ) : repMod3 (-r) = -repMod3 r := by
  unfold repMod3
  split_ifs <;> omega

/-- Exact minimal-norm `mod 3` Syracuse-type Collatz map on `ℤ[√-10]` (`u = √-10 = (0, 1)`). -/
def T_Z10 (z : ℤ × ℤ) : ℤ × ℤ :=
  if z.1 % 3 = 0 ∧ z.2 % 3 = 0 then (z.1 / 3, z.2 / 3)
  else
    let uz := mulZ10 (0, 1) z
    ((uz.1 - repMod3 uz.1) / 3, (uz.2 - repMod3 uz.2) / 3)

/-- Odd symmetry `T_Z10 (-z) = -T_Z10 z`, matching `(-u) = -u` sign symmetry. -/
theorem T_Z10_neg (z : ℤ × ℤ) :
    T_Z10 (-z.1, -z.2) = (-(T_Z10 z).1, -(T_Z10 z).2) := by
  unfold T_Z10 mulZ10 repMod3
  split_ifs <;> ext <;> dsimp <;> omega

theorem T_Z10_neg_iter (k : ℕ) (z : ℤ × ℤ) :
    T_Z10^[k] (-z.1, -z.2) = (-(T_Z10^[k] z).1, -(T_Z10^[k] z).2) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, T_Z10_neg, ih]

/-- Sharp `4`-cycle threshold (`[DF2]` / `[DH3]`): at `a = 13`, `(13, 2)` is periodic of period `4`. -/
theorem t_z10_cycle_13 : T_Z10^[4] (13, 2) = (13, 2) := by
  decide

/-- Explicit first step from `(a, 2)`: maps to `(-7, k)` where `a - 1 ≤ 3 * k ≤ a + 1`. -/
theorem t_z10_step1_a2 (a : ℤ) :
    T_Z10 (a, 2) = (-7, (a - repMod3 a) / 3) := by
  unfold T_Z10 mulZ10 repMod3
  split_ifs <;> ext <;> dsimp <;> omega

/-- Explicit second step from `(-7, k)`: maps to `(-((10 * k - repMod3 (10 * k)) / 3), -2)`. -/
theorem t_z10_step2_neg7 (k : ℤ) :
    T_Z10 (-7, k) = (-((10 * k - repMod3 (10 * k)) / 3), -2) := by
  unfold T_Z10 mulZ10 repMod3
  split_ifs <;> ext <;> dsimp <;> omega

/-- **2-Step Anti-Symmetric Expansion Theorem (`[DH3]`)**:
for ALL `a : ℤ` with `14 ≤ a`, `T_Z10^[2] (a, 2) = (-a', -2)` where `9 * (a' - 13) ≥ 10 * (a - 13)`,
so `a + 1 ≤ a'` and neither step takes the `(3)`-division branch. -/
theorem t_z10_two_step_expansion {a : ℤ} (ha : 14 ≤ a) :
    ∃ a' : ℤ, T_Z10^[2] (a, 2) = (-a', -2) ∧
      9 * (a' - 13) ≥ 10 * (a - 13) ∧
      9 * a' ≥ 10 * a - 13 ∧
      a + 1 ≤ a' ∧
      ¬((a % 3 = 0 ∧ (2 : ℤ) % 3 = 0)) ∧
      ¬(((T_Z10 (a, 2)).1 % 3 = 0 ∧ (T_Z10 (a, 2)).2 % 3 = 0)) := by
  let k : ℤ := (a - repMod3 a) / 3
  let a' : ℤ := (10 * k - repMod3 (10 * k)) / 3
  refine ⟨a', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change T_Z10 (T_Z10 (a, 2)) = (-a', -2)
    rw [t_z10_step1_a2, t_z10_step2_neg7]
  · have hrb1 := repMod3_bounds a
    have hrb2 := repMod3_bounds (10 * k)
    have hk_div := three_dvd_sub_repMod3 a
    have ha'_div := three_dvd_sub_repMod3 (10 * k)
    have h3k : 3 * k = a - repMod3 a := by omega
    have h3a' : 3 * a' = 10 * k - repMod3 (10 * k) := by omega
    omega
  · have hrb1 := repMod3_bounds a
    have hrb2 := repMod3_bounds (10 * k)
    have hk_div := three_dvd_sub_repMod3 a
    have ha'_div := three_dvd_sub_repMod3 (10 * k)
    omega
  · have hrb1 := repMod3_bounds a
    have hrb2 := repMod3_bounds (10 * k)
    have hk_div := three_dvd_sub_repMod3 a
    have ha'_div := three_dvd_sub_repMod3 (10 * k)
    omega
  · omega
  · rw [t_z10_step1_a2]
    omega

/-- **4-Step Positive Expansion Theorem (`[DH3]`)**:
for `14 ≤ a`, `T_Z10^[4] (a, 2) = (a₄, 2)` with `81 * (a₄ - 13) ≥ 100 * (a - 13)` and `a + 2 ≤ a₄`. -/
theorem t_z10_four_step_expansion {a : ℤ} (ha : 14 ≤ a) :
    ∃ a₄ : ℤ, T_Z10^[4] (a, 2) = (a₄, 2) ∧
      81 * (a₄ - 13) ≥ 100 * (a - 13) ∧
      81 * a₄ ≥ 100 * a - 247 ∧
      a + 2 ≤ a₄ := by
  rcases t_z10_two_step_expansion ha with ⟨a', h2, h9, _, ha1, _, _⟩
  rcases t_z10_two_step_expansion (by omega : 14 ≤ a') with ⟨a₄, h4, h9', _, ha'1, _, _⟩
  refine ⟨a₄, ?_, ?_, ?_, ?_⟩
  · have hiter : T_Z10^[4] (a, 2) = T_Z10^[2] (T_Z10^[2] (a, 2)) := by rfl
    rw [hiter, h2, T_Z10_neg_iter 2 (a', 2), h4]
    simp
  · nlinarith
  · nlinarith
  · omega

/-- Exact `2*n`-step glider trajectory from `(14, 2)` with zero `(3)`-division hits and exact
`(10/9)^n` exponential amplification `9^n * (a_n - 13) ≥ 10^n`. -/
theorem t_z10_glider_orbit (n : ℕ) :
    ∃ a : ℤ, (14 : ℤ) + n ≤ a ∧
      (9 : ℤ) ^ n * (a - 13) ≥ (10 : ℤ) ^ n ∧
      (if n % 2 = 0 then T_Z10^[2 * n] (14, 2) = (a, 2)
       else T_Z10^[2 * n] (14, 2) = (-a, -2)) := by
  induction n with
  | zero =>
    refine ⟨14, by omega, by norm_num, by simp⟩
  | succ n ih =>
    rcases ih with ⟨a, h14, hexp, horb⟩
    have ha14 : 14 ≤ a := by omega
    rcases t_z10_two_step_expansion ha14 with ⟨a', h2, h9, _, ha1, _, _⟩
    refine ⟨a', by omega, ?_, ?_⟩
    · have h9mul : (9 : ℤ) ^ (n + 1) * (a' - 13) = (9 : ℤ) ^ n * (9 * (a' - 13)) := by ring
      have h10mul : (10 : ℤ) ^ (n + 1) = (10 : ℤ) ^ n * 10 := by ring
      rw [h9mul, h10mul]
      calc (9 : ℤ) ^ n * (9 * (a' - 13))
          ≥ (9 : ℤ) ^ n * (10 * (a - 13)) := by
            gcongr
        _ = ((9 : ℤ) ^ n * (a - 13)) * 10 := by ring
        _ ≥ (10 : ℤ) ^ n * 10 := by gcongr
    · have hstep : T_Z10^[2 * (n + 1)] (14, 2) = T_Z10^[2] (T_Z10^[2 * n] (14, 2)) := by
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
        rw [horb, T_Z10_neg_iter 2 (a, 2), h2]
        simp

/-- The `(14, 2)` glider in `ℤ[√-10] mod 3` NEVER hits the `(3)`-division branch (`d₀ = 0`). -/
theorem t_z10_glider_zero_div (k : ℕ) :
    ¬((T_Z10^[k] (14, 2)).1 % 3 = 0 ∧ (T_Z10^[k] (14, 2)).2 % 3 = 0) := by
  have hk2 : k = 2 * (k / 2) + k % 2 := by omega
  rcases t_z10_glider_orbit (k / 2) with ⟨a, h14, _, horb⟩
  have hr : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hr with hr0 | hr1
  · rw [show k = 2 * (k / 2) by omega]
    by_cases hp : (k / 2) % 2 = 0
    · simp only [hp, ↓reduceIte] at horb; rw [horb]; omega
    · simp only [hp, ↓reduceIte] at horb; rw [horb]; omega
  · rw [show k = 1 + 2 * (k / 2) by omega, Function.iterate_add_apply, Function.iterate_one]
    by_cases hp : (k / 2) % 2 = 0
    · simp only [hp, ↓reduceIte] at horb
      rw [horb, t_z10_step1_a2]; omega
    · simp only [hp, ↓reduceIte] at horb
      have hneg := T_Z10_neg (a, 2)
      dsimp only at hneg
      rw [horb, hneg, t_z10_step1_a2]
      omega

/-- **Unbounded Norm Divergence in `ℤ[√-10] mod 3` (`t_z10_glider_unbounded`, `[DF2]` + `[DH3]`)**:
starting from `(14, 2)`, `normZ10 (T_Z10^[k] (14, 2))` diverges to `+∞`. -/
theorem t_z10_glider_unbounded (M : ℕ) :
    ∃ k : ℕ, M < (normZ10 (T_Z10^[k] (14, 2))).natAbs := by
  refine ⟨2 * (M + 1), ?_⟩
  rcases t_z10_glider_orbit (M + 1) with ⟨a, ha, _, horb⟩
  have hnorm : normZ10 (T_Z10^[2 * (M + 1)] (14, 2)) = a ^ 2 + 40 := by
    by_cases hp : (M + 1) % 2 = 0
    · simp only [hp, ↓reduceIte] at horb; rw [horb, normZ10]; ring
    · simp only [hp, ↓reduceIte] at horb; rw [horb, normZ10]; ring
  rw [hnorm]
  have haM : (M : ℤ) + 15 ≤ a := by omega
  have hsq : ((M : ℤ) + 15) ^ 2 ≤ a ^ 2 := by nlinarith
  have hlt : (M : ℤ) < a ^ 2 + 40 := by nlinarith
  omega

end ZSqrtNeg10Glider

/-!
===============================================================================
SECTION 2: PARITY COORDINATE-SWAP & OBSTRUCTION IN `ℤ[√-5] mod 2` (`h = 2`)
===============================================================================
-/

section ZSqrtNeg5Obstruction

/-- Exact multiplication in `ℤ[√-5]` represented on `ℤ × ℤ` via `(a, b) ↦ a + b√-5`. -/
def mulZ5 (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - 5 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Exact field norm `N(a + b√-5) = a^2 + 5 b^2` on `ℤ × ℤ`. -/
def normZ5 (z : ℤ × ℤ) : ℤ :=
  z.1 ^ 2 + 5 * z.2 ^ 2

theorem normZ5_nonneg (z : ℤ × ℤ) : 0 ≤ normZ5 z := by
  unfold normZ5
  positivity

theorem normZ5_mul (x y : ℤ × ℤ) : normZ5 (mulZ5 x y) = normZ5 x * normZ5 y := by
  unfold normZ5 mulZ5
  ring

theorem mul_uZ5 (z : ℤ × ℤ) : mulZ5 (0, 1) z = (-5 * z.2, z.1) := by
  unfold mulZ5
  ext <;> ring

/-- Exact minimal-norm `mod 2` Syracuse-type Collatz map on `ℤ[√-5]` (`u = √-5 = (0, 1)`).
Equivalently to minimal-norm `mod 2` shifts `{-1, 0}`: `(u0 + s0)/2 = u0 / 2` in `ℤ`. -/
def T_Z5 (z : ℤ × ℤ) : ℤ × ℤ :=
  if z.1 % 2 = 0 ∧ z.2 % 2 = 0 then (z.1 / 2, z.2 / 2)
  else ((-5 * z.2) / 2, z.1 / 2)

theorem t_z5_step_nondiv (z : ℤ × ℤ) (hz : ¬(z.1 % 2 = 0 ∧ z.2 % 2 = 0)) :
    T_Z5 z = ((-5 * z.2) / 2, z.1 / 2) := by
  unfold T_Z5
  simp only [hz, ↓reduceIte]

/-- Divisible `(0, 0) mod 2` steps contract norm by an exact factor `1/4`. -/
theorem t_z5_div_norm (z : ℤ × ℤ) (hz : z.1 % 2 = 0 ∧ z.2 % 2 = 0) :
    4 * normZ5 (T_Z5 z) = normZ5 z := by
  unfold T_Z5 normZ5
  simp only [hz, and_self, ↓reduceIte]
  have hz1 : z.1 = 2 * (z.1 / 2) := by omega
  have hz2 : z.2 = 2 * (z.2 / 2) := by omega
  conv_rhs => rw [hz1, hz2]
  ring

/-- **Exact Parity Coordinate-Swap Lemma (`[DI2]` + `[DG1]`)**:
every non-`(0,0) mod 2` step swaps `re` directly into `im` (`2 * (T_Z5 z).2 = z.1 - z.1 % 2`),
so keeping `|(T_Z5 z).2| ≤ B` immediately forces `|z.1| ≤ 2 * B + 1`. -/
theorem t_z5_parity_coordinate_swap (z : ℤ × ℤ) (hz : ¬(z.1 % 2 = 0 ∧ z.2 % 2 = 0)) :
    2 * (T_Z5 z).2 = z.1 - z.1 % 2 ∧
      2 * (T_Z5 z).1 = -5 * z.2 - (-5 * z.2) % 2 ∧
      |z.1| ≤ 2 * |(T_Z5 z).2| + 1 := by
  rw [t_z5_step_nondiv z hz]
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  rcases abs_cases z.1 with ⟨h1, hp1⟩ | ⟨h1, hn1⟩ <;>
    rcases abs_cases (z.1 / 2) with ⟨h2, hp2⟩ | ⟨h2, hn2⟩ <;>
    omega

/-- **Four-Step Fixed-`b` Non-Dividing Glider Obstruction**:
unlike `ℤ[√-10]` (where `(a, 2)` returns to `(a₄, 2)` with fixed `|b| = 2`), under `T_Z5`
four consecutive non-`(0,0) mod 2` steps transform `b` into `(-5 * ((-5 * b) / 2 / 2)) / 2 / 2`,
which STRICTLY INCREASES `|b|` for EVERY nonzero `b ≠ 0` — obstructing fixed-small-`|b|` gliders! -/
theorem t_z5_four_step_nondiv_im_growth (z : ℤ × ℤ)
    (h0 : ¬(z.1 % 2 = 0 ∧ z.2 % 2 = 0))
    (h1 : ¬((T_Z5 z).1 % 2 = 0 ∧ (T_Z5 z).2 % 2 = 0))
    (h2 : ¬((T_Z5^[2] z).1 % 2 = 0 ∧ (T_Z5^[2] z).2 % 2 = 0))
    (h3 : ¬((T_Z5^[3] z).1 % 2 = 0 ∧ (T_Z5^[3] z).2 % 2 = 0))
    (hb : z.2 ≠ 0) :
    |z.2| < |(T_Z5^[4] z).2| := by
  have hs1 : T_Z5 z = ((-5 * z.2) / 2, z.1 / 2) := t_z5_step_nondiv z h0
  have hs2 : T_Z5^[2] z = ((-5 * (z.1 / 2)) / 2, ((-5 * z.2) / 2) / 2) := by
    change T_Z5 (T_Z5 z) = _
    rw [hs1] at h1 ⊢
    exact t_z5_step_nondiv _ h1
  have hs3 : T_Z5^[3] z =
      ((-5 * (((-5 * z.2) / 2) / 2)) / 2, (-5 * (z.1 / 2)) / 2 / 2) := by
    change T_Z5 (T_Z5^[2] z) = _
    rw [hs2] at h2 ⊢
    exact t_z5_step_nondiv _ h2
  have hs4_im : (T_Z5^[4] z).2 = ((-5 * (((-5 * z.2) / 2) / 2)) / 2) / 2 := by
    change (T_Z5 (T_Z5^[3] z)).2 = _
    rw [hs3] at h3 ⊢
    rw [t_z5_step_nondiv _ h3]
  rw [hs4_im]
  by_cases h1p : z.2 = 1
  · rw [h1p]; decide
  · by_cases h1m : z.2 = -1
    · rw [h1m]; decide
    · set b : ℤ := z.2
      set d1 : ℤ := (-5 * b) / 2
      set d2 : ℤ := d1 / 2
      set d3 : ℤ := (-5 * d2) / 2
      set d4 : ℤ := d3 / 2
      have h1lo : -5 * b - 1 ≤ 2 * d1 := by omega
      have h1hi : 2 * d1 ≤ -5 * b := by omega
      have h2lo : d1 - 1 ≤ 2 * d2 := by omega
      have h2hi : 2 * d2 ≤ d1 := by omega
      have h3lo : -5 * d2 - 1 ≤ 2 * d3 := by omega
      have h3hi : 2 * d3 ≤ -5 * d2 := by omega
      have h4lo : d3 - 1 ≤ 2 * d4 := by omega
      have h4hi : 2 * d4 ≤ d3 := by omega
      have hlb : 25 * b - 12 ≤ 16 * d4 := by linarith
      have hub : 16 * d4 ≤ 25 * b + 15 := by linarith
      have hb2 : 2 ≤ b ∨ b ≤ -2 := by omega
      rcases hb2 with hge2 | hle_neg2
      · have hbd : b < d4 := by linarith
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
        exact hbd
      · have hdb : d4 < b := by linarith
        rw [abs_of_neg (by omega), abs_of_neg (by omega)]
        linarith

/-- Exact subcritical `[DJ2]` Lyapunov contraction inequality in rational form:
`(5 / 4)^3 * (1 / 4) = 125 / 256 < 1` (`N_crit(N=4)^3 = 4^4 = 256 > 125 = N(√-5)^3`). -/
theorem t_z5_subcritical_lyapunov_lt_one :
    ((5 / 4 : ℚ) ^ 3 * (1 / 4 : ℚ) = 125 / 256 ∧
      (5 / 4 : ℚ) ^ 3 * (1 / 4 : ℚ) < 1 ∧
      (5 : ℕ) ^ 3 < 4 ^ 4) := by
  norm_num

/-- Certified `[DJ2]` bounded attractors in `ℤ[√-5] mod 2`: fixed point `(0, 0)`,
length-`14` cycles starting at `(-8, -4)` & `(-20, -7)`, and length-`65` cycle `(-413, 331)`. -/
theorem t_z5_certified_attractors :
    T_Z5 (0, 0) = (0, 0) ∧
      T_Z5^[14] (-8, -4) = (-8, -4) ∧
      T_Z5^[14] (-20, -7) = (-20, -7) ∧
      T_Z5^[65] (-413, 331) = (-413, 331) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have h1 : T_Z5^[13] (-413, 331) = (157, -127) := by decide
  have h2 : T_Z5^[13] (157, -127) = (300, -242) := by decide
  have h3 : T_Z5^[13] (300, -242) = (-113, 92) := by decide
  have h4 : T_Z5^[13] (-113, 92) = (-870, -217) := by decide
  have h5 : T_Z5^[13] (-870, -217) = (-413, 331) := by decide
  calc T_Z5^[65] (-413, 331)
      = T_Z5^[13] (T_Z5^[13] (T_Z5^[13] (T_Z5^[13] (T_Z5^[13] (-413, 331))))) := by
          simp only [← Function.iterate_add_apply]
    _ = (-413, 331) := by rw [h1, h2, h3, h4, h5]

end ZSqrtNeg5Obstruction

/-!
===============================================================================
SECTION 3: EXACT `RANK-1 + NILPOTENT(m)` BACKWARD SYRACUSE OPERATOR `B_{back}|_{(ℤ/3^m ℤ)^*}`
===============================================================================
-/

section BackwardSyracuseNilpotency

/-- Minimum `2`-valuation exponent `v₀(y)` mod `3` so `2^{v₀} y ≡ 1 (mod 3)`: `v₀(1)=2`, `v₀(2)=1`. -/
def v0Back (m : ℕ) (y : ZMod (3 ^ m)) : ℕ :=
  if y.val % 3 = 1 then 2 else 1

/-- Exact normalized geometric `2^{-v}` weight along `r = v₀(y) + 2*j (mod 2 * 3^(m-1))`
for `0 ≤ j < 3^(m-1)`, collapsing the infinite series `∑_{t ≥ 0} 2^{-(r + P t)} / Z(y)`
to an exact rational fraction. -/
def wBack (m j : ℕ) : ℚ :=
  (1 / 4 : ℚ) ^ j * (3 / 4 : ℚ) / (1 - (1 / 4 : ℚ) ^ (3 ^ (m - 1)))

theorem wBack_denom_pos (m : ℕ) : 0 < 1 - (1 / 4 : ℚ) ^ (3 ^ (m - 1)) := by
  have hp : 0 < 3 ^ (m - 1) := pow_pos (by decide) _
  have hlt : (1 / 4 : ℚ) ^ (3 ^ (m - 1)) < 1 :=
    pow_lt_one₀ (by positivity) (by norm_num) (Nat.ne_of_gt hp)
  linarith

theorem wBack_nonneg (m j : ℕ) : 0 ≤ wBack m j := by
  unfold wBack
  exact div_nonneg (mul_nonneg (by positivity) (by norm_num)) (le_of_lt (wBack_denom_pos m))

theorem sum_wBack_eq_one (m : ℕ) :
    ∑ j ∈ Finset.range (3 ^ (m - 1)), wBack m j = 1 := by
  have hgeom : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, (1 / 4 : ℚ) ^ j * (3 / 4 : ℚ) = 1 - (1 / 4 : ℚ) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  unfold wBack
  rw [← Finset.sum_div, hgeom (3 ^ (m - 1))]
  exact div_self (ne_of_gt (wBack_denom_pos m))

/-- Exact rational backward Syracuse Markov operator `B_{back}|_{(ℤ/3^m ℤ)^*}` for all `m ≥ 1`,
zero outside units `(ℤ/3^m ℤ)^*` (`y.val % 3 = 0 ∨ x.val % 3 = 0`). -/
def BbackMat (m : ℕ) (y x : ZMod (3 ^ m)) : ℚ :=
  if y.val % 3 = 0 ∨ x.val % 3 = 0 then 0
  else
    ∑ j ∈ Finset.range (3 ^ (m - 1)), ∑ ka ∈ Finset.range 3,
      if ((((y.val + ka * 3 ^ m) * 2 ^ (v0Back m y + 2 * j) - 1) / 3 : ℕ) : ZMod (3 ^ m)) = x
      then wBack m j * (1 / 3 : ℚ) else 0

theorem BbackMat_nonneg (m : ℕ) (y x : ZMod (3 ^ m)) : 0 ≤ BbackMat m y x := by
  unfold BbackMat
  split_ifs
  · exact le_refl 0
  · refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun ka _ => ?_
    split_ifs
    · exact mul_nonneg (wBack_nonneg m j) (by norm_num)
    · exact le_refl 0

theorem BbackMat_eq_zero_left (m : ℕ) {y : ZMod (3 ^ m)} (hy : y.val % 3 = 0)
    (x : ZMod (3 ^ m)) : BbackMat m y x = 0 := by
  unfold BbackMat
  simp [hy]

theorem BbackMat_eq_zero_right (m : ℕ) (y : ZMod (3 ^ m)) {x : ZMod (3 ^ m)}
    (hx : x.val % 3 = 0) : BbackMat m y x = 0 := by
  unfold BbackMat
  simp [hx]

/-- Matrix multiplication over finite index `n → n → ℚ`. -/
def matMul {n : Type*} [Fintype n] (A B : n → n → ℚ) (y x : n) : ℚ :=
  ∑ z : n, A y z * B z x

/-- Matrix power over finite index `n → n → ℚ`. -/
def matPow {n : Type*} [Fintype n] [DecidableEq n] (A : n → n → ℚ) : ℕ → n → n → ℚ
  | 0 => fun y x => if y = x then 1 else 0
  | k + 1 => matMul (matPow A k) A

/-- Column action `A *ᵥ v` over finite index `n`. -/
def matVec {n : Type*} [Fintype n] (A : n → n → ℚ) (v : n → ℚ) (y : n) : ℚ :=
  ∑ x : n, A y x * v x

/-- Row action `v^T * A` over finite index `n`. -/
def vecMat {n : Type*} [Fintype n] (v : n → ℚ) (A : n → n → ℚ) (x : n) : ℚ :=
  ∑ y : n, v y * A y x

theorem matMul_assoc {n : Type*} [Fintype n] (A B C : n → n → ℚ) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext y x
  unfold matMul
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem matPow_one {n : Type*} [Fintype n] [DecidableEq n] (A : n → n → ℚ) :
    matPow A 1 = A := by
  funext y x
  simp [matPow, matMul]

theorem matPow_succ' {n : Type*} [Fintype n] [DecidableEq n] (A : n → n → ℚ) (k : ℕ) :
    matPow A (k + 1) = matMul A (matPow A k) := by
  induction k with
  | zero =>
    rw [matPow_one]
    funext y x
    simp [matPow, matMul]
  | succ k ih =>
    calc matPow A (k + 2)
        = matMul (matPow A (k + 1)) A := rfl
      _ = matMul (matMul A (matPow A k)) A := by rw [ih]
      _ = matMul A (matMul (matPow A k) A) := matMul_assoc A (matPow A k) A
      _ = matMul A (matPow A (k + 1)) := rfl

theorem matVec_matPow_succ {n : Type*} [Fintype n] [DecidableEq n]
    (A : n → n → ℚ) (k : ℕ) (v : n → ℚ) :
    matVec (matPow A (k + 1)) v = matVec (matPow A k) (matVec A v) := by
  funext y
  rw [show matPow A (k + 1) = matMul (matPow A k) A from rfl]
  unfold matVec matMul
  calc ∑ x : n, (∑ z : n, matPow A k y z * A z x) * v x
      = ∑ x : n, ∑ z : n, matPow A k y z * (A z x * v x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => mul_assoc _ _ _
    _ = ∑ z : n, ∑ x : n, matPow A k y z * (A z x * v x) := Finset.sum_comm
    _ = ∑ z : n, matPow A k y z * ∑ x : n, A z x * v x := by
          refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm

theorem matVec_matPow_succ' {n : Type*} [Fintype n] [DecidableEq n]
    (A : n → n → ℚ) (k : ℕ) (v : n → ℚ) :
    matVec (matPow A (k + 1)) v = matVec A (matVec (matPow A k) v) := by
  funext y
  rw [matPow_succ']
  unfold matVec matMul
  calc ∑ x : n, (∑ z : n, A y z * matPow A k z x) * v x
      = ∑ x : n, ∑ z : n, A y z * (matPow A k z x * v x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => mul_assoc _ _ _
    _ = ∑ z : n, ∑ x : n, A y z * (matPow A k z x * v x) := Finset.sum_comm
    _ = ∑ z : n, A y z * ∑ x : n, matPow A k z x * v x := by
          refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm

/-- Canonical equivalence `ZMod (3^m) × Fin 3 ≃ ZMod (3^(m+1))`. -/
def zmodSplitEquiv (m : ℕ) : ZMod (3 ^ m) × Fin 3 ≃ ZMod (3 ^ (m + 1)) where
  toFun p := ((p.1.val + p.2.1 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
  invFun z := (((z.val : ℕ) : ZMod (3 ^ m)), ⟨z.val / 3 ^ m,
    Nat.div_lt_of_lt_mul (by
      have h2 : NeZero (3 ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by decide)⟩
      calc z.val < 3 ^ (m + 1) := @ZMod.val_lt _ h2 z
        _ = 3 ^ m * 3 := by ring)⟩)
  left_inv p := by
    rcases p with ⟨y, ka⟩
    have h1 : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
    have hy : y.val < 3 ^ m := @ZMod.val_lt _ h1 y
    have hka : ka.1 < 3 := ka.2
    have hlt : y.val + ka.1 * 3 ^ m < 3 ^ (m + 1) := by
      have : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
      nlinarith
    have hval : ((y.val + ka.1 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))).val = y.val + ka.1 * 3 ^ m := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    ext
    · dsimp
      rw [hval, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      exact @ZMod.natCast_zmod_val _ h1 y
    · dsimp
      rw [hval]
      have hpos : 0 < 3 ^ m := pow_pos (by decide) m
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hy, zero_add]
  right_inv z := by
    have h2 : NeZero (3 ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by decide)⟩
    have hmod : (((z.val : ℕ) : ZMod (3 ^ m))).val = z.val % 3 ^ m := ZMod.val_natCast _ _
    dsimp
    rw [hmod, mul_comm (z.val / 3 ^ m), Nat.mod_add_div]
    exact @ZMod.natCast_zmod_val _ h2 z

private lemma projThree_split (m : ℕ) (p : ZMod (3 ^ m) × Fin 3) :
    projThree m (zmodSplitEquiv m p) = p.1 := by
  have h1 : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  dsimp [zmodSplitEquiv]
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  exact @ZMod.natCast_zmod_val _ h1 p.1

private lemma zmodSplit_val (m : ℕ) (p : ZMod (3 ^ m) × Fin 3) :
    (zmodSplitEquiv m p).val = p.1.val + p.2.1 * 3 ^ m := by
  have h1 : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have hp : p.1.val < 3 ^ m := @ZMod.val_lt _ h1 p.1
  have hk : p.2.1 < 3 := p.2.2
  have hlt : p.1.val + p.2.1 * 3 ^ m < 3 ^ (m + 1) := by
    have : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
    nlinarith
  dsimp [zmodSplitEquiv]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private lemma zmod_eq_one_plus_three_mul_iff (m : ℕ) (hm : 1 ≤ m) (z : ZMod (3 ^ (m + 1)))
    (x : ZMod (3 ^ m)) (s j : ℕ) (hs : s = 1 ∨ s = 2) :
    ((projThree m z).val % 3 ≠ 0 ∧ v0Back m (projThree m z) = s ∧
        ((((z.val * 2 ^ (s + 2 * j) - 1) / 3 : ℕ) : ZMod (3 ^ m)) = x)) ↔
      z * (2 : ZMod (3 ^ (m + 1))) ^ (s + 2 * j) = 3 * (x.val : ZMod (3 ^ (m + 1))) + 1 := by
  have h1 : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have h2 : NeZero (3 ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by decide)⟩
  have h3m : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
  have hpval : (projThree m z).val % 3 = z.val % 3 := by
    have hproj : projThree m z = ((z.val : ℕ) : ZMod (3 ^ m)) := by
      calc projThree m z = projThree m ((z.val : ℕ) : ZMod (3 ^ (m + 1))) := by
            rw [@ZMod.natCast_zmod_val _ h2 z]
        _ = ((z.val : ℕ) : ZMod (3 ^ m)) := map_natCast _ _
    rw [hproj, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3m]
  have h2pow : (2 : ℕ) ^ (s + 2 * j) % 3 = if s = 2 then 1 else 2 := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    have h4 : (4 ^ j : ℕ) % 3 = 1 := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, Nat.mul_mod, ih]
    rcases hs with rfl | rfl
    · simp [Nat.mul_mod, h4]
    · rw [Nat.mul_mod, h4]; decide
  constructor
  · rintro ⟨hne0, hvs, hqx⟩
    have hzp : z.val % 3 = if s = 2 then 1 else 2 := by
      rw [← hpval]
      unfold v0Back at hvs
      rcases hs with rfl | rfl <;> split_ifs at hvs <;> simp <;> omega
    have hprod_mod : (z.val * 2 ^ (s + 2 * j)) % 3 = 1 := by
      rw [Nat.mul_mod, hzp, h2pow]
      rcases hs with rfl | rfl <;> simp
    have hpos : 1 ≤ z.val * 2 ^ (s + 2 * j) := by
      by_contra hc
      have h0 : z.val * 2 ^ (s + 2 * j) = 0 := by omega
      rw [h0] at hprod_mod; omega
    set q := (z.val * 2 ^ (s + 2 * j) - 1) / 3
    have hdiv3 : 3 * q = z.val * 2 ^ (s + 2 * j) - 1 := by omega
    have hqx' : q % 3 ^ m = x.val := by
      have := congrArg ZMod.val hqx
      rw [ZMod.val_natCast] at this
      exact this
    have h3q : (3 * q) % 3 ^ (m + 1) = 3 * x.val := by
      rw [show 3 ^ (m + 1) = 3 * 3 ^ m by ring, Nat.mul_mod_mul_left, hqx']
    have hzcast : ((z.val * 2 ^ (s + 2 * j) - 1 : ℕ) : ZMod (3 ^ (m + 1))) =
        3 * (x.val : ZMod (3 ^ (m + 1))) := by
      rw [← hdiv3]
      calc ((3 * q : ℕ) : ZMod (3 ^ (m + 1)))
          = (((3 * q) % 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 1))) := (ZMod.natCast_mod _ _).symm
        _ = ((3 * x.val : ℕ) : ZMod (3 ^ (m + 1))) := by rw [h3q]
        _ = 3 * (x.val : ZMod (3 ^ (m + 1))) := by push_cast; ring
    have hsub := Nat.sub_add_cancel hpos
    have h' := congrArg (Nat.cast : ℕ → ZMod (3 ^ (m + 1))) hsub
    rw [Nat.cast_add, Nat.cast_one, hzcast] at h'
    simpa [Nat.cast_mul, Nat.cast_pow, @ZMod.natCast_zmod_val _ h2 z] using h'.symm
  · intro heq
    have heq_nat : ((z.val * 2 ^ (s + 2 * j) : ℕ) : ZMod (3 ^ (m + 1))) =
        ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
      have h' := heq
      rw [← @ZMod.natCast_zmod_val _ h2 z] at h'
      push_cast
      exact h'
    have hmod_m1 : (z.val * 2 ^ (s + 2 * j)) % 3 ^ (m + 1) = (3 * x.val + 1) % 3 ^ (m + 1) := by
      have := congrArg ZMod.val heq_nat
      simpa only [ZMod.val_natCast] using this
    have hxlt : x.val < 3 ^ m := @ZMod.val_lt _ h1 x
    have h3xlt : 3 * x.val + 1 < 3 ^ (m + 1) := by
      have : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
      omega
    rw [Nat.mod_eq_of_lt h3xlt] at hmod_m1
    have h3m1 : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (Nat.succ_ne_zero m)
    have hprod_mod : (z.val * 2 ^ (s + 2 * j)) % 3 = 1 := by
      calc (z.val * 2 ^ (s + 2 * j)) % 3
          = ((z.val * 2 ^ (s + 2 * j)) % 3 ^ (m + 1)) % 3 := (Nat.mod_mod_of_dvd _ h3m1).symm
        _ = (3 * x.val + 1) % 3 := by rw [hmod_m1]
        _ = 1 := by omega
    have hzp : z.val % 3 = if s = 2 then 1 else 2 := by
      rw [Nat.mul_mod, h2pow] at hprod_mod
      rcases hs with rfl | rfl <;> simp at hprod_mod ⊢ <;> omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hpval, hzp]; rcases hs with rfl | rfl <;> simp
    · unfold v0Back; rw [hpval, hzp]; rcases hs with rfl | rfl <;> simp
    · have hpos : 1 ≤ z.val * 2 ^ (s + 2 * j) := by
        by_contra hc; have : z.val * 2 ^ (s + 2 * j) = 0 := by omega
        omega
      obtain ⟨t, ht⟩ : ∃ t : ℕ, z.val * 2 ^ (s + 2 * j) = 3 * x.val + 1 + t * 3 ^ (m + 1) :=
        ⟨(z.val * 2 ^ (s + 2 * j)) / 3 ^ (m + 1), by
          rw [← hmod_m1, mul_comm _ (3 ^ (m + 1)), Nat.mod_add_div]⟩
      have hdiv3 : (z.val * 2 ^ (s + 2 * j) - 1) / 3 = x.val + t * 3 ^ m := by
        have h1' : z.val * 2 ^ (s + 2 * j) - 1 = 3 * (x.val + t * 3 ^ m) := by
          calc z.val * 2 ^ (s + 2 * j) - 1
              = (3 * x.val + t * (3 * 3 ^ m) + 1) - 1 := by
                  rw [ht, show 3 ^ (m + 1) = 3 * 3 ^ m by ring,
                    show 3 * x.val + 1 + t * (3 * 3 ^ m) = 3 * x.val + t * (3 * 3 ^ m) + 1 by ring]
            _ = 3 * (x.val + t * 3 ^ m) := by rw [Nat.add_sub_cancel]; ring
        rw [h1', Nat.mul_div_right _ (by decide : 0 < 3)]
      rw [hdiv3, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      exact @ZMod.natCast_zmod_val _ h1 x

/-- Unique lifted preimage `z = (3 * x + 1) * 2^{-r}` in `ZMod (3^(m+1))`. -/
def preZ (m r : ℕ) (x : ZMod (3 ^ m)) : ZMod (3 ^ (m + 1)) :=
  (3 * (x.val : ZMod (3 ^ (m + 1))) + 1) * ((2 : ZMod (3 ^ (m + 1)))⁻¹) ^ r

private lemma zmod_two_mul_inv (n : ℕ) :
    (2 : ZMod (3 ^ n)) * (2 : ZMod (3 ^ n))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one 2 (Nat.Coprime.pow_right n (by decide))

private lemma preZ_unique_eq (m r : ℕ) (x : ZMod (3 ^ m)) (z : ZMod (3 ^ (m + 1))) :
    (z * (2 : ZMod (3 ^ (m + 1))) ^ r = 3 * (x.val : ZMod (3 ^ (m + 1))) + 1) ↔
      z = preZ m r x := by
  have h2 : (2 : ZMod (3 ^ (m + 1))) ^ r * ((2 : ZMod (3 ^ (m + 1)))⁻¹) ^ r = 1 := by
    rw [← mul_pow, zmod_two_mul_inv, one_pow]
  constructor
  · intro hz
    have hmul := congrArg (· * ((2 : ZMod (3 ^ (m + 1)))⁻¹) ^ r) hz
    rw [mul_assoc, h2, mul_one] at hmul
    exact hmul
  · intro hz
    rw [hz, preZ, mul_assoc, mul_comm (((2 : ZMod (3 ^ (m + 1)))⁻¹) ^ r), h2, mul_one]

/-- **Core Collapsed Left-Action Formula**:
summing `f y * BbackMat m y x` over `y : ZMod (3^m)` (`3 ∤ x.val`) collapses via `zmodSplitEquiv`
to a sum purely over `(s, j) ∈ {1, 2} × [0, 3^(m-1))` evaluated at `projThree m (preZ m (s + 2*j) x)`. -/
theorem vecMat_BbackMat_eq (m : ℕ) (hm : 1 ≤ m) (f : ZMod (3 ^ m) → ℚ)
    {x : ZMod (3 ^ m)} (hx : x.val % 3 ≠ 0) :
    vecMat f (BbackMat m) x =
      ∑ s ∈ ({1, 2} : Finset ℕ), ∑ j ∈ Finset.range (3 ^ (m - 1)),
        f (projThree m (preZ m (s + 2 * j) x)) * (wBack m j * (1 / 3 : ℚ)) := by
  unfold vecMat BbackMat
  have hterm : ∀ y : ZMod (3 ^ m),
      f y * (if y.val % 3 = 0 ∨ x.val % 3 = 0 then 0 else
        ∑ j ∈ Finset.range (3 ^ (m - 1)), ∑ ka ∈ Finset.range 3,
          if ((((y.val + ka * 3 ^ m) * 2 ^ (v0Back m y + 2 * j) - 1) / 3 : ℕ) : ZMod (3 ^ m)) = x
          then wBack m j * (1 / 3 : ℚ) else 0) =
      ∑ s ∈ ({1, 2} : Finset ℕ), ∑ j ∈ Finset.range (3 ^ (m - 1)), ∑ ka : Fin 3,
        if (y.val % 3 ≠ 0 ∧ v0Back m y = s ∧
            ((((y.val + ka.1 * 3 ^ m) * 2 ^ (s + 2 * j) - 1) / 3 : ℕ) : ZMod (3 ^ m)) = x)
        then f y * (wBack m j * (1 / 3 : ℚ)) else 0 := by
    intro y
    by_cases hy : y.val % 3 = 0
    · simp [hy]
    · have hvs : v0Back m y = 1 ∨ v0Back m y = 2 := by
        unfold v0Back; split_ifs <;> simp
      simp only [hy, hx, or_self, ↓reduceIte, Finset.mul_sum]
      rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      rcases hvs with hv1 | hv2
      · rw [hv1]
        have hzero :
            ∑ j ∈ Finset.range (3 ^ (m - 1)), ∑ ka : Fin 3,
              (if (y.val % 3 ≠ 0 ∧ 1 = 2 ∧
                  ((((y.val + ka.1 * 3 ^ m) * 2 ^ (2 + 2 * j) - 1) / 3 : ℕ) : ZMod (3 ^ m)) = x)
               then f y * (wBack m j * (1 / 3 : ℚ)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun ka _ => ?_
          simp
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun ka _ => ?_
        simp [hy]
      · rw [hv2]
        have hzero :
            ∑ j ∈ Finset.range (3 ^ (m - 1)), ∑ ka : Fin 3,
              (if (y.val % 3 ≠ 0 ∧ 2 = 1 ∧
                  ((((y.val + ka.1 * 3 ^ m) * 2 ^ (1 + 2 * j) - 1) / 3 : ℕ) : ZMod (3 ^ m)) = x)
               then f y * (wBack m j * (1 / 3 : ℚ)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun ka _ => ?_
          simp
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun ka _ => ?_
        simp [hy]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs12 : s = 1 ∨ s = 2 := by
    simpa [Finset.mem_insert, Finset.mem_singleton] using hs
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fintype.sum_prod_type']
  rw [Fintype.sum_equiv (zmodSplitEquiv m)
    (fun p : ZMod (3 ^ m) × Fin 3 =>
      if (p.1.val % 3 ≠ 0 ∧ v0Back m p.1 = s ∧
          ((((p.1.val + p.2.1 * 3 ^ m) * 2 ^ (s + 2 * j) - 1) / 3 : ℕ) : ZMod (3 ^ m)) = x)
      then f p.1 * (wBack m j * (1 / 3 : ℚ)) else 0)
    (fun z : ZMod (3 ^ (m + 1)) =>
      if z = preZ m (s + 2 * j) x
      then f (projThree m z) * (wBack m j * (1 / 3 : ℚ)) else 0)
    (fun p => by
      have hp := projThree_split m p
      have hv := zmodSplit_val m p
      have hiff := zmod_eq_one_plus_three_mul_iff m hm (zmodSplitEquiv m p) x s j hs12
      have huniq := preZ_unique_eq m (s + 2 * j) x (zmodSplitEquiv m p)
      rw [hp, hv] at hiff
      rw [hp]
      simp_rw [hiff, huniq])]
  simp

/-- **Constant Column Sum (`2 / 3`) on `(ℤ/3^m ℤ)^*` (`[DJ3]` + `[DK2]` + `[DL1]`)**:
for ALL `m ≥ 1` and ALL `x ∈ (ℤ/3^m ℤ)^*`, `∑ y, BbackMat m y x = 2 / 3`. -/
theorem bback_col_sum (m : ℕ) (hm : 1 ≤ m) {x : ZMod (3 ^ m)} (hx : x.val % 3 ≠ 0) :
    ∑ y : ZMod (3 ^ m), BbackMat m y x = (2 / 3 : ℚ) := by
  have h := vecMat_BbackMat_eq m hm (fun _ => (1 : ℚ)) hx
  unfold vecMat at h
  simp only [one_mul] at h
  rw [h, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  have hhalf : ∑ j ∈ Finset.range (3 ^ (m - 1)), wBack m j * (1 / 3 : ℚ) = (1 / 3 : ℚ) := by
    rw [← Finset.sum_mul, sum_wBack_eq_one, one_mul]
  rw [hhalf]
  norm_num

theorem bback_pow_col_sum (m : ℕ) (hm : 1 ≤ m) (k : ℕ) {x : ZMod (3 ^ m)} (hx : x.val % 3 ≠ 0) :
    ∑ y : ZMod (3 ^ m), matPow (BbackMat m) k y x = (2 / 3 : ℚ) ^ k := by
  induction k generalizing x with
  | zero =>
    unfold matPow
    simp
  | succ k ih =>
    unfold matPow matMul
    calc ∑ y : ZMod (3 ^ m), ∑ z : ZMod (3 ^ m), matPow (BbackMat m) k y z * BbackMat m z x
        = ∑ z : ZMod (3 ^ m), (∑ y : ZMod (3 ^ m), matPow (BbackMat m) k y z) * BbackMat m z x := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_mul]
      _ = ∑ z : ZMod (3 ^ m), (2 / 3 : ℚ) ^ k * BbackMat m z x := by
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hz : z.val % 3 = 0
            · rw [BbackMat_eq_zero_left m hz x, mul_zero, mul_zero]
            · rw [ih hz]
      _ = (2 / 3 : ℚ) ^ k * ∑ z : ZMod (3 ^ m), BbackMat m z x := by rw [← Finset.mul_sum]
      _ = (2 / 3 : ℚ) ^ (k + 1) := by rw [bback_col_sum m hm hx, pow_succ]

theorem bback_pow_eq_zero_left (m k : ℕ) (hk : 1 ≤ k) {y : ZMod (3 ^ m)} (hy : y.val % 3 = 0)
    (x : ZMod (3 ^ m)) : matPow (BbackMat m) k y x = 0 := by
  induction k generalizing y x with
  | zero => omega
  | succ k _ =>
    rw [matPow_succ']
    unfold matMul
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [BbackMat_eq_zero_left m hy z, zero_mul]

theorem bback_pow_eq_zero_right (m k : ℕ) (hk : 1 ≤ k) (y : ZMod (3 ^ m)) {x : ZMod (3 ^ m)}
    (hx : x.val % 3 = 0) : matPow (BbackMat m) k y x = 0 := by
  induction k generalizing y x with
  | zero => omega
  | succ k _ =>
    unfold matPow matMul
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [BbackMat_eq_zero_right m z hx, mul_zero]

/-- Unit-supported `3^k`-periodicity predicate on `(ℤ/3^m ℤ)^*`. -/
def PeriodicMod (m k : ℕ) (f : ZMod (3 ^ m) → ℚ) : Prop :=
  ∀ y₁ y₂ : ZMod (3 ^ m), y₁.val % 3 ≠ 0 → y₂.val % 3 ≠ 0 →
    y₁.val % 3 ^ k = y₂.val % 3 ^ k → f y₁ = f y₂

private lemma preZ_projThree_mod_pow (m k r : ℕ) (hk : k + 1 ≤ m)
    {x₁ x₂ : ZMod (3 ^ m)} (hmod : x₁.val % 3 ^ k = x₂.val % 3 ^ k) :
    (projThree m (preZ m r x₁)).val % 3 ≠ 0 ∧
      (projThree m (preZ m r x₂)).val % 3 ≠ 0 ∧
      (projThree m (preZ m r x₁)).val % 3 ^ (k + 1) =
        (projThree m (preZ m r x₂)).val % 3 ^ (k + 1) := by
  have hm : 1 ≤ m := by omega
  have h1 : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have h2 : NeZero (3 ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by decide)⟩
  have h3d : 3 ^ (k + 1) ∣ 3 ^ (m + 1) := Nat.pow_dvd_pow 3 (by omega)
  have h3m : 3 ^ (k + 1) ∣ 3 ^ m := Nat.pow_dvd_pow 3 hk
  have h3_1 : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
  have hcast : ∀ x : ZMod (3 ^ m),
      (projThree m (preZ m r x)).val % 3 ^ (k + 1) = (preZ m r x).val % 3 ^ (k + 1) := by
    intro x
    have hp : projThree m (preZ m r x) = (((preZ m r x).val : ℕ) : ZMod (3 ^ m)) := by
      calc projThree m (preZ m r x)
          = projThree m (((preZ m r x).val : ℕ) : ZMod (3 ^ (m + 1))) := by
              rw [@ZMod.natCast_zmod_val _ h2 (preZ m r x)]
        _ = (((preZ m r x).val : ℕ) : ZMod (3 ^ m)) := map_natCast _ _
    rw [hp, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3m]
  have hne : ∀ x : ZMod (3 ^ m), (projThree m (preZ m r x)).val % 3 ≠ 0 := by
    intro x
    have hp : projThree m (preZ m r x) = (((preZ m r x).val : ℕ) : ZMod (3 ^ m)) := by
      calc projThree m (preZ m r x)
          = projThree m (((preZ m r x).val : ℕ) : ZMod (3 ^ (m + 1))) := by
              rw [@ZMod.natCast_zmod_val _ h2 (preZ m r x)]
        _ = (((preZ m r x).val : ℕ) : ZMod (3 ^ m)) := map_natCast _ _
    rw [hp, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3_1]
    have heq := (preZ_unique_eq m r x (preZ m r x)).mpr rfl
    have heq_m1 : ((preZ m r x).val * 2 ^ r) % 3 ^ (m + 1) = (3 * x.val + 1) % 3 ^ (m + 1) := by
      have hcast_eq : (((preZ m r x).val * 2 ^ r : ℕ) : ZMod (3 ^ (m + 1))) =
          ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
        have h' := heq
        rw [← @ZMod.natCast_zmod_val _ h2 (preZ m r x)] at h'
        push_cast
        exact h'
      have := congrArg ZMod.val hcast_eq
      simpa only [ZMod.val_natCast] using this
    have h3dvd : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (Nat.succ_ne_zero m)
    have hmul3 : ((preZ m r x).val * 2 ^ r) % 3 = 1 := by
      calc ((preZ m r x).val * 2 ^ r) % 3
          = (((preZ m r x).val * 2 ^ r) % 3 ^ (m + 1)) % 3 := (Nat.mod_mod_of_dvd _ h3dvd).symm
        _ = ((3 * x.val + 1) % 3 ^ (m + 1)) % 3 := by rw [heq_m1]
        _ = (3 * x.val + 1) % 3 := Nat.mod_mod_of_dvd _ h3dvd
        _ = 1 := by omega
    intro hz0
    rw [Nat.mul_mod, hz0, zero_mul, Nat.zero_mod] at hmul3
    omega
  refine ⟨hne x₁, hne x₂, ?_⟩
  rw [hcast x₁, hcast x₂]
  let ψ : ZMod (3 ^ (m + 1)) →+* ZMod (3 ^ (k + 1)) :=
    ZMod.castHom h3d (ZMod (3 ^ (k + 1)))
  have h3x : (3 * (x₁.val : ZMod (3 ^ (k + 1))) + 1) =
      3 * (x₂.val : ZMod (3 ^ (k + 1))) + 1 := by
    let d := 3 ^ k
    let r := x₁.val % d
    have hr1 : x₁.val = r + (x₁.val / d) * d := by
      dsimp [r, d]; rw [mul_comm (x₁.val / 3 ^ k), Nat.mod_add_div]
    have hr2 : x₂.val = r + (x₂.val / d) * d := by
      dsimp [r, d]; rw [hmod, mul_comm (x₂.val / 3 ^ k), Nat.mod_add_div]
    have hd3 : 3 * d = 3 ^ (k + 1) := by dsimp [d]; ring
    have heq1 : ((3 * x₁.val + 1 : ℕ) : ZMod (3 ^ (k + 1))) =
        ((3 * r + 1 : ℕ) : ZMod (3 ^ (k + 1))) := by
      have hnat : 3 * x₁.val + 1 = (3 * r + 1) + (x₁.val / d) * 3 ^ (k + 1) := by
        conv_lhs => rw [hr1]
        rw [← hd3]; ring
      rw [hnat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    have heq2 : ((3 * x₂.val + 1 : ℕ) : ZMod (3 ^ (k + 1))) =
        ((3 * r + 1 : ℕ) : ZMod (3 ^ (k + 1))) := by
      have hnat : 3 * x₂.val + 1 = (3 * r + 1) + (x₂.val / d) * 3 ^ (k + 1) := by
        conv_lhs => rw [hr2]
        rw [← hd3]; ring
      rw [hnat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using heq1.trans heq2.symm
  have hψ : ψ (preZ m r x₁) = ψ (preZ m r x₂) := by
    unfold preZ
    simp only [map_mul, map_add, map_natCast, map_one, map_ofNat]
    rw [h3x]
  have hval_eq : ∀ z : ZMod (3 ^ (m + 1)), (ψ z).val = z.val % 3 ^ (k + 1) := by
    intro z
    have hψz : ψ z = ((z.val : ℕ) : ZMod (3 ^ (k + 1))) := by
      calc ψ z = ψ ((z.val : ℕ) : ZMod (3 ^ (m + 1))) := by
            rw [@ZMod.natCast_zmod_val _ h2 z]
        _ = ((z.val : ℕ) : ZMod (3 ^ (k + 1))) := map_natCast _ _
    rw [hψz, ZMod.val_natCast]
  have hv := congrArg ZMod.val hψ
  rwa [hval_eq, hval_eq] at hv

/-- **3-Adic Digit-Stripping Periodicity Reduction (`[DL1]`)**:
if `f` is `PeriodicMod m (k + 1)` (`k + 1 ≤ m`), then `vecMat f (BbackMat m)` is
`PeriodicMod m k`, stripping one `3`-adic digit per backward step! -/
theorem bback_step_periodicMod (m : ℕ) (hm : 1 ≤ m) {k : ℕ} (hk : k + 1 ≤ m)
    {f : ZMod (3 ^ m) → ℚ} (hf : PeriodicMod m (k + 1) f) :
    PeriodicMod m k (vecMat f (BbackMat m)) := by
  intro x₁ x₂ hx1 hx2 hmod
  rw [vecMat_BbackMat_eq m hm f hx1, vecMat_BbackMat_eq m hm f hx2]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
  have hpr := preZ_projThree_mod_pow m k (s + 2 * j) hk hmod
  rw [hf _ _ hpr.1 hpr.2.1 hpr.2.2]

theorem bback_pow_periodicMod (m : ℕ) (hm : 1 ≤ m) (s : ℕ) (hs : s ≤ m) (y : ZMod (3 ^ m)) :
    PeriodicMod m (m - s) (fun x => matPow (BbackMat m) s y x) := by
  induction s with
  | zero =>
    intro x₁ x₂ _ _ hmod
    have h1 : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
    have hx1lt : x₁.val < 3 ^ m := @ZMod.val_lt _ h1 x₁
    have hx2lt : x₂.val < 3 ^ m := @ZMod.val_lt _ h1 x₂
    rw [Nat.sub_zero, Nat.mod_eq_of_lt hx1lt, Nat.mod_eq_of_lt hx2lt] at hmod
    have heq : x₁ = x₂ := ZMod.val_injective _ hmod
    subst heq
    rfl
  | succ s ih =>
    have hk : (m - (s + 1)) + 1 ≤ m := by omega
    have hprev : PeriodicMod m ((m - (s + 1)) + 1) (fun z => matPow (BbackMat m) s y z) := by
      have : (m - (s + 1)) + 1 = m - s := by omega
      rw [this]
      exact ih (by omega)
    have hstep := bback_step_periodicMod m hm hk hprev
    have heq : vecMat (fun z => matPow (BbackMat m) s y z) (BbackMat m) =
        fun x => matPow (BbackMat m) (s + 1) y x := rfl
    rwa [heq] at hstep

/-- **Exact Rank-1 `m`-Step Collapse Theorem (`bback_pow_m_rank_one`, `[DK2]` + `[DL1]`)**:
for ALL `m ≥ 1`, ALL `y`, and ALL units `x₁, x₂ ∈ (ℤ/3^m ℤ)^*`, `(BbackMat m)^m y x₁ = (BbackMat m)^m y x₂`! -/
theorem bback_pow_m_rank_one (m : ℕ) (hm : 1 ≤ m) (y x₁ x₂ : ZMod (3 ^ m))
    (hx1 : x₁.val % 3 ≠ 0) (hx2 : x₂.val % 3 ≠ 0) :
    matPow (BbackMat m) m y x₁ = matPow (BbackMat m) m y x₂ := by
  have h0 := bback_pow_periodicMod m hm m (le_refl m) y
  rw [Nat.sub_self] at h0
  exact h0 x₁ x₂ hx1 hx2 (by simp [Nat.mod_one])

/-- Unique stationary unit right eigenvector `u_m(y) := (BbackMat m)^m y 1` spanning `range(B^m)`. -/
def uBack (m : ℕ) (y : ZMod (3 ^ m)) : ℚ :=
  matPow (BbackMat m) m y 1

private lemma zmod_one_unit_mod3 {m : ℕ} (hm : 1 ≤ m) :
    ((1 : ZMod (3 ^ m)).val % 3 ≠ 0) := by
  have h1lt : 1 < 3 ^ m := one_lt_pow₀ (by decide) (by omega)
  have hv : (1 : ZMod (3 ^ m)).val = 1 := by
    have : ((1 : ℕ) : ZMod (3 ^ m)).val = 1 % 3 ^ m := ZMod.val_natCast _ _
    simpa [Nat.mod_eq_of_lt h1lt] using this
  rw [hv]
  decide

/-- **`(BbackMat m)^m = u_m · 1_{U_m}^T`**: exact rank-1 outer product over `(ℤ/3^m ℤ)^*`. -/
theorem bback_pow_m_eq_rank_one (m : ℕ) (hm : 1 ≤ m) (y x : ZMod (3 ^ m))
    (hx : x.val % 3 ≠ 0) :
    matPow (BbackMat m) m y x = uBack m y :=
  bback_pow_m_rank_one m hm y x 1 hx (zmod_one_unit_mod3 hm)

theorem bback_uBack_eq_zero_of_not_unit (m : ℕ) (hm : 1 ≤ m) {y : ZMod (3 ^ m)}
    (hy : y.val % 3 = 0) : uBack m y = 0 :=
  bback_pow_eq_zero_left m m hm hy 1

theorem bback_uBack_sum (m : ℕ) (hm : 1 ≤ m) :
    ∑ y : ZMod (3 ^ m), uBack m y = (2 / 3 : ℚ) ^ m :=
  bback_pow_col_sum m hm m (zmod_one_unit_mod3 hm)

/-- `u_m` is the exact right eigenvector of `BbackMat m` with simple eigenvalue `2 / 3`. -/
theorem bback_uBack_eigen (m : ℕ) (hm : 1 ≤ m) (y : ZMod (3 ^ m)) :
    matVec (BbackMat m) (uBack m) y = (2 / 3 : ℚ) * uBack m y := by
  unfold matVec uBack
  have h1 : matPow (BbackMat m) (m + 1) y 1 =
      ∑ x : ZMod (3 ^ m), BbackMat m y x * matPow (BbackMat m) m x 1 := by
    rw [matPow_succ']; rfl
  have h2 : matPow (BbackMat m) (m + 1) y 1 =
      ∑ z : ZMod (3 ^ m), matPow (BbackMat m) m y z * BbackMat m z 1 := rfl
  rw [← h1, h2]
  calc ∑ z : ZMod (3 ^ m), matPow (BbackMat m) m y z * BbackMat m z 1
      = ∑ z : ZMod (3 ^ m), matPow (BbackMat m) m y 1 * BbackMat m z 1 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : z.val % 3 = 0
          · rw [BbackMat_eq_zero_left m hz 1, mul_zero, mul_zero]
          · rw [bback_pow_m_rank_one m hm y z 1 hz (zmod_one_unit_mod3 hm)]
    _ = matPow (BbackMat m) m y 1 * ∑ z : ZMod (3 ^ m), BbackMat m z 1 := by
          rw [← Finset.mul_sum]
    _ = (2 / 3 : ℚ) * matPow (BbackMat m) m y 1 := by
          rw [bback_col_sum m hm (zmod_one_unit_mod3 hm), mul_comm]

/-- Zero-sum hyperplane `{w | ∑_{x ∈ U_m} w x = 0}` is invariant under `BbackMat m` and
annihilated identically in `m` steps (`(BbackMat m)^m *ᵥ w = 0`)! -/
theorem bback_zero_sum_nilpotent (m : ℕ) (hm : 1 ≤ m) (w : ZMod (3 ^ m) → ℚ)
    (hw_supp : ∀ x, x.val % 3 = 0 → w x = 0)
    (hw_sum : ∑ x : ZMod (3 ^ m), w x = 0) :
    (∑ y : ZMod (3 ^ m), matVec (BbackMat m) w y = 0) ∧
      (∀ y : ZMod (3 ^ m), matVec (matPow (BbackMat m) m) w y = 0) := by
  constructor
  · unfold matVec
    calc ∑ y : ZMod (3 ^ m), ∑ x : ZMod (3 ^ m), BbackMat m y x * w x
        = ∑ x : ZMod (3 ^ m), (∑ y : ZMod (3 ^ m), BbackMat m y x) * w x := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
      _ = ∑ x : ZMod (3 ^ m), (2 / 3 : ℚ) * w x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : x.val % 3 = 0
            · rw [hw_supp x hx, mul_zero, mul_zero]
            · rw [bback_col_sum m hm hx]
      _ = (2 / 3 : ℚ) * ∑ x : ZMod (3 ^ m), w x := by rw [← Finset.mul_sum]
      _ = 0 := by rw [hw_sum, mul_zero]
  · intro y
    unfold matVec
    calc ∑ x : ZMod (3 ^ m), matPow (BbackMat m) m y x * w x
        = ∑ x : ZMod (3 ^ m), uBack m y * w x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : x.val % 3 = 0
            · rw [hw_supp x hx, mul_zero, mul_zero]
            · rw [bback_pow_m_eq_rank_one m hm y x hx]
      _ = uBack m y * ∑ x : ZMod (3 ^ m), w x := by rw [← Finset.mul_sum]
      _ = 0 := by rw [hw_sum, mul_zero]

private lemma rat_pow_eq_zero {μ : ℚ} {k : ℕ} (h : μ ^ k = 0) : μ = 0 := by
  induction k with
  | zero => norm_num at h
  | succ k ih =>
    rw [pow_succ'] at h
    rcases mul_eq_zero.mp h with h0 | h0
    · exact h0
    · exact ih h0

/-- **Complete Spectral Rigidity of `B_{back}|_{(ℤ/3^m ℤ)^*}` (`[DK2]` + `[DL1]`)**:
every rational eigenvector `v ≠ 0` supported on `(ℤ/3^m ℤ)^*` satisfies EITHER
`(μ = 2/3, v = c • uBack m)` (simple top eigenvalue, multiplicity `1`) OR
`(μ = 0, ∑ x, v x = 0)` (all remaining eigenvalues are `0`, spectral gap `= 1`). -/
theorem bback_eigenvalue_dichotomy (m : ℕ) (hm : 1 ≤ m) (μ : ℚ) (v : ZMod (3 ^ m) → ℚ)
    (hv_supp : ∀ x, x.val % 3 = 0 → v x = 0)
    (hv_ne : ∃ x : ZMod (3 ^ m), v x ≠ 0)
    (heig : matVec (BbackMat m) v = fun y => μ * v y) :
    (μ = (2 / 3 : ℚ) ∧ ∃ c : ℚ, c ≠ 0 ∧ v = fun y => c * uBack m y) ∨
      (μ = 0 ∧ ∑ x : ZMod (3 ^ m), v x = 0) := by
  have hpow_eig : ∀ k : ℕ, matVec (matPow (BbackMat m) k) v = fun y => μ ^ k * v y := by
    intro k
    induction k with
    | zero =>
      funext y; unfold matVec matPow; simp
    | succ k ih =>
      rw [matVec_matPow_succ', ih]
      funext y
      calc matVec (BbackMat m) (fun z => μ ^ k * v z) y
          = ∑ x : ZMod (3 ^ m), BbackMat m y x * (μ ^ k * v x) := rfl
        _ = μ ^ k * matVec (BbackMat m) v y := by
            unfold matVec
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
        _ = μ ^ (k + 1) * v y := by rw [heig, pow_succ]; ring
  have hsum : (2 / 3 : ℚ) * ∑ x : ZMod (3 ^ m), v x = μ * ∑ y : ZMod (3 ^ m), v y := by
    calc (2 / 3 : ℚ) * ∑ x : ZMod (3 ^ m), v x
        = ∑ x : ZMod (3 ^ m), (2 / 3 : ℚ) * v x := by rw [Finset.mul_sum]
      _ = ∑ x : ZMod (3 ^ m), (∑ y : ZMod (3 ^ m), BbackMat m y x) * v x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : x.val % 3 = 0
            · rw [hv_supp x hx, mul_zero, mul_zero]
            · rw [bback_col_sum m hm hx]
      _ = ∑ y : ZMod (3 ^ m), matVec (BbackMat m) v y := by
            unfold matVec
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
      _ = μ * ∑ y : ZMod (3 ^ m), v y := by
            rw [heig, ← Finset.mul_sum]
  have hrank : ∀ y : ZMod (3 ^ m), μ ^ m * v y = (∑ x : ZMod (3 ^ m), v x) * uBack m y := by
    intro y
    have hm_eq := congrFun (hpow_eig m) y
    rw [← hm_eq]
    unfold matVec
    calc ∑ x : ZMod (3 ^ m), matPow (BbackMat m) m y x * v x
        = ∑ x : ZMod (3 ^ m), uBack m y * v x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : x.val % 3 = 0
            · rw [hv_supp x hx, mul_zero, mul_zero]
            · rw [bback_pow_m_eq_rank_one m hm y x hx]
      _ = (∑ x : ZMod (3 ^ m), v x) * uBack m y := by rw [← Finset.mul_sum, mul_comm]
  by_cases hsv : ∑ x : ZMod (3 ^ m), v x = 0
  · right
    refine ⟨?_, hsv⟩
    rcases hv_ne with ⟨x₀, hx₀⟩
    have hmx := hrank x₀
    rw [hsv, zero_mul] at hmx
    exact rat_pow_eq_zero ((mul_eq_zero.mp hmx).resolve_right hx₀)
  · left
    have hμ : μ = (2 / 3 : ℚ) := by
      have hm0 : (μ - (2 / 3 : ℚ)) * ∑ x : ZMod (3 ^ m), v x = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm0).resolve_right hsv)
    refine ⟨hμ, (∑ x : ZMod (3 ^ m), v x) / (2 / 3 : ℚ) ^ m, ?_, ?_⟩
    · exact div_ne_zero hsv (pow_ne_zero m (by norm_num))
    · funext y
      have hne23 : (2 / 3 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      have hmy := hrank y
      rw [hμ] at hmy
      calc v y = ((2 / 3 : ℚ) ^ m * v y) / (2 / 3 : ℚ) ^ m := by field_simp [hne23]
        _ = ((∑ x : ZMod (3 ^ m), v x) * uBack m y) / (2 / 3 : ℚ) ^ m := by rw [hmy]
        _ = ((∑ x : ZMod (3 ^ m), v x) / (2 / 3 : ℚ) ^ m) * uBack m y := by ring

/-- **Exact `m`-Step Uniformization of `(BbackMat m)^T` (`[DJ3]` + `[DL1]`)**:
after `m` steps, `vecMat v ((BbackMat m)^m)` is IDENTICALLY CONSTANT across all units `x ∈ (ℤ/3^m ℤ)^*`
(hence normalizes to the exact uniform distribution `Unif_{(ℤ/3^m ℤ)^*}` for EVERY `v`),
while the uniform indicator is already an exact left `2/3`-eigenvector at step `1`. -/
theorem bback_transpose_pow_m_uniform (m : ℕ) (hm : 1 ≤ m) (v : ZMod (3 ^ m) → ℚ) :
    (∀ x₁ x₂ : ZMod (3 ^ m), x₁.val % 3 ≠ 0 → x₂.val % 3 ≠ 0 →
      vecMat v (matPow (BbackMat m) m) x₁ = vecMat v (matPow (BbackMat m) m) x₂) ∧
    (∀ x : ZMod (3 ^ m), x.val % 3 ≠ 0 →
      vecMat (fun y => if y.val % 3 = 0 then (0 : ℚ) else 1) (BbackMat m) x = (2 / 3 : ℚ)) := by
  constructor
  · intro x₁ x₂ hx1 hx2
    unfold vecMat
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [bback_pow_m_rank_one m hm y x₁ x₂ hx1 hx2]
  · intro x hx
    unfold vecMat
    calc ∑ y : ZMod (3 ^ m), (if y.val % 3 = 0 then (0 : ℚ) else 1) * BbackMat m y x
        = ∑ y : ZMod (3 ^ m), BbackMat m y x := by
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases hy : y.val % 3 = 0
            · simp [hy, BbackMat_eq_zero_left m hy x]
            · simp [hy]
      _ = (2 / 3 : ℚ) := bback_col_sum m hm hx

private lemma zmod_natCast_eq_nat_iff (m q a : ℕ) :
    ((q : ℕ) : ZMod (3 ^ m)) = ((a : ℕ) : ZMod (3 ^ m)) ↔ q % 3 ^ m = a % 3 ^ m :=
  ZMod.natCast_eq_natCast_iff' q a (3 ^ m)

private lemma zmod_val_of_lt {n a : ℕ} (ha : a < n) : ((a : ℕ) : ZMod n).val = a := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha]

private lemma BbackMat_1_eval (y x : ℕ) (hy : y < 3) (hx : x < 3) :
    BbackMat 1 ((y : ℕ) : ZMod (3 ^ 1)) ((x : ℕ) : ZMod (3 ^ 1)) =
      if y % 3 = 0 ∨ x % 3 = 0 then 0 else
        ∑ ka ∈ Finset.range 3,
          if ((((y + ka * 3) * 2 ^ (if y % 3 = 1 then 2 else 1) - 1) / 3) % 3 = x % 3)
          then (1 / 3 : ℚ) else 0 := by
  unfold BbackMat v0Back wBack
  rw [zmod_val_of_lt (by omega : y < 3 ^ 1), zmod_val_of_lt (by omega : x < 3 ^ 1)]
  simp only [Nat.sub_self, pow_zero, Finset.range_one, Finset.sum_singleton, pow_one, mul_zero,
    add_zero, show (1 / 4 : ℚ) ^ 0 = 1 by norm_num, one_mul,
    show (3 / 4 : ℚ) / (1 - 1 / 4) * (1 / 3 : ℚ) = (1 / 3 : ℚ) by norm_num]
  refine congrArg (if y % 3 = 0 ∨ x % 3 = 0 then 0 else ·) ?_
  refine Finset.sum_congr rfl fun ka _ => ?_
  have hiff : (((((y + ka * 3) * 2 ^ (if y % 3 = 1 then 2 else 1) - 1) / 3 : ℕ) : ZMod (3 ^ 1)) =
      ((x : ℕ) : ZMod (3 ^ 1))) ↔
      ((((y + ka * 3) * 2 ^ (if y % 3 = 1 then 2 else 1) - 1) / 3) % 3 = x % 3) := by
    simpa only [pow_one] using
      zmod_natCast_eq_nat_iff 1 (((y + ka * 3) * 2 ^ (if y % 3 = 1 then 2 else 1) - 1) / 3) x
  rw [if_congr hiff rfl rfl]

/-- Verified `m = 1` exact matrix values matching `[DL1]` (`BbackMat 1` is `[[1/3, 1/3], [1/3, 1/3]]`). -/
theorem bback_m1_exact :
    BbackMat 1 1 1 = (1 / 3 : ℚ) ∧
      BbackMat 1 1 2 = (1 / 3 : ℚ) ∧
      BbackMat 1 2 1 = (1 / 3 : ℚ) ∧
      BbackMat 1 2 2 = (1 / 3 : ℚ) := by
  change BbackMat 1 ((1 : ℕ) : ZMod (3 ^ 1)) ((1 : ℕ) : ZMod (3 ^ 1)) = (1 / 3 : ℚ) ∧
    BbackMat 1 ((1 : ℕ) : ZMod (3 ^ 1)) ((2 : ℕ) : ZMod (3 ^ 1)) = (1 / 3 : ℚ) ∧
    BbackMat 1 ((2 : ℕ) : ZMod (3 ^ 1)) ((1 : ℕ) : ZMod (3 ^ 1)) = (1 / 3 : ℚ) ∧
    BbackMat 1 ((2 : ℕ) : ZMod (3 ^ 1)) ((2 : ℕ) : ZMod (3 ^ 1)) = (1 / 3 : ℚ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := BbackMat_1_eval 1 1 (by decide) (by decide); norm_num [Finset.sum_range_succ] at h; exact h
  · have h := BbackMat_1_eval 1 2 (by decide) (by decide); norm_num [Finset.sum_range_succ] at h; exact h
  · have h := BbackMat_1_eval 2 1 (by decide) (by decide); norm_num [Finset.sum_range_succ] at h; exact h
  · have h := BbackMat_1_eval 2 2 (by decide) (by decide); norm_num [Finset.sum_range_succ] at h; exact h

private lemma BbackMat_2_eval (y x : ℕ) (hy : y < 9) (hx : x < 9) :
    BbackMat 2 ((y : ℕ) : ZMod (3 ^ 2)) ((x : ℕ) : ZMod (3 ^ 2)) =
      if y % 3 = 0 ∨ x % 3 = 0 then 0 else
        ∑ j ∈ Finset.range 3, ∑ ka ∈ Finset.range 3,
          if (((((y + ka * 9) * 2 ^ ((if y % 3 = 1 then 2 else 1) + 2 * j) - 1) / 3) % 9) = x % 9)
          then ((1 / 4 : ℚ) ^ j * (3 / 4 : ℚ) / (1 - (1 / 4 : ℚ) ^ 3)) * (1 / 3 : ℚ) else 0 := by
  unfold BbackMat v0Back wBack
  rw [zmod_val_of_lt (by omega : y < 3 ^ 2), zmod_val_of_lt (by omega : x < 3 ^ 2)]
  simp only [show 3 ^ (2 - 1) = 3 by decide, show (3 ^ 2 : ℕ) = 9 by decide]
  refine congrArg (if y % 3 = 0 ∨ x % 3 = 0 then 0 else ·) ?_
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ka _ => ?_
  have hiff : (((((y + ka * 9) * 2 ^ ((if y % 3 = 1 then 2 else 1) + 2 * j) - 1) / 3 : ℕ) :
      ZMod (3 ^ 2)) = ((x : ℕ) : ZMod (3 ^ 2))) ↔
      ((((y + ka * 9) * 2 ^ ((if y % 3 = 1 then 2 else 1) + 2 * j) - 1) / 3) % 9 = x % 9) := by
    simpa only [show (3 ^ 2 : ℕ) = 9 by decide] using
      zmod_natCast_eq_nat_iff 2
        (((y + ka * 9) * 2 ^ ((if y % 3 = 1 then 2 else 1) + 2 * j) - 1) / 3) x
  rw [if_congr hiff rfl rfl]

/-- Verified `m = 2` exact `6 × 6` rational entries from `[DL1]` (`16/63, 4/63` and rank-1 `uBack 2 1 = 20/189`). -/
theorem bback_m2_exact :
    BbackMat 2 1 1 = (16 / 63 : ℚ) ∧
      BbackMat 2 1 2 = (4 / 63 : ℚ) ∧
      uBack 2 1 = (20 / 189 : ℚ) := by
  have h11 : BbackMat 2 1 1 = (16 / 63 : ℚ) := by
    have h := BbackMat_2_eval 1 1 (by decide) (by decide)
    norm_num [Finset.sum_range_succ] at h
    simpa using h
  have h12 : BbackMat 2 1 2 = (4 / 63 : ℚ) := by
    have h := BbackMat_2_eval 1 2 (by decide) (by decide)
    norm_num [Finset.sum_range_succ] at h
    simpa using h
  have hu : uBack 2 1 = (20 / 189 : ℚ) := by
    unfold uBack
    rw [show matPow (BbackMat 2) 2 1 1 = matMul (matPow (BbackMat 2) 1) (BbackMat 2) 1 1 from rfl,
      matPow_one]
    unfold matMul
    have hb : ∀ (y x : ℕ), y < 9 → x < 9 →
        BbackMat 2 ((y : ℕ) : ZMod (3 ^ 2)) ((x : ℕ) : ZMod (3 ^ 2)) = _ :=
      fun y x hy hx => BbackMat_2_eval y x hy hx
    have e11 := h11
    have e12 := h12
    have e14 : BbackMat 2 1 4 = (16 / 63 : ℚ) := by
      have h := BbackMat_2_eval 1 4 (by decide) (by decide); norm_num [Finset.sum_range_succ] at h; simpa using h
    have e15 : BbackMat 2 1 5 = (4 / 63 : ℚ) := by
      have h := BbackMat_2_eval 1 5 (by decide) (by decide); norm_num [Finset.sum_range_succ] at h; simpa using h
    have e17 : BbackMat 2 1 7 = (16 / 63 : ℚ) := by
      have h := BbackMat_2_eval 1 7 (by decide) (by decide); norm_num [Finset.sum_range_succ] at h; simpa using h
    have e18 : BbackMat 2 1 8 = (4 / 63 : ℚ) := by
      have h := BbackMat_2_eval 1 8 (by decide) (by decide); norm_num [Finset.sum_range_succ] at h; simpa using h
    have e21 : BbackMat 2 2 1 = (16 / 63 : ℚ) := by
      have h := BbackMat_2_eval 2 1 (by decide) (by decide); norm_num [Finset.sum_range_succ] at h; simpa using h
    have e41 : BbackMat 2 4 1 = (1 / 63 : ℚ) := by
      have h := BbackMat_2_eval 4 1 (by decide) (by decide); norm_num [Finset.sum_range_succ] at h; simpa using h
    have e51 : BbackMat 2 5 1 = (4 / 63 : ℚ) := by
      have h := BbackMat_2_eval 5 1 (by decide) (by decide); norm_num [Finset.sum_range_succ] at h; simpa using h
    have e71 : BbackMat 2 7 1 = (4 / 63 : ℚ) := by
      have h := BbackMat_2_eval 7 1 (by decide) (by decide); norm_num [Finset.sum_range_succ] at h; simpa using h
    have e81 : BbackMat 2 8 1 = (1 / 63 : ℚ) := by
      have h := BbackMat_2_eval 8 1 (by decide) (by decide); norm_num [Finset.sum_range_succ] at h; simpa using h
    have h0a : BbackMat 2 0 1 = 0 := BbackMat_eq_zero_left 2 (by decide) 1
    have h3a : BbackMat 2 3 1 = 0 := BbackMat_eq_zero_left 2 (by decide) 1
    have h6a : BbackMat 2 6 1 = 0 := BbackMat_eq_zero_left 2 (by decide) 1
    have hZ9 : ∀ f : ZMod (3 ^ 2) → ℚ,
        ∑ z : ZMod (3 ^ 2), f z = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
      intro f
      have huniv : (Finset.univ : Finset (ZMod (3 ^ 2))) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by
        decide
      rw [huniv]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hZ9]
    rw [h0a, h3a, h6a, e11, e12, e21, e14, e41, e15, e51, e17, e71, e18, e81]
    norm_num
  exact ⟨h11, h12, hu⟩

end BackwardSyracuseNilpotency

/-!
===============================================================================
SECTION 4: `x_* = -1 / (a - 2)` COSET-LOCK IDENTITY & `a_crit = 4` PHASE TRANSITION
===============================================================================
-/

section CosetLockAndMellinPhaseTransition

/-- For any odd `a ≥ 3`, `a - 2` is coprime to `a`. -/
theorem odd_coprime_sub_two {a : ℕ} (ha_odd : a % 2 = 1) (ha3 : 3 ≤ a) :
    Nat.Coprime (a - 2) a := by
  refine Nat.coprime_of_dvd' fun k _ hkd1 hkd2 => ?_
  have hk2 : k ∣ 2 := by
    have hsub : k ∣ a - (a - 2) := Nat.dvd_sub hkd2 hkd1
    simpa [show a - (a - 2) = 2 by omega] using hsub
  have hk_odd : k % 2 ≠ 0 := by
    intro hev
    have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero hev
    have h2a : 2 ∣ a := dvd_trans h2k hkd2
    omega
  have hk_le : k ≤ 2 := Nat.le_of_dvd (by decide) hk2
  have hneq2 : k ≠ 2 := fun h2 => by subst h2; simp at hk_odd
  have hneq0 : k ≠ 0 := fun h0 => by subst h0; omega
  have hneq1 : k = 1 := by omega
  subst hneq1
  exact dvd_refl 1

private lemma sub_two_mul_inv (a m : ℕ) (ha_odd : a % 2 = 1) (ha3 : 3 ≤ a) :
    ((a - 2 : ℕ) : ZMod (a ^ m)) * ((a - 2 : ℕ) : ZMod (a ^ m))⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one (a - 2) ((odd_coprime_sub_two ha_odd ha3).pow_right m)

private lemma two_mul_inv_odd_pow (a m : ℕ) (ha_odd : a % 2 = 1) :
    (2 : ZMod (a ^ m)) * (2 : ZMod (a ^ m))⁻¹ = 1 := by
  have hc2 : Nat.Coprime 2 a :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr fun h => by
      have hm0 := Nat.mod_eq_zero_of_dvd h
      omega
  exact ZMod.coe_mul_inv_eq_one 2 (hc2.pow_right m)

/-- Unique `a`-adic attracting fixed point `x_* = -1 / (a - 2)` in `ZMod (a^m)`. -/
def xStar (a m : ℕ) : ZMod (a ^ m) :=
  -(((a - 2 : ℕ) : ZMod (a ^ m))⁻¹)

/-- **Unique `a`-Adic Fixed-Point Theorem (`[DL2]`)**:
for every odd `a ≥ 3` and `m ≥ 0`, `xStar a m` is the UNIQUE solution to `(a - 2) * x + 1 = 0`
in `ZMod (a^m)`, equivalently `a * x + 1 = 2 * x` in `ZMod (a^m)`. -/
theorem xStar_fixedPoint_unique {a m : ℕ} (ha_odd : a % 2 = 1) (ha3 : 3 ≤ a) :
    (((a - 2 : ℕ) : ZMod (a ^ m)) * xStar a m + 1 = 0) ∧
      (∀ x : ZMod (a ^ m), ((a - 2 : ℕ) : ZMod (a ^ m)) * x + 1 = 0 ↔ x = xStar a m) ∧
      ((a : ZMod (a ^ m)) * xStar a m + 1 = 2 * xStar a m) := by
  have hu : ((a - 2 : ℕ) : ZMod (a ^ m)) * ((a - 2 : ℕ) : ZMod (a ^ m))⁻¹ = 1 :=
    sub_two_mul_inv a m ha_odd ha3
  have hfix : ((a - 2 : ℕ) : ZMod (a ^ m)) * xStar a m + 1 = 0 := by
    unfold xStar
    rw [mul_neg, hu]
    ring
  refine ⟨hfix, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      have hmul : ((a - 2 : ℕ) : ZMod (a ^ m)) * x = -1 := eq_neg_of_add_eq_zero_left hx
      have h' := congrArg (((a - 2 : ℕ) : ZMod (a ^ m))⁻¹ * ·) hmul
      rw [← mul_assoc, mul_comm (((a - 2 : ℕ) : ZMod (a ^ m))⁻¹), hu, one_mul] at h'
      simpa [xStar] using h'
    · intro hx
      rw [hx]
      exact hfix
  · have ha2 : (a : ZMod (a ^ m)) = ((a - 2 : ℕ) : ZMod (a ^ m)) + 2 := by
      have hnat : ((a : ℕ) : ZMod (a ^ m)) = ((a - 2 + 2 : ℕ) : ZMod (a ^ m)) :=
        congrArg (Nat.cast : ℕ → ZMod (a ^ m)) (by omega : a = (a - 2) + 2)
      simpa [Nat.cast_add, Nat.cast_ofNat] using hnat
    rw [ha2, add_mul, add_assoc]
    have h0 := hfix
    linear_combination h0

/-- Canonical odd integer lift `xOddStar a m ∈ [0, 2*a^m)` reducing to `xStar a m` mod `a^m`. -/
def xOddStar (a m : ℕ) : ℕ :=
  if (xStar a m).val % 2 = 1 then (xStar a m).val else (xStar a m).val + a ^ m

/-- **Exact `v = 1` Bottleneck Fixed Point in `ℕ`**:
for every odd `a ≥ 3` and `m ≥ 1`, `X := xOddStar a m` is odd, reduces to `xStar a m` mod `a^m`,
has `2 ∣ a * X + 1`, and satisfies `(a * X + 1) / 2 ≡ xStar a m [ZMOD a^m]`. -/
theorem xOddStar_syr_fixedPoint {a m : ℕ} (ha_odd : a % 2 = 1) (ha3 : 3 ≤ a) (_hm : 1 ≤ m) :
    xOddStar a m % 2 = 1 ∧
      ((xOddStar a m : ℕ) : ZMod (a ^ m)) = xStar a m ∧
      2 ∣ a * xOddStar a m + 1 ∧
      (((a * xOddStar a m + 1) / 2 : ℕ) : ZMod (a ^ m)) = xStar a m := by
  have ha_pow_odd : ∀ k : ℕ, (a ^ k) % 2 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, ha_odd]
  have ha_pow_pos : 0 < a ^ m := pow_pos (by omega) m
  have ha_pow_ne : NeZero (a ^ m) := ⟨Nat.ne_of_gt ha_pow_pos⟩
  have hodd : xOddStar a m % 2 = 1 := by
    unfold xOddStar
    split_ifs with h1
    · exact h1
    · rw [Nat.add_mod, ha_pow_odd m]; omega
  have hcast : ((xOddStar a m : ℕ) : ZMod (a ^ m)) = xStar a m := by
    unfold xOddStar
    split_ifs
    · exact @ZMod.natCast_zmod_val _ ha_pow_ne (xStar a m)
    · rw [Nat.cast_add, ZMod.natCast_self, add_zero]
      exact @ZMod.natCast_zmod_val _ ha_pow_ne (xStar a m)
  have hdvd2 : 2 ∣ a * xOddStar a m + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mul_mod, ha_odd, hodd]
  have hsyr : (((a * xOddStar a m + 1) / 2 : ℕ) : ZMod (a ^ m)) = xStar a m := by
    have hdiv2 : 2 * ((a * xOddStar a m + 1) / 2) = a * xOddStar a m + 1 :=
      Nat.mul_div_cancel' hdvd2
    have hc2 : (2 : ZMod (a ^ m)) * (((a * xOddStar a m + 1) / 2 : ℕ) : ZMod (a ^ m)) =
        2 * xStar a m := by
      calc (2 : ZMod (a ^ m)) * (((a * xOddStar a m + 1) / 2 : ℕ) : ZMod (a ^ m))
          = ((2 * ((a * xOddStar a m + 1) / 2) : ℕ) : ZMod (a ^ m)) := by push_cast; ring
        _ = ((a * xOddStar a m + 1 : ℕ) : ZMod (a ^ m)) := by rw [hdiv2]
        _ = (a : ZMod (a ^ m)) * ((xOddStar a m : ℕ) : ZMod (a ^ m)) + 1 := by push_cast; ring
        _ = (a : ZMod (a ^ m)) * xStar a m + 1 := by rw [hcast]
        _ = 2 * xStar a m := (xStar_fixedPoint_unique ha_odd ha3).2.2
    have hu2 := two_mul_inv_odd_pow a m ha_odd
    have hmul := congrArg ((2 : ZMod (a ^ m))⁻¹ * ·) hc2
    rw [← mul_assoc, ← mul_assoc, mul_comm (2 : ZMod (a ^ m))⁻¹, hu2, one_mul] at hmul
    simpa using hmul
  exact ⟨hodd, hcast, hdvd2, hsyr⟩

/-- **Exact `±(a - 2) * 2^j` Coset-Lock Cancellation (`[DL2]`)**:
multiplying `±(a - 2) * 2^j` by `xStar a m` cancels `(a - 2)` identically into `∓2^j` in `ZMod (a^m)`. -/
theorem xStar_coset_lock {a m : ℕ} (ha_odd : a % 2 = 1) (ha3 : 3 ≤ a) (j : ℕ) :
    ((((a - 2) * 2 ^ j : ℕ) : ZMod (a ^ m)) * xStar a m = -((2 : ZMod (a ^ m)) ^ j)) ∧
      ((((-((a - 2 : ℕ) * 2 ^ j : ℤ) : ℤ) : ZMod (a ^ m)) * xStar a m) =
        ((2 : ZMod (a ^ m)) ^ j)) := by
  have hu : ((a - 2 : ℕ) : ZMod (a ^ m)) * xStar a m = -1 := by
    have hfix := (@xStar_fixedPoint_unique a m ha_odd ha3).1
    exact eq_neg_of_add_eq_zero_left hfix
  constructor
  · calc ((((a - 2) * 2 ^ j : ℕ) : ZMod (a ^ m)) * xStar a m)
        = (2 : ZMod (a ^ m)) ^ j * (((a - 2 : ℕ) : ZMod (a ^ m)) * xStar a m) := by
            push_cast; ring
      _ = (2 : ZMod (a ^ m)) ^ j * (-1) := by rw [hu]
      _ = -((2 : ZMod (a ^ m)) ^ j) := by ring
  · calc ((((-((a - 2 : ℕ) * 2 ^ j : ℤ) : ℤ) : ZMod (a ^ m)) * xStar a m))
        = -((2 : ZMod (a ^ m)) ^ j * (((a - 2 : ℕ) : ZMod (a ^ m)) * xStar a m)) := by
            push_cast; ring
      _ = -((2 : ZMod (a ^ m)) ^ j * (-1)) := by rw [hu]
      _ = (2 : ZMod (a ^ m)) ^ j := by ring

/-- Universal closed-form Mellin ray symbol for `ax + 1` along `±(a - 2) 2^j / a^m`:
`M_a(s) = a^s / (2^{1+s} - 1)` for `s > -1`. -/
noncomputable def mellinRay (a : ℕ) (s : ℝ) : ℝ :=
  (a : ℝ) ^ s / ((2 : ℝ) ^ (1 + s) - 1)

theorem mellinRay_zero (a : ℕ) : mellinRay a 0 = 1 := by
  norm_num [mellinRay]

theorem mellinRay_denom_pos {s : ℝ} (hs : -1 < s) : 0 < (2 : ℝ) ^ (1 + s) - 1 := by
  have h1s : 0 < 1 + s := by linarith
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 + s) := Real.one_lt_rpow (by norm_num) h1s
  linarith

/-- **Exact Mellin Ray Derivative at `s = 0` (`[DK3]` + `[DL2]`)**:
for ALL `a ≥ 1`, `M_a'(0) = log(a / 4)`, identifying `a_crit = 4` as the exact phase transition! -/
theorem mellinRay_hasDerivAt_zero {a : ℕ} (ha : 1 ≤ a) :
    HasDerivAt (mellinRay a) (Real.log ((a : ℝ) / 4)) 0 := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hnum : HasDerivAt (fun s : ℝ => (a : ℝ) ^ s) (Real.log (a : ℝ)) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).const_rpow ha_pos
    simpa using h
  have hden : HasDerivAt (fun s : ℝ => (2 : ℝ) ^ (1 + s) - 1) (Real.log 4) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    have hpow := (hlin.const_rpow (by norm_num : (0 : ℝ) < 2)).sub_const 1
    have h2 : Real.log (2 : ℝ) * 1 * (2 : ℝ) ^ (1 + (0 : ℝ)) = Real.log 4 := by
      have h4eq : (4 : ℝ) = 2 * 2 := by norm_num
      rw [h4eq, Real.log_mul (by norm_num) (by norm_num)]
      norm_num
      ring
    rwa [h2] at hpow
  have hdiv := hnum.div hden (by norm_num : (2 : ℝ) ^ (1 + (0 : ℝ)) - 1 ≠ 0)
  have heq : (Real.log (a : ℝ) * ((2 : ℝ) ^ (1 + (0 : ℝ)) - 1) -
      (a : ℝ) ^ (0 : ℝ) * Real.log 4) / ((2 : ℝ) ^ (1 + (0 : ℝ)) - 1) ^ 2 =
      Real.log ((a : ℝ) / 4) := by
    rw [Real.log_div (ne_of_gt ha_pos) (by norm_num)]
    norm_num
  rw [heq] at hdiv
  change HasDerivAt (fun s : ℝ => (a : ℝ) ^ s / ((2 : ℝ) ^ (1 + s) - 1))
    (Real.log ((a : ℝ) / 4)) 0
  exact hdiv

private lemma two_pow_one_add_sub_one_le_four_pow (s : ℝ) :
    (2 : ℝ) ^ (1 + s) - 1 ≤ (4 : ℝ) ^ s := by
  have h1 : (2 : ℝ) ^ (1 + s) = 2 * (2 : ℝ) ^ s := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have h4 : (4 : ℝ) ^ s = ((2 : ℝ) ^ s) ^ 2 := by
    have h22 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h22, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num)]
    norm_num
  rw [h1, h4]
  nlinarith [sq_nonneg ((2 : ℝ) ^ s - 1)]

/-- **Sub-`4` Phase (`a = 3 < 4`, `[DL2]`)**:
`M_3'(0) = log(3/4) < 0`, `M_3(s) ≥ 1` on ALL `(-1, 0]` (no nonpositive contracting saddle),
while `M_3(1/2) < 1`, placing the resonant Mellin saddle strictly in `s^* > 0`! -/
theorem mellinRay_three_phase :
    Real.log ((3 : ℝ) / 4) < 0 ∧
      (∀ s : ℝ, -1 < s → s ≤ 0 → 1 ≤ mellinRay 3 s) ∧
      mellinRay 3 (1 / 2) < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact Real.log_neg (by norm_num) (by norm_num)
  · intro s hs hle0
    have hden : 0 < (2 : ℝ) ^ (1 + s) - 1 := mellinRay_denom_pos hs
    have h34 : (4 : ℝ) ^ s ≤ (3 : ℝ) ^ s := by
      have h3neg : (3 : ℝ) ^ s = ((3 : ℝ) ^ (-s))⁻¹ := by
        rw [Real.rpow_neg (by norm_num), inv_inv]
      have h4neg : (4 : ℝ) ^ s = ((4 : ℝ) ^ (-s))⁻¹ := by
        rw [Real.rpow_neg (by norm_num), inv_inv]
      rw [h3neg, h4neg]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) (-s))
        (Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith))
    have hle : (2 : ℝ) ^ (1 + s) - 1 ≤ (3 : ℝ) ^ s :=
      le_trans (two_pow_one_add_sub_one_le_four_pow s) h34
    unfold mellinRay
    exact (one_le_div hden).mpr hle
  · have hden : 0 < (2 : ℝ) ^ (1 + (1 / 2 : ℝ)) - 1 := mellinRay_denom_pos (by norm_num)
    unfold mellinRay
    rw [div_lt_one hden]
    have h3 : ((3 : ℕ) : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 3 := by
      norm_num
      exact (Real.sqrt_eq_rpow 3).symm
    have h2 : (2 : ℝ) ^ (1 + (1 / 2 : ℝ)) = 2 * Real.sqrt 2 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow 2]
    rw [h3, h2]
    have hs3 : Real.sqrt 3 < 7 / 4 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hs2 : 7 / 5 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    nlinarith

/-- **Super-`4` Phase (`4 < a`, ALL `a ≥ 5`, `[DK3]`)**:
`M_a'(0) = log(a/4) > 0`, `M_a(s) > 1` on ALL `(0, ∞)` (no positive contracting saddle),
while there ALWAYS exists `s ∈ (-1, 0)` with `M_a(s) < 1`, flipping the saddle to `s^* < 0`! -/
theorem mellinRay_ge_five_phase {a : ℕ} (ha5 : 5 ≤ a) :
    0 < Real.log ((a : ℝ) / 4) ∧
      (∀ s : ℝ, 0 < s → 1 < mellinRay a s) ∧
      (∃ s : ℝ, -1 < s ∧ s < 0 ∧ mellinRay a s < 1) := by
  have ha_ge5 : (5 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha5
  have hlog : 0 < Real.log ((a : ℝ) / 4) := Real.log_pos (by linarith)
  refine ⟨hlog, ?_, ?_⟩
  · intro s hs
    have hden : 0 < (2 : ℝ) ^ (1 + s) - 1 := mellinRay_denom_pos (by linarith)
    have h4a : (4 : ℝ) ^ s < (a : ℝ) ^ s :=
      Real.rpow_lt_rpow (by norm_num) (by linarith) hs
    have hlt : (2 : ℝ) ^ (1 + s) - 1 < (a : ℝ) ^ s :=
      lt_of_le_of_lt (two_pow_one_add_sub_one_le_four_pow s) h4a
    unfold mellinRay
    exact (one_lt_div hden).mpr hlt
  · have hder := mellinRay_hasDerivAt_zero (by omega : 1 ≤ a)
    have hlim := hder.tendsto_slope_zero
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim
    rcases hlim (Real.log ((a : ℝ) / 4) / 2) (by linarith) with ⟨δ, hδ, hclose⟩
    let s : ℝ := -min (δ / 2) (1 / 2)
    have hs_neg1 : -1 < s := by
      have hm : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      dsimp [s]; linarith
    have hs_neg : s < 0 := by
      have hm : 0 < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
      dsimp [s]; linarith
    have hs_ne : s ≠ 0 := ne_of_lt hs_neg
    have hs_mem : s ∈ ({0}ᶜ : Set ℝ) := hs_ne
    have hs_dist : dist s 0 < δ := by
      have hm : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
      rw [Real.dist_eq, sub_zero, abs_of_neg hs_neg]
      dsimp [s]
      linarith
    have hbd := hclose hs_mem hs_dist
    rw [Real.dist_eq, smul_eq_mul, zero_add, mellinRay_zero] at hbd
    have hpos_slope : Real.log ((a : ℝ) / 4) / 2 < s⁻¹ * (mellinRay a s - 1) := by
      have h1 := (abs_lt.mp hbd).1
      linarith
    have hmul : s * (s⁻¹ * (mellinRay a s - 1)) < s * (Real.log ((a : ℝ) / 4) / 2) :=
      mul_lt_mul_of_neg_left hpos_slope hs_neg
    rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul] at hmul
    have hsL : s * (Real.log ((a : ℝ) / 4) / 2) < 0 :=
      mul_neg_of_neg_of_pos hs_neg (by linarith)
    exact ⟨s, hs_neg1, hs_neg, by linarith⟩

end CosetLockAndMellinPhaseTransition

/-!
===============================================================================
SECTION 5: MASTER CAPSTONE THEOREM
===============================================================================
-/

section MasterTheorem

/-- **Master Capstone (`class_number_two_gliders_and_backward_nilpotency_master`, Reports `DF–DL`)**:
1. Constructive class-number-`2` divergent glider in `ℤ[√-10] mod 3` (`(13, 2)` 4-cycle vs
   `(14, 2)` unbounded `(10/9)^n` exponential orbit with zero `(3)`-division hits).
2. Parity coordinate-swap & 4-step fixed-`|b|` obstruction in `ℤ[√-5] mod 2`, certified
   attractors (`[1, 14, 65]`), `1/4` divisible contraction, and subcritical Lyapunov
   threshold `125 / 256 < 1` (`5^3 < 4^4`).
3. Exact `rank-1 + nilpotent(m)` backward Syracuse matrix `B_{back}|_{(ℤ/3^m ℤ)^*}` for ALL
   `m ≥ 1`: column sum `2/3`, exact `m`-step rank-1 collapse, `m`-step nilpotency on the
   zero-sum hyperplane, complete eigenvalue rigidity `{2/3 (mult 1), 0}`, and `m`-step
   uniformization of `(B_{back})^T`.
4. Exact `a`-adic attracting fixed point `x_* = -1 / (a - 2)` (`v = 1` odd integer lift),
   `±(a - 2) 2^j` coset-lock cancellation, and exact `a_crit = 4` Mellin derivative
   phase transition (`M_a'(0) = log(a/4)`). -/
theorem class_number_two_gliders_and_backward_nilpotency_master :
    (T_Z10^[4] (13, 2) = (13, 2) ∧
      (∀ M : ℕ, ∃ k : ℕ, M < (normZ10 (T_Z10^[k] (14, 2))).natAbs) ∧
      (∀ k : ℕ, ¬((T_Z10^[k] (14, 2)).1 % 3 = 0 ∧ (T_Z10^[k] (14, 2)).2 % 3 = 0))) ∧
    ((∀ z : ℤ × ℤ, ¬(z.1 % 2 = 0 ∧ z.2 % 2 = 0) → |z.1| ≤ 2 * |(T_Z5 z).2| + 1) ∧
      (5 / 4 : ℚ) ^ 3 * (1 / 4 : ℚ) < 1 ∧
      T_Z5^[14] (-8, -4) = (-8, -4) ∧
      T_Z5^[65] (-413, 331) = (-413, 331)) ∧
    ((∀ (m : ℕ) (_ : 1 ≤ m) {x : ZMod (3 ^ m)}, x.val % 3 ≠ 0 →
        ∑ y : ZMod (3 ^ m), BbackMat m y x = (2 / 3 : ℚ)) ∧
      (∀ (m : ℕ) (_ : 1 ≤ m) (y x₁ x₂ : ZMod (3 ^ m)), x₁.val % 3 ≠ 0 → x₂.val % 3 ≠ 0 →
        matPow (BbackMat m) m y x₁ = matPow (BbackMat m) m y x₂) ∧
      (∀ (m : ℕ) (_ : 1 ≤ m) (w : ZMod (3 ^ m) → ℚ),
        (∀ x, x.val % 3 = 0 → w x = 0) → ∑ x, w x = 0 →
        ∀ y, matVec (matPow (BbackMat m) m) w y = 0)) ∧
    ((∀ {a m : ℕ}, a % 2 = 1 → 3 ≤ a → ∀ j : ℕ,
        ((((a - 2) * 2 ^ j : ℕ) : ZMod (a ^ m)) * xStar a m = -((2 : ZMod (a ^ m)) ^ j))) ∧
      (∀ {a : ℕ}, 1 ≤ a → HasDerivAt (mellinRay a) (Real.log ((a : ℝ) / 4)) 0) ∧
      mellinRay 3 (1 / 2) < 1 ∧
      (∀ {a : ℕ}, 5 ≤ a → ∃ s : ℝ, -1 < s ∧ s < 0 ∧ mellinRay a s < 1)) := by
  refine ⟨⟨t_z10_cycle_13, t_z10_glider_unbounded, t_z10_glider_zero_div⟩,
    ⟨fun z hz => (t_z5_parity_coordinate_swap z hz).2.2,
      t_z5_subcritical_lyapunov_lt_one.2.1,
      t_z5_certified_attractors.2.1,
      t_z5_certified_attractors.2.2.2⟩,
    ⟨fun m hm x hx => bback_col_sum m hm hx,
      fun m hm y x₁ x₂ hx1 hx2 => bback_pow_m_rank_one m hm y x₁ x₂ hx1 hx2,
      fun m hm w hw1 hw2 y => (bback_zero_sum_nilpotent m hm w hw1 hw2).2 y⟩,
    ⟨fun ha_odd ha3 j => (xStar_coset_lock ha_odd ha3 j).1,
      fun ha => mellinRay_hasDerivAt_zero ha,
      mellinRay_three_phase.2.2,
      fun ha5 => (mellinRay_ge_five_phase ha5).2.2⟩⟩

end MasterTheorem

end ClassNumberTwoGlidersAndBackwardSyracuseNilpotency

end
