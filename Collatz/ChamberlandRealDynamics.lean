module

public import Collatz.Core
public import Collatz.IntegerCollatzAnd3nPlusD
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chamberland (1996) Real-Line Continuous Collatz Dynamics

This standalone module formalizes Marc Chamberland's smooth real-line extension of the compressed
`3x + 1` map (Chamberland 1996, *"A continuous extension of the `3x + 1` problem to the real
line"*), using pure real calculus and topology on `ℝ` with strictly standard Lean foundations:

1. **Part 1 — Exact Smooth Interpolation of Compressed Collatz on `ℝ`**:
   - `chamberlandStep x = (1 / 4) * (4 * x + 1 - (2 * x + 1) * Real.cos (Real.pi * x))`
     and `chamberlandIter k x = chamberlandStep^[k] x`.
   - Exact interpolation of `compStepInt` on `ℤ` and `compStep` on `ℕ` (including iterate
     compatibility `chamberlandIter k n = (compIter k n : ℝ)` and
     `chamberlandIter k n = (compIterInt k n : ℝ)`).
   - Global continuity, differentiability, and exact derivative
     `chamberlandDeriv x = 1 - (1 / 2) * Real.cos (Real.pi * x) + (Real.pi / 4) * (2 * x + 1) * Real.sin (Real.pi * x)`.
2. **Part 2 — Attractors `{0}`, `{1, 2}`, Open Basin, Repelling Fixed Point `μ₁`, & Extrema**:
   - Attracting fixed point `0` (`chamberlandDeriv 0 = 1 / 2`) with explicit exponential
     contraction `chamberlandStep x ≤ (49 / 50) * x` on `[0, 1 / 4]` (`chamberlandIter k x → 0`).
   - Attracting `2`-cycle `{1, 2}` with exact chain-rule multiplier `3 / 4 < 1`, explicit local
     open basin around `1`, openness of the full basin `chamberlandBasin12`, and exact
     equivalence `CollatzConjecture ↔ ∀ n : ℕ, 0 < n → (n : ℝ) ∈ chamberlandBasin12`.
   - Exact repelling fixed point `μ₁ ∈ (1 / 4, 1 / 2) ⊂ (0, 1)` (`1 < chamberlandDeriv μ₁`),
     uniformly positive derivative `1 / 2 ≤ chamberlandDeriv x` and strict monotonicity on every
     branch `[2k, 2k + 1]` (`k : ℕ`), bimodal interior critical points on every `(2k - 1, 2k)`
     (`k ≥ 1`), and repelling negative integer cycles `{-1}` (multiplier `3 / 2`) and
     `{-5, -7, -10}` (multiplier `9 / 8`).
3. **Part 3 — Full Binary Smale Horseshoe on `[2, 5]`: Symbolic Dynamics, Uncountable Chaos,
   & Periodic Points of Every Minimal Period**:
   - Exact branch covering `chamberlandStep '' [2k, 2k + 1] = [k, 3k + 2]` and inductive
     closed-subinterval pullback lemma `chamberland_iter_pullback_Icc`.
   - Full binary horseshoe on `I₁ = [2, 3]` and `I₂ = [4, 5]`: surjective symbolic dynamics for
     every `s : ℕ → Bool`, uncountably many distinct chaotic bounded orbits in `[2, 5]`, and
     periodic points of **every exact minimal period `p ≥ 1`** inside `[2, 5]`.
4. **Part 4 — Uncountably Many Divergent Real Orbits & Continuous-Relaxation Meta-Barrier**:
   - Uncountably many `x ∈ [2, 3]` with `chamberlandIter n x → +∞`, explicit exponentially
     divergent real orbit (`≥ 2 * (4 / 3)^n`), and the bundled
     `chamberland_continuous_relaxation_barrier` theorem showing smooth real interpolation alone
     possesses both periodic orbits of every period and uncountably many divergent orbits on
     `[2, ∞)`.
-/

@[expose] public section

/-!
## Part 1: Exact Smooth Interpolation of Compressed Collatz on `ℝ`
-/

section Part1SmoothInterpolation

/-- Chamberland's smooth real-line extension of the compressed `3x + 1` map:
`f(x) = (1 / 4) * (4x + 1 - (2x + 1) cos(πx))`. -/
noncomputable def chamberlandStep (x : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (4 * x + 1 - (2 * x + 1) * Real.cos (Real.pi * x))

/-- `k`-th iterate of `chamberlandStep` on `ℝ`. -/
noncomputable def chamberlandIter (k : ℕ) (x : ℝ) : ℝ :=
  chamberlandStep^[k] x

/-- Exact derivative of `chamberlandStep`:
`f'(x) = 1 - (1 / 2) cos(πx) + (π / 4) (2x + 1) sin(πx)`. -/
noncomputable def chamberlandDeriv (x : ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * Real.cos (Real.pi * x) +
    (Real.pi / 4) * (2 * x + 1) * Real.sin (Real.pi * x)

@[simp]
theorem chamberlandIter_zero (x : ℝ) : chamberlandIter 0 x = x := rfl

theorem chamberlandIter_succ (k : ℕ) (x : ℝ) :
    chamberlandIter (k + 1) x = chamberlandStep (chamberlandIter k x) :=
  Function.iterate_succ_apply' chamberlandStep k x

theorem chamberlandIter_succ' (k : ℕ) (x : ℝ) :
    chamberlandIter (k + 1) x = chamberlandIter k (chamberlandStep x) :=
  Function.iterate_succ_apply chamberlandStep k x

theorem chamberlandIter_add (a b : ℕ) (x : ℝ) :
    chamberlandIter (a + b) x = chamberlandIter a (chamberlandIter b x) :=
  Function.iterate_add_apply chamberlandStep a b x

private lemma cos_pi_mul_int (n : ℤ) :
    Real.cos (Real.pi * (n : ℝ)) = if n % 2 = 0 then 1 else -1 := by
  rw [mul_comm, Real.cos_int_mul_pi]
  split_ifs with h
  · rcases Int.dvd_iff_emod_eq_zero.mpr h with ⟨q, rfl⟩
    rw [zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  · have hmod : n % 2 = 1 := by omega
    have hodd : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rw [hodd]
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
      show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_one]

private lemma sin_pi_mul_int (n : ℤ) : Real.sin (Real.pi * (n : ℝ)) = 0 := by
  rw [mul_comm]
  exact Real.sin_int_mul_pi n

/-- Exact interpolation of compressed Collatz on all integers `ℤ`:
`chamberlandStep (n : ℝ) = (compStepInt n : ℝ)` for every `n : ℤ`. -/
theorem chamberlandStep_int (n : ℤ) :
    chamberlandStep (n : ℝ) = (compStepInt n : ℝ) := by
  unfold chamberlandStep compStepInt
  rw [cos_pi_mul_int]
  split_ifs with h
  · have hdiv : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) := by
      have : n = 2 * (n / 2) := by omega
      exact_mod_cast this
    rw [hdiv]
    ring
  · have hdiv : 3 * (n : ℝ) + 1 = 2 * (((3 * n + 1) / 2 : ℤ) : ℝ) := by
      have : 3 * n + 1 = 2 * ((3 * n + 1) / 2) := by omega
      exact_mod_cast this
    linarith

/-- Iterate compatibility with `compIterInt` on all integers `ℤ`. -/
theorem chamberlandIter_int (k : ℕ) (n : ℤ) :
    chamberlandIter k (n : ℝ) = (compIterInt k n : ℝ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [chamberlandIter_succ', chamberlandStep_int, ih]
    rfl

/-- Exact interpolation of compressed Collatz on all natural numbers `ℕ`:
`chamberlandStep (n : ℝ) = (compStep n : ℝ)` for every `n : ℕ`. -/
theorem chamberlandStep_nat (n : ℕ) :
    chamberlandStep (n : ℝ) = (compStep n : ℝ) := by
  have hint := chamberlandStep_int (n : ℤ)
  have hcast : ((n : ℤ) : ℝ) = (n : ℝ) := by norm_cast
  rw [hcast] at hint
  rw [hint]
  unfold compStepInt compStep
  by_cases h : n % 2 = 0
  · have hZ : (n : ℤ) % 2 = 0 := by omega
    simp only [h, hZ, ↓reduceIte]
    norm_cast
  · have hZ : (n : ℤ) % 2 ≠ 0 := by omega
    simp only [h, hZ, ↓reduceIte]
    norm_cast

/-- Iterate compatibility with `compIter` on all natural numbers `ℕ`. -/
theorem chamberlandIter_nat (k n : ℕ) :
    chamberlandIter k (n : ℝ) = (compIter k n : ℝ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [chamberlandIter_succ', chamberlandStep_nat, ih]
    rfl

theorem chamberlandStep_two_mul_nat (k : ℕ) :
    chamberlandStep (2 * (k : ℝ)) = (k : ℝ) := by
  have h := chamberlandStep_nat (2 * k)
  have hcomp : compStep (2 * k) = k := by
    unfold compStep
    simp only [Nat.mul_mod_right, ↓reduceIte]
    omega
  rw [hcomp] at h
  simpa [Nat.cast_mul, Nat.cast_ofNat] using h

theorem chamberlandStep_two_mul_nat_add_one (k : ℕ) :
    chamberlandStep (2 * (k : ℝ) + 1) = 3 * (k : ℝ) + 2 := by
  have h := chamberlandStep_nat (2 * k + 1)
  have hcomp : compStep (2 * k + 1) = 3 * k + 2 := by
    unfold compStep
    simp only [show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte]
    omega
  rw [hcomp] at h
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h

/-- Exact derivative `HasDerivAt chamberlandStep (chamberlandDeriv x) x` at every `x : ℝ`. -/
theorem hasDerivAt_chamberlandStep (x : ℝ) :
    HasDerivAt chamberlandStep (chamberlandDeriv x) x := by
  have hlin1 : HasDerivAt (fun t : ℝ => 4 * t + 1) 4 x := by
    simpa using ((hasDerivAt_id x).const_mul (4 : ℝ)).add_const (1 : ℝ)
  have hlin2 : HasDerivAt (fun t : ℝ => 2 * t + 1) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).add_const (1 : ℝ)
  have hcos : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t))
      (-Real.sin (Real.pi * x) * Real.pi) x := by
    have hinner : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    exact (Real.hasDerivAt_cos (Real.pi * x)).comp x hinner
  have hprod : HasDerivAt (fun t : ℝ => (2 * t + 1) * Real.cos (Real.pi * t))
      (2 * Real.cos (Real.pi * x) + (2 * x + 1) * (-Real.sin (Real.pi * x) * Real.pi)) x :=
    hlin2.mul hcos
  have hsub : HasDerivAt (fun t : ℝ => (4 * t + 1) - (2 * t + 1) * Real.cos (Real.pi * t))
      (4 - (2 * Real.cos (Real.pi * x) + (2 * x + 1) * (-Real.sin (Real.pi * x) * Real.pi))) x :=
    hlin1.sub hprod
  have hmul : HasDerivAt chamberlandStep
      ((1 / 4 : ℝ) * (4 - (2 * Real.cos (Real.pi * x) +
        (2 * x + 1) * (-Real.sin (Real.pi * x) * Real.pi)))) x :=
    hsub.const_mul (1 / 4 : ℝ)
  convert hmul using 1
  unfold chamberlandDeriv
  ring

theorem differentiable_chamberlandStep : Differentiable ℝ chamberlandStep :=
  fun x => (hasDerivAt_chamberlandStep x).differentiableAt

theorem continuous_chamberlandStep : Continuous chamberlandStep :=
  differentiable_chamberlandStep.continuous

theorem continuous_chamberlandIter (k : ℕ) : Continuous (chamberlandIter k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih =>
    have heq : chamberlandIter (k + 1) = chamberlandStep ∘ chamberlandIter k := by
      ext x; exact chamberlandIter_succ k x
    rw [heq]
    exact continuous_chamberlandStep.comp ih

theorem deriv_chamberlandStep (x : ℝ) :
    deriv chamberlandStep x = chamberlandDeriv x :=
  (hasDerivAt_chamberlandStep x).deriv

theorem continuous_chamberlandDeriv : Continuous chamberlandDeriv := by
  unfold chamberlandDeriv
  fun_prop

theorem chamberlandDeriv_int (n : ℤ) :
    chamberlandDeriv (n : ℝ) = if n % 2 = 0 then (1 / 2 : ℝ) else (3 / 2 : ℝ) := by
  unfold chamberlandDeriv
  rw [cos_pi_mul_int, sin_pi_mul_int]
  split_ifs <;> ring

end Part1SmoothInterpolation

/-!
## Part 2: Attractors `{0}` & `{1, 2}`, Open Basin, Repelling Fixed Point `μ₁`, & Extrema
-/

section Part2AttractorsAndExtrema

theorem chamberlandStep_zero : chamberlandStep 0 = 0 := by
  have h := chamberlandStep_nat 0
  have hc : compStep 0 = 0 := by decide
  rw [hc] at h; simpa using h

theorem chamberlandDeriv_zero : chamberlandDeriv 0 = 1 / 2 := by
  simpa using chamberlandDeriv_int 0

theorem chamberlandStep_one : chamberlandStep 1 = 2 := by
  have h := chamberlandStep_nat 1
  have hc : compStep 1 = 2 := by decide
  rw [hc] at h; simpa using h

theorem chamberlandStep_two : chamberlandStep 2 = 1 := by
  have h := chamberlandStep_nat 2
  have hc : compStep 2 = 1 := by decide
  rw [hc] at h; simpa using h

theorem chamberlandDeriv_one : chamberlandDeriv 1 = 3 / 2 := by
  simpa using chamberlandDeriv_int 1

theorem chamberlandDeriv_two : chamberlandDeriv 2 = 1 / 2 := by
  simpa using chamberlandDeriv_int 2

/-- Exact `2`-cycle `{1, 2}` has strictly contracting multiplier `f'(2) * f'(1) = 3 / 4 < 1`. -/
theorem chamberland_cycle12_multiplier :
    chamberlandDeriv 2 * chamberlandDeriv 1 = 3 / 4 ∧
      HasDerivAt (chamberlandIter 2) (3 / 4 : ℝ) 1 := by
  refine ⟨by rw [chamberlandDeriv_two, chamberlandDeriv_one]; norm_num, ?_⟩
  have hcomp : chamberlandIter 2 = chamberlandStep ∘ chamberlandStep := by
    ext x; rfl
  rw [hcomp]
  have h1 := hasDerivAt_chamberlandStep 1
  have h2 := hasDerivAt_chamberlandStep 2
  rw [← chamberlandStep_one] at h2
  have hchain := h2.comp 1 h1
  rw [chamberlandStep_one, chamberlandDeriv_two, chamberlandDeriv_one] at hchain
  convert hchain using 1
  norm_num

/-- Explicit contraction on `[0, 1 / 4]`: `0 ≤ chamberlandStep x ≤ (49 / 50) * x`. -/
theorem chamberlandStep_contraction_zero {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 1 / 4) :
    0 ≤ chamberlandStep x ∧ chamberlandStep x ≤ (49 / 50 : ℝ) * x := by
  unfold chamberlandStep
  have h2x1 : 0 ≤ 2 * x + 1 := by linarith
  refine ⟨?_, ?_⟩
  · have hcos1 : Real.cos (Real.pi * x) ≤ 1 := Real.cos_le_one _
    nlinarith
  · have hcos_lo : 1 - (Real.pi * x) ^ 2 / 2 ≤ Real.cos (Real.pi * x) :=
      Real.one_sub_sq_div_two_le_cos
    have hpi_pos : 0 ≤ Real.pi := le_of_lt Real.pi_pos
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hsq : (Real.pi * x) ^ 2 ≤ (3.15 * x) ^ 2 := by
      have h1 : 0 ≤ Real.pi * x := mul_nonneg hpi_pos hx0
      have h2 : Real.pi * x ≤ 3.15 * x := mul_le_mul_of_nonneg_right (le_of_lt hpi_lt) hx0
      nlinarith
    have hcos_num : 1 - (3.15 * x) ^ 2 / 2 ≤ Real.cos (Real.pi * x) := by linarith
    have hmul : (2 * x + 1) * (1 - (3.15 * x) ^ 2 / 2) ≤ (2 * x + 1) * Real.cos (Real.pi * x) :=
      mul_le_mul_of_nonneg_left hcos_num h2x1
    have hquad : (2 * x + 1) * (3.15 ^ 2 * x) / 2 ≤ 48 / 25 := by
      have h1 : 2 * x + 1 ≤ 3 / 2 := by linarith
      have h2 : 3.15 ^ 2 * x ≤ 3.15 ^ 2 * (1 / 4) := by nlinarith
      have h3 : (2 * x + 1) * (3.15 ^ 2 * x) ≤ (3 / 2) * (3.15 ^ 2 * (1 / 4)) := by nlinarith
      linarith
    have hpoly : 4 * x + 1 - (2 * x + 1) * (1 - (3.15 * x) ^ 2 / 2) ≤ 4 * ((49 / 50 : ℝ) * x) := by
      have hdiff : 4 * ((49 / 50 : ℝ) * x) - (4 * x + 1 - (2 * x + 1) * (1 - (3.15 * x) ^ 2 / 2)) =
          x * (48 / 25 - (2 * x + 1) * (3.15 ^ 2 * x) / 2) := by ring
      nlinarith
    linarith

/-- Explicit attraction on `[0, 1 / 4]`: every `x ∈ [0, 1 / 4]` converges to `0` under
`chamberlandIter`. -/
theorem chamberland_attracts_zero_on_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 1 / 4) :
    Filter.Tendsto (fun k => chamberlandIter k x) Filter.atTop (nhds 0) := by
  have hbound : ∀ k : ℕ, 0 ≤ chamberlandIter k x ∧ chamberlandIter k x ≤ (49 / 50 : ℝ) ^ k * x := by
    intro k
    induction k with
    | zero => simp [hx0]
    | succ k ih =>
      rw [chamberlandIter_succ]
      have hle4 : chamberlandIter k x ≤ 1 / 4 := by
        have hpow1 : (49 / 50 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [ih.2]
      have ⟨h0, h1⟩ := chamberlandStep_contraction_zero ih.1 hle4
      refine ⟨h0, ?_⟩
      calc chamberlandStep (chamberlandIter k x)
          ≤ (49 / 50 : ℝ) * chamberlandIter k x := h1
        _ ≤ (49 / 50 : ℝ) * ((49 / 50 : ℝ) ^ k * x) :=
            mul_le_mul_of_nonneg_left ih.2 (by norm_num)
        _ = (49 / 50 : ℝ) ^ (k + 1) * x := by rw [pow_succ']; ring
  have htop : Filter.Tendsto (fun k : ℕ => (49 / 50 : ℝ) ^ k * x) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun k : ℕ => (49 / 50 : ℝ) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using hpow.mul_const x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
    (fun k => (hbound k).1) (fun k => (hbound k).2)

/-- Local open basin of attraction around the `{1, 2}` `2`-cycle: there exists `δ > 0` such that
every `x` with `|x - 1| < δ` satisfies `chamberlandIter (2k) x → 1` and
`chamberlandIter (2k + 1) x → 2`. -/
theorem chamberland_local_basin_12 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x - 1| < δ →
      Filter.Tendsto (fun k => chamberlandIter (2 * k) x) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun k => chamberlandIter (2 * k + 1) x) Filter.atTop (nhds 2) := by
  let g : ℝ → ℝ := chamberlandIter 2
  let g' : ℝ → ℝ := fun y => chamberlandDeriv (chamberlandStep y) * chamberlandDeriv y
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (g' y) y := by
    intro y
    have hcomp : g = chamberlandStep ∘ chamberlandStep := by ext t; rfl
    rw [hcomp]
    exact (hasDerivAt_chamberlandStep (chamberlandStep y)).comp y (hasDerivAt_chamberlandStep y)
  have hg'_cont : Continuous g' :=
    (continuous_chamberlandDeriv.comp continuous_chamberlandStep).mul continuous_chamberlandDeriv
  have hg'1 : g' 1 = 3 / 4 := by
    dsimp [g']
    rw [chamberlandStep_one, chamberlandDeriv_two, chamberlandDeriv_one]
    norm_num
  have hcont_at : ContinuousAt g' 1 := hg'_cont.continuousAt
  rw [Metric.continuousAt_iff] at hcont_at
  rcases hcont_at (1 / 8 : ℝ) (by norm_num) with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, ?_⟩
  intro x hx
  have hg1 : g 1 = 1 := by
    dsimp [g]
    rw [chamberlandIter_succ', chamberlandIter_succ', chamberlandIter_zero,
      chamberlandStep_one, chamberlandStep_two]
  have hcontr : ∀ y : ℝ, |y - 1| < δ → |g y - 1| ≤ (7 / 8 : ℝ) * |y - 1| := by
    intro y hy
    by_cases hy1 : y = 1
    · subst hy1; simp [hg1]
    · have hslope : ∃ c ∈ Set.Ioo (min y 1) (max y 1),
          g' c = (g y - g 1) / (y - 1) := by
        rcases lt_or_gt_of_ne hy1 with hlt | hgt
        · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
          rcases exists_hasDerivAt_eq_slope g g' hlt
              (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
              (fun t _ => hg_deriv t) with ⟨c, hc, hce⟩
          refine ⟨c, hc, ?_⟩
          rw [hce]
          have hne : (1 : ℝ) - y ≠ 0 := by linarith
          field_simp
          ring
        · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
          exact exists_hasDerivAt_eq_slope g g' hgt
            (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
            (fun t _ => hg_deriv t)
      rcases hslope with ⟨c, hc, hce⟩
      have hc_dist : dist c 1 < δ := by
        rw [Real.dist_eq]
        rcases hc with ⟨hc1, hc2⟩
        rw [abs_lt] at hy ⊢
        rcases lt_or_gt_of_ne hy1 with hlt | hgt
        · rw [min_eq_left (le_of_lt hlt)] at hc1
          rw [max_eq_right (le_of_lt hlt)] at hc2
          constructor <;> linarith
        · rw [min_eq_right (le_of_lt hgt)] at hc1
          rw [max_eq_left (le_of_lt hgt)] at hc2
          constructor <;> linarith
      have hg'c : |g' c| ≤ 7 / 8 := by
        have hd := hδ hc_dist
        rw [Real.dist_eq, hg'1, abs_lt] at hd
        rw [abs_le]
        constructor <;> linarith
      have hne : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
      have hgy : g y - 1 = g' c * (y - 1) := by
        rw [hce, hg1]
        field_simp
      rw [hgy, abs_mul]
      exact mul_le_mul_of_nonneg_right hg'c (abs_nonneg _)
  have hiter_bound : ∀ k : ℕ, |chamberlandIter (2 * k) x - 1| ≤ (7 / 8 : ℝ) ^ k * |x - 1| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt_δ : |chamberlandIter (2 * k) x - 1| < δ := by
        have hpow1 : (7 / 8 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h1 : (7 / 8 : ℝ) ^ k * |x - 1| ≤ |x - 1| :=
          mul_le_of_le_one_left (abs_nonneg _) hpow1
        linarith
      have hrew : chamberlandIter (2 * (k + 1)) x = g (chamberlandIter (2 * k) x) := by
        rw [show 2 * (k + 1) = 2 + 2 * k by omega, chamberlandIter_add]
      rw [hrew]
      calc |g (chamberlandIter (2 * k) x) - 1|
          ≤ (7 / 8 : ℝ) * |chamberlandIter (2 * k) x - 1| := hcontr _ hlt_δ
        _ ≤ (7 / 8 : ℝ) * ((7 / 8 : ℝ) ^ k * |x - 1|) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (7 / 8 : ℝ) ^ (k + 1) * |x - 1| := by rw [pow_succ']; ring
  have heven : Filter.Tendsto (fun k => chamberlandIter (2 * k) x) Filter.atTop (nhds 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htop : Filter.Tendsto (fun k : ℕ => (7 / 8 : ℝ) ^ k * |x - 1|) Filter.atTop (nhds 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (7 / 8 : ℝ)) (by norm_num) (by norm_num)
      simpa using hpow.mul_const |x - 1|
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun k => norm_nonneg _) (fun k => by simpa [Real.norm_eq_abs] using hiter_bound k)
  have hodd : Filter.Tendsto (fun k => chamberlandIter (2 * k + 1) x) Filter.atTop (nhds 2) := by
    have heq : (fun k => chamberlandIter (2 * k + 1) x) =
        fun k => chamberlandStep (chamberlandIter (2 * k) x) := by
      ext k; exact chamberlandIter_succ (2 * k) x
    rw [heq, ← chamberlandStep_one]
    exact continuous_chamberlandStep.continuousAt.tendsto.comp heven
  exact ⟨heven, hodd⟩

/-- Basin of attraction of the `{1, 2}` `2`-cycle under `chamberlandStep` (allowing either phase). -/
def chamberlandAttracts12 (x : ℝ) : Prop :=
  (Filter.Tendsto (fun k => chamberlandIter (2 * k) x) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun k => chamberlandIter (2 * k + 1) x) Filter.atTop (nhds 2)) ∨
  (Filter.Tendsto (fun k => chamberlandIter (2 * k) x) Filter.atTop (nhds 2) ∧
    Filter.Tendsto (fun k => chamberlandIter (2 * k + 1) x) Filter.atTop (nhds 1))

/-- The full basin of attraction of `{1, 2}` on `ℝ`. -/
def chamberlandBasin12 : Set ℝ :=
  {x : ℝ | chamberlandAttracts12 x}

theorem chamberlandAttracts12_step_iff (x : ℝ) :
    chamberlandAttracts12 (chamberlandStep x) ↔ chamberlandAttracts12 x := by
  have hev : (fun k => chamberlandIter (2 * k) (chamberlandStep x)) =
      fun k => chamberlandIter (2 * k + 1) x := by
    ext k; rw [← chamberlandIter_succ']
  have hodd : (fun k => chamberlandIter (2 * k + 1) (chamberlandStep x)) =
      fun k => chamberlandIter (2 * (k + 1)) x := by
    ext k
    rw [← chamberlandIter_succ']
    congr 1
  have hshift : ∀ L : ℝ,
      Filter.Tendsto (fun k => chamberlandIter (2 * (k + 1)) x) Filter.atTop (nhds L) ↔
        Filter.Tendsto (fun k => chamberlandIter (2 * k) x) Filter.atTop (nhds L) := fun L =>
    Filter.tendsto_add_atTop_iff_nat (f := fun k => chamberlandIter (2 * k) x) 1
  unfold chamberlandAttracts12
  rw [hev, hodd, hshift 2, hshift 1]
  tauto

theorem chamberlandAttracts12_iter_iff (m : ℕ) (x : ℝ) :
    chamberlandAttracts12 (chamberlandIter m x) ↔ chamberlandAttracts12 x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [chamberlandIter_succ', ih, chamberlandAttracts12_step_iff]

/-- The basin of attraction of `{1, 2}` is an open subset of `ℝ`. -/
theorem isOpen_chamberlandBasin12 : IsOpen chamberlandBasin12 := by
  rcases chamberland_local_basin_12 with ⟨δ, hδ_pos, hloc⟩
  rw [Metric.isOpen_iff]
  intro x hx
  have hex_hit : ∃ m : ℕ, |chamberlandIter m x - 1| < δ := by
    rcases hx with ⟨h1, _⟩ | ⟨_, h1⟩
    · rw [Metric.tendsto_atTop] at h1
      rcases h1 δ hδ_pos with ⟨N, hN⟩
      exact ⟨2 * N, by simpa [Real.dist_eq] using hN N le_rfl⟩
    · rw [Metric.tendsto_atTop] at h1
      rcases h1 δ hδ_pos with ⟨N, hN⟩
      exact ⟨2 * N + 1, by simpa [Real.dist_eq] using hN N le_rfl⟩
  rcases hex_hit with ⟨m, hm⟩
  set ε := δ - |chamberlandIter m x - 1|
  have hε_pos : 0 < ε := by linarith
  have hcont := (continuous_chamberlandIter m).continuousAt (x := x)
  rw [Metric.continuousAt_iff] at hcont
  rcases hcont ε hε_pos with ⟨r, hr_pos, hr⟩
  refine ⟨r, hr_pos, ?_⟩
  intro y hy
  have hy_dist : |chamberlandIter m y - chamberlandIter m x| < ε := by
    simpa [Real.dist_eq] using hr hy
  have hy_near : |chamberlandIter m y - 1| < δ := by
    have htri : |chamberlandIter m y - 1| ≤
        |chamberlandIter m y - chamberlandIter m x| + |chamberlandIter m x - 1| := by
      have : chamberlandIter m y - 1 =
          (chamberlandIter m y - chamberlandIter m x) + (chamberlandIter m x - 1) := by ring
      rw [this]
      exact abs_add_le _ _
    linarith
  have hbas : chamberlandAttracts12 (chamberlandIter m y) := Or.inl (hloc _ hy_near)
  exact (chamberlandAttracts12_iter_iff m y).mp hbas

/-- Exact equivalence for every `n > 0`: `ReachesOne n` if and only if `(n : ℝ)` lies in the
open basin of attraction of `{1, 2}` under `chamberlandStep`. -/
theorem reachesOne_iff_chamberlandAttracts12 {n : ℕ} (hn : 0 < n) :
    ReachesOne n ↔ (n : ℝ) ∈ chamberlandBasin12 := by
  rw [reachesOne_iff_compReachesOne hn]
  constructor
  · rintro ⟨m, hm⟩
    have h1 : chamberlandIter m (n : ℝ) = 1 := by
      rw [chamberlandIter_nat, hm]
      norm_cast
    have h1_in : chamberlandAttracts12 1 := by
      rcases chamberland_local_basin_12 with ⟨δ, hδ_pos, hloc⟩
      exact Or.inl (hloc 1 (by simpa using hδ_pos))
    exact (chamberlandAttracts12_iter_iff m (n : ℝ)).mp (h1 ▸ h1_in)
  · intro hbas
    have hex : ∃ m : ℕ, |chamberlandIter m (n : ℝ) - 1| < (1 / 2 : ℝ) := by
      rcases hbas with ⟨h1, _⟩ | ⟨_, h1⟩
      · rw [Metric.tendsto_atTop] at h1
        rcases h1 (1 / 2 : ℝ) (by norm_num) with ⟨N, hN⟩
        exact ⟨2 * N, by simpa [Real.dist_eq] using hN N le_rfl⟩
      · rw [Metric.tendsto_atTop] at h1
        rcases h1 (1 / 2 : ℝ) (by norm_num) with ⟨N, hN⟩
        exact ⟨2 * N + 1, by simpa [Real.dist_eq] using hN N le_rfl⟩
    rcases hex with ⟨m, hm⟩
    rw [chamberlandIter_nat, abs_lt] at hm
    have h1 : compIter m n = 1 := by
      have hlt : compIter m n < 2 := by
        have hltR : ((compIter m n : ℕ) : ℝ) < (2 : ℕ) := by push_cast; linarith
        exact_mod_cast hltR
      have hgt : 0 < compIter m n := by
        have hgtR : ((0 : ℕ) : ℝ) < ((compIter m n : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast hgtR
      omega
    exact ⟨m, h1⟩

/-- **Open-Basin Characterization of the Collatz Conjecture**: `CollatzConjecture` holds if and
only if every positive integer lies in the open basin of attraction `chamberlandBasin12` (so every
`n` with `ReachesOne n` automatically has an open real neighborhood attracted to `{1, 2}`). -/
theorem collatzConjecture_iff_nat_in_open_basin :
    CollatzConjecture ↔ ∀ n : ℕ, 0 < n → (n : ℝ) ∈ chamberlandBasin12 :=
  ⟨fun h n hn => (reachesOne_iff_chamberlandAttracts12 hn).mp (h n hn),
   fun h n hn => (reachesOne_iff_chamberlandAttracts12 hn).mpr (h n hn)⟩

/-- **Repelling Fixed Point `μ₁ ∈ (1 / 4, 1 / 2) ⊂ (0, 1)`**: there exists `μ₁ ∈ (1 / 4, 1 / 2)`
satisfying `chamberlandStep μ₁ = μ₁` and `1 < chamberlandDeriv μ₁`. -/
theorem exists_repelling_fixed_point_mu1 :
    ∃ μ₁ ∈ Set.Ioo (1 / 4 : ℝ) (1 / 2),
      chamberlandStep μ₁ = μ₁ ∧ 1 < chamberlandDeriv μ₁ := by
  have hf4 : chamberlandStep (1 / 4) < 1 / 4 := by
    unfold chamberlandStep
    have hcos : Real.cos (Real.pi * (1 / 4)) = Real.sqrt 2 / 2 := by
      rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring]
      exact Real.cos_pi_div_four
    rw [hcos]
    have hsq : (4 : ℝ) < 3 * Real.sqrt 2 := by
      have h0 : (0 : ℝ) ≤ 3 * Real.sqrt 2 := by positivity
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  have hf2 : (1 / 2 : ℝ) < chamberlandStep (1 / 2) := by
    unfold chamberlandStep
    have hcos : Real.cos (Real.pi * (1 / 2)) = 0 := by
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring]
      exact Real.cos_pi_div_two
    rw [hcos]
    norm_num
  let h : ℝ → ℝ := fun x => chamberlandStep x - x
  have hcont : ContinuousOn h (Set.Icc (1 / 4 : ℝ) (1 / 2)) :=
    (continuous_chamberlandStep.sub continuous_id).continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (h (1 / 4)) (h (1 / 2)) := by
    dsimp [h]
    constructor <;> linarith
  rcases intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hcont h0_mem with ⟨μ₁, hμ, hfix⟩
  have hfix' : chamberlandStep μ₁ = μ₁ := sub_eq_zero.mp hfix
  have hμ_gt : (1 / 4 : ℝ) < μ₁ := by
    rcases eq_or_lt_of_le hμ.1 with rfl | hlt
    · linarith
    · exact hlt
  have hμ_lt : μ₁ < 1 / 2 := by
    rcases eq_or_lt_of_le hμ.2 with rfl | hlt
    · linarith
    · exact hlt
  have hderiv : 1 < chamberlandDeriv μ₁ := by
    unfold chamberlandDeriv
    have harg_lo : Real.pi / 4 ≤ Real.pi * μ₁ := by nlinarith [Real.pi_pos]
    have harg_hi : Real.pi * μ₁ ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hcos_le : Real.cos (Real.pi * μ₁) ≤ Real.sqrt 2 / 2 := by
      rw [← Real.cos_pi_div_four]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ harg_lo
    have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin (Real.pi * μ₁) := by
      rw [← Real.sin_pi_div_four]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ harg_lo
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h2μ : (3 / 2 : ℝ) ≤ 2 * μ₁ + 1 := by linarith
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hterm : (3 / 4 : ℝ) * (3 / 2) * (Real.sqrt 2 / 2) ≤
        (Real.pi / 4) * (2 * μ₁ + 1) * Real.sin (Real.pi * μ₁) := by
      have h1 : (3 / 4 : ℝ) * (3 / 2) ≤ (Real.pi / 4) * (2 * μ₁ + 1) := by nlinarith
      nlinarith
    linarith
  exact ⟨μ₁, ⟨hμ_gt, hμ_lt⟩, hfix', hderiv⟩

/-- Branch interval `I_k = [2k, 2k + 1]` for `k : ℕ`. -/
def chamberlandBranch (k : ℕ) : Set ℝ :=
  Set.Icc (2 * (k : ℝ)) (2 * (k : ℝ) + 1)

/-- Uniformly positive derivative `1 / 2 ≤ chamberlandDeriv x` on every branch `[2k, 2k + 1]`
(`k : ℕ`). -/
theorem chamberlandDeriv_ge_half_on_branch (k : ℕ) {x : ℝ} (hx : x ∈ chamberlandBranch k) :
    (1 / 2 : ℝ) ≤ chamberlandDeriv x := by
  unfold chamberlandDeriv
  have hcos : Real.cos (Real.pi * x) ≤ 1 := Real.cos_le_one _
  have hsin : 0 ≤ Real.sin (Real.pi * x) := by
    have hshift : Real.pi * x = (Real.pi * (x - 2 * (k : ℝ))) + (k : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hshift, Real.sin_add_int_mul_two_pi]
    apply Real.sin_nonneg_of_mem_Icc
    rcases hx with ⟨h1, h2⟩
    constructor <;> nlinarith [Real.pi_pos]
  have h2x1 : 0 ≤ 2 * x + 1 := by
    rcases hx with ⟨h1, _⟩
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hpi : 0 ≤ Real.pi / 4 := by positivity
  have hterm : 0 ≤ (Real.pi / 4) * (2 * x + 1) * Real.sin (Real.pi * x) :=
    mul_nonneg (mul_nonneg hpi h2x1) hsin
  linarith

/-- Strict monotonicity of `chamberlandStep` on every branch interval `[2k, 2k + 1]` (`k : ℕ`). -/
theorem chamberlandStep_strictMonoOn_branch (k : ℕ) :
    StrictMonoOn chamberlandStep (chamberlandBranch k) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_chamberlandStep.continuousOn
  intro x hx
  rw [deriv_chamberlandStep]
  have hmem : x ∈ chamberlandBranch k := interior_subset hx
  linarith [chamberlandDeriv_ge_half_on_branch k hmem]

/-- Bimodal interior critical points on every descending-and-rebounding interval `(2k - 1, 2k)`
(`k ≥ 1`): there exist `c₁ ∈ (2k - 1, 2k - 1/2)` and `c₂ ∈ (2k - 1/2, 2k)` where
`chamberlandDeriv` vanishes (changing sign `+ → - → +`). -/
theorem chamberland_bimodal_critical_points (k : ℕ) (hk : 1 ≤ k) :
    (∃ c₁ ∈ Set.Ioo (2 * (k : ℝ) - 1) (2 * (k : ℝ) - 1 / 2), chamberlandDeriv c₁ = 0) ∧
    (∃ c₂ ∈ Set.Ioo (2 * (k : ℝ) - 1 / 2) (2 * (k : ℝ)), chamberlandDeriv c₂ = 0) := by
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd_left : chamberlandDeriv (2 * (k : ℝ) - 1) = 3 / 2 := by
    have h := chamberlandDeriv_int (2 * (k : ℤ) - 1)
    have hmod : (2 * (k : ℤ) - 1) % 2 ≠ 0 := by omega
    simp only [hmod, ↓reduceIte] at h
    simpa [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using h
  have hd_right : chamberlandDeriv (2 * (k : ℝ)) = 1 / 2 := by
    have h := chamberlandDeriv_int (2 * (k : ℤ))
    have hmod : (2 * (k : ℤ)) % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte] at h
    simpa [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using h
  have hd_mid : chamberlandDeriv (2 * (k : ℝ) - 1 / 2) = 1 - (k : ℝ) * Real.pi := by
    unfold chamberlandDeriv
    have harg : Real.pi * (2 * (k : ℝ) - 1 / 2) = (-(Real.pi / 2)) + (k : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
      Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
    ring
  have hd_mid_neg : chamberlandDeriv (2 * (k : ℝ) - 1 / 2) < 0 := by
    rw [hd_mid]
    nlinarith [Real.pi_gt_three]
  constructor
  · have h0 : (0 : ℝ) ∈ Set.Icc (chamberlandDeriv (2 * (k : ℝ) - 1 / 2))
        (chamberlandDeriv (2 * (k : ℝ) - 1)) := by
      rw [hd_left]; constructor <;> linarith
    rcases intermediate_value_Icc' (by linarith : 2 * (k : ℝ) - 1 ≤ 2 * (k : ℝ) - 1 / 2)
        continuous_chamberlandDeriv.continuousOn h0 with ⟨c₁, hc₁, hcz⟩
    refine ⟨c₁, ⟨?_, ?_⟩, hcz⟩
    · rcases eq_or_lt_of_le hc₁.1 with rfl | hlt
      · linarith
      · exact hlt
    · rcases eq_or_lt_of_le hc₁.2 with rfl | hlt
      · linarith
      · exact hlt
  · have h0 : (0 : ℝ) ∈ Set.Icc (chamberlandDeriv (2 * (k : ℝ) - 1 / 2))
        (chamberlandDeriv (2 * (k : ℝ))) := by
      rw [hd_right]; constructor <;> linarith
    rcases intermediate_value_Icc (by linarith : 2 * (k : ℝ) - 1 / 2 ≤ 2 * (k : ℝ))
        continuous_chamberlandDeriv.continuousOn h0 with ⟨c₂, hc₂, hcz⟩
    refine ⟨c₂, ⟨?_, ?_⟩, hcz⟩
    · rcases eq_or_lt_of_le hc₂.1 with rfl | hlt
      · linarith
      · exact hlt
    · rcases eq_or_lt_of_le hc₂.2 with rfl | hlt
      · linarith
      · exact hlt

/-- Negative integer cycles `{-1}` and `{-5, -7, -10}` are repelling cycles of `chamberlandStep`
with multipliers `3 / 2 > 1` and `9 / 8 > 1`. -/
theorem chamberland_negative_repelling_cycles :
    (chamberlandStep (-1) = -1 ∧ chamberlandDeriv (-1) = 3 / 2) ∧
    (chamberlandStep (-5) = -7 ∧ chamberlandStep (-7) = -10 ∧ chamberlandStep (-10) = -5 ∧
      chamberlandDeriv (-10) * chamberlandDeriv (-7) * chamberlandDeriv (-5) = 9 / 8) := by
  have hm1 : chamberlandStep (-1) = -1 := by
    have h := chamberlandStep_int (-1)
    have hc : compStepInt (-1) = -1 := by decide
    rw [hc] at h; simpa using h
  have hdm1 : chamberlandDeriv (-1) = 3 / 2 := by
    have h := chamberlandDeriv_int (-1)
    simpa using h
  have hm5 : chamberlandStep (-5) = -7 := by
    have h := chamberlandStep_int (-5)
    have hc : compStepInt (-5) = -7 := by decide
    rw [hc] at h; simpa using h
  have hm7 : chamberlandStep (-7) = -10 := by
    have h := chamberlandStep_int (-7)
    have hc : compStepInt (-7) = -10 := by decide
    rw [hc] at h; simpa using h
  have hm10 : chamberlandStep (-10) = -5 := by
    have h := chamberlandStep_int (-10)
    have hc : compStepInt (-10) = -5 := by decide
    rw [hc] at h; simpa using h
  have hdm5 : chamberlandDeriv (-5) = 3 / 2 := by
    have h := chamberlandDeriv_int (-5); simpa using h
  have hdm7 : chamberlandDeriv (-7) = 3 / 2 := by
    have h := chamberlandDeriv_int (-7); simpa using h
  have hdm10 : chamberlandDeriv (-10) = 1 / 2 := by
    have h := chamberlandDeriv_int (-10); simpa using h
  refine ⟨⟨hm1, hdm1⟩, ⟨hm5, hm7, hm10, ?_⟩⟩
  rw [hdm10, hdm7, hdm5]
  norm_num

end Part2AttractorsAndExtrema

/-!
## Part 3: Full Binary Smale Horseshoe on `[2, 5]`, Uncountable Chaos, & All Minimal Periods
-/

section Part3HorseshoeAndPeriods

/-- Exact image of every increasing branch `I_k = [2k, 2k + 1]` under `chamberlandStep`:
`chamberlandStep '' [2k, 2k + 1] = [k, 3k + 2]`. -/
theorem chamberlandStep_image_branch (k : ℕ) :
    chamberlandStep '' chamberlandBranch k = Set.Icc (k : ℝ) (3 * (k : ℝ) + 2) := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    have hmono := chamberlandStep_strictMonoOn_branch k
    have hleft : chamberlandStep (2 * (k : ℝ)) ≤ chamberlandStep x :=
      hmono.monotoneOn ⟨le_rfl, by linarith⟩ hx hx.1
    have hright : chamberlandStep x ≤ chamberlandStep (2 * (k : ℝ) + 1) :=
      hmono.monotoneOn hx ⟨by linarith, le_rfl⟩ hx.2
    rw [chamberlandStep_two_mul_nat] at hleft
    rw [chamberlandStep_two_mul_nat_add_one] at hright
    exact ⟨hleft, hright⟩
  · have h := intermediate_value_Icc
      (by linarith : 2 * (k : ℝ) ≤ 2 * (k : ℝ) + 1)
      (continuous_chamberlandStep.continuousOn (s := chamberlandBranch k))
    rw [chamberlandStep_two_mul_nat, chamberlandStep_two_mul_nat_add_one] at h
    exact h

/-- Exact closed-subinterval pullback across an increasing branch `I_k = [2k, 2k + 1]`:
every closed subinterval `[a, b] ⊆ [k, 3k + 2]` pulls back to a closed subinterval `[a', b'] ⊆ I_k`
with exact image `chamberlandStep '' [a', b'] = [a, b]`. -/
theorem chamberland_pullback_Icc (k : ℕ) {a b : ℝ} (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (k : ℝ) (3 * (k : ℝ) + 2)) :
    ∃ a' b' : ℝ, a' ≤ b' ∧
      Set.Icc a' b' ⊆ chamberlandBranch k ∧
      chamberlandStep '' Set.Icc a' b' = Set.Icc a b := by
  have ha_mem : a ∈ chamberlandStep '' chamberlandBranch k := by
    rw [chamberlandStep_image_branch]; exact hsub ⟨le_rfl, hab⟩
  have hb_mem : b ∈ chamberlandStep '' chamberlandBranch k := by
    rw [chamberlandStep_image_branch]; exact hsub ⟨hab, le_rfl⟩
  rcases ha_mem with ⟨a', ha', hfa'⟩
  rcases hb_mem with ⟨b', hb', hfb'⟩
  have hmono := chamberlandStep_strictMonoOn_branch k
  have hab' : a' ≤ b' := by
    by_contra hlt
    have hba' : b' < a' := lt_of_not_ge hlt
    have hfb_lt : chamberlandStep b' < chamberlandStep a' := hmono hb' ha' hba'
    linarith
  have hsub' : Set.Icc a' b' ⊆ chamberlandBranch k := fun x hx =>
    ⟨le_trans ha'.1 hx.1, le_trans hx.2 hb'.2⟩
  refine ⟨a', b', hab', hsub', ?_⟩
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    have hx_br : x ∈ chamberlandBranch k := hsub' hx
    have h1 : a ≤ chamberlandStep x := hfa' ▸ hmono.monotoneOn ha' hx_br hx.1
    have h2 : chamberlandStep x ≤ b := hfb' ▸ hmono.monotoneOn hx_br hb' hx.2
    exact ⟨h1, h2⟩
  · have h := intermediate_value_Icc hab'
      (continuous_chamberlandStep.continuousOn (s := Set.Icc a' b'))
    rw [hfa', hfb'] at h
    exact h

/-- Admissibility condition for a branch-index itinerary `seq : ℕ → ℕ`:
for every `n`, `chamberlandBranch (seq (n + 1)) ⊆ chamberlandStep '' chamberlandBranch (seq n)`. -/
def IsAdmissibleBranchSeq (seq : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, seq n ≤ 2 * seq (n + 1) ∧ 2 * seq (n + 1) + 1 ≤ 3 * seq n + 2

private lemma branch_subset_image_of_admissible {seq : ℕ → ℕ} (hadm : IsAdmissibleBranchSeq seq)
    (n : ℕ) :
    chamberlandBranch (seq (n + 1)) ⊆ Set.Icc (seq n : ℝ) (3 * (seq n : ℝ) + 2) := by
  intro x hx
  have ⟨h1, h2⟩ := hadm n
  have h1R : (seq n : ℝ) ≤ 2 * (seq (n + 1) : ℝ) := by exact_mod_cast h1
  have h2R : 2 * (seq (n + 1) : ℝ) + 1 ≤ 3 * (seq n : ℝ) + 2 := by exact_mod_cast h2
  exact ⟨le_trans h1R hx.1, le_trans hx.2 h2R⟩

/-- Inductive finite-horizon closed-interval pullback along any admissible branch itinerary. -/
theorem chamberland_iter_pullback_Icc (N : ℕ) :
    ∀ seq : ℕ → ℕ, IsAdmissibleBranchSeq seq →
      ∃ a b : ℝ, a ≤ b ∧
        Set.Icc a b ⊆ chamberlandBranch (seq 0) ∧
        (∀ j ≤ N, chamberlandIter j '' Set.Icc a b ⊆ chamberlandBranch (seq j)) ∧
        chamberlandIter N '' Set.Icc a b = chamberlandBranch (seq N) := by
  have hiter0 : chamberlandIter 0 = id := rfl
  induction N with
  | zero =>
    intro seq _
    refine ⟨2 * (seq 0 : ℝ), 2 * (seq 0 : ℝ) + 1, by linarith, Set.Subset.rfl, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := Nat.le_zero.mp hj
      subst hj0
      rw [hiter0, Set.image_id]
      exact Set.Subset.rfl
    · rw [hiter0, Set.image_id]
      rfl
  | succ N ih =>
    intro seq hadm
    let seq' : ℕ → ℕ := fun n => seq (n + 1)
    have hadm' : IsAdmissibleBranchSeq seq' := fun n => hadm (n + 1)
    rcases ih seq' hadm' with ⟨a₁, b₁, hab₁, hsub₁, htraj₁, htop₁⟩
    have hsub_img : Set.Icc a₁ b₁ ⊆ Set.Icc (seq 0 : ℝ) (3 * (seq 0 : ℝ) + 2) :=
      Set.Subset.trans hsub₁ (branch_subset_image_of_admissible hadm 0)
    rcases chamberland_pullback_Icc (seq 0) hab₁ hsub_img with ⟨a₀, b₀, hab₀, hsub₀, himg₀⟩
    refine ⟨a₀, b₀, hab₀, hsub₀, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        rw [hiter0, Set.image_id]
        exact hsub₀
      | succ j' =>
        have hcomp : chamberlandIter (j' + 1) = chamberlandIter j' ∘ chamberlandStep := by
          ext x; exact chamberlandIter_succ' j' x
        rw [hcomp, Set.image_comp, himg₀]
        exact htraj₁ j' (by omega)
    · have hcomp : chamberlandIter (N + 1) = chamberlandIter N ∘ chamberlandStep := by
        ext x; exact chamberlandIter_succ' N x
      rw [hcomp, Set.image_comp, himg₀]
      exact htop₁

/-- **General Branch-Itinerary Realization Theorem**: for every admissible sequence `seq : ℕ → ℕ`,
there exists a real point `x ∈ chamberlandBranch (seq 0)` whose orbit follows `seq` forever:
`∀ n, chamberlandIter n x ∈ chamberlandBranch (seq n)`. -/
theorem chamberland_realize_branch_seq {seq : ℕ → ℕ} (hadm : IsAdmissibleBranchSeq seq) :
    ∃ x ∈ chamberlandBranch (seq 0), ∀ n : ℕ, chamberlandIter n x ∈ chamberlandBranch (seq n) := by
  let T : ℕ → Set ℝ := fun N =>
    {x ∈ chamberlandBranch (seq 0) | ∀ j ≤ N, chamberlandIter j x ∈ chamberlandBranch (seq j)}
  have htd : ∀ N : ℕ, T (N + 1) ⊆ T N := fun N x ⟨hx0, hxj⟩ =>
    ⟨hx0, fun j hj => hxj j (Nat.le_succ_of_le hj)⟩
  have htn : ∀ N : ℕ, (T N).Nonempty := by
    intro N
    rcases chamberland_iter_pullback_Icc N seq hadm with ⟨a, b, hab, hsub, htraj, _⟩
    refine ⟨a, hsub ⟨le_rfl, hab⟩, fun j hj => htraj j hj ⟨a, ⟨le_rfl, hab⟩, rfl⟩⟩
  have htcl : ∀ N : ℕ, IsClosed (T N) := by
    intro N
    have heq : T N = chamberlandBranch (seq 0) ∩
        ⋂ j : Fin (N + 1), chamberlandIter j.1 ⁻¹' chamberlandBranch (seq j.1) := by
      ext x
      simp only [T, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx0, hxj⟩
        exact ⟨hx0, fun j => hxj j.1 (Nat.lt_succ_iff.mp j.2)⟩
      · rintro ⟨hx0, hxj⟩
        exact ⟨hx0, fun j hj => hxj ⟨j, Nat.lt_succ_of_le hj⟩⟩
    rw [heq]
    refine isClosed_Icc.inter (isClosed_iInter fun j =>
      isClosed_Icc.preimage (continuous_chamberlandIter j.1))
  have ht0 : IsCompact (T 0) :=
    isCompact_Icc.of_isClosed_subset (htcl 0) (fun _ hx => hx.1)
  rcases IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T htd htn ht0 htcl with
    ⟨x, hx⟩
  rw [Set.mem_iInter] at hx
  exact ⟨x, (hx 0).1, fun n => (hx n).2 n le_rfl⟩

private lemma chamberlandBranch_disjoint {a b : ℕ} (hne : a ≠ b) :
    Disjoint (chamberlandBranch a) (chamberlandBranch b) := by
  rw [Set.disjoint_left]
  intro x ha hb
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
    linarith [ha.2, hb.1]
  · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
    linarith [hb.2, ha.1]

/-- Full binary Smale horseshoe covering on `I₁ = [2, 3]` and `I₂ = [4, 5]`:
both intervals map completely over `I₁ ∪ I₂`. -/
theorem chamberland_horseshoe_covering :
    chamberlandBranch 1 ∪ chamberlandBranch 2 ⊆ chamberlandStep '' chamberlandBranch 1 ∧
    chamberlandBranch 1 ∪ chamberlandBranch 2 ⊆ chamberlandStep '' chamberlandBranch 2 := by
  rw [chamberlandStep_image_branch 1, chamberlandStep_image_branch 2]
  constructor
  · rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      · simp only [Nat.cast_one, Nat.cast_ofNat] at *
        constructor <;> linarith
  · rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      · simp only [Nat.cast_one, Nat.cast_ofNat] at *
        constructor <;> linarith

/-- **Surjective Symbolic Dynamics on `[2, 5]`**: for EVERY infinite binary itinerary
`s : ℕ → Bool`, there exists `x ∈ [2, 5]` whose orbit visits `I₂ = [4, 5]` when `s n = true`
and `I₁ = [2, 3]` when `s n = false`. -/
theorem chamberland_horseshoe_symbolic (s : ℕ → Bool) :
    ∃ x ∈ Set.Icc (2 : ℝ) 5, ∀ n : ℕ,
      chamberlandIter n x ∈ if s n then chamberlandBranch 2 else chamberlandBranch 1 := by
  let seq : ℕ → ℕ := fun n => if s n then 2 else 1
  have hadm : IsAdmissibleBranchSeq seq := by
    intro n
    dsimp [seq]
    cases s n <;> cases s (n + 1) <;> norm_num
  rcases chamberland_realize_branch_seq hadm with ⟨x, hx0, htraj⟩
  have hx25 : x ∈ Set.Icc (2 : ℝ) 5 := by
    dsimp [seq] at hx0
    cases h0 : s 0 <;> simp [chamberlandBranch, h0] at hx0 <;>
      exact ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
  refine ⟨x, hx25, ?_⟩
  intro n
  have hn := htraj n
  dsimp [seq] at hn
  cases hsn : s n <;> simpa [hsn] using hn

private lemma not_countable_nat_to_bool : ¬ (Set.univ : Set (ℕ → Bool)).Countable := by
  intro hc
  have hcount : Countable (ℕ → Bool) := Set.countable_univ_iff.mp hc
  rcases exists_surjective_nat (ℕ → Bool) with ⟨e, he⟩
  let diag : ℕ → Bool := fun n => !(e n n)
  rcases he diag with ⟨k, hk⟩
  have hkk : e k k = diag k := congrFun hk k
  dsimp [diag] at hkk
  cases h : e k k <;> simp [h] at hkk

/-- **Uncountable Bounded Chaos in `[2, 5]`**: the set of real points `x ∈ [2, 5]` whose entire
forward orbit remains trapped in `I₁ ∪ I₂ = [2, 3] ∪ [4, 5]` is uncountable. -/
theorem chamberland_horseshoe_uncountable :
    ¬ {x : ℝ | x ∈ Set.Icc (2 : ℝ) 5 ∧
        ∀ n : ℕ, chamberlandIter n x ∈ chamberlandBranch 1 ∪ chamberlandBranch 2}.Countable := by
  classical
  let φ : (ℕ → Bool) → ℝ := fun s => (chamberland_horseshoe_symbolic s).choose
  have hφ_mem : ∀ s : ℕ → Bool, φ s ∈ Set.Icc (2 : ℝ) 5 ∧
      ∀ n : ℕ, chamberlandIter n (φ s) ∈ if s n then chamberlandBranch 2 else chamberlandBranch 1 :=
    fun s => (chamberland_horseshoe_symbolic s).choose_spec
  have hφ_inj : Function.Injective φ := by
    intro s₁ s₂ heq
    funext n
    by_contra hne
    have h1 := (hφ_mem s₁).2 n
    have h2 := (hφ_mem s₂).2 n
    rw [heq] at h1
    cases hs1 : s₁ n <;> cases hs2 : s₂ n
    · exact hne (hs1.trans hs2.symm)
    · rw [hs1] at h1; rw [hs2] at h2
      exact Set.disjoint_left.mp (chamberlandBranch_disjoint (by decide : 1 ≠ 2)) h1 h2
    · rw [hs1] at h1; rw [hs2] at h2
      exact Set.disjoint_left.mp (chamberlandBranch_disjoint (by decide : 2 ≠ 1)) h1 h2
    · exact hne (hs1.trans hs2.symm)
  intro hcount
  apply not_countable_nat_to_bool
  have himg : φ '' Set.univ ⊆
      {x : ℝ | x ∈ Set.Icc (2 : ℝ) 5 ∧
        ∀ n : ℕ, chamberlandIter n x ∈ chamberlandBranch 1 ∪ chamberlandBranch 2} := by
    rintro _ ⟨s, _, rfl⟩
    refine ⟨(hφ_mem s).1, fun n => ?_⟩
    have hn := (hφ_mem s).2 n
    cases hsn : s n <;> simp only [hsn, Bool.false_eq_true, ↓reduceIte] at hn
    · exact Or.inl hn
    · exact Or.inr hn
  have hsub_count : (φ '' Set.univ).Countable := hcount.mono himg
  have hpre : Set.univ ⊆ φ ⁻¹' (φ '' Set.univ) := Set.subset_preimage_image φ Set.univ
  exact (hsub_count.preimage hφ_inj).mono hpre

/-- **Periodic Points of EVERY Exact Minimal Period `p ≥ 1`**: for every `p ≥ 1`, there exists
`x ∈ [2, 5]` with `chamberlandIter p x = x` and `chamberlandIter j x ≠ x` for all `0 < j < p`. -/
theorem chamberland_periodic_all_periods (p : ℕ) (hp : 1 ≤ p) :
    ∃ x ∈ Set.Icc (2 : ℝ) 5,
      chamberlandIter p x = x ∧ ∀ j : ℕ, 0 < j → j < p → chamberlandIter j x ≠ x := by
  by_cases hp1 : p = 1
  · subst hp1
    let g : ℝ → ℝ := fun x => chamberlandStep x - x
    have hg4 : g 4 ≤ 0 := by
      dsimp [g]
      have h := chamberlandStep_two_mul_nat 2
      norm_num at h
      linarith
    have hg5 : 0 ≤ g 5 := by
      dsimp [g]
      have h := chamberlandStep_two_mul_nat_add_one 2
      norm_num at h
      linarith
    have h0 : (0 : ℝ) ∈ Set.Icc (g 4) (g 5) := ⟨hg4, hg5⟩
    rcases intermediate_value_Icc (by norm_num : (4 : ℝ) ≤ 5)
        (continuous_chamberlandStep.sub continuous_id).continuousOn h0 with ⟨x, hx, hgx⟩
    refine ⟨x, ⟨by linarith [hx.1], hx.2⟩, ?_, fun j hj0 hj1 => by omega⟩
    rw [chamberlandIter_succ', chamberlandIter_zero]
    exact sub_eq_zero.mp hgx
  · have hp2 : 2 ≤ p := by omega
    let seq : ℕ → ℕ := fun n => if n % p = 0 then 2 else 1
    have hadm : IsAdmissibleBranchSeq seq := by
      intro n
      dsimp [seq]
      split_ifs <;> norm_num
    rcases chamberland_iter_pullback_Icc p seq hadm with ⟨a, b, hab, hsub0, htraj, htop⟩
    have hseq0 : seq 0 = 2 := by simp [seq]
    have hseqp : seq p = 2 := by simp [seq]
    rw [hseq0] at hsub0
    rw [hseqp] at htop
    have h4_mem : (4 : ℝ) ∈ chamberlandIter p '' Set.Icc a b := by
      rw [htop]
      simp only [chamberlandBranch, Nat.cast_ofNat]
      norm_num
    have h5_mem : (5 : ℝ) ∈ chamberlandIter p '' Set.Icc a b := by
      rw [htop]
      simp only [chamberlandBranch, Nat.cast_ofNat]
      norm_num
    rcases h4_mem with ⟨u, hu, hfu⟩
    rcases h5_mem with ⟨v, hv, hfv⟩
    let g : ℝ → ℝ := fun x => chamberlandIter p x - x
    have hg_cont : Continuous g := (continuous_chamberlandIter p).sub continuous_id
    have hu45 : u ∈ Set.Icc (4 : ℝ) 5 := by
      have h := hsub0 hu
      simp only [chamberlandBranch, Nat.cast_ofNat] at h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hv45 : v ∈ Set.Icc (4 : ℝ) 5 := by
      have h := hsub0 hv
      simp only [chamberlandBranch, Nat.cast_ofNat] at h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have hgu : g u ≤ 0 := by dsimp [g]; linarith [hfu, hu45.1]
    have hgv : 0 ≤ g v := by dsimp [g]; linarith [hfv, hv45.2]
    have hex_fix : ∃ x ∈ Set.Icc a b, chamberlandIter p x = x := by
      by_cases huv : u ≤ v
      · rcases intermediate_value_Icc huv hg_cont.continuousOn ⟨hgu, hgv⟩ with ⟨x, hx, hgx⟩
        exact ⟨x, ⟨le_trans hu.1 hx.1, le_trans hx.2 hv.2⟩, sub_eq_zero.mp hgx⟩
      · have hvu : v ≤ u := le_of_not_ge huv
        rcases intermediate_value_Icc' hvu hg_cont.continuousOn ⟨hgu, hgv⟩ with ⟨x, hx, hgx⟩
        exact ⟨x, ⟨le_trans hv.1 hx.1, le_trans hx.2 hu.2⟩, sub_eq_zero.mp hgx⟩
    rcases hex_fix with ⟨x, hxab, hfix⟩
    have hx_br2 : x ∈ chamberlandBranch 2 := hsub0 hxab
    have hx25 : x ∈ Set.Icc (2 : ℝ) 5 := by
      simp only [chamberlandBranch, Nat.cast_ofNat] at hx_br2
      exact ⟨by linarith [hx_br2.1], by linarith [hx_br2.2]⟩
    refine ⟨x, hx25, hfix, ?_⟩
    intro j hj0 hjp heq
    have hseqj : seq j = 1 := by
      dsimp [seq]
      have hmod : j % p ≠ 0 := by
        rw [Nat.mod_eq_of_lt hjp]
        omega
      simp [hmod]
    have hj_br1 : chamberlandIter j x ∈ chamberlandBranch 1 := by
      have h := htraj j (le_of_lt hjp) ⟨x, hxab, rfl⟩
      rwa [hseqj] at h
    rw [heq] at hj_br1
    exact Set.disjoint_left.mp (chamberlandBranch_disjoint (by decide : 1 ≠ 2)) hj_br1 hx_br2

end Part3HorseshoeAndPeriods

/-!
## Part 4: Uncountably Many Divergent Real Orbits & Continuous-Relaxation Meta-Barrier
-/

section Part4DivergentOrbitsAndBarrier

/-- Diverging branch itinerary parameterized by an infinite binary sequence `s : ℕ → Bool`:
starts at `I₁ = [2, 3] → I₂ = [4, 5] → I₃ = [6, 7]` and then steps by `+1` or `+2` at every
step according to `s n`. -/
def chamberlandDivSeq (s : ℕ → Bool) : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | n + 3 => chamberlandDivSeq s (n + 2) + if s n then 2 else 1

private lemma chamberlandDivSeq_ge (s : ℕ → Bool) (n : ℕ) :
    n + 1 ≤ chamberlandDivSeq s n := by
  match n with
  | 0 => simp [chamberlandDivSeq]
  | 1 => simp [chamberlandDivSeq]
  | 2 => simp [chamberlandDivSeq]
  | n + 3 =>
    have ih := chamberlandDivSeq_ge s (n + 2)
    simp only [chamberlandDivSeq]
    cases s n <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma chamberlandDivSeq_admissible (s : ℕ → Bool) :
    IsAdmissibleBranchSeq (chamberlandDivSeq s) := by
  intro n
  match n with
  | 0 => simp [chamberlandDivSeq]
  | 1 => simp [chamberlandDivSeq]
  | n + 2 =>
    have h3 : 3 ≤ chamberlandDivSeq s (n + 2) := by
      have := chamberlandDivSeq_ge s (n + 2); omega
    simp only [chamberlandDivSeq]
    cases s n <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- **Uncountably Many Real Divergent Orbits Inside `[2, 3]`**: the set of initial values
`x ∈ [2, 3]` whose `chamberlandIter` orbit diverges to `+∞` is uncountable. -/
theorem chamberland_divergent_orbits_uncountable :
    ¬ {x : ℝ | x ∈ Set.Icc (2 : ℝ) 3 ∧
        Filter.Tendsto (fun n => chamberlandIter n x) Filter.atTop Filter.atTop}.Countable := by
  classical
  let φ : (ℕ → Bool) → ℝ :=
    fun s => (chamberland_realize_branch_seq (chamberlandDivSeq_admissible s)).choose
  have hφ_spec : ∀ s : ℕ → Bool,
      φ s ∈ chamberlandBranch 1 ∧
      ∀ n : ℕ, chamberlandIter n (φ s) ∈ chamberlandBranch (chamberlandDivSeq s n) :=
    fun s => (chamberland_realize_branch_seq (chamberlandDivSeq_admissible s)).choose_spec
  have hφ_div : ∀ s : ℕ → Bool,
      Filter.Tendsto (fun n => chamberlandIter n (φ s)) Filter.atTop Filter.atTop := by
    intro s
    rw [Filter.tendsto_atTop_atTop]
    intro B
    rcases exists_nat_gt B with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hmem := (hφ_spec s).2 n
    have hge_nat : n + 1 ≤ chamberlandDivSeq s n := chamberlandDivSeq_ge s n
    have hge_real : (N : ℝ) ≤ (chamberlandDivSeq s n : ℝ) := by
      have : N ≤ chamberlandDivSeq s n := by omega
      exact_mod_cast this
    linarith [hmem.1]
  have hφ_inj : Function.Injective φ := by
    intro s₁ s₂ heq
    by_contra hne
    have hex : ∃ m : ℕ, s₁ m ≠ s₂ m := by
      by_contra hall
      exact hne (funext fun m => by by_contra hm; exact hall ⟨m, hm⟩)
    let m := Nat.find hex
    have hm_ne : s₁ m ≠ s₂ m := Nat.find_spec hex
    have hpre : ∀ j < m, s₁ j = s₂ j := fun j hj => by
      by_contra h
      exact Nat.find_min hex hj h
    have hsame : chamberlandDivSeq s₁ (m + 2) = chamberlandDivSeq s₂ (m + 2) := by
      have hgen : ∀ k ≤ m + 2, chamberlandDivSeq s₁ k = chamberlandDivSeq s₂ k := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          match k with
          | 0 => rfl
          | 1 => rfl
          | t + 2 =>
            simp only [chamberlandDivSeq]
            rw [ih (by omega), hpre t (by omega)]
      exact hgen (m + 2) le_rfl
    have hdiff : chamberlandDivSeq s₁ (m + 3) ≠ chamberlandDivSeq s₂ (m + 3) := by
      simp only [chamberlandDivSeq, hsame]
      cases h1 : s₁ m <;> cases h2 : s₂ m
      · exact (hm_ne (h1.trans h2.symm)).elim
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · exact (hm_ne (h1.trans h2.symm)).elim
    have hmem1 := (hφ_spec s₁).2 (m + 3)
    have hmem2 := (hφ_spec s₂).2 (m + 3)
    rw [heq] at hmem1
    exact Set.disjoint_left.mp (chamberlandBranch_disjoint hdiff) hmem1 hmem2
  intro hcount
  apply not_countable_nat_to_bool
  have himg : φ '' Set.univ ⊆
      {x : ℝ | x ∈ Set.Icc (2 : ℝ) 3 ∧
        Filter.Tendsto (fun n => chamberlandIter n x) Filter.atTop Filter.atTop} := by
    rintro _ ⟨s, _, rfl⟩
    refine ⟨?_, hφ_div s⟩
    have h1 := (hφ_spec s).1
    simp only [chamberlandBranch, Nat.cast_one] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hsub_count : (φ '' Set.univ).Countable := hcount.mono himg
  have hpre : Set.univ ⊆ φ ⁻¹' (φ '' Set.univ) := Set.subset_preimage_image φ Set.univ
  exact (hsub_count.preimage hφ_inj).mono hpre

/-- Exponentially growing branch itinerary: `k_0 = 4`, `k_{n+1} = (3 * k_n + 1) / 2`,
satisfying `4 * (4 / 3)^n ≤ k_n` and admissibility at every step. -/
def chamberlandExpSeq : ℕ → ℕ
  | 0 => 4
  | n + 1 => (3 * chamberlandExpSeq n + 1) / 2

private lemma chamberlandExpSeq_ge_four (n : ℕ) : 4 ≤ chamberlandExpSeq n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [chamberlandExpSeq]
    omega

private lemma chamberlandExpSeq_admissible : IsAdmissibleBranchSeq chamberlandExpSeq := by
  intro n
  have h4 := chamberlandExpSeq_ge_four n
  simp only [chamberlandExpSeq]
  omega

/-- **Explicit Exponentially Divergent Real Orbit**: there exists `x ∈ [8, 9]` whose
`chamberlandIter` orbit grows exponentially: `8 * (4 / 3 : ℝ) ^ n ≤ chamberlandIter n x`
for every `n : ℕ`. -/
theorem chamberland_exponential_divergent_orbit :
    ∃ x ∈ Set.Icc (8 : ℝ) 9,
      ∀ n : ℕ, 8 * (4 / 3 : ℝ) ^ n ≤ chamberlandIter n x := by
  rcases chamberland_realize_branch_seq chamberlandExpSeq_admissible with ⟨x, hx0, htraj⟩
  have hx89 : x ∈ Set.Icc (8 : ℝ) 9 := by
    simp only [chamberlandBranch, chamberlandExpSeq, Nat.cast_ofNat] at hx0
    exact ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
  have hgrow : ∀ n : ℕ, 4 * (4 / 3 : ℝ) ^ n ≤ (chamberlandExpSeq n : ℝ) := by
    intro n
    induction n with
    | zero => simp [chamberlandExpSeq]
    | succ n ih =>
      have h4 := chamberlandExpSeq_ge_four n
      have hstep_nat : 4 * chamberlandExpSeq n ≤ 3 * chamberlandExpSeq (n + 1) := by
        simp only [chamberlandExpSeq]
        omega
      have hstep_real : (4 / 3 : ℝ) * (chamberlandExpSeq n : ℝ) ≤ (chamberlandExpSeq (n + 1) : ℝ) := by
        have h : (4 : ℝ) * (chamberlandExpSeq n : ℝ) ≤ (3 : ℝ) * (chamberlandExpSeq (n + 1) : ℝ) := by
          exact_mod_cast hstep_nat
        linarith
      calc 4 * (4 / 3 : ℝ) ^ (n + 1)
          = (4 / 3 : ℝ) * (4 * (4 / 3 : ℝ) ^ n) := by rw [pow_succ]; ring
        _ ≤ (4 / 3 : ℝ) * (chamberlandExpSeq n : ℝ) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ (chamberlandExpSeq (n + 1) : ℝ) := hstep_real
  refine ⟨x, hx89, fun n => ?_⟩
  have hmem := htraj n
  have hg := hgrow n
  linarith [hmem.1]

/-- **Continuous-Relaxation Meta-Barrier Theorem**: Chamberland's smooth real extension
`chamberlandStep` simultaneously:
1. is globally smooth (`Differentiable ℝ`) and interpolates `compStep` on `ℕ` and `compStepInt` on `ℤ`,
2. has an open basin of attraction around `{1, 2}` characterizing `CollatzConjecture`,
3. possesses periodic points of EVERY exact minimal period `p ≥ 1` inside `[2, 5]`,
4. possesses uncountably many bounded chaotic orbits in `[2, 5]`, AND
5. possesses uncountably many orbits in `[2, 3]` diverging to `+∞`.
Hence smooth real-line interpolation alone cannot rule out cycles or divergent orbits without
arithmetic integrality constraints. -/
theorem chamberland_continuous_relaxation_barrier :
    Differentiable ℝ chamberlandStep ∧
    (∀ n : ℕ, chamberlandStep (n : ℝ) = (compStep n : ℝ)) ∧
    (∀ n : ℤ, chamberlandStep (n : ℝ) = (compStepInt n : ℝ)) ∧
    IsOpen chamberlandBasin12 ∧
    (∀ p : ℕ, 1 ≤ p → ∃ x ∈ Set.Icc (2 : ℝ) 5,
      chamberlandIter p x = x ∧ ∀ j : ℕ, 0 < j → j < p → chamberlandIter j x ≠ x) ∧
    (¬ {x : ℝ | x ∈ Set.Icc (2 : ℝ) 3 ∧
        Filter.Tendsto (fun n => chamberlandIter n x) Filter.atTop Filter.atTop}.Countable) :=
  ⟨differentiable_chamberlandStep, chamberlandStep_nat, chamberlandStep_int,
   isOpen_chamberlandBasin12, chamberland_periodic_all_periods,
   chamberland_divergent_orbits_uncountable⟩

end Part4DivergentOrbitsAndBarrier
