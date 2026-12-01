module

public import Collatz.TaoFourier
public import Collatz.SyracusePrimeModulusSpectralGapAndSingularity

/-!
# Exponential Gliders in Real `ℤ[√+5] mod 2` & Imaginary `ℤ[√-13] mod 3`,
# Discrete Multifractal `Z(q)` / Legendre `τ(q)` Spectrum, & Backward Syracuse `KL > 0`

This standalone module formalizes three interconnected unconditional theorems from Reports
`DJ`, `DP`, and `DQ` (`[DJ3]`, `[DP2]`, `[DQ2]`, `[DQ3]`), using strictly standard Lean
foundations (`{propext, Classical.choice, Quot.sound}`), pure finite sums and integer/real
arithmetic (zero measure-theory imports, zero analytic integrals, zero compiler options, zero
unverified extensions), and default compiler heartbeats:

1. **Part 1 — Exact Exponential Gliders in Real `ℤ[√+5] mod 2` & Imaginary `ℤ[√-13] mod 3` (`[DQ3]`)**:
   - Exact ring arithmetic on `ZSqrt5` (`normSqrt5 (a, b) = a^2 - 5 b^2`, multiplicative),
     minimal-norm coset map `T_Sqrt5`, closed-form two-step law
     `T_Sqrt5^[2] (-7, b) = (-7, b + b.fdiv 4 + 1)` for ALL `b : ℤ`, complete classification
     of the four integer fixed points `b ∈ {-4, -3, -2, -1}`, and exponential `(√5 / 2)^k`
     unbounded divergence for ALL `b ≥ 0` (`→ +∞`) and ALL `b ≤ -5` (`→ -∞`).
   - Exact ring arithmetic on `ZSqrt13` (`normZ13 (a, b) = a^2 + 13 b^2`, multiplicative),
     minimal-norm balanced ternary map `T_Z13`, exact odd antisymmetry `T_Z13 (-z) = -T_Z13 z`,
     exact two-step recurrence `T_Z13^[2] (a, 1) = (-((13 * ((a + 1).fdiv 3) + 1).fdiv 3), -1)`,
     and exponential `(√13 / 3)^k` unbounded norm divergence for ALL `a ≥ 5`.
2. **Part 2 — Discrete Multifractal `Z(q)` Hölder–Convexity, Legendre Identity, & Moment Separation (`[DP2]`, `[DQ2]`)**:
   - Exact discrete partition function `multifractalZ w q` over nonzero weights (`0 < w i`),
     Cauchy–Schwarz midpoint convexity `Z((p + r) / 2)^2 ≤ Z p * Z r`, strict ordering
     `D_∞ ≤ D_2 ≤ D_1 ≤ 1`, and exact Legendre identity `τ(q) = q * α(q) - f(α(q))`.
   - Strict separation criterion `D_∞ < D_2 < D_1 < 1` verified cleanly on `|Δ_m^{Syr}|`
     (and `(Δ_m^{Syr})^2`) at `a = 3, m = 2, 3`.
3. **Part 3 — Forward-vs-Backward Syracuse `KL > 0` Separation (`∀ m ≥ 2`, `[DJ3]`) & Ternary Intermodulation (`[DQ2]`)**:
   - Pure finite-sum KL divergence `klDiv p q`, Gibbs' inequality `0 ≤ klDiv p q` and exact
     zero characterization `klDiv p q = 0 ↔ p = q` for positive probability distributions.
   - Strict positivity `0 < aSyrDensity 3 m x` on ALL units `(x.val % 3 ≠ 0)` and exact vanishing
     on `3 ∣ x.val` (`m ≥ 1`), proving uniform backward equilibrium `unifUnits m` strictly
     diverges from forward `hSyrUnits m` (`0 < klDiv (unifUnits m) (hSyrUnits m)`) for ALL `m ≥ 2`
     via the `(3/2)^m` bottleneck growth at `x_* = -1`.
   - Exact `3`-adic shift identity collapsing `±(b * 3^{m-1} + s * 2^j)` ternary intermodulation
     frequencies onto binary rays `s * 2^j` via `projThree (m - 1)` and `syrCharFun_three_mul`.
4. **Part 4 — Master Capstone**: `real_quadratic_gliders_multifractal_tau_and_kl_master`.
-/

@[expose] public section

namespace RealQuadraticGlidersMultifractalTauAndBackwardSyracuseKL

open SyracusePrimeModulusSpectralGapAndSingularity

/-!
===============================================================================
PART 1: EXPONENTIAL GLIDERS IN REAL `ℤ[√+5] mod 2` & IMAGINARY `ℤ[√-13] mod 3`
===============================================================================
-/

section QuadraticGliders

/-- Exact norm on `ℤ[√+5]`: `N(a + b √5) = a^2 - 5 b^2`. -/
def normSqrt5 (z : ℤ × ℤ) : ℤ :=
  z.1 ^ 2 - 5 * z.2 ^ 2

/-- Multiplication in `ℤ[√+5]`: `(a + b √5)(c + d √5) = (ac + 5bd) + (ad + bc)√5`. -/
def mulSqrt5 (z w : ℤ × ℤ) : ℤ × ℤ :=
  (z.1 * w.1 + 5 * z.2 * w.2, z.1 * w.2 + z.2 * w.1)

theorem normSqrt5_mul (z w : ℤ × ℤ) :
    normSqrt5 (mulSqrt5 z w) = normSqrt5 z * normSqrt5 w := by
  unfold normSqrt5 mulSqrt5
  dsimp only
  ring

/-- Minimal-norm coset representatives modulo `2` in `ℤ[√+5]` (`[DQ3]`):
`{(0,0), (-1,0), (-2,-1), (-1,-1)}`. -/
def repsSqrt5 (a b : ℤ) : ℤ × ℤ :=
  match a % 2, b % 2 with
  | 0, 0 => (0, 0)
  | 1, 0 => (-1, 0)
  | 0, 1 => (-2, -1)
  | _, _ => (-1, -1)

/-- Exact `[DQ3]` map `T_Sqrt5` on `ℤ[√+5]` modulo `2` (`u = √5`, `p = 2`). -/
def T_Sqrt5 (z : ℤ × ℤ) : ℤ × ℤ :=
  let a := z.1
  let b := z.2
  if a % 2 = 0 ∧ b % 2 = 0 then (a.fdiv 2, b.fdiv 2)
  else
    let na := 5 * b
    let nb := a
    let s := repsSqrt5 na nb
    ((na - s.1).fdiv 2, (nb - s.2).fdiv 2)

private lemma t_sqrt5_of_a_odd {a b : ℤ} (ha : a % 2 ≠ 0) :
    T_Sqrt5 (a, b) = ((5 * b - (repsSqrt5 (5 * b) a).1) / 2, (a - (repsSqrt5 (5 * b) a).2) / 2) := by
  unfold T_Sqrt5
  have hcond : ¬ (a % 2 = 0 ∧ b % 2 = 0) := fun h => ha h.1
  simp only [hcond, ↓reduceIte, Int.fdiv_eq_ediv, show (0 : ℤ) ≤ 2 by decide, true_or, sub_zero]

private lemma t_sqrt5_of_b_odd {a b : ℤ} (hb : b % 2 ≠ 0) :
    T_Sqrt5 (a, b) = ((5 * b - (repsSqrt5 (5 * b) a).1) / 2, (a - (repsSqrt5 (5 * b) a).2) / 2) := by
  unfold T_Sqrt5
  have hcond : ¬ (a % 2 = 0 ∧ b % 2 = 0) := fun h => hb h.2
  simp only [hcond, ↓reduceIte, Int.fdiv_eq_ediv, show (0 : ℤ) ≤ 2 by decide, true_or, sub_zero]

/-- **Exact Two-Step Invariant Glider Formula in `ℤ[√+5] mod 2` (`[DQ3]`)**:
For EVERY integer `b : ℤ`, `T_Sqrt5^[2] (-7, b) = (-7, b + b.fdiv 4 + 1)`. -/
theorem t_sqrt5_two_step_formula (b : ℤ) :
    T_Sqrt5^[2] (-7, b) = (-7, b + b.fdiv 4 + 1) := by
  change T_Sqrt5 (T_Sqrt5 (-7, b)) = (-7, b + b.fdiv 4 + 1)
  have hf4 : b.fdiv 4 = b / 4 := by simp [Int.fdiv_eq_ediv]
  rw [hf4]
  set q := b / 4
  rcases (show b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 by omega) with
    hb | hb | hb | hb
  · have hbq : b = 4 * q := by omega
    have hs1 : T_Sqrt5 (-7, 4 * q) = (10 * q + 1, -3) := by
      rw [t_sqrt5_of_a_odd (by decide)]
      have hr1 : repsSqrt5 (5 * (4 * q)) (-7) = (-2, -1) := by
        unfold repsSqrt5
        rw [show (5 * (4 * q)) % 2 = 0 by omega, show (-7 : ℤ) % 2 = 1 by decide]
        rfl
      rw [hr1]
      ext <;> dsimp only <;> omega
    rw [hbq, hs1, t_sqrt5_of_b_odd (by decide)]
    have hr2 : repsSqrt5 (5 * (-3)) (10 * q + 1) = (-1, -1) := by
      unfold repsSqrt5
      rw [show (5 * (-3 : ℤ)) % 2 = 1 by decide, show (10 * q + 1) % 2 = 1 by omega]
      rfl
    rw [hr2]
    ext <;> dsimp only <;> omega
  · have hbq : b = 4 * q + 1 := by omega
    have hs1 : T_Sqrt5 (-7, 4 * q + 1) = (10 * q + 3, -3) := by
      rw [t_sqrt5_of_a_odd (by decide)]
      have hr1 : repsSqrt5 (5 * (4 * q + 1)) (-7) = (-1, -1) := by
        unfold repsSqrt5
        rw [show (5 * (4 * q + 1)) % 2 = 1 by omega, show (-7 : ℤ) % 2 = 1 by decide]
        rfl
      rw [hr1]
      ext <;> dsimp only <;> omega
    rw [hbq, hs1, t_sqrt5_of_b_odd (by decide)]
    have hr2 : repsSqrt5 (5 * (-3)) (10 * q + 3) = (-1, -1) := by
      unfold repsSqrt5
      rw [show (5 * (-3 : ℤ)) % 2 = 1 by decide, show (10 * q + 3) % 2 = 1 by omega]
      rfl
    rw [hr2]
    ext <;> dsimp only <;> omega
  · have hbq : b = 4 * q + 2 := by omega
    have hs1 : T_Sqrt5 (-7, 4 * q + 2) = (10 * q + 6, -3) := by
      rw [t_sqrt5_of_a_odd (by decide)]
      have hr1 : repsSqrt5 (5 * (4 * q + 2)) (-7) = (-2, -1) := by
        unfold repsSqrt5
        rw [show (5 * (4 * q + 2)) % 2 = 0 by omega, show (-7 : ℤ) % 2 = 1 by decide]
        rfl
      rw [hr1]
      ext <;> dsimp only <;> omega
    rw [hbq, hs1, t_sqrt5_of_b_odd (by decide)]
    have hr2 : repsSqrt5 (5 * (-3)) (10 * q + 6) = (-1, 0) := by
      unfold repsSqrt5
      rw [show (5 * (-3 : ℤ)) % 2 = 1 by decide, show (10 * q + 6) % 2 = 0 by omega]
      rfl
    rw [hr2]
    ext <;> dsimp only <;> omega
  · have hbq : b = 4 * q + 3 := by omega
    have hs1 : T_Sqrt5 (-7, 4 * q + 3) = (10 * q + 8, -3) := by
      rw [t_sqrt5_of_a_odd (by decide)]
      have hr1 : repsSqrt5 (5 * (4 * q + 3)) (-7) = (-1, -1) := by
        unfold repsSqrt5
        rw [show (5 * (4 * q + 3)) % 2 = 1 by omega, show (-7 : ℤ) % 2 = 1 by decide]
        rfl
      rw [hr1]
      ext <;> dsimp only <;> omega
    rw [hbq, hs1, t_sqrt5_of_b_odd (by decide)]
    have hr2 : repsSqrt5 (5 * (-3)) (10 * q + 8) = (-1, 0) := by
      unfold repsSqrt5
      rw [show (5 * (-3 : ℤ)) % 2 = 1 by decide, show (10 * q + 8) % 2 = 0 by omega]
      rfl
    rw [hr2]
    ext <;> dsimp only <;> omega

/-- Complete classification of integer fixed points along the `a = -7` glider spine in
`ℤ[√+5] mod 2`: `T_Sqrt5^[2] (-7, b) = (-7, b)` iff `b ∈ {-4, -3, -2, -1}`. -/
theorem t_sqrt5_spine_fixed_iff (b : ℤ) :
    T_Sqrt5^[2] (-7, b) = (-7, b) ↔ b = -4 ∨ b = -3 ∨ b = -2 ∨ b = -1 := by
  rw [t_sqrt5_two_step_formula b]
  have hf4 : b.fdiv 4 = b / 4 := by simp [Int.fdiv_eq_ediv]
  rw [hf4]
  constructor
  · intro h
    have hb := congrArg Prod.snd h
    dsimp only at hb
    omega
  · intro h
    rcases h with rfl | rfl | rfl | rfl <;> norm_num

/-- Closed-form two-step second coordinate `b ↦ b + b.fdiv 4 + 1` along `(-7, b)`. -/
def sqrt5SpineStep (b : ℤ) : ℤ :=
  b + b.fdiv 4 + 1

theorem t_sqrt5_spine_iter (k : ℕ) (b : ℤ) :
    T_Sqrt5^[2 * k] (-7, b) = (-7, sqrt5SpineStep^[k] b) := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, Function.iterate_add_apply,
      t_sqrt5_two_step_formula b]
    change T_Sqrt5^[2 * k] (-7, sqrt5SpineStep b) = (-7, sqrt5SpineStep^[k] (sqrt5SpineStep b))
    exact ih (sqrt5SpineStep b)

private lemma sqrt5SpineStep_pos_growth {b : ℤ} (hb : 0 ≤ b) :
    b + 1 ≤ sqrt5SpineStep b ∧ 5 * b + 1 ≤ 4 * sqrt5SpineStep b := by
  unfold sqrt5SpineStep
  have hf4 : b.fdiv 4 = b / 4 := by simp [Int.fdiv_eq_ediv]
  rw [hf4]
  omega

private lemma sqrt5SpineStep_neg_growth {b : ℤ} (hb : b ≤ -5) :
    sqrt5SpineStep b ≤ b - 1 ∧ 5 * (-b - 4) ≤ 4 * (-sqrt5SpineStep b - 4) := by
  unfold sqrt5SpineStep
  have hf4 : b.fdiv 4 = b / 4 := by simp [Int.fdiv_eq_ediv]
  rw [hf4]
  omega

private lemma sqrt5SpineStep_iter_ge {b : ℤ} (hb : 0 ≤ b) (k : ℕ) :
    (k : ℤ) + b ≤ sqrt5SpineStep^[k] b ∧
      (5 : ℤ) ^ k * (b + 1) ≤ (4 : ℤ) ^ k * (sqrt5SpineStep^[k] b + 1) := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    have h1 := sqrt5SpineStep_pos_growth hb
    have ih' := ih (by omega : 0 ≤ sqrt5SpineStep b)
    rw [Function.iterate_succ_apply]
    constructor
    · omega
    · calc
        (5 : ℤ) ^ (k + 1) * (b + 1)
            = (5 : ℤ) ^ k * (5 * b + 5) := by rw [pow_succ]; ring
        _ ≤ (5 : ℤ) ^ k * (4 * (sqrt5SpineStep b + 1)) := by
              refine mul_le_mul_of_nonneg_left (by omega) (pow_nonneg (by decide) k)
        _ = 4 * ((5 : ℤ) ^ k * (sqrt5SpineStep b + 1)) := by ring
        _ ≤ 4 * ((4 : ℤ) ^ k * (sqrt5SpineStep^[k] (sqrt5SpineStep b) + 1)) := by
              refine mul_le_mul_of_nonneg_left ih'.2 (by decide)
        _ = (4 : ℤ) ^ (k + 1) * (sqrt5SpineStep^[k] (sqrt5SpineStep b) + 1) := by
              rw [pow_succ]; ring

private lemma sqrt5SpineStep_iter_le {b : ℤ} (hb : b ≤ -5) (k : ℕ) :
    sqrt5SpineStep^[k] b ≤ b - (k : ℤ) ∧
      (5 : ℤ) ^ k * (-b - 4) ≤ (4 : ℤ) ^ k * (-sqrt5SpineStep^[k] b - 4) := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    have h1 := sqrt5SpineStep_neg_growth hb
    have ih' := ih (by omega : sqrt5SpineStep b ≤ -5)
    rw [Function.iterate_succ_apply]
    constructor
    · omega
    · calc
        (5 : ℤ) ^ (k + 1) * (-b - 4)
            = (5 : ℤ) ^ k * (5 * (-b - 4)) := by rw [pow_succ]; ring
        _ ≤ (5 : ℤ) ^ k * (4 * (-sqrt5SpineStep b - 4)) := by
              refine mul_le_mul_of_nonneg_left h1.2 (pow_nonneg (by decide) k)
        _ = 4 * ((5 : ℤ) ^ k * (-sqrt5SpineStep b - 4)) := by ring
        _ ≤ 4 * ((4 : ℤ) ^ k * (-sqrt5SpineStep^[k] (sqrt5SpineStep b) - 4)) := by
              refine mul_le_mul_of_nonneg_left ih'.2 (by decide)
        _ = (4 : ℤ) ^ (k + 1) * (-sqrt5SpineStep^[k] (sqrt5SpineStep b) - 4) := by
              rw [pow_succ]; ring

/-- **Unbounded Exponential `(√5/2)^k` Glider Divergence in `ℤ[√+5] mod 2` (`[DQ3]`)**:
For EVERY `b ≥ 0` and EVERY `b ≤ -5`, the orbit `T_Sqrt5^[2*k] (-7, b)` stays on `a = -7`
while growing exponentially at rate `(5/4)^k` (`∀ M, ∃ k, M < |b_k|` and `normSqrt5` unbounded). -/
theorem t_sqrt5_glider_unbounded {b : ℤ} (hb : 0 ≤ b ∨ b ≤ -5) :
    (∀ k : ℕ,
      4 ^ k * (|((T_Sqrt5^[2 * k] (-7, b)).2)| + 5) ≥
        5 ^ k * (if 0 ≤ b then b + 1 else -b - 4)) ∧
      (∀ M : ℤ, ∃ k : ℕ, M < |((T_Sqrt5^[2 * k] (-7, b)).2)| ∧
        M < |normSqrt5 (T_Sqrt5^[2 * k] (-7, b))|) := by
  rcases hb with hpos | hneg
  · have hpos' : 0 ≤ b := hpos
    constructor
    · intro k
      rw [t_sqrt5_spine_iter k b]
      dsimp only
      simp only [hpos', ↓reduceIte]
      have hite := sqrt5SpineStep_iter_ge hpos' k
      have hnn : 0 ≤ sqrt5SpineStep^[k] b := by omega
      rw [abs_of_nonneg hnn]
      have h4pos : (0 : ℤ) ≤ 4 ^ k := pow_nonneg (by decide) k
      nlinarith [hite.2]
    · intro M
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (4 ^ 2 + M.natAbs) < k := ⟨4 ^ 2 + M.natAbs + 1, by omega⟩
      refine ⟨k, ?_, ?_⟩
      · rw [t_sqrt5_spine_iter k b]
        dsimp only
        have hite := (sqrt5SpineStep_iter_ge hpos' k).1
        have hnn : 0 ≤ sqrt5SpineStep^[k] b := by omega
        rw [abs_of_nonneg hnn]
        omega
      · rw [t_sqrt5_spine_iter k b]
        unfold normSqrt5
        dsimp only
        have hite := (sqrt5SpineStep_iter_ge hpos' k).1
        have hM : M ≤ (M.natAbs : ℤ) := Int.le_natAbs
        have hbk : (k : ℤ) ≤ sqrt5SpineStep^[k] b := by omega
        have hsq : (49 : ℤ) < 5 * (sqrt5SpineStep^[k] b) ^ 2 - M := by
          have hk10 : (M.natAbs : ℤ) + 16 < (k : ℤ) := by omega
          have hbk16 : (16 : ℤ) ≤ sqrt5SpineStep^[k] b := by omega
          nlinarith [hM, hbk, hk10, hbk16]
        have hneg_norm : (-7 : ℤ) ^ 2 - 5 * (sqrt5SpineStep^[k] b) ^ 2 ≤ 0 := by
          have hbk16 : (16 : ℤ) ≤ sqrt5SpineStep^[k] b := by omega
          nlinarith
        rw [abs_of_nonpos hneg_norm]
        linarith
  · have hn0 : ¬ (0 ≤ b) := by omega
    constructor
    · intro k
      rw [t_sqrt5_spine_iter k b]
      dsimp only
      simp only [hn0, ↓reduceIte]
      have hite := sqrt5SpineStep_iter_le hneg k
      have hneg_k : sqrt5SpineStep^[k] b ≤ 0 := by omega
      rw [abs_of_nonpos hneg_k]
      have h4pos : (0 : ℤ) ≤ 4 ^ k := pow_nonneg (by decide) k
      nlinarith [hite.2]
    · intro M
      refine ⟨M.natAbs + 17, ?_, ?_⟩
      · rw [t_sqrt5_spine_iter _ b]
        dsimp only
        have hite := (sqrt5SpineStep_iter_le hneg (M.natAbs + 17)).1
        have hneg_k : sqrt5SpineStep^[M.natAbs + 17] b ≤ 0 := by omega
        rw [abs_of_nonpos hneg_k]
        omega
      · rw [t_sqrt5_spine_iter _ b]
        unfold normSqrt5
        dsimp only
        have hite := (sqrt5SpineStep_iter_le hneg (M.natAbs + 17)).1
        have hM : M ≤ (M.natAbs : ℤ) := Int.le_natAbs
        have hbk : sqrt5SpineStep^[M.natAbs + 17] b ≤ -(M.natAbs + 17 : ℤ) - 5 := by omega
        have hneg_norm : (-7 : ℤ) ^ 2 - 5 * (sqrt5SpineStep^[M.natAbs + 17] b) ^ 2 ≤ 0 := by
          nlinarith
        rw [abs_of_nonpos hneg_norm]
        nlinarith [hM]

/-! ### Exact Exponential Glider in Imaginary `ℤ[√-13] mod 3` (`[DQ3]`) -/

/-- Exact norm on `ℤ[√-13]`: `N(a + b √-13) = a^2 + 13 b^2`. -/
def normZ13 (z : ℤ × ℤ) : ℤ :=
  z.1 ^ 2 + 13 * z.2 ^ 2

/-- Multiplication in `ℤ[√-13]`: `(a + b √-13)(c + d √-13) = (ac - 13bd) + (ad + bc)√-13`. -/
def mulZ13 (z w : ℤ × ℤ) : ℤ × ℤ :=
  (z.1 * w.1 - 13 * z.2 * w.2, z.1 * w.2 + z.2 * w.1)

theorem normZ13_mul (z w : ℤ × ℤ) :
    normZ13 (mulZ13 z w) = normZ13 z * normZ13 w := by
  unfold normZ13 mulZ13
  dsimp only
  ring

/-- Balanced ternary representative `{-1, 0, +1}` of `x mod 3`. -/
def rep3 (x : ℤ) : ℤ :=
  if x % 3 = 0 then 0 else if x % 3 = 1 then 1 else -1

private lemma rep3_neg (x : ℤ) : rep3 (-x) = -rep3 x := by
  unfold rep3
  omega

private lemma sub_rep3_div3 (x : ℤ) : (x - rep3 x) / 3 = (x + 1) / 3 := by
  unfold rep3
  omega

/-- Exact `[DQ3]` map `T_Z13` on `ℤ[√-13]` modulo `3` (`u = √-13`, `p = 3`). -/
def T_Z13 (z : ℤ × ℤ) : ℤ × ℤ :=
  let a := z.1
  let b := z.2
  if a % 3 = 0 ∧ b % 3 = 0 then (a.fdiv 3, b.fdiv 3)
  else
    let na := -13 * b
    let nb := a
    ((na - rep3 na).fdiv 3, (nb - rep3 nb).fdiv 3)

/-- Exact odd antisymmetry `T_Z13 (-z) = -T_Z13 z` identically for ALL `z : ℤ × ℤ` (`[DQ3]`). -/
theorem t_z13_neg (z : ℤ × ℤ) :
    T_Z13 (-z.1, -z.2) = (-(T_Z13 z).1, -(T_Z13 z).2) := by
  unfold T_Z13
  dsimp only
  simp only [Int.fdiv_eq_ediv, show (0 : ℤ) ≤ 3 by decide, true_or, ↓reduceIte, sub_zero]
  by_cases h0 : z.1 % 3 = 0 ∧ z.2 % 3 = 0
  · have hn0 : (-z.1) % 3 = 0 ∧ (-z.2) % 3 = 0 := by omega
    simp only [h0, hn0, and_self, ↓reduceIte]
    ext <;> dsimp only <;> omega
  · have hn0 : ¬ ((-z.1) % 3 = 0 ∧ (-z.2) % 3 = 0) := by omega
    simp only [h0, hn0, ↓reduceIte]
    have hna : (-13 : ℤ) * (-z.2) = -((-13) * z.2) := by ring
    rw [hna, rep3_neg, rep3_neg]
    have hm1 : (-13 * z.2 - rep3 (-13 * z.2)) % 3 = 0 := by unfold rep3; omega
    have hm2 : (z.1 - rep3 z.1) % 3 = 0 := by unfold rep3; omega
    ext <;> dsimp only <;> omega

/-- Exact two-step second-to-first coordinate update along `(a, 1)` in `ℤ[√-13] mod 3`. -/
def z13Step (a : ℤ) : ℤ :=
  (13 * ((a + 1).fdiv 3) + 1).fdiv 3

/-- **Exact Two-Step Invariant Glider Formula in `ℤ[√-13] mod 3` (`[DQ3]`)**:
For EVERY `a : ℤ`, `T_Z13^[2] (a, 1) = (-z13Step a, -1)` and
`T_Z13^[4] (a, 1) = (z13Step (z13Step a), 1)`. -/
theorem t_z13_two_step_formula (a : ℤ) :
    T_Z13^[2] (a, 1) = (-z13Step a, -1) ∧
      T_Z13^[4] (a, 1) = (z13Step (z13Step a), 1) := by
  have hf3 : ∀ x : ℤ, x.fdiv 3 = x / 3 := fun x => by simp [Int.fdiv_eq_ediv]
  have hstep1 : ∀ x : ℤ, T_Z13 (x, 1) = (-4, (x + 1) / 3) := by
    intro x
    unfold T_Z13
    have hne : ¬ (x % 3 = 0 ∧ (1 : ℤ) % 3 = 0) := by omega
    simp only [hne, ↓reduceIte, hf3]
    have h13 : ((-13 : ℤ) * 1 - rep3 (-13 * 1)) / 3 = -4 := by
      unfold rep3; decide
    rw [h13, sub_rep3_div3]
  have hstep2 : ∀ b1 : ℤ, T_Z13 (-4, b1) = (-((13 * b1 + 1) / 3), -1) := by
    intro b1
    unfold T_Z13
    have hne : ¬ ((-4 : ℤ) % 3 = 0 ∧ b1 % 3 = 0) := by omega
    simp only [hne, ↓reduceIte, hf3]
    have h4 : ((-4 : ℤ) - rep3 (-4)) / 3 = -1 := by unfold rep3; decide
    have h13b : (-13 * b1 - rep3 (-13 * b1)) / 3 = -((13 * b1 + 1) / 3) := by
      have hr : rep3 (-13 * b1) = -rep3 (13 * b1) := by
        simpa [neg_mul] using rep3_neg (13 * b1)
      rw [hr]
      have hdiv := sub_rep3_div3 (13 * b1)
      have hm : (13 * b1 - rep3 (13 * b1)) % 3 = 0 := by unfold rep3; omega
      omega
    rw [h4, h13b]
  have h2 : T_Z13^[2] (a, 1) = (-z13Step a, -1) := by
    change T_Z13 (T_Z13 (a, 1)) = (-z13Step a, -1)
    rw [hstep1 a, hstep2 ((a + 1) / 3)]
    unfold z13Step
    simp only [hf3]
  refine ⟨h2, ?_⟩
  change T_Z13^[2] (T_Z13^[2] (a, 1)) = (z13Step (z13Step a), 1)
  rw [h2]
  have hstep3 : T_Z13 (-z13Step a, -1) = (4, -((z13Step a + 1) / 3)) := by
    have ht := t_z13_neg (z13Step a, 1)
    dsimp only at ht
    rw [ht, hstep1 (z13Step a)]
    simp
  have hstep4 : T_Z13 (4, -((z13Step a + 1) / 3)) = (z13Step (z13Step a), 1) := by
    have ht := t_z13_neg (-4, (z13Step a + 1) / 3)
    dsimp only at ht
    have h4eq : (4, -((z13Step a + 1) / 3)) = (-(-4), -((z13Step a + 1) / 3)) := by
      ext
      · dsimp only; ring
      · rfl
    rw [h4eq, ht, hstep2 ((z13Step a + 1) / 3)]
    unfold z13Step
    simp only [hf3]
    ext <;> dsimp only <;> ring
  change T_Z13 (T_Z13 (-z13Step a, -1)) = _
  rw [hstep3, hstep4]

private lemma z13Step_growth {a : ℤ} (ha : 5 ≤ a) :
    a + 2 ≤ z13Step a ∧ 13 * (a - 4) ≤ 9 * (z13Step a - 4) := by
  unfold z13Step
  have hf3 : ∀ x : ℤ, x.fdiv 3 = x / 3 := fun x => by simp [Int.fdiv_eq_ediv]
  simp only [hf3]
  omega

private lemma z13Step_iter_ge {a : ℤ} (ha : 5 ≤ a) (k : ℕ) :
    a + 2 * (k : ℤ) ≤ z13Step^[k] a ∧
      (13 : ℤ) ^ k * (a - 4) ≤ (9 : ℤ) ^ k * (z13Step^[k] a - 4) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have h1 := z13Step_growth ha
    have ih' := ih (by omega : 5 ≤ z13Step a)
    rw [Function.iterate_succ_apply]
    constructor
    · omega
    · calc
        (13 : ℤ) ^ (k + 1) * (a - 4)
            = (13 : ℤ) ^ k * (13 * (a - 4)) := by rw [pow_succ]; ring
        _ ≤ (13 : ℤ) ^ k * (9 * (z13Step a - 4)) := by
              refine mul_le_mul_of_nonneg_left h1.2 (pow_nonneg (by decide) k)
        _ = 9 * ((13 : ℤ) ^ k * (z13Step a - 4)) := by ring
        _ ≤ 9 * ((9 : ℤ) ^ k * (z13Step^[k] (z13Step a) - 4)) := by
              refine mul_le_mul_of_nonneg_left ih'.2 (by decide)
        _ = (9 : ℤ) ^ (k + 1) * (z13Step^[k] (z13Step a) - 4) := by
              rw [pow_succ]; ring

private lemma t_z13_spine_iter4 (k : ℕ) (a : ℤ) :
    T_Z13^[4 * k] (a, 1) = (z13Step^[2 * k] a, 1) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 * k + 4 by omega, Function.iterate_add_apply,
      (t_z13_two_step_formula a).2]
    rw [ih (z13Step (z13Step a)), show 2 * (k + 1) = 2 * k + 2 by omega,
      Function.iterate_add_apply]
    rfl

/-- **Unbounded Exponential `(√13/3)^k` Glider Divergence in `ℤ[√-13] mod 3` (`[DQ3]`)**:
For EVERY `a ≥ 5`, `(T_Z13^[4*k] (a, 1)) = (a_{2k}, 1)` grows strictly and exponentially
at rate `(13/9)^{2k}` (`normZ13` strictly exceeds every bound `M`). -/
theorem t_z13_glider_unbounded {a : ℤ} (ha : 5 ≤ a) :
    (∀ k : ℕ, 13 ^ (2 * k) * (a - 4) ≤ 9 ^ (2 * k) * ((T_Z13^[4 * k] (a, 1)).1 - 4)) ∧
      (∀ M : ℤ, ∃ k : ℕ, M < normZ13 (T_Z13^[4 * k] (a, 1))) := by
  constructor
  · intro k
    rw [t_z13_spine_iter4 k a]
    exact (z13Step_iter_ge ha (2 * k)).2
  · intro M
    refine ⟨M.natAbs + 1, ?_⟩
    rw [t_z13_spine_iter4 (M.natAbs + 1) a]
    unfold normZ13
    dsimp only
    have hge := (z13Step_iter_ge ha (2 * (M.natAbs + 1))).1
    have hM : M ≤ (M.natAbs : ℤ) := Int.le_natAbs
    have h1 : (M.natAbs + 2 : ℤ) ≤ z13Step^[2 * (M.natAbs + 1)] a := by omega
    nlinarith [hM]

end QuadraticGliders

/-!
===============================================================================
PART 2: DISCRETE MULTIFRACTAL `Z(q)` HÖLDER–CONVEXITY, LEGENDRE DUALITY,
        & STRICT `D_∞ < D_2 < D_1 < 1` SEPARATION (`[DP2]`, `[DQ2]`)
===============================================================================
-/

section DiscreteMultifractalSpectrum

/-- Discrete multifractal partition function `Z(q) := ∑_{w i > 0} (w i)^q`. -/
noncomputable def multifractalZ {ι : Type*} [Fintype ι] (w : ι → ℝ) (q : ℝ) : ℝ :=
  ∑ i : ι, if 0 < w i then (w i) ^ q else 0

/-- Peak normalized weight `supWeight w := max_i w i`. -/
noncomputable def supWeight {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty w

/-- Discrete multifractal scaling exponent `τ(q) := -log Z(q) / log N`. -/
noncomputable def tauQ {ι : Type*} [Fintype ι] (w : ι → ℝ) (q : ℝ) : ℝ :=
  -Real.log (multifractalZ w q) / Real.log (Fintype.card ι : ℝ)

/-- Generalized Rényi dimension `D_q := τ(q) / (q - 1)` for `q ≠ 1`. -/
noncomputable def renyiDim {ι : Type*} [Fintype ι] (w : ι → ℝ) (q : ℝ) : ℝ :=
  tauQ w q / (q - 1)

/-- Information dimension `D_1 := (-∑_{w i > 0} w_i log w_i) / log N`. -/
noncomputable def renyiDimOne {ι : Type*} [Fintype ι] (w : ι → ℝ) : ℝ :=
  (-∑ i : ι, if 0 < w i then w i * Real.log (w i) else 0) / Real.log (Fintype.card ι : ℝ)

/-- Min-entropy dimension `D_∞ := -log(max_i w i) / log N`. -/
noncomputable def renyiDimInf {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ) : ℝ :=
  -Real.log (supWeight w) / Real.log (Fintype.card ι : ℝ)

/-- Escort / Gibbs measure `μ_q(i) := w_i^q / Z(q)` (`0` when `w_i ≤ 0`). -/
noncomputable def gibbsMeasure {ι : Type*} [Fintype ι] (w : ι → ℝ) (q : ℝ) (i : ι) : ℝ :=
  (if 0 < w i then (w i) ^ q else 0) / multifractalZ w q

/-- Escort pointwise Hölder exponent `α(q) := (-∑ μ_q(i) log w_i) / log N`. -/
noncomputable def alphaQ {ι : Type*} [Fintype ι] (w : ι → ℝ) (q : ℝ) : ℝ :=
  (-∑ i : ι, if 0 < w i then gibbsMeasure w q i * Real.log (w i) else 0) /
    Real.log (Fintype.card ι : ℝ)

/-- Legendre multifractal singularity spectrum `f(α(q)) := (-∑ μ_q(i) log μ_q(i)) / log N`. -/
noncomputable def fAlphaQ {ι : Type*} [Fintype ι] (w : ι → ℝ) (q : ℝ) : ℝ :=
  (-∑ i : ι, if 0 < w i then gibbsMeasure w q i * Real.log (gibbsMeasure w q i) else 0) /
    Real.log (Fintype.card ι : ℝ)

theorem multifractalZ_pos_of_exists {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hex : ∃ i : ι, 0 < w i) (q : ℝ) : 0 < multifractalZ w q := by
  rcases hex with ⟨i₀, hi₀⟩
  have hterm_pos : 0 < (if 0 < w i₀ then (w i₀) ^ q else 0) := by
    simp only [hi₀, ↓reduceIte]
    exact Real.rpow_pos_of_pos hi₀ q
  unfold multifractalZ
  refine lt_of_lt_of_le hterm_pos ?_
  refine Finset.single_le_sum (f := fun i => if 0 < w i then (w i) ^ q else 0)
    (fun i _ => ?_) (Finset.mem_univ i₀)
  split_ifs with h
  · exact le_of_lt (Real.rpow_pos_of_pos h q)
  · exact le_rfl

/-- **Discrete Cauchy–Schwarz Midpoint Convexity (`[DQ2]`)**:
`(Z((p + r) / 2))^2 ≤ Z(p) * Z(r)` identically for all `p, r : ℝ` and weights `w : ι → ℝ`. -/
theorem multifractalZ_midpoint_convex {ι : Type*} [Fintype ι] (w : ι → ℝ) (p r : ℝ) :
    (multifractalZ w ((p + r) / 2)) ^ 2 ≤ multifractalZ w p * multifractalZ w r := by
  let f : ι → ℝ := fun i => if 0 < w i then (w i) ^ (p / 2) else 0
  let g : ι → ℝ := fun i => if 0 < w i then (w i) ^ (r / 2) else 0
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) f g
  have hfg : ∑ i : ι, f i * g i = multifractalZ w ((p + r) / 2) := by
    unfold multifractalZ
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [f, g]
    split_ifs with hi
    · rw [← Real.rpow_add hi, show p / 2 + r / 2 = (p + r) / 2 by ring]
    · ring
  have hf2 : ∑ i : ι, (f i) ^ 2 = multifractalZ w p := by
    unfold multifractalZ
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [f]
    split_ifs with hi
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hi),
        show (p / 2) * ((2 : ℕ) : ℝ) = p by push_cast; ring]
    · norm_num
  have hg2 : ∑ i : ι, (g i) ^ 2 = multifractalZ w r := by
    unfold multifractalZ
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [g]
    split_ifs with hi
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hi),
        show (r / 2) * ((2 : ℕ) : ℝ) = r by push_cast; ring]
    · norm_num
  rwa [hfg, hf2, hg2] at hcs

/-- Monotonicity `Z(r) ≤ Z(p)` for `p ≤ r` on discrete probability weights. -/
theorem multifractalZ_antitone_of_prob {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1) {p r : ℝ} (hpr : p ≤ r) :
    multifractalZ w r ≤ multifractalZ w p := by
  unfold multifractalZ
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hi
  · have hle1 : w i ≤ 1 := by
      have hs := Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
      linarith
    exact Real.rpow_le_rpow_of_exponent_ge hi hle1 hpr
  · exact le_rfl

/-- **Exact Discrete Legendre Identity (`[DQ2]`)**:
`τ(q) = q * α(q) - f(α(q))` identically with zero error for ALL positive-support weights `w`. -/
theorem legendre_tau_eq {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hex : ∃ i : ι, 0 < w i) (q : ℝ) :
    tauQ w q = q * alphaQ w q - fAlphaQ w q := by
  set Z := multifractalZ w q
  have hZpos : 0 < Z := multifractalZ_pos_of_exists hex q
  have hZne : Z ≠ 0 := ne_of_gt hZpos
  have hsum_gibbs : (∑ i : ι, if 0 < w i then gibbsMeasure w q i else 0) = 1 := by
    have hterm : ∀ i : ι,
        (if 0 < w i then gibbsMeasure w q i else 0) =
          (if 0 < w i then (w i) ^ q else 0) / Z := by
      intro i
      unfold gibbsMeasure
      split_ifs <;> simp [Z]
    simp_rw [hterm, ← Finset.sum_div]
    exact div_self hZne
  have hsum_rel :
      (∑ i : ι, if 0 < w i then gibbsMeasure w q i * Real.log (gibbsMeasure w q i) else 0) =
        q * (∑ i : ι, if 0 < w i then gibbsMeasure w q i * Real.log (w i) else 0) -
          Real.log Z := by
    have hterm : ∀ i : ι,
        (if 0 < w i then gibbsMeasure w q i * Real.log (gibbsMeasure w q i) else 0) =
          q * (if 0 < w i then gibbsMeasure w q i * Real.log (w i) else 0) -
            (if 0 < w i then gibbsMeasure w q i else 0) * Real.log Z := by
      intro i
      split_ifs with hi
      · unfold gibbsMeasure
        simp only [hi, ↓reduceIte]
        change ((w i) ^ q / Z) * Real.log ((w i) ^ q / Z) =
          q * (((w i) ^ q / Z) * Real.log (w i)) - ((w i) ^ q / Z) * Real.log Z
        rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hi q)) hZne, Real.log_rpow hi]
        ring
      · ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum_gibbs,
      one_mul]
  unfold tauQ alphaQ fAlphaQ
  rw [hsum_rel]
  set lnN := Real.log (Fintype.card ι : ℝ)
  set A := ∑ i : ι, if 0 < w i then gibbsMeasure w q i * Real.log (w i) else 0
  ring

private lemma supWeight_pos_of_sum_one {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw1 : ∑ i : ι, w i = 1) : 0 < supWeight w := by
  by_contra hle
  have hsum_le : ∑ i : ι, w i ≤ ∑ _i : ι, (0 : ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact le_trans (Finset.le_sup' w (Finset.mem_univ i)) (not_lt.mp hle)
  simp at hsum_le
  linarith

private lemma multifractalZ_one_of_prob {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1) :
    multifractalZ w 1 = 1 := by
  unfold multifractalZ
  have hterm : ∀ i : ι, (if 0 < w i then (w i) ^ (1 : ℝ) else 0) = w i := by
    intro i
    split_ifs with hi
    · exact Real.rpow_one (w i)
    · linarith [hw0 i]
  simp_rw [hterm]
  exact hw1

/-- **Discrete Rényi Dimension Hierarchy (`D_∞ ≤ D_2 ≤ D_1 ≤ 1`)**:
for EVERY probability distribution `w` on `ι` (`2 ≤ Fintype.card ι`). -/
theorem renyiDim_hierarchy {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hcard : 2 ≤ Fintype.card ι) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1) :
    renyiDimInf w ≤ renyiDim w 2 ∧
      renyiDim w 2 ≤ renyiDimOne w ∧
      renyiDimOne w ≤ 1 := by
  have hln_pos : 0 < Real.log (Fintype.card ι : ℝ) := by
    apply Real.log_pos
    have h1 : (1 : ℝ) < (2 : ℝ) := by norm_num
    exact lt_of_lt_of_le h1 (by exact_mod_cast hcard)
  have hex_pos : ∃ i : ι, 0 < w i := by
    by_contra h
    have h0 : ∀ i : ι, w i = 0 := fun i => le_antisymm (not_lt.mp fun hi => h ⟨i, hi⟩) (hw0 i)
    have hsum0 : ∑ i : ι, w i = 0 := Finset.sum_eq_zero fun i _ => h0 i
    linarith
  have hSpos : 0 < multifractalZ w 2 := multifractalZ_pos_of_exists hex_pos 2
  have hMpos : 0 < supWeight w := by
    rcases hex_pos with ⟨i₀, hi₀⟩
    exact lt_of_lt_of_le hi₀ (Finset.le_sup' w (Finset.mem_univ i₀))
  have hZ2_eq : multifractalZ w 2 = ∑ i : ι, (if 0 < w i then w i * w i else 0) := by
    unfold multifractalZ
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [Real.rpow_two, sq]
    · rfl
  have hS_le_M : multifractalZ w 2 ≤ supWeight w := by
    rw [hZ2_eq]
    calc
      ∑ i : ι, (if 0 < w i then w i * w i else 0)
          ≤ ∑ i : ι, supWeight w * (if 0 < w i then w i else 0) := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs with hi
            · exact mul_le_mul_of_nonneg_right (Finset.le_sup' w (Finset.mem_univ i)) (le_of_lt hi)
            · simp
      _ = supWeight w * ∑ i : ι, (if 0 < w i then w i else 0) := (Finset.mul_sum _ _ _).symm
      _ = supWeight w * 1 := by
            congr 1
            simpa only [multifractalZ, Real.rpow_one] using multifractalZ_one_of_prob hw0 hw1
      _ = supWeight w := mul_one _
  have hinf_2 : renyiDimInf w ≤ renyiDim w 2 := by
    unfold renyiDimInf renyiDim tauQ
    rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one]
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hSpos hS_le_M)) (le_of_lt hln_pos)
  have h2_1 : renyiDim w 2 ≤ renyiDimOne w := by
    unfold renyiDim tauQ renyiDimOne
    rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hln_pos)
    have hterm : ∀ i : ι,
        (if 0 < w i then w i * (Real.log (w i) - Real.log (multifractalZ w 2)) else 0) ≤
          (if 0 < w i then w i * (w i / multifractalZ w 2 - 1) else 0) := by
      intro i
      split_ifs with hi
      · rw [← Real.log_div (ne_of_gt hi) (ne_of_gt hSpos)]
        exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hi hSpos)) (le_of_lt hi)
      · exact le_rfl
    have hsum_le :
        (∑ i : ι, if 0 < w i then w i * (Real.log (w i) - Real.log (multifractalZ w 2)) else 0) ≤
          ∑ i : ι, (if 0 < w i then w i * (w i / multifractalZ w 2 - 1) else 0) :=
      Finset.sum_le_sum fun i _ => hterm i
    have hlhs :
        (∑ i : ι, if 0 < w i then w i * (Real.log (w i) - Real.log (multifractalZ w 2)) else 0) =
          (∑ i : ι, if 0 < w i then w i * Real.log (w i) else 0) - Real.log (multifractalZ w 2) := by
      have heq : ∀ i : ι,
          (if 0 < w i then w i * (Real.log (w i) - Real.log (multifractalZ w 2)) else 0) =
            (if 0 < w i then w i * Real.log (w i) else 0) -
              (if 0 < w i then w i else 0) * Real.log (multifractalZ w 2) := by
        intro i; split_ifs <;> ring
      simp_rw [heq, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hw1' : (∑ i : ι, if 0 < w i then w i else 0) = 1 := by
        simpa only [multifractalZ, Real.rpow_one] using multifractalZ_one_of_prob hw0 hw1
      rw [hw1', one_mul]
    have hrhs :
        (∑ i : ι, if 0 < w i then w i * (w i / multifractalZ w 2 - 1) else 0) = 0 := by
      have heq : ∀ i : ι,
          (if 0 < w i then w i * (w i / multifractalZ w 2 - 1) else 0) =
            (if 0 < w i then w i * w i else 0) / multifractalZ w 2 -
              (if 0 < w i then w i else 0) := by
        intro i; split_ifs <;> ring
      simp_rw [heq, Finset.sum_sub_distrib, ← Finset.sum_div, ← hZ2_eq]
      have hw1' : (∑ i : ι, if 0 < w i then w i else 0) = 1 := by
        simpa only [multifractalZ, Real.rpow_one] using multifractalZ_one_of_prob hw0 hw1
      rw [div_self (ne_of_gt hSpos), hw1', sub_self]
    rw [hlhs, hrhs] at hsum_le
    linarith
  have h1_le1 : renyiDimOne w ≤ 1 := by
    unfold renyiDimOne
    rw [div_le_one hln_pos]
    set N : ℝ := (Fintype.card ι : ℝ)
    have hNpos : 0 < N := by
      dsimp only [N]
      exact_mod_cast Fintype.card_pos
    have hterm : ∀ i : ι,
        (if 0 < w i then w i * (-Real.log N - Real.log (w i)) else 0) ≤
          (if 0 < w i then N⁻¹ - w i else 0) := by
      intro i
      split_ifs with hi
      · have hlog : -Real.log N - Real.log (w i) = Real.log (N⁻¹ / w i) := by
          rw [Real.log_div (ne_of_gt (inv_pos.mpr hNpos)) (ne_of_gt hi), Real.log_inv]
        rw [hlog]
        have hle := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hNpos) hi))
          (le_of_lt hi)
        have hmul : w i * (N⁻¹ / w i - 1) = N⁻¹ - w i := by
          field_simp [ne_of_gt hi]
        linarith [hle, hmul]
      · exact le_rfl
    have hsum_le :
        (∑ i : ι, if 0 < w i then w i * (-Real.log N - Real.log (w i)) else 0) ≤
          ∑ i : ι, (if 0 < w i then N⁻¹ - w i else 0) :=
      Finset.sum_le_sum fun i _ => hterm i
    have hlhs :
        (∑ i : ι, if 0 < w i then w i * (-Real.log N - Real.log (w i)) else 0) =
          -Real.log N - ∑ i : ι, if 0 < w i then w i * Real.log (w i) else 0 := by
      have heq : ∀ i : ι,
          (if 0 < w i then w i * (-Real.log N - Real.log (w i)) else 0) =
            (if 0 < w i then w i else 0) * (-Real.log N) -
              (if 0 < w i then w i * Real.log (w i) else 0) := by
        intro i; split_ifs <;> ring
      simp_rw [heq, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hw1' : (∑ i : ι, if 0 < w i then w i else 0) = 1 := by
        simpa only [multifractalZ, Real.rpow_one] using multifractalZ_one_of_prob hw0 hw1
      rw [hw1', one_mul]
    have hrhs : (∑ i : ι, if 0 < w i then N⁻¹ - w i else 0) ≤ 0 := by
      have hcard_le : (∑ i : ι, if 0 < w i then N⁻¹ else 0) ≤ 1 := by
        calc
          ∑ i : ι, (if 0 < w i then N⁻¹ else 0)
              ≤ ∑ _i : ι, N⁻¹ := by
                refine Finset.sum_le_sum fun i _ => ?_
                split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr (le_of_lt hNpos)]
          _ = N * N⁻¹ := by simp [N]
          _ = 1 := mul_inv_cancel₀ (ne_of_gt hNpos)
      have heq : ∀ i : ι,
          (if 0 < w i then N⁻¹ - w i else 0) =
            (if 0 < w i then N⁻¹ else 0) - (if 0 < w i then w i else 0) := by
        intro i; split_ifs <;> ring
      simp_rw [heq, Finset.sum_sub_distrib]
      have hw1' : (∑ i : ι, if 0 < w i then w i else 0) = 1 := by
        simpa only [multifractalZ, Real.rpow_one] using multifractalZ_one_of_prob hw0 hw1
      rw [hw1']
      linarith
    linarith
  exact ⟨hinf_2, h2_1, h1_le1⟩

/-- **Strict Multifractal Dimension Separation Criterion (`D_∞ < D_2 < D_1 < 1`)**:
Whenever a discrete probability distribution `w` on `ι` (`|ι| ≥ 2`) has both a zero entry
and a positive non-maximal entry `0 < w i₀ < supWeight w`, ALL THREE dimension inequalities
are strictly separated (`D_∞ < D_2 < D_1 < 1`). -/
theorem renyiDim_strict_separation {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hcard : 2 ≤ Fintype.card ι) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1)
    (hsplit : ∃ i₀ : ι, 0 < w i₀ ∧ w i₀ < supWeight w)
    (hzero : ∃ j₀ : ι, w j₀ = 0) :
    renyiDimInf w < renyiDim w 2 ∧
      renyiDim w 2 < renyiDimOne w ∧
      renyiDimOne w < 1 := by
  have hln_pos : 0 < Real.log (Fintype.card ι : ℝ) := by
    apply Real.log_pos
    have h1 : (1 : ℝ) < (2 : ℝ) := by norm_num
    exact lt_of_lt_of_le h1 (by exact_mod_cast hcard)
  rcases hsplit with ⟨i₀, hi₀_pos, hi₀_lt⟩
  rcases hzero with ⟨j₀, hj₀⟩
  have hSpos : 0 < multifractalZ w 2 := multifractalZ_pos_of_exists ⟨i₀, hi₀_pos⟩ 2
  have hZ2_eq : multifractalZ w 2 = ∑ i : ι, (if 0 < w i then w i * w i else 0) := by
    unfold multifractalZ
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [Real.rpow_two, sq]
    · rfl
  have hS_lt_M : multifractalZ w 2 < supWeight w := by
    rw [hZ2_eq]
    have hle_pt : ∀ i : ι,
        (if 0 < w i then w i * w i else 0) ≤ supWeight w * (if 0 < w i then w i else 0) := by
      intro i
      split_ifs with hi
      · exact mul_le_mul_of_nonneg_right (Finset.le_sup' w (Finset.mem_univ i)) (le_of_lt hi)
      · simp
    have hlt_pt :
        (if 0 < w i₀ then w i₀ * w i₀ else 0) < supWeight w * (if 0 < w i₀ then w i₀ else 0) := by
      simp only [hi₀_pos, ↓reduceIte]
      exact mul_lt_mul_of_pos_right hi₀_lt hi₀_pos
    have hsum_lt := Finset.sum_lt_sum (fun i _ => hle_pt i) ⟨i₀, Finset.mem_univ i₀, hlt_pt⟩
    have hrhs : ∑ i : ι, supWeight w * (if 0 < w i then w i else 0) = supWeight w := by
      rw [← Finset.mul_sum]
      have hw1' : (∑ i : ι, if 0 < w i then w i else 0) = 1 := by
        simpa only [multifractalZ, Real.rpow_one] using multifractalZ_one_of_prob hw0 hw1
      rw [hw1', mul_one]
    linarith
  have hinf_lt_2 : renyiDimInf w < renyiDim w 2 := by
    unfold renyiDimInf renyiDim tauQ
    rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one]
    exact div_lt_div_of_pos_right (neg_lt_neg (Real.log_lt_log hSpos hS_lt_M)) hln_pos
  have hex_max : ∃ imax : ι, w imax = supWeight w := by
    have hmem := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
    rcases hmem with ⟨imax, _, himax⟩
    exact ⟨imax, himax.symm⟩
  rcases hex_max with ⟨imax, himax⟩
  have himax_pos : 0 < w imax := by linarith
  have hne_S : ∃ i₁ : ι, 0 < w i₁ ∧ w i₁ ≠ multifractalZ w 2 := by
    by_cases h0eq : w i₀ = multifractalZ w 2
    · refine ⟨imax, himax_pos, ?_⟩
      intro heq
      linarith
    · exact ⟨i₀, hi₀_pos, h0eq⟩
  rcases hne_S with ⟨i₁, hi₁_pos, hi₁_ne⟩
  have h2_lt_1 : renyiDim w 2 < renyiDimOne w := by
    unfold renyiDim tauQ renyiDimOne
    rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one]
    refine div_lt_div_of_pos_right ?_ hln_pos
    have hle_pt : ∀ i : ι,
        (if 0 < w i then w i * (Real.log (w i) - Real.log (multifractalZ w 2)) else 0) ≤
          (if 0 < w i then w i * (w i / multifractalZ w 2 - 1) else 0) := by
      intro i
      split_ifs with hi
      · rw [← Real.log_div (ne_of_gt hi) (ne_of_gt hSpos)]
        exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hi hSpos)) (le_of_lt hi)
      · exact le_rfl
    have hlt_pt :
        (if 0 < w i₁ then w i₁ * (Real.log (w i₁) - Real.log (multifractalZ w 2)) else 0) <
          (if 0 < w i₁ then w i₁ * (w i₁ / multifractalZ w 2 - 1) else 0) := by
      simp only [hi₁_pos, ↓reduceIte]
      rw [← Real.log_div (ne_of_gt hi₁_pos) (ne_of_gt hSpos)]
      have hne1 : w i₁ / multifractalZ w 2 ≠ 1 := by
        intro h
        exact hi₁_ne (by
          calc
            w i₁ = (w i₁ / multifractalZ w 2) * multifractalZ w 2 := by
              field_simp [ne_of_gt hSpos]
            _ = 1 * multifractalZ w 2 := by rw [h]
            _ = multifractalZ w 2 := one_mul _)
      exact mul_lt_mul_of_pos_left
        (Real.log_lt_sub_one_of_pos (div_pos hi₁_pos hSpos) hne1) hi₁_pos
    have hsum_lt := Finset.sum_lt_sum (fun i _ => hle_pt i) ⟨i₁, Finset.mem_univ i₁, hlt_pt⟩
    have hlhs :
        (∑ i : ι, if 0 < w i then w i * (Real.log (w i) - Real.log (multifractalZ w 2)) else 0) =
          (∑ i : ι, if 0 < w i then w i * Real.log (w i) else 0) - Real.log (multifractalZ w 2) := by
      have heq : ∀ i : ι,
          (if 0 < w i then w i * (Real.log (w i) - Real.log (multifractalZ w 2)) else 0) =
            (if 0 < w i then w i * Real.log (w i) else 0) -
              (if 0 < w i then w i else 0) * Real.log (multifractalZ w 2) := by
        intro i; split_ifs <;> ring
      simp_rw [heq, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hw1' : (∑ i : ι, if 0 < w i then w i else 0) = 1 := by
        simpa only [multifractalZ, Real.rpow_one] using multifractalZ_one_of_prob hw0 hw1
      rw [hw1', one_mul]
    have hrhs :
        (∑ i : ι, if 0 < w i then w i * (w i / multifractalZ w 2 - 1) else 0) = 0 := by
      have heq : ∀ i : ι,
          (if 0 < w i then w i * (w i / multifractalZ w 2 - 1) else 0) =
            (if 0 < w i then w i * w i else 0) / multifractalZ w 2 -
              (if 0 < w i then w i else 0) := by
        intro i; split_ifs <;> ring
      simp_rw [heq, Finset.sum_sub_distrib, ← Finset.sum_div, ← hZ2_eq]
      have hw1' : (∑ i : ι, if 0 < w i then w i else 0) = 1 := by
        simpa only [multifractalZ, Real.rpow_one] using multifractalZ_one_of_prob hw0 hw1
      rw [div_self (ne_of_gt hSpos), hw1', sub_self]
    rw [hlhs, hrhs] at hsum_lt
    linarith
  have h1_lt_1 : renyiDimOne w < 1 := by
    unfold renyiDimOne
    rw [div_lt_one hln_pos]
    set N : ℝ := (Fintype.card ι : ℝ)
    have hNpos : 0 < N := by
      dsimp only [N]
      exact_mod_cast Fintype.card_pos
    have hterm : ∀ i : ι,
        (if 0 < w i then w i * (-Real.log N - Real.log (w i)) else 0) ≤
          (if 0 < w i then N⁻¹ - w i else 0) := by
      intro i
      split_ifs with hi
      · have hlog : -Real.log N - Real.log (w i) = Real.log (N⁻¹ / w i) := by
          rw [Real.log_div (ne_of_gt (inv_pos.mpr hNpos)) (ne_of_gt hi), Real.log_inv]
        rw [hlog]
        have hle := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr hNpos) hi))
          (le_of_lt hi)
        have hmul : w i * (N⁻¹ / w i - 1) = N⁻¹ - w i := by
          field_simp [ne_of_gt hi]
        linarith [hle, hmul]
      · exact le_rfl
    have hsum_le :
        (∑ i : ι, if 0 < w i then w i * (-Real.log N - Real.log (w i)) else 0) ≤
          ∑ i : ι, (if 0 < w i then N⁻¹ - w i else 0) :=
      Finset.sum_le_sum fun i _ => hterm i
    have hlhs :
        (∑ i : ι, if 0 < w i then w i * (-Real.log N - Real.log (w i)) else 0) =
          -Real.log N - ∑ i : ι, if 0 < w i then w i * Real.log (w i) else 0 := by
      have heq : ∀ i : ι,
          (if 0 < w i then w i * (-Real.log N - Real.log (w i)) else 0) =
            (if 0 < w i then w i else 0) * (-Real.log N) -
              (if 0 < w i then w i * Real.log (w i) else 0) := by
        intro i; split_ifs <;> ring
      simp_rw [heq, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hw1' : (∑ i : ι, if 0 < w i then w i else 0) = 1 := by
        simpa only [multifractalZ, Real.rpow_one] using multifractalZ_one_of_prob hw0 hw1
      rw [hw1', one_mul]
    have hcard_lt : (∑ i : ι, if 0 < w i then N⁻¹ else 0) < 1 := by
      have hj_le : (if 0 < w j₀ then N⁻¹ else (0 : ℝ)) < N⁻¹ := by
        simp [hj₀, inv_pos.mpr hNpos]
      have hsum_lt :
          (∑ i : ι, if 0 < w i then N⁻¹ else (0 : ℝ)) < ∑ _i : ι, N⁻¹ :=
        Finset.sum_lt_sum (fun i _ => by
          split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr (le_of_lt hNpos)])
          ⟨j₀, Finset.mem_univ j₀, hj_le⟩
      have htot : ∑ _i : ι, N⁻¹ = 1 := by simp [N]
      linarith [hsum_lt, htot]
    have hrhs_lt : (∑ i : ι, if 0 < w i then N⁻¹ - w i else 0) < 0 := by
      have heq : ∀ i : ι,
          (if 0 < w i then N⁻¹ - w i else 0) =
            (if 0 < w i then N⁻¹ else 0) - (if 0 < w i then w i else 0) := by
        intro i; split_ifs <;> ring
      simp_rw [heq, Finset.sum_sub_distrib]
      have hw1' : (∑ i : ι, if 0 < w i then w i else 0) = 1 := by
        simpa only [multifractalZ, Real.rpow_one] using multifractalZ_one_of_prob hw0 hw1
      rw [hw1']
      linarith
    linarith
  exact ⟨hinf_lt_2, h2_lt_1, h1_lt_1⟩

/-- Normalized probability weights `u i / ∑ j, u j` from unnormalized weights `u`. -/
noncomputable def normWeights {ι : Type*} [Fintype ι] (u : ι → ℝ) : ι → ℝ :=
  fun i => u i / ∑ j : ι, u j

theorem normWeights_nonneg {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu0 : ∀ i, 0 ≤ u i) :
    ∀ i, 0 ≤ normWeights u i := by
  intro i
  unfold normWeights
  exact div_nonneg (hu0 i) (Finset.sum_nonneg fun j _ => hu0 j)

theorem normWeights_sum_one {ι : Type*} [Fintype ι] {u : ι → ℝ} (hu0 : ∀ i, 0 ≤ u i)
    (hpos : ∃ i₀ : ι, 0 < u i₀) :
    ∑ i : ι, normWeights u i = 1 := by
  rcases hpos with ⟨i₀, hi₀⟩
  have hS : 0 < ∑ j : ι, u j :=
    lt_of_lt_of_le hi₀ (Finset.single_le_sum (f := u) (fun j _ => hu0 j) (Finset.mem_univ i₀))
  unfold normWeights
  rw [← Finset.sum_div, div_self (ne_of_gt hS)]

/-- Convenience specialization of `renyiDim_strict_separation` to unnormalized weights `u`. -/
theorem renyiDim_strict_separation_of_unnorm {ι : Type*} [Fintype ι] [Nonempty ι] {u : ι → ℝ}
    (hcard : 2 ≤ Fintype.card ι) (hu0 : ∀ i, 0 ≤ u i)
    (hzero : ∃ j₀ : ι, u j₀ = 0)
    (hgap : ∃ i₀ i₁ : ι, 0 < u i₀ ∧ u i₀ < u i₁) :
    renyiDimInf (normWeights u) < renyiDim (normWeights u) 2 ∧
      renyiDim (normWeights u) 2 < renyiDimOne (normWeights u) ∧
      renyiDimOne (normWeights u) < 1 := by
  rcases hzero with ⟨j₀, hj₀⟩
  rcases hgap with ⟨i₀, i₁, hi₀, hi₀₁⟩
  have hS : 0 < ∑ j : ι, u j :=
    lt_of_lt_of_le hi₀ (Finset.single_le_sum (f := u) (fun j _ => hu0 j) (Finset.mem_univ i₀))
  refine renyiDim_strict_separation hcard (normWeights_nonneg hu0)
    (normWeights_sum_one hu0 ⟨i₀, hi₀⟩) ?_ ⟨j₀, ?_⟩
  · refine ⟨i₀, div_pos hi₀ hS, ?_⟩
    exact lt_of_lt_of_le (div_lt_div_of_pos_right hi₀₁ hS)
      (Finset.le_sup' (normWeights u) (Finset.mem_univ i₁))
  · simp [normWeights, hj₀]

private lemma aOrder_three : aOrder 3 = 2 := by
  unfold aOrder
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm0 hm2 => ?_⟩
  have hm1 : m = 1 := by omega
  subst hm1
  decide

private lemma zmod3_inv_two : (2 : ZMod 3)⁻¹ = 2 := by
  have hmul : (2 : ZMod 3) * (2 : ZMod 3)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime 2 3).mpr (by decide))
  calc
    (2 : ZMod 3)⁻¹ = 1 * (2 : ZMod 3)⁻¹ := (one_mul _).symm
    _ = ((2 : ZMod 3) * 2) * (2 : ZMod 3)⁻¹ := by rw [show (2 : ZMod 3) * 2 = 1 by decide]
    _ = 2 * ((2 : ZMod 3) * (2 : ZMod 3)⁻¹) := by ring
    _ = 2 := by rw [hmul, mul_one]

private lemma aResClass_three_zero : aResClass 3 ⟨0, by rw [aOrder_three]; decide⟩ = 2 := by
  unfold aResClass
  change ((2 : ZMod 3)⁻¹ ^ (0 + 1)).val = 2
  rw [zmod3_inv_two, zero_add, pow_one]
  decide

private lemma aResClass_three_one : aResClass 3 ⟨1, by rw [aOrder_three]; decide⟩ = 1 := by
  unfold aResClass
  change ((2 : ZMod 3)⁻¹ ^ (1 + 1)).val = 1
  rw [zmod3_inv_two]
  decide

/-- Closed-form expansion of `aBranch 3 m h y` on `ZMod (3^(m+1))`. -/
theorem aBranch_three_explicit (m : ℕ) (h : ZMod (3 ^ m) → ℝ) (y : ZMod (3 ^ (m + 1))) :
    aBranch 3 m h y =
      (if y.val % 3 = 2 then
        (3 / 2 : ℝ) * h (((2 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ m))) else 0) +
      (if y.val % 3 = 1 then
        (3 / 4 : ℝ) * h (((4 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ m))) else 0) := by
  unfold aBranch
  have hord : aOrder 3 = 2 := aOrder_three
  have hsum : ∀ f : Fin (aOrder 3) → ℝ,
      ∑ r : Fin (aOrder 3), f r =
        f ⟨0, by rw [hord]; decide⟩ + f ⟨1, by rw [hord]; decide⟩ := by
    intro f
    have heq : (Finset.univ : Finset (Fin (aOrder 3))) =
        {⟨0, by rw [hord]; decide⟩, ⟨1, by rw [hord]; decide⟩} := by
      ext ⟨r, hr⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        true_iff]
      omega
    rw [heq, Finset.sum_pair (by intro h; have := congrArg Fin.val h; norm_num at this)]
  rw [hsum]
  have hc0 : aResClass 3 ⟨0, by rw [hord]; decide⟩ = 2 := aResClass_three_zero
  have hc1 : aResClass 3 ⟨1, by rw [hord]; decide⟩ = 1 := aResClass_three_one
  have hp0 : aPreBranch 3 m ⟨0, by rw [hord]; decide⟩ y =
      ((2 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ m)) := by
    unfold aPreBranch
    rw [hc0]
    norm_num
  have hp1 : aPreBranch 3 m ⟨1, by rw [hord]; decide⟩ y =
      ((4 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ m)) := by
    unfold aPreBranch
    rw [hc1]
    norm_num
  rw [hc0, hc1, hp0, hp1]
  simp only
  have hw0 : ((3 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (0 + 1) = 3 / 2 := by norm_num
  have hw1 : ((3 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (1 + 1) = 3 / 4 := by norm_num
  rw [hw0, hw1]

private lemma aSyrStep_eq_of_functional_eq {a : ℕ} (ha3 : 3 ≤ a) (haOdd : Odd a)
    (m : ℕ) (h : ZMod (a ^ m) → ℝ) (v : ZMod (a ^ (m + 1)) → ℝ)
    (hv : ∀ y : ZMod (a ^ (m + 1)),
      v y = (2 : ℝ)⁻¹ ^ aOrder a * v ((2 : ZMod (a ^ (m + 1))) ^ aOrder a * y) +
        aBranch a m h y) :
    ∀ y : ZMod (a ^ (m + 1)), aSyrStep a m h y = v y := by
  have : NeZero (a ^ (m + 1)) := ⟨Nat.ne_of_gt (pow_pos (by omega) _)⟩
  set d := aOrder a
  set u : ZMod (a ^ (m + 1)) := (2 : ZMod (a ^ (m + 1))) ^ d
  have hstep : ∀ y : ZMod (a ^ (m + 1)),
      aSyrStep a m h y - v y =
        (2 : ℝ)⁻¹ ^ d * (aSyrStep a m h (u * y) - v (u * y)) := by
    intro y
    have h1 := aSyrStep_functional_eq ha3 haOdd m h y
    have h2 := hv y
    linarith
  have hpow : ∀ k : ℕ, ∀ y : ZMod (a ^ (m + 1)),
      aSyrStep a m h y - v y =
        ((2 : ℝ)⁻¹ ^ d) ^ k * (aSyrStep a m h (u ^ k * y) - v (u ^ k * y)) := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ j hj =>
      intro y
      have hu_eq : u ^ j * (u * y) = u ^ (j + 1) * y := by
        rw [← mul_assoc, ← pow_succ]
      rw [hstep y, hj (u * y), hu_eq, ← mul_assoc, ← pow_succ']
  intro y
  set L := aShiftOrder a m
  have hL_pos : 0 < L := aShiftOrder_pos ha3 haOdd m
  have huL : u ^ L = 1 := pow_orderOf_eq_one u
  have heq := hpow L y
  rw [huL, one_mul] at heq
  have hd_pos : 0 < d := aOrder_pos ha3 haOdd
  have hpow_lt1 : ((2 : ℝ)⁻¹ ^ d) ^ L < 1 :=
    pow_lt_one₀ (by positivity)
      (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hd_pos))
      (Nat.ne_of_gt hL_pos)
  have h1m_ne : (1 - ((2 : ℝ)⁻¹ ^ d) ^ L) ≠ 0 := by linarith
  have hzero : (1 - ((2 : ℝ)⁻¹ ^ d) ^ L) * (aSyrStep a m h y - v y) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left h1m_ne)

/-- Canonical `ZMod N ≃ Fin N` bijection for `NeZero N`. -/
def zmodFinEquiv (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, ZMod.val_lt x⟩
  invFun i := (i.val : ZMod N)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

private theorem aSyrDensity_three_eq_of_qTable {m : ℕ}
    (hPrev : Fin (3 ^ m) → ℚ) (v : Fin (3 ^ (m + 1)) → ℚ)
    (hh : ∀ x : ZMod (3 ^ m), aSyrDensity 3 m x = ((hPrev (zmodFinEquiv (3 ^ m) x) : ℚ) : ℝ))
    (hvq : ∀ k : Fin (3 ^ (m + 1)),
      v k =
        (1 / 4 : ℚ) * v ⟨(4 * k.val) % 3 ^ (m + 1), Nat.mod_lt _ (by positivity)⟩ +
        (if k.val % 3 = 2 then
          (3 / 2 : ℚ) * hPrev ⟨(2 * (k.val / 3) + 1) % 3 ^ m, Nat.mod_lt _ (by positivity)⟩
        else 0) +
        (if k.val % 3 = 1 then
          (3 / 4 : ℚ) * hPrev ⟨(4 * (k.val / 3) + 1) % 3 ^ m, Nat.mod_lt _ (by positivity)⟩
        else 0)) :
    ∀ y : ZMod (3 ^ (m + 1)),
      aSyrDensity 3 (m + 1) y = ((v (zmodFinEquiv (3 ^ (m + 1)) y) : ℚ) : ℝ) := by
  have haOdd3 : Odd 3 := ⟨1, rfl⟩
  let vr : ZMod (3 ^ (m + 1)) → ℝ := fun y => ((v (zmodFinEquiv (3 ^ (m + 1)) y) : ℚ) : ℝ)
  have hfeq : ∀ y : ZMod (3 ^ (m + 1)),
      vr y = (2 : ℝ)⁻¹ ^ aOrder 3 * vr ((2 : ZMod (3 ^ (m + 1))) ^ aOrder 3 * y) +
        aBranch 3 m (aSyrDensity 3 m) y := by
    intro y
    rw [aOrder_three, aBranch_three_explicit]
    have h4val : zmodFinEquiv (3 ^ (m + 1)) ((2 : ZMod (3 ^ (m + 1))) ^ 2 * y) =
        ⟨(4 * y.val) % 3 ^ (m + 1), Nat.mod_lt _ (by positivity)⟩ := by
      apply Fin.ext
      change ((2 : ZMod (3 ^ (m + 1))) ^ 2 * y).val = (4 * y.val) % 3 ^ (m + 1)
      have hcast : (2 : ZMod (3 ^ (m + 1))) ^ 2 * y =
          ((4 * y.val : ℕ) : ZMod (3 ^ (m + 1))) := by
        push_cast; rw [ZMod.natCast_zmod_val]; ring
      rw [hcast, ZMod.val_natCast]
    have hx2 : zmodFinEquiv (3 ^ m) (((2 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ m))) =
        ⟨(2 * (y.val / 3) + 1) % 3 ^ m, Nat.mod_lt _ (by positivity)⟩ := by
      apply Fin.ext
      change (((2 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ m))).val = (2 * (y.val / 3) + 1) % 3 ^ m
      rw [ZMod.val_natCast]
    have hx4 : zmodFinEquiv (3 ^ m) (((4 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ m))) =
        ⟨(4 * (y.val / 3) + 1) % 3 ^ m, Nat.mod_lt _ (by positivity)⟩ := by
      apply Fin.ext
      change (((4 * (y.val / 3) + 1 : ℕ) : ZMod (3 ^ m))).val = (4 * (y.val / 3) + 1) % 3 ^ m
      rw [ZMod.val_natCast]
    have h14 : (2 : ℝ)⁻¹ ^ 2 = (1 / 4 : ℝ) := by norm_num
    have hq_real := congrArg (fun q : ℚ => (q : ℝ)) (hvq (zmodFinEquiv (3 ^ (m + 1)) y))
    simp only [zmodFinEquiv, Equiv.coe_fn_mk] at hq_real
    dsimp only [vr]
    rw [h4val, hh _, hx2, hh _, hx4, h14]
    change ((v ⟨y.val, ZMod.val_lt y⟩ : ℚ) : ℝ) = _
    by_cases h2 : y.val % 3 = 2 <;> by_cases h1 : y.val % 3 = 1 <;>
      simp [h2, h1] at hq_real ⊢ <;> norm_num at hq_real ⊢ <;> linarith [hq_real]
  intro y
  change aSyrStep 3 m (aSyrDensity 3 m) y = vr y
  exact aSyrStep_eq_of_functional_eq (by decide) haOdd3 m (aSyrDensity 3 m) vr hfeq y

/-- Exact `ℚ` lookup table for `h_0 = aSyrDensity 3 0` (`Fin 1`). -/
def h0Q : Fin 1 → ℚ := fun _ => 1

/-- Exact `ℚ` lookup table for `h_1 = aSyrDensity 3 1` (`Fin 3`): `[0, 1, 2]`. -/
def h1Q : Fin 3 → ℚ := fun k =>
  match k.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 0

/-- Exact `ℚ` lookup table for `h_2 = aSyrDensity 3 2` (`Fin 9`). -/
def h2Q : Fin 9 → ℚ := fun k =>
  match k.val with
  | 0 => 0
  | 1 => 8 / 7
  | 2 => 16 / 7
  | 3 => 0
  | 4 => 11 / 7
  | 5 => 4 / 7
  | 6 => 0
  | 7 => 2 / 7
  | 8 => 22 / 7
  | _ => 0

/-- Exact `ℚ` lookup table for `h_3 = aSyrDensity 3 3` (`Fin 27`). -/
def h3Q : Fin 27 → ℚ := fun k =>
  match k.val with
  | 0 => 0
  | 1 => 1376 / 1387
  | 2 => 2752 / 1387
  | 3 => 0
  | 4 => 5240 / 9709
  | 5 => 8632 / 9709
  | 6 => 0
  | 7 => 344 / 1387
  | 8 => 10480 / 9709
  | 9 => 0
  | 10 => 17264 / 9709
  | 11 => 12784 / 9709
  | 12 => 0
  | 13 => 23285 / 9709
  | 14 => 688 / 1387
  | 15 => 0
  | 16 => 4316 / 9709
  | 17 => 34492 / 9709
  | 18 => 0
  | 19 => 6392 / 9709
  | 20 => 34528 / 9709
  | 21 => 0
  | 22 => 17246 / 9709
  | 23 => 3196 / 9709
  | 24 => 0
  | 25 => 1598 / 9709
  | 26 => 46570 / 9709
  | _ => 0

theorem aSyrDensity_three_zero_eq (x : ZMod (3 ^ 0)) :
    aSyrDensity 3 0 x = ((h0Q (zmodFinEquiv (3 ^ 0) x) : ℚ) : ℝ) := by
  simp [aSyrDensity, h0Q]

theorem aSyrDensity_three_one_eq (y : ZMod (3 ^ 1)) :
    aSyrDensity 3 1 y = ((h1Q (zmodFinEquiv (3 ^ 1) y) : ℚ) : ℝ) := by
  refine aSyrDensity_three_eq_of_qTable h0Q h1Q aSyrDensity_three_zero_eq (fun k => ?_) y
  fin_cases k <;> simp [h0Q, h1Q] <;> norm_num

theorem aSyrDensity_three_two_eq (y : ZMod (3 ^ 2)) :
    aSyrDensity 3 2 y = ((h2Q (zmodFinEquiv (3 ^ 2) y) : ℚ) : ℝ) := by
  refine aSyrDensity_three_eq_of_qTable h1Q h2Q aSyrDensity_three_one_eq (fun k => ?_) y
  fin_cases k <;> simp [h1Q, h2Q] <;> norm_num

theorem aSyrDensity_three_three_eq (y : ZMod (3 ^ 3)) :
    aSyrDensity 3 3 y = ((h3Q (zmodFinEquiv (3 ^ 3) y) : ℚ) : ℝ) := by
  refine aSyrDensity_three_eq_of_qTable h2Q h3Q aSyrDensity_three_two_eq (fun k => ?_) y
  fin_cases k <;> simp [h2Q, h3Q] <;> norm_num

/-- Backward Syracuse martingale increment `Δ_{m+1}(x) := h_{m+1}(x) - h_m(projThree m x)`. -/
noncomputable def syrDiff (m : ℕ) (x : ZMod (3 ^ (m + 1))) : ℝ :=
  aSyrDensity 3 (m + 1) x - aSyrDensity 3 m (projThree m x)

/-- Normalized probability weights from `|Δ_{m+1}|` (`m = 1` gives `3^2`, `m = 2` gives `3^3`). -/
noncomputable def syrAbsWeights (m : ℕ) : ZMod (3 ^ (m + 1)) → ℝ :=
  normWeights (fun x => |syrDiff m x|)

/-- Normalized probability weights from `Δ_{m+1}^2`. -/
noncomputable def syrSqWeights (m : ℕ) : ZMod (3 ^ (m + 1)) → ℝ :=
  normWeights (fun x => (syrDiff m x) ^ 2)

private lemma syrDiff_one_0 : syrDiff 1 (0 : ZMod (3 ^ 2)) = 0 := by
  unfold syrDiff
  rw [map_zero (projThree 1)]
  rw [aSyrDensity_three_two_eq, aSyrDensity_three_one_eq]
  simp [zmodFinEquiv, h2Q, h1Q]

private lemma syrDiff_one_1 : syrDiff 1 (1 : ZMod (3 ^ 2)) = 1 / 7 := by
  unfold syrDiff
  have hproj : projThree 1 (1 : ZMod (3 ^ 2)) = (1 : ZMod (3 ^ 1)) := map_one _
  rw [hproj, aSyrDensity_three_two_eq, aSyrDensity_three_one_eq]
  have hz1 : zmodFinEquiv (3 ^ 2) (1 : ZMod (3 ^ 2)) = ⟨1, by decide⟩ := by
    apply Fin.ext; simp [zmodFinEquiv]; decide
  have hz1' : zmodFinEquiv (3 ^ 1) (1 : ZMod (3 ^ 1)) = ⟨1, by decide⟩ := by
    apply Fin.ext; simp [zmodFinEquiv]; decide
  rw [hz1, hz1']
  simp [h2Q, h1Q]
  norm_num

private lemma syrDiff_one_8 : syrDiff 1 ((8 : ℕ) : ZMod (3 ^ 2)) = 8 / 7 := by
  unfold syrDiff
  have hproj : projThree 1 ((8 : ℕ) : ZMod (3 ^ 2)) = ((8 : ℕ) : ZMod (3 ^ 1)) :=
    map_natCast _ 8
  rw [hproj, aSyrDensity_three_two_eq, aSyrDensity_three_one_eq]
  have hz8 : zmodFinEquiv (3 ^ 2) ((8 : ℕ) : ZMod (3 ^ 2)) = ⟨8, by decide⟩ := by
    apply Fin.ext; simp [zmodFinEquiv]; decide
  have hz2 : zmodFinEquiv (3 ^ 1) ((8 : ℕ) : ZMod (3 ^ 1)) = ⟨2, by decide⟩ := by
    apply Fin.ext; simp [zmodFinEquiv]; decide
  rw [hz8, hz2]
  simp [h2Q, h1Q]
  norm_num

private lemma syrDiff_two_0 : syrDiff 2 (0 : ZMod (3 ^ 3)) = 0 := by
  unfold syrDiff
  have hproj : projThree 2 (0 : ZMod (3 ^ 3)) = (0 : ZMod (3 ^ 2)) := map_zero _
  rw [hproj, aSyrDensity_three_three_eq, aSyrDensity_three_two_eq]
  simp [zmodFinEquiv, h3Q, h2Q]

private lemma syrDiff_two_1 : syrDiff 2 (1 : ZMod (3 ^ 3)) = -1464 / 9709 := by
  unfold syrDiff
  have hproj : projThree 2 (1 : ZMod (3 ^ 3)) = (1 : ZMod (3 ^ 2)) := map_one _
  rw [hproj, aSyrDensity_three_three_eq, aSyrDensity_three_two_eq]
  have hz1 : zmodFinEquiv (3 ^ 3) (1 : ZMod (3 ^ 3)) = ⟨1, by decide⟩ := by
    apply Fin.ext; simp [zmodFinEquiv]; decide
  have hz1' : zmodFinEquiv (3 ^ 2) (1 : ZMod (3 ^ 2)) = ⟨1, by decide⟩ := by
    apply Fin.ext; simp [zmodFinEquiv]; decide
  rw [hz1, hz1']
  simp [h3Q, h2Q]
  norm_num

private lemma syrDiff_two_26 : syrDiff 2 ((26 : ℕ) : ZMod (3 ^ 3)) = 16056 / 9709 := by
  unfold syrDiff
  have hproj : projThree 2 ((26 : ℕ) : ZMod (3 ^ 3)) = ((26 : ℕ) : ZMod (3 ^ 2)) :=
    map_natCast _ 26
  rw [hproj, aSyrDensity_three_three_eq, aSyrDensity_three_two_eq]
  have hz26 : zmodFinEquiv (3 ^ 3) ((26 : ℕ) : ZMod (3 ^ 3)) = ⟨26, by decide⟩ := by
    apply Fin.ext; simp [zmodFinEquiv]; decide
  have hz8 : zmodFinEquiv (3 ^ 2) ((26 : ℕ) : ZMod (3 ^ 2)) = ⟨8, by decide⟩ := by
    apply Fin.ext; simp [zmodFinEquiv]; decide
  rw [hz26, hz8]
  simp [h3Q, h2Q]
  norm_num

/-- Certified `m = 2` (`|Δ_2|` on `ZMod 9`) strict multifractal separation `D_∞ < D_2 < D_1 < 1`. -/
theorem syrAbsWeights_strict_separation_two :
    renyiDimInf (syrAbsWeights 1) < renyiDim (syrAbsWeights 1) 2 ∧
      renyiDim (syrAbsWeights 1) 2 < renyiDimOne (syrAbsWeights 1) ∧
      renyiDimOne (syrAbsWeights 1) < 1 := by
  refine renyiDim_strict_separation_of_unnorm
    (by simp [ZMod.card]) (fun x => abs_nonneg _)
    ⟨0, by simp [syrDiff_one_0]⟩ ⟨1, (8 : ℕ), ?_, ?_⟩
  · rw [syrDiff_one_1]; norm_num
  · rw [syrDiff_one_1, syrDiff_one_8]; norm_num

/-- Certified `m = 2` (`Δ_2^2` on `ZMod 9`) strict multifractal separation `D_∞ < D_2 < D_1 < 1`. -/
theorem syrSqWeights_strict_separation_two :
    renyiDimInf (syrSqWeights 1) < renyiDim (syrSqWeights 1) 2 ∧
      renyiDim (syrSqWeights 1) 2 < renyiDimOne (syrSqWeights 1) ∧
      renyiDimOne (syrSqWeights 1) < 1 := by
  refine renyiDim_strict_separation_of_unnorm
    (by simp [ZMod.card]) (fun x => sq_nonneg _)
    ⟨0, by simp [syrDiff_one_0]⟩ ⟨1, (8 : ℕ), ?_, ?_⟩
  · rw [syrDiff_one_1]; norm_num
  · rw [syrDiff_one_1, syrDiff_one_8]; norm_num

/-- Certified `m = 3` (`|Δ_3|` on `ZMod 27`) strict multifractal separation `D_∞ < D_2 < D_1 < 1`. -/
theorem syrAbsWeights_strict_separation_three :
    renyiDimInf (syrAbsWeights 2) < renyiDim (syrAbsWeights 2) 2 ∧
      renyiDim (syrAbsWeights 2) 2 < renyiDimOne (syrAbsWeights 2) ∧
      renyiDimOne (syrAbsWeights 2) < 1 := by
  refine renyiDim_strict_separation_of_unnorm
    (by simp [ZMod.card]) (fun x => abs_nonneg _)
    ⟨0, by simp [syrDiff_two_0]⟩ ⟨1, (26 : ℕ), ?_, ?_⟩
  · rw [syrDiff_two_1]; norm_num
  · rw [syrDiff_two_1, syrDiff_two_26]; norm_num

/-- Certified `m = 3` (`Δ_3^2` on `ZMod 27`) strict multifractal separation `D_∞ < D_2 < D_1 < 1`. -/
theorem syrSqWeights_strict_separation_three :
    renyiDimInf (syrSqWeights 2) < renyiDim (syrSqWeights 2) 2 ∧
      renyiDim (syrSqWeights 2) 2 < renyiDimOne (syrSqWeights 2) ∧
      renyiDimOne (syrSqWeights 2) < 1 := by
  refine renyiDim_strict_separation_of_unnorm
    (by simp [ZMod.card]) (fun x => sq_nonneg _)
    ⟨0, by simp [syrDiff_two_0]⟩ ⟨1, (26 : ℕ), ?_, ?_⟩
  · rw [syrDiff_two_1]; norm_num
  · rw [syrDiff_two_1, syrDiff_two_26]; norm_num

end DiscreteMultifractalSpectrum

/-!
===============================================================================
PART 3: FORWARD-VS-BACKWARD SYRACUSE `KL > 0` (`∀ m ≥ 2`, `[DJ3]`) &
TERNARY INTERMODULATION COLLAPSE (`[DQ2]`)
===============================================================================
-/

section BackwardSyracuseKLAndTernaryShift

/-- Finite Kullback–Leibler divergence `D_KL(p ‖ q) := ∑ i, p i * log (p i / q i)`.
Uses Lean's convention `0 * log 0 = 0`, matching exact zero-contribution on `p i = 0`. -/
noncomputable def klDiv {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i : ι, p i * Real.log (p i / q i)

private lemma klDiv_term_ge_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  by_cases ha0 : a = 0
  · subst ha0
    simp
    exact le_of_lt hb
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hlog : Real.log (b / a) ≤ b / a - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hb hap)
    have hmul : a * Real.log (b / a) ≤ b - a := by
      have h1 := mul_le_mul_of_nonneg_left hlog ha
      have h2 : a * (b / a - 1) = b - a := by field_simp [ne_of_gt hap]
      linarith [h1, h2]
    have hneg : a * Real.log (a / b) = -(a * Real.log (b / a)) := by
      have hinv : a / b = (b / a)⁻¹ := by field_simp [ne_of_gt hap, ne_of_gt hb]
      rw [hinv, Real.log_inv]
      ring
    linarith [hmul, hneg]

private lemma klDiv_term_gt_sub_of_ne {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hne : a ≠ b) :
    a - b < a * Real.log (a / b) := by
  by_cases ha0 : a = 0
  · subst ha0
    simpa using hb
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hba_ne : b / a ≠ 1 := by
      intro h
      exact hne (by
        calc
          a = 1 * a := (one_mul a).symm
          _ = (b / a) * a := by rw [h]
          _ = b := by field_simp [ne_of_gt hap])
    have hlog : Real.log (b / a) < b / a - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hb hap) hba_ne
    have hmul : a * Real.log (b / a) < b - a := by
      have h1 := mul_lt_mul_of_pos_left hlog hap
      have h2 : a * (b / a - 1) = b - a := by field_simp [ne_of_gt hap]
      linarith [h1, h2]
    have hneg : a * Real.log (a / b) = -(a * Real.log (b / a)) := by
      have hinv : a / b = (b / a)⁻¹ := by field_simp [ne_of_gt hap, ne_of_gt hb]
      rw [hinv, Real.log_inv]
      ring
    linarith [hmul, hneg]

/-- **Gibbs' Inequality (`0 ≤ D_KL(p ‖ q)`)**: holds unconditionally for every nonnegative
probability distribution `p` and strictly positive probability distribution `q` on `ι`. -/
theorem klDiv_nonneg {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i, 0 < q i)
    (hp1 : ∑ i : ι, p i = 1) (hq1 : ∑ i : ι, q i = 1) :
    0 ≤ klDiv p q := by
  have hsum : (∑ i : ι, (p i - q i)) ≤ ∑ i : ι, p i * Real.log (p i / q i) :=
    Finset.sum_le_sum fun i _ => klDiv_term_ge_sub (hp0 i) (hq0 i)
  rw [Finset.sum_sub_distrib, hp1, hq1, sub_self] at hsum
  exact hsum

/-- **Strict Gibbs' Separation (`p ≠ q → 0 < D_KL(p ‖ q)`)**. -/
theorem klDiv_pos_of_ne {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i, 0 < q i)
    (hp1 : ∑ i : ι, p i = 1) (hq1 : ∑ i : ι, q i = 1) (hne : p ≠ q) :
    0 < klDiv p q := by
  have hex : ∃ i₀ : ι, p i₀ ≠ q i₀ := by
    by_contra h
    apply hne
    ext i
    by_contra hneq
    exact h ⟨i, hneq⟩
  rcases hex with ⟨i₀, hi₀⟩
  have hsum : (∑ i : ι, (p i - q i)) < ∑ i : ι, p i * Real.log (p i / q i) :=
    Finset.sum_lt_sum (fun i _ => klDiv_term_ge_sub (hp0 i) (hq0 i))
      ⟨i₀, Finset.mem_univ i₀, klDiv_term_gt_sub_of_ne (hp0 i₀) (hq0 i₀) hi₀⟩
  rw [Finset.sum_sub_distrib, hp1, hq1, sub_self] at hsum
  exact hsum

/-- **Exact KL Equality Criterion (`D_KL(p ‖ q) = 0 ↔ p = q`)**. -/
theorem klDiv_eq_zero_iff {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i, 0 < q i)
    (hp1 : ∑ i : ι, p i = 1) (hq1 : ∑ i : ι, q i = 1) :
    klDiv p q = 0 ↔ p = q := by
  constructor
  · intro h0
    by_contra hne
    linarith [klDiv_pos_of_ne hp0 hq0 hp1 hq1 hne]
  · intro heq
    subst heq
    unfold klDiv
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [div_self (ne_of_gt (hq0 i)), Real.log_one, mul_zero]

private lemma four_mul_val_mod_three (n : ℕ) (hn : 1 ≤ n) (y : ZMod (3 ^ n)) :
    ((4 : ZMod (3 ^ n)) * y).val % 3 = y.val % 3 := by
  have hdvd : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
  have hcast : (4 : ZMod (3 ^ n)) * y = ((4 * y.val : ℕ) : ZMod (3 ^ n)) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd]
  omega

/-- Every `3`-multiple residue class carries EXACT ZERO forward Syracuse density (`m ≥ 1`). -/
theorem aSyrDensity_three_dvd_eq_zero (m : ℕ) (hm : 1 ≤ m) (y : ZMod (3 ^ m))
    (hdvd : y.val % 3 = 0) : aSyrDensity 3 m y = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have haOdd3 : Odd 3 := ⟨1, rfl⟩
  let v : ZMod (3 ^ (k + 1)) → ℝ := fun z =>
    if z.val % 3 = 0 then 0 else aSyrDensity 3 (k + 1) z
  have hv : ∀ z : ZMod (3 ^ (k + 1)),
      v z = (2 : ℝ)⁻¹ ^ aOrder 3 * v ((2 : ZMod (3 ^ (k + 1))) ^ aOrder 3 * z) +
        aBranch 3 k (aSyrDensity 3 k) z := by
    intro z
    have h4z : ((2 : ZMod (3 ^ (k + 1))) ^ aOrder 3 * z).val % 3 = z.val % 3 := by
      rw [aOrder_three]
      simpa [show ((2 : ZMod (3 ^ (k + 1))) ^ 2) = 4 by norm_num] using
        four_mul_val_mod_three (k + 1) (by omega) z
    have hfeq := aSyrStep_functional_eq (by decide) haOdd3 k (aSyrDensity 3 k) z
    change aSyrDensity 3 (k + 1) z = _ at hfeq
    dsimp only [v]
    by_cases hz0 : z.val % 3 = 0
    · have hbr0 : aBranch 3 k (aSyrDensity 3 k) z = 0 := by
        rw [aBranch_three_explicit, hz0]
        simp
      rw [hz0, h4z, hz0, hbr0]
      simp
    · simp only [hz0, ↓reduceIte, h4z]
      exact hfeq
  have huniq : aSyrDensity 3 (k + 1) y = v y := by
    change aSyrStep 3 k (aSyrDensity 3 k) y = v y
    exact aSyrStep_eq_of_functional_eq (by decide) haOdd3 k (aSyrDensity 3 k) v hv y
  rw [huniq]
  dsimp only [v]
  simp [hdvd]

private lemma aSyrDensity_three_four_mul_le (k : ℕ) (y : ZMod (3 ^ (k + 1))) :
    (1 / 4 : ℝ) * aSyrDensity 3 (k + 1) (4 * y) ≤ aSyrDensity 3 (k + 1) y := by
  have haOdd3 : Odd 3 := ⟨1, rfl⟩
  have hfeq := aSyrStep_functional_eq (by decide) haOdd3 k (aSyrDensity 3 k) y
  rw [aOrder_three] at hfeq
  have h4 : (2 : ZMod (3 ^ (k + 1))) ^ 2 = 4 := by norm_num
  have h14 : (2 : ℝ)⁻¹ ^ 2 = (1 / 4 : ℝ) := by norm_num
  rw [h4, h14] at hfeq
  have hfeq' : aSyrDensity 3 (k + 1) y =
      (1 / 4 : ℝ) * aSyrDensity 3 (k + 1) (4 * y) + aBranch 3 k (aSyrDensity 3 k) y := hfeq
  have hbr_nonneg : 0 ≤ aBranch 3 k (aSyrDensity 3 k) y := by
    rw [aBranch_three_explicit]
    refine add_nonneg ?_ ?_
    · split_ifs
      · exact mul_nonneg (by norm_num) (aSyrDensity_nonneg (by decide) haOdd3 k _)
      · exact le_rfl
    · split_ifs
      · exact mul_nonneg (by norm_num) (aSyrDensity_nonneg (by decide) haOdd3 k _)
      · exact le_rfl
  linarith

private lemma aBranch_le_aSyrDensity (k : ℕ) (y : ZMod (3 ^ (k + 1))) :
    aBranch 3 k (aSyrDensity 3 k) y ≤ aSyrDensity 3 (k + 1) y := by
  have haOdd3 : Odd 3 := ⟨1, rfl⟩
  have hfeq := aSyrStep_functional_eq (by decide) haOdd3 k (aSyrDensity 3 k) y
  have hfeq' : aSyrDensity 3 (k + 1) y =
      (2 : ℝ)⁻¹ ^ aOrder 3 * aSyrDensity 3 (k + 1) ((2 : ZMod (3 ^ (k + 1))) ^ aOrder 3 * y) +
        aBranch 3 k (aSyrDensity 3 k) y := hfeq
  have hnn := aSyrDensity_nonneg (by decide) haOdd3 (k + 1)
    ((2 : ZMod (3 ^ (k + 1))) ^ aOrder 3 * y)
  have hp_nonneg : 0 ≤ (2 : ℝ)⁻¹ ^ aOrder 3 := by positivity
  linarith [mul_nonneg hp_nonneg hnn]

private lemma four_mul_val_mod_nine (n : ℕ) (hn : 2 ≤ n) (y : ZMod (3 ^ n)) :
    ((4 : ZMod (3 ^ n)) * y).val % 9 = (4 * y.val) % 9 := by
  have hdvd : 9 ∣ 3 ^ n := by
    have : 9 = 3 ^ 2 := by norm_num
    rw [this]
    exact pow_dvd_pow 3 hn
  have hcast : (4 : ZMod (3 ^ n)) * y = ((4 * y.val : ℕ) : ZMod (3 ^ n)) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd]

private lemma aBranch_three_pos_of_mod_nine_one_or_two (m : ℕ)
    (ih : ∀ x : ZMod (3 ^ (m + 1)), x.val % 3 ≠ 0 → 0 < aSyrDensity 3 (m + 1) x)
    (w : ZMod (3 ^ (m + 2))) (hw : w.val % 9 = 1 ∨ w.val % 9 = 2) :
    0 < aBranch 3 (m + 1) (aSyrDensity 3 (m + 1)) w := by
  have hdvd3 : 3 ∣ 3 ^ (m + 1) := dvd_pow_self 3 (by omega)
  rw [aBranch_three_explicit]
  rcases hw with hw1 | hw2
  · have hm3 : w.val % 3 = 1 := by omega
    have hq3 : (w.val / 3) % 3 = 0 := by omega
    have hx_mod : (((4 * (w.val / 3) + 1 : ℕ) : ZMod (3 ^ (m + 1))).val) % 3 ≠ 0 := by
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd3]
      omega
    have hih := ih ((4 * (w.val / 3) + 1 : ℕ) : ZMod (3 ^ (m + 1))) hx_mod
    simp [hm3]
    push_cast at hih
    linarith
  · have hm3 : w.val % 3 = 2 := by omega
    have hq3 : (w.val / 3) % 3 = 0 := by omega
    have hx_mod : (((2 * (w.val / 3) + 1 : ℕ) : ZMod (3 ^ (m + 1))).val) % 3 ≠ 0 := by
      rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd3]
      omega
    have hih := ih ((2 * (w.val / 3) + 1 : ℕ) : ZMod (3 ^ (m + 1))) hx_mod
    simp [hm3]
    push_cast at hih
    linarith

/-- Every `3`-adic unit residue class `(y.val % 3 ≠ 0)` carries STRICTLY POSITIVE forward
Syracuse density (`0 < aSyrDensity 3 m y`) for ALL `m ≥ 1`. -/
theorem aSyrDensity_three_unit_pos :
    ∀ m : ℕ, 1 ≤ m → ∀ y : ZMod (3 ^ m), y.val % 3 ≠ 0 → 0 < aSyrDensity 3 m y := by
  intro m hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  induction n with
  | zero =>
    intro y hy
    rw [aSyrDensity_three_one_eq]
    have hlt : y.val < 3 := by simpa using ZMod.val_lt y
    have hy12 : y.val = 1 ∨ y.val = 2 := by omega
    rcases hy12 with h1 | h2
    · have hz1 : zmodFinEquiv (3 ^ 1) y = ⟨1, by decide⟩ := Fin.ext h1
      rw [hz1]; simp [h1Q]
    · have hz2 : zmodFinEquiv (3 ^ 1) y = ⟨2, by decide⟩ := Fin.ext h2
      rw [hz2]; simp [h1Q]
  | succ k ih =>
    intro y hy
    have hstep1 := aSyrDensity_three_four_mul_le (k + 1) y
    have hstep2 := aSyrDensity_three_four_mul_le (k + 1) (4 * y)
    have hbr0 := aBranch_le_aSyrDensity (k + 1) y
    have hbr1 := aBranch_le_aSyrDensity (k + 1) (4 * y)
    have hbr2 := aBranch_le_aSyrDensity (k + 1) (4 * (4 * y))
    have hm4 : ((4 : ZMod (3 ^ (k + 2))) * y).val % 9 = (4 * (y.val % 9)) % 9 := by
      rw [four_mul_val_mod_nine (k + 2) (by omega) y, Nat.mul_mod 4 y.val 9, show 4 % 9 = 4 by decide]
    have hm16 : ((4 : ZMod (3 ^ (k + 2))) * (4 * y)).val % 9 =
        (4 * ((4 * (y.val % 9)) % 9)) % 9 := by
      rw [four_mul_val_mod_nine (k + 2) (by omega) (4 * y), Nat.mul_mod 4 ((4 * y).val) 9,
        hm4, show 4 % 9 = 4 by decide]
    have hy_mod3 : (y.val % 9) % 3 ≠ 0 := by omega
    have hy_lt9 : y.val % 9 < 9 := Nat.mod_lt _ (by decide)
    have hr_cases :
        y.val % 9 = 1 ∨ y.val % 9 = 2 ∨ y.val % 9 = 4 ∨
        y.val % 9 = 5 ∨ y.val % 9 = 7 ∨ y.val % 9 = 8 := by omega
    have hcase :
        (y.val % 9 = 1 ∨ y.val % 9 = 2) ∨
        (((4 : ZMod (3 ^ (k + 2))) * y).val % 9 = 1 ∨
          ((4 : ZMod (3 ^ (k + 2))) * y).val % 9 = 2) ∨
        (((4 : ZMod (3 ^ (k + 2))) * (4 * y)).val % 9 = 1 ∨
          ((4 : ZMod (3 ^ (k + 2))) * (4 * y)).val % 9 = 2) := by
      rcases hr_cases with hr | hr | hr | hr | hr | hr <;>
        simp [hm4, hm16, hr]
    rcases hcase with h0 | h1 | h2
    · exact lt_of_lt_of_le (aBranch_three_pos_of_mod_nine_one_or_two k (ih (by omega)) y h0) hbr0
    · have hpos := aBranch_three_pos_of_mod_nine_one_or_two k (ih (by omega)) (4 * y) h1
      linarith
    · have hpos := aBranch_three_pos_of_mod_nine_one_or_two k (ih (by omega)) (4 * (4 * y)) h2
      linarith

/-- **Bottleneck Exponential Lower Bound at `x_* = -1 mod 3^m`**:
for ALL `m : ℕ`, `(3 / 2)^m ≤ aSyrDensity 3 m (-1)`. -/
theorem aSyrDensity_three_neg_one_ge (m : ℕ) :
    (3 / 2 : ℝ) ^ m ≤ aSyrDensity 3 m (-1) := by
  induction m with
  | zero =>
    simp [aSyrDensity]
  | succ k ih =>
    have hbr := aBranch_le_aSyrDensity k (-1 : ZMod (3 ^ (k + 1)))
    have hpow_pos : 0 < 3 ^ (k + 1) := pow_pos (by decide) (k + 1)
    have hval : ((-1 : ZMod (3 ^ (k + 1))).val) = 3 ^ (k + 1) - 1 := by
      have : NeZero (3 ^ (k + 1)) := ⟨Nat.ne_of_gt hpow_pos⟩
      have hn1 : (3 ^ (k + 1) - 1 : ℕ) < 3 ^ (k + 1) := by omega
      have hcast : (-1 : ZMod (3 ^ (k + 1))) = ((3 ^ (k + 1) - 1 : ℕ) : ZMod (3 ^ (k + 1))) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self]
        ring
      rw [hcast, ZMod.val_natCast_of_lt hn1]
    have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
    have hmod2 : ((-1 : ZMod (3 ^ (k + 1))).val) % 3 = 2 := by
      rw [hval, h3]
      have hp : 0 < 3 ^ k := pow_pos (by decide) k
      omega
    have hdiv : ((-1 : ZMod (3 ^ (k + 1))).val) / 3 = 3 ^ k - 1 := by
      rw [hval, h3]
      have hp : 0 < 3 ^ k := pow_pos (by decide) k
      omega
    have hpre : (((2 * (((-1 : ZMod (3 ^ (k + 1))).val) / 3) + 1 : ℕ) : ZMod (3 ^ k))) =
        (-1 : ZMod (3 ^ k)) := by
      rw [hdiv]
      have hp : 0 < 3 ^ k := pow_pos (by decide) k
      have h2eq : 2 * (3 ^ k - 1) + 1 = 2 * 3 ^ k - 1 := by omega
      rw [h2eq, Nat.cast_sub (by omega), Nat.cast_mul, ZMod.natCast_self]
      ring
    rw [aBranch_three_explicit, hmod2, hpre] at hbr
    simp only [OfNat.ofNat_ne_one, ↓reduceIte, add_zero] at hbr
    rw [pow_succ']
    exact le_trans (mul_le_mul_of_nonneg_left ih (by norm_num)) hbr

/-- Subtype of `3`-adic unit residue classes `(ℤ/3^m ℤ)^*` (`x.val % 3 ≠ 0`). -/
abbrev UnitMod3 (m : ℕ) := { x : ZMod (3 ^ m) // x.val % 3 ≠ 0 }

instance unitMod3_fintype (m : ℕ) : Fintype (UnitMod3 m) :=
  inferInstanceAs (Fintype { x : ZMod (3 ^ m) // x.val % 3 ≠ 0 })

private def unitMod3Equiv (n : ℕ) : UnitMod3 (n + 1) ≃ ZMod (3 ^ n) × Bool where
  toFun u :=
    ⟨((u.1.val / 3 : ℕ) : ZMod (3 ^ n)), decide (u.1.val % 3 = 1)⟩
  invFun p :=
    ⟨((3 * p.1.val + (if p.2 then 1 else 2) : ℕ) : ZMod (3 ^ (n + 1))), by
      have hlt : 3 * p.1.val + (if p.2 then 1 else 2) < 3 ^ (n + 1) := by
        have hp := ZMod.val_lt p.1
        rw [pow_succ']
        split_ifs <;> omega
      rw [ZMod.val_natCast_of_lt hlt]
      split_ifs <;> omega⟩
  left_inv u := by
    apply Subtype.ext
    have hu_lt : u.1.val < 3 ^ n * 3 :=
      lt_of_lt_of_eq (ZMod.val_lt u.1) (pow_succ 3 n)
    have hq_lt : u.1.val / 3 < 3 ^ n := by omega
    have hu_eq : 3 * ((u.1.val / 3 : ℕ) : ZMod (3 ^ n)).val +
        (if decide (u.1.val % 3 = 1) then 1 else 2) = u.1.val := by
      rw [ZMod.val_natCast_of_lt hq_lt]
      have hne : u.1.val % 3 ≠ 0 := u.2
      by_cases h1 : u.1.val % 3 = 1
      · simp [h1]; omega
      · simp [h1]; omega
    simp only [hu_eq, ZMod.natCast_zmod_val]
  right_inv p := by
    have hlt : 3 * p.1.val + (if p.2 then 1 else 2) < 3 ^ (n + 1) := by
      have hp := ZMod.val_lt p.1
      rw [pow_succ']
      split_ifs <;> omega
    ext
    · simp only [ZMod.val_natCast_of_lt hlt]
      have hdiv : (3 * p.1.val + (if p.2 then 1 else 2)) / 3 = p.1.val := by
        split_ifs <;> omega
      rw [hdiv, ZMod.natCast_zmod_val]
    · simp only [ZMod.val_natCast_of_lt hlt]
      cases p.2 <;> simp

/-- Exact unit group cardinality `|(ℤ/3^m ℤ)^*| = 2 · 3^(m - 1)` for `m ≥ 1`. -/
theorem card_unitMod3 (m : ℕ) (hm : 1 ≤ m) :
    Fintype.card (UnitMod3 m) = 2 * 3 ^ (m - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Fintype.card_congr (unitMod3Equiv n), Fintype.card_prod, ZMod.card, Fintype.card_bool]
  simp [Nat.mul_comm]

/-- Uniform backward Syracuse equilibrium `unifUnits m` on `(ℤ/3^m ℤ)^*` (`[DJ3]`). -/
noncomputable def unifUnits (m : ℕ) : UnitMod3 m → ℝ :=
  fun _ => ((Fintype.card (UnitMod3 m) : ℕ) : ℝ)⁻¹

/-- Forward Syracuse probability density `hSyrUnits m` on `(ℤ/3^m ℤ)^*`. -/
noncomputable def hSyrUnits (m : ℕ) : UnitMod3 m → ℝ :=
  fun u => (3 ^ m : ℝ)⁻¹ * aSyrDensity 3 m u.1

theorem unifUnits_pos (m : ℕ) (hm : 1 ≤ m) (u : UnitMod3 m) : 0 < unifUnits m u := by
  unfold unifUnits
  rw [card_unitMod3 m hm]
  positivity

theorem sum_unifUnits_eq_one (m : ℕ) (hm : 1 ≤ m) :
    ∑ u : UnitMod3 m, unifUnits m u = 1 := by
  unfold unifUnits
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : ((Fintype.card (UnitMod3 m) : ℕ) : ℝ) ≠ 0 := by
    rw [card_unitMod3 m hm]
    positivity
  exact mul_inv_cancel₀ hc

theorem hSyrUnits_pos (m : ℕ) (hm : 1 ≤ m) (u : UnitMod3 m) : 0 < hSyrUnits m u := by
  unfold hSyrUnits
  exact mul_pos (by positivity) (aSyrDensity_three_unit_pos m hm u.1 u.2)

theorem hSyrUnits_nonneg (m : ℕ) (u : UnitMod3 m) : 0 ≤ hSyrUnits m u := by
  unfold hSyrUnits
  have haOdd3 : Odd 3 := ⟨1, rfl⟩
  exact mul_nonneg (by positivity) (aSyrDensity_nonneg (by decide) haOdd3 m u.1)

theorem sum_hSyrUnits_eq_one (m : ℕ) (hm : 1 ≤ m) :
    ∑ u : UnitMod3 m, hSyrUnits m u = 1 := by
  unfold hSyrUnits
  rw [← Finset.mul_sum]
  have hsum_full : ∑ x : ZMod (3 ^ m), aSyrDensity 3 m x = (3 ^ m : ℝ) := by
    have haOdd3 : Odd 3 := ⟨1, rfl⟩
    have havg := aHaarAvg_aSyrDensity_eq_one (by decide) haOdd3 m
    unfold aHaarAvg at havg
    have hne : ((3 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
    have havg' : ((3 ^ m : ℕ) : ℝ)⁻¹ * ∑ y : ZMod (3 ^ m), aSyrDensity 3 m y = 1 := by
      simpa using havg
    have heq := ((inv_mul_eq_one₀ hne).mp havg').symm
    push_cast at heq
    exact heq
  have hsplit : ∑ x : ZMod (3 ^ m), aSyrDensity 3 m x =
      ∑ u : UnitMod3 m, aSyrDensity 3 m u.1 := by
    have hadd := Fintype.sum_subtype_add_sum_subtype
      (fun x : ZMod (3 ^ m) => x.val % 3 ≠ 0) (fun x => aSyrDensity 3 m x)
    have hzero : ∑ u : { x : ZMod (3 ^ m) // ¬ x.val % 3 ≠ 0 }, aSyrDensity 3 m u.1 = 0 := by
      refine Finset.sum_eq_zero fun u _ => ?_
      exact aSyrDensity_three_dvd_eq_zero m hm u.1 (not_ne_iff.mp u.2)
    rw [hzero, add_zero] at hadd
    exact hadd.symm
  rw [← hsplit, hsum_full]
  exact inv_mul_cancel₀ (by positivity)

theorem neg_one_val_mod_three_ne_zero (m : ℕ) (hm : 1 ≤ m) :
    ((-1 : ZMod (3 ^ m)).val) % 3 ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hpow_pos : 0 < 3 ^ (k + 1) := pow_pos (by decide) (k + 1)
  have : NeZero (3 ^ (k + 1)) := ⟨Nat.ne_of_gt hpow_pos⟩
  have hval : ((-1 : ZMod (3 ^ (k + 1))).val) = 3 ^ (k + 1) - 1 := by
    have hn1 : 3 ^ (k + 1) - 1 < 3 ^ (k + 1) := by omega
    have hcast : (-1 : ZMod (3 ^ (k + 1))) = ((3 ^ (k + 1) - 1 : ℕ) : ZMod (3 ^ (k + 1))) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]
      ring
    rw [hcast, ZMod.val_natCast_of_lt hn1]
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  have hp : 0 < 3 ^ k := pow_pos (by decide) k
  rw [hval, h3]
  omega

/-- Canonical `3`-adic unit `-1 mod 3^m` (`= 3^m - 1`, fixed point of `(3x + 1)/2`) for `m ≥ 1`. -/
def unitNegOne (m : ℕ) (hm : 1 ≤ m) : UnitMod3 m :=
  ⟨-1, neg_one_val_mod_three_ne_zero m hm⟩

private lemma two_pow_lt_three_pow {k : ℕ} (hk : 1 ≤ k) : 2 ^ k < 3 ^ k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction r with
  | zero => decide
  | succ t ih =>
    rw [show 1 + (t + 1) = (1 + t) + 1 by omega, pow_succ, pow_succ]
    omega

/-- **Exponential Skew at `x_* = -1 mod 3^m` (`[DJ3]`)**:
for EVERY `m ≥ 2`, the normalized forward density `hSyrUnits m (-1)` strictly exceeds the
uniform backward equilibrium `unifUnits m (-1) = (2 · 3^(m-1))⁻¹` (`≥ 2⁻ᵐ`). -/
theorem hSyrUnits_negOne_gt_unif (m : ℕ) (hm : 2 ≤ m) :
    unifUnits m (unitNegOne m (by omega)) < hSyrUnits m (unitNegOne m (by omega)) := by
  have hm1 : 1 ≤ m := by omega
  unfold unifUnits hSyrUnits unitNegOne
  rw [card_unitMod3 m hm1]
  change ((2 * 3 ^ (m - 1) : ℕ) : ℝ)⁻¹ < (3 ^ m : ℝ)⁻¹ * aSyrDensity 3 m (-1)
  have hpow_ge : (3 / 2 : ℝ) ^ m ≤ aSyrDensity 3 m (-1) := aSyrDensity_three_neg_one_ge m
  have hlower : ((2 ^ m : ℕ) : ℝ)⁻¹ ≤ (3 ^ m : ℝ)⁻¹ * aSyrDensity 3 m (-1) := by
    have hmul : (3 ^ m : ℝ)⁻¹ * (3 / 2 : ℝ) ^ m ≤ (3 ^ m : ℝ)⁻¹ * aSyrDensity 3 m (-1) :=
      mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    have heq : (3 ^ m : ℝ)⁻¹ * (3 / 2 : ℝ) ^ m = ((2 ^ m : ℕ) : ℝ)⁻¹ := by
      push_cast
      rw [div_pow]
      field_simp
    linarith [hmul, heq]
  have h2m_eq : 2 ^ m = 2 * 2 ^ (m - 1) := by
    have hm_succ : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm_succ, pow_succ']
  have hlt_nat : 2 ^ m < 2 * 3 ^ (m - 1) := by
    rw [h2m_eq]
    have hpow := two_pow_lt_three_pow (k := m - 1) (by omega)
    omega
  have hlt_real : ((2 ^ m : ℕ) : ℝ) < ((2 * 3 ^ (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast hlt_nat
  have hinv_lt : ((2 * 3 ^ (m - 1) : ℕ) : ℝ)⁻¹ < ((2 ^ m : ℕ) : ℝ)⁻¹ :=
    inv_strictAnti₀ (by positivity) hlt_real
  exact lt_of_lt_of_le hinv_lt hlower

/-- **Unconditional Forward-vs-Backward Syracuse `KL > 0` Separation (`∀ m ≥ 2`, `[DJ3]`)**:
`D_KL(Unif((ℤ/3^m ℤ)^*) ‖ h_m^{Syr}) > 0` identically for EVERY `m ≥ 2`. -/
theorem syracuse_klDiv_pos (m : ℕ) (hm : 2 ≤ m) :
    0 < klDiv (unifUnits m) (hSyrUnits m) := by
  refine klDiv_pos_of_ne (fun u => le_of_lt (unifUnits_pos m (by omega) u))
    (hSyrUnits_pos m (by omega)) (sum_unifUnits_eq_one m (by omega))
    (sum_hSyrUnits_eq_one m (by omega)) ?_
  intro heq
  have hlt := hSyrUnits_negOne_gt_unif m hm
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- **Reverse KL Divergence Separation (`D_KL(h_m^{Syr} ‖ Unif((ℤ/3^m ℤ)^*)) > 0` for ALL `m ≥ 2`)**. -/
theorem syracuse_klDiv_rev_pos (m : ℕ) (hm : 2 ≤ m) :
    0 < klDiv (hSyrUnits m) (unifUnits m) := by
  refine klDiv_pos_of_ne (fun u => hSyrUnits_nonneg m u)
    (unifUnits_pos m (by omega)) (sum_hSyrUnits_eq_one m (by omega))
    (sum_unifUnits_eq_one m (by omega)) ?_
  intro heq
  have hlt := hSyrUnits_negOne_gt_unif m hm
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- Certified `m = 2` bottleneck witness on `(ℤ/9ℤ)^*`:
`h_2^{Syr}(-1) = 22 / 63 > 1 / 6 = unifUnits 2 (-1)`. -/
theorem hSyrUnits_two_negOne_witness :
    unifUnits 2 (unitNegOne 2 (by decide)) = 1 / 6 ∧
      hSyrUnits 2 (unitNegOne 2 (by decide)) = 22 / 63 := by
  constructor
  · unfold unifUnits
    rw [card_unitMod3 2 (by decide)]
    norm_num
  · unfold hSyrUnits unitNegOne
    change (3 ^ 2 : ℝ)⁻¹ * aSyrDensity 3 2 (-1) = 22 / 63
    have hneg : (-1 : ZMod (3 ^ 2)) = ((8 : ℕ) : ZMod (3 ^ 2)) := by decide
    rw [hneg, aSyrDensity_three_two_eq]
    have hz8 : zmodFinEquiv (3 ^ 2) ((8 : ℕ) : ZMod (3 ^ 2)) = ⟨8, by decide⟩ := by
      apply Fin.ext; simp [zmodFinEquiv]; decide
    rw [hz8]
    simp [h2Q]
    norm_num

/-- **3-Adic Shift Collapse (`[DQ2]`)**:
any ternary intermodulation shift `b · 3^m` vanishes under projection `projThree m : ZMod (3^(m+1)) →+* ZMod (3^m)`. -/
theorem projThree_ternary_shift (m : ℕ) (b : ℤ) (r : ZMod (3 ^ (m + 1))) :
    projThree m ((b : ZMod (3 ^ (m + 1))) * (3 : ZMod (3 ^ (m + 1))) ^ m + r) =
      projThree m r := by
  have hzero : projThree m ((3 : ZMod (3 ^ (m + 1))) ^ m) = 0 := by
    rw [map_pow]
    have h3 : projThree m (3 : ZMod (3 ^ (m + 1))) = ((3 : ℕ) : ZMod (3 ^ m)) :=
      map_natCast _ 3
    rw [h3, ← Nat.cast_pow, ZMod.natCast_self]
  rw [map_add, map_mul, hzero, mul_zero, zero_add]

/-- Signed ternary shift collapse `projThree m (-(b · 3^m + r)) = -projThree m r`. -/
theorem projThree_neg_ternary_shift (m : ℕ) (b : ℤ) (r : ZMod (3 ^ (m + 1))) :
    projThree m (-((b : ZMod (3 ^ (m + 1))) * (3 : ZMod (3 ^ (m + 1))) ^ m + r)) =
      -(projThree m r) := by
  rw [map_neg, projThree_ternary_shift]

/-- **3-Adic Fourier Decoupling (`[DQ2]`)**:
evaluating `syrCharFun (m + 1)` at `3 * (b · 3^m + r)` eliminates the ternary shift `b · 3^m`
completely and projects onto `syrCharFun m (projThree m r)`. -/
theorem syrCharFun_ternary_three_mul (m : ℕ) (b : ℤ) (r : ZMod (3 ^ (m + 1))) :
    syrCharFun (m + 1) (3 * ((b : ZMod (3 ^ (m + 1))) * (3 : ZMod (3 ^ (m + 1))) ^ m + r)) =
      syrCharFun m (projThree m r) := by
  rw [syrCharFun_three_mul, projThree_ternary_shift]

/-- Negative-sign characteristic function `c_m(q) := E[e(-q x)] = syrCharFun m (-q)`. -/
noncomputable def syrNegCharFun (m : ℕ) (q : ZMod (3 ^ m)) : ℂ :=
  syrCharFun m (-q)

/-- Exact two-term negative-sign Fourier feed equation `c_m(2q) = (1/2) c_m(q) + (1/2) e(-q) c_m(3q)`. -/
theorem syrNegCharFun_two_mul (m : ℕ) (q : ZMod (3 ^ m)) :
    syrNegCharFun m (2 * q) =
      (1 / 2 : ℂ) * syrNegCharFun m q +
        (1 / 2 : ℂ) * e3 m (-q) * syrNegCharFun m (3 * q) := by
  unfold syrNegCharFun
  rw [show -(2 * q) = 2 * (-q) by ring, syrCharFun_two_mul, show 3 * (-q) = -(3 * q) by ring]

/-- Exact scale-projection identity `c_{m+1}(3q) = c_m(projThree m q)`. -/
theorem syrNegCharFun_three_mul (m : ℕ) (q : ZMod (3 ^ (m + 1))) :
    syrNegCharFun (m + 1) (3 * q) = syrNegCharFun m (projThree m q) := by
  unfold syrNegCharFun
  rw [show -(3 * q) = 3 * (-q) by ring, syrCharFun_three_mul, map_neg]

/-- **Exact Ternary Intermodulation Feeding Law (`[DQ2]`)**:
for any coarse shift `b : ℤ`, sign `s : ℤ`, and binary dyadic octave `j : ℕ` (`q := b · 3^m + s · 2^j`),
stepping `j → j + 1` satisfies
`c_{m+1}(2b · 3^m + s · 2^{j+1}) = (1/2) c_{m+1}(q) + (1/2) e(-q) c_m(projThree m (s · 2^j))`,
and `‖e(-b · 3^m)‖ = 1`: the `b · 3^m` ternary shift rotates the phase by a cube root of unity
without attenuating `c_m(projThree m (s · 2^j))`. -/
theorem syrNegCharFun_ternary_intermod_feed (m j : ℕ) (b s : ℤ) :
    let q : ZMod (3 ^ (m + 1)) :=
      (b : ZMod (3 ^ (m + 1))) * (3 : ZMod (3 ^ (m + 1))) ^ m +
        (s : ZMod (3 ^ (m + 1))) * (2 : ZMod (3 ^ (m + 1))) ^ j
    syrNegCharFun (m + 1)
        (((2 * b : ℤ) : ZMod (3 ^ (m + 1))) * (3 : ZMod (3 ^ (m + 1))) ^ m +
          (s : ZMod (3 ^ (m + 1))) * (2 : ZMod (3 ^ (m + 1))) ^ (j + 1)) =
      (1 / 2 : ℂ) * syrNegCharFun (m + 1) q +
        (1 / 2 : ℂ) * e3 (m + 1) (-q) *
          syrNegCharFun m (projThree m ((s : ZMod (3 ^ (m + 1))) * (2 : ZMod (3 ^ (m + 1))) ^ j)) ∧
    e3 (m + 1) (-q) =
      e3 (m + 1) (-((b : ZMod (3 ^ (m + 1))) * (3 : ZMod (3 ^ (m + 1))) ^ m)) *
        e3 (m + 1) (-((s : ZMod (3 ^ (m + 1))) * (2 : ZMod (3 ^ (m + 1))) ^ j)) ∧
    ‖e3 (m + 1) (-((b : ZMod (3 ^ (m + 1))) * (3 : ZMod (3 ^ (m + 1))) ^ m))‖ = 1 := by
  dsimp only
  set q : ZMod (3 ^ (m + 1)) :=
    (b : ZMod (3 ^ (m + 1))) * (3 : ZMod (3 ^ (m + 1))) ^ m +
      (s : ZMod (3 ^ (m + 1))) * (2 : ZMod (3 ^ (m + 1))) ^ j
  have h2q :
      (((2 * b : ℤ) : ZMod (3 ^ (m + 1))) * (3 : ZMod (3 ^ (m + 1))) ^ m +
          (s : ZMod (3 ^ (m + 1))) * (2 : ZMod (3 ^ (m + 1))) ^ (j + 1)) =
        2 * q := by
    dsimp only [q]
    push_cast
    rw [pow_succ']
    ring
  refine ⟨?_, ?_, e3_norm _ _⟩
  · rw [h2q, syrNegCharFun_two_mul, syrNegCharFun_three_mul, projThree_ternary_shift]
  · dsimp only [q]
    rw [neg_add, e3_add]

end BackwardSyracuseKLAndTernaryShift

/-!
===============================================================================
PART 4: MASTER CAPSTONE
===============================================================================
-/

/-- **Master Theorem (`RealQuadraticGlidersMultifractalTauAndBackwardSyracuseKL`)**:
Unconditional synthesis of the four pillars from Reports `DJ`, `DP`, and `DQ`:
1. **Real `ℤ[√+5] mod 2` & Imaginary `ℤ[√-13] mod 3` Gliders (`[DQ3]`)**:
   closed-form two-step recurrences, all four fixed points `b ∈ {-4, -3, -2, -1}` in
   `ℤ[√+5] mod 2`, odd antisymmetry `T_Z13 (-z) = -T_Z13 z`, and unbounded exponential
   norm divergence (`b ≥ 0 ∨ b ≤ -5` in `ℤ[√+5]`; `5 ≤ a` in `ℤ[√-13]`).
2. **Discrete Multifractal `Z(q)` Hölder-Convexity, Legendre `τ(q)`, & Moment Gap (`[DP2]`, `[DQ2]`)**:
   universal Cauchy–Schwarz midpoint convexity, exact Legendre duality, universal hierarchy
   `D_∞ ≤ D_2 ≤ D_1 ≤ 1`, and certified strict separation `D_∞ < D_2 < D_1 < 1` for `|Δ_m|`
   and `Δ_m^2` at `a = 3, m = 2, 3`.
3. **Backward Syracuse `KL > 0` (`∀ m ≥ 2`, `[DJ3]`) & Ternary Intermodulation Collapse (`[DQ2]`)**:
   finite Gibbs inequality `klDiv_eq_zero_iff`, exact `3`-adic non-unit positivity vs
   `3`-multiple vanishing, exponential bottleneck at `-1 mod 3^m` forcing `0 < klDiv (unifUnits m) (hSyrUnits m)`
   and `0 < klDiv (hSyrUnits m) (unifUnits m)` for ALL `m ≥ 2`, plus exact ternary shift collapse
   onto binary rays through `(1/2) e(-q) c_m(projThree m (s · 2^j))`. -/
theorem real_quadratic_gliders_multifractal_tau_and_kl_master :
    (∀ b : ℤ, T_Sqrt5^[2] (-7, b) = (-7, b + b.fdiv 4 + 1)) ∧
    (∀ b : ℤ, T_Sqrt5^[2] (-7, b) = (-7, b) ↔ b ∈ ({-4, -3, -2, -1} : Set ℤ)) ∧
    (∀ b : ℤ, 0 ≤ b ∨ b ≤ -5 →
      ∀ M : ℤ, ∃ k : ℕ, M < |normSqrt5 (T_Sqrt5^[k] (-7, b))|) ∧
    (∀ z : ℤ × ℤ, T_Z13 (-z) = -T_Z13 z) ∧
    (∀ a : ℤ, 5 ≤ a →
      ∀ M : ℤ, ∃ k : ℕ, M < normZ13 (T_Z13^[k] (a, 1))) ∧
    (∀ {ι : Type} [Fintype ι] (w : ι → ℝ) (p r : ℝ),
      (multifractalZ w ((p + r) / 2)) ^ 2 ≤ multifractalZ w p * multifractalZ w r) ∧
    (renyiDimInf (syrAbsWeights 1) < renyiDim (syrAbsWeights 1) 2 ∧
      renyiDim (syrAbsWeights 1) 2 < renyiDimOne (syrAbsWeights 1) ∧
      renyiDimOne (syrAbsWeights 1) < 1) ∧
    (renyiDimInf (syrAbsWeights 2) < renyiDim (syrAbsWeights 2) 2 ∧
      renyiDim (syrAbsWeights 2) 2 < renyiDimOne (syrAbsWeights 2) ∧
      renyiDimOne (syrAbsWeights 2) < 1) ∧
    (∀ m : ℕ, 2 ≤ m →
      0 < klDiv (unifUnits m) (hSyrUnits m) ∧
        0 < klDiv (hSyrUnits m) (unifUnits m)) ∧
    (∀ m j : ℕ, ∀ b s : ℤ,
      let q : ZMod (3 ^ (m + 1)) :=
        (b : ZMod (3 ^ (m + 1))) * (3 : ZMod (3 ^ (m + 1))) ^ m +
          (s : ZMod (3 ^ (m + 1))) * (2 : ZMod (3 ^ (m + 1))) ^ j
      syrNegCharFun (m + 1)
          (((2 * b : ℤ) : ZMod (3 ^ (m + 1))) * (3 : ZMod (3 ^ (m + 1))) ^ m +
            (s : ZMod (3 ^ (m + 1))) * (2 : ZMod (3 ^ (m + 1))) ^ (j + 1)) =
        (1 / 2 : ℂ) * syrNegCharFun (m + 1) q +
          (1 / 2 : ℂ) * e3 (m + 1) (-q) *
            syrNegCharFun m (projThree m ((s : ZMod (3 ^ (m + 1))) * (2 : ZMod (3 ^ (m + 1))) ^ j))) :=
  ⟨t_sqrt5_two_step_formula, t_sqrt5_spine_fixed_iff,
    fun _ hb M => let ⟨k, hk⟩ := (t_sqrt5_glider_unbounded hb).2 M; ⟨2 * k, hk.2⟩,
    t_z13_neg, fun _ ha M => let ⟨k, hk⟩ := (t_z13_glider_unbounded ha).2 M; ⟨4 * k, hk⟩,
    fun w p r => multifractalZ_midpoint_convex w p r,
    syrAbsWeights_strict_separation_two,
    syrAbsWeights_strict_separation_three,
    fun m hm => ⟨syracuse_klDiv_pos m hm, syracuse_klDiv_rev_pos m hm⟩,
    fun m j b s => (syrNegCharFun_ternary_intermod_feed m j b s).1⟩

end RealQuadraticGlidersMultifractalTauAndBackwardSyracuseKL

end