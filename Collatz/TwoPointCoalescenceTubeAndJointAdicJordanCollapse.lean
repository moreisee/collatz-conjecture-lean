module

public import Collatz.Core
public import Collatz.Terras
public import Collatz.StoppingTimeEquality
public import Collatz.NilpotentModularMixingAndAdicBiasDuality
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Point `D_t = 0` Coalescence Tube, All-`(K, M)` Inductive Adic Nilpotence, and Joint `(2^K · 3^M · p)` Jordan Collapse

This standalone module unifies four structural phenomena from Reports `[FM]`–`[FQ]`:

1. **Part 1 — Unconditional `D_t = 0` Coalescence Tube & `2^t > 3^o Δ` Phase Transition (`[FO2] + [FQ2]`)**:
   - Exact difference law `2^t ((T_c^t a : ℤ) - T_c^t b) = 3^{o_a} a - 3^{o_b} b + (c_a - c_b)`.
   - On `D_t = o_a - o_b = 0`: leading-term factorization `3^o (a - b)` and threshold vanishing
     `3^o |a - b| < 2^t ⇒ |(T_c^t a : ℝ) - T_c^t b| < 1 + |c_a - c_b| / 2^t`
     (and integer bound `≤ 1 + |c_a - c_b| / 2^t`, with strict zero-carry uniqueness `c_a = c_b ⇒ a = b`).
   - On `D_t ≠ 0`: exact Diophantine gap equation `3^{o_a} a + c_a = 3^{o_b} b + c_b`, asymmetric
     lower bound `2^t (T_c^t a - T_c^t b) > 3^{o_b} (3a - b - 2^t)`, and symmetric pre-attractor
     no-collision dichotomy `3 min(a,b) ≥ max(a,b) + 2^t ⇒ T_c^t a ≠ T_c^t b`.

2. **Part 2 — General ALL-`K` `2`-Adic & ALL-`M` `3`-Adic Inductive Nilpotence (`[FM1]` + `U · V`)**:
   - Universal rank-1 `U · V` collapse engine `uv_collapse_step` and `Matrix.rank` certificate helper
     `exactRank_of_factor_inv`.
   - **`terrasMatQ_collapse_all_K` (`∀ K ≥ 1`)**: exact forward Terras matrix `terrasMatQ K` (`2^K × 2^K`),
     inductive `L * R` factorization, exact `k`-step closed form for ALL `k ≤ K`, rank-1 collapse
     `(terrasMatQ K)^K = unifRankOneMat (2^K)`, `(terrasMatQ K - unif)^K = 0`, strict lower bound
     `(T_K - unif)^k ≠ 0` (`∀ k < K`), and exact `Matrix.rank ((T_K)^k) = 2^{K - k}`.
   - **`dyadicBitKer_collapse_all_K` (`∀ K ≥ 1`)**: inductive collapse of `dyadicBitKer 3 K` on odd
     residues `(ℤ/2^K ℤ)^×` in `K - 1` steps for ALL `K ≥ 1`.
   - **`krasikovFwdMat_collapse_all_M` (`∀ M ≥ 1`)**: inductive `3`-adic `U_M · V_M` collapse of
     `krasikovFwdMat M` on `(ℤ/3^M ℤ)^×` in `M` steps for ALL `M ≥ 1`, matching `π_3, π_9, π_{27}`.
   - **`jointBitModKer_collapse_all_KM` (`∀ K ≥ 1, M ≥ 1`)**: exact collapse of `jointBitModKer K M`
     to `outerOne π_{K,M}` in `K + M - 1` steps for ALL `K ≥ 1, M ≥ 1`.

3. **Part 3 — Multi-Digit Strict Jordan Index `K + M - 1 > max(K, M)`, Rank Sequences, Flush-Horizon Clusters, & `mod (2^K · 3^M · p)` Lift Invariance (`[FN1] + [FO1] + [FQ1]`)**.

4. **Part 4 — Master Capstone**: `two_point_coalescence_tube_and_joint_adic_jordan_master`.
-/

@[expose] public section

namespace Collatz

namespace TwoPointCoalescenceTubeAndJointAdicJordanCollapse

open Collatz.NilpotentModularMixingAndAdicBiasDuality

/-! ## Part 1: Unconditional `D_t = 0` Coalescence Tube & `2^t > 3^o Δ` Phase Transition -/

/-- Exact compressed Collatz two-point affine difference identity:
`2^t * (compIter t a - compIter t b) = 3^(o_a) * a - 3^(o_b) * b + (c_a - c_b)`. -/
theorem compIter_sub_exact (t a b : ℕ) :
    (2 : ℤ) ^ t * ((compIter t a : ℤ) - (compIter t b : ℤ)) =
      (3 : ℤ) ^ compOddCount t a * (a : ℤ) - (3 : ℤ) ^ compOddCount t b * (b : ℤ) +
        ((compConst t a : ℤ) - (compConst t b : ℤ)) := by
  have ha : (2 : ℤ) ^ t * (compIter t a : ℤ) =
      (3 : ℤ) ^ compOddCount t a * (a : ℤ) + (compConst t a : ℤ) := by
    exact_mod_cast comp_affine t a
  have hb : (2 : ℤ) ^ t * (compIter t b : ℤ) =
      (3 : ℤ) ^ compOddCount t b * (b : ℤ) + (compConst t b : ℤ) := by
    exact_mod_cast comp_affine t b
  linarith

/-- **Unconditional `D_t = 0` Coalescence Tube & `2^t > 3^o Δ` Threshold Theorem (`[FO2] + [FQ2]`)**:
When `compOddCount t a = compOddCount t b = o` (`D_t = 0`):
1. Exact leading-term cancellation `2^t * (a_t - b_t) = 3^o * (a - b) + (c_a - c_b)`.
2. Unconditional separation bound `|a_t - b_t| ≤ (3^o / 2^t) |a - b| + |c_a - c_b| / 2^t`.
3. Whenever `3^o |a - b| < 2^t` (`2^t > 3^o Δ`):
   - the amplified initial separation vanishes strictly (`(3^o / 2^t) |a - b| < 1`),
   - `|(T_c^t a : ℝ) - T_c^t b| < 1 + |c_a - c_b| / 2^t` and
     `|(T_c^t a : ℤ) - T_c^t b| ≤ 1 + |c_a - c_b| / 2^t`,
   - and equal carries `c_a = c_b` force `a = b` when `compIter t a = compIter t b`. -/
theorem compIter_tube_of_oddCount_eq {t a b : ℕ} (hD : compOddCount t a = compOddCount t b) :
    let o := compOddCount t a
    ((2 : ℤ) ^ t * ((compIter t a : ℤ) - (compIter t b : ℤ)) =
      (3 : ℤ) ^ o * ((a : ℤ) - (b : ℤ)) + ((compConst t a : ℤ) - (compConst t b : ℤ))) ∧
    (|(compIter t a : ℝ) - (compIter t b : ℝ)| ≤
      (3 : ℝ) ^ o / (2 : ℝ) ^ t * |(a : ℝ) - (b : ℝ)| +
        |(compConst t a : ℝ) - (compConst t b : ℝ)| / (2 : ℝ) ^ t) ∧
    ((3 : ℤ) ^ o * |(a : ℤ) - (b : ℤ)| < (2 : ℤ) ^ t →
      ((3 : ℝ) ^ o / (2 : ℝ) ^ t * |(a : ℝ) - (b : ℝ)| < 1) ∧
      (|(compIter t a : ℝ) - (compIter t b : ℝ)| <
        1 + |(compConst t a : ℝ) - (compConst t b : ℝ)| / (2 : ℝ) ^ t) ∧
      (|(compIter t a : ℤ) - (compIter t b : ℤ)| ≤
        1 + |(compConst t a : ℤ) - (compConst t b : ℤ)| / (2 : ℤ) ^ t) ∧
      (compConst t a = compConst t b → a = b)) := by
  intro o
  have hexact : (2 : ℤ) ^ t * ((compIter t a : ℤ) - (compIter t b : ℤ)) =
      (3 : ℤ) ^ o * ((a : ℤ) - (b : ℤ)) + ((compConst t a : ℤ) - (compConst t b : ℤ)) := by
    have h := compIter_sub_exact t a b
    rw [← hD] at h
    dsimp only [o]
    linarith
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hexactR : (2 : ℝ) ^ t * ((compIter t a : ℝ) - (compIter t b : ℝ)) =
      (3 : ℝ) ^ o * ((a : ℝ) - (b : ℝ)) + ((compConst t a : ℝ) - (compConst t b : ℝ)) := by
    exact_mod_cast hexact
  have hdivR : (compIter t a : ℝ) - (compIter t b : ℝ) =
      (3 : ℝ) ^ o / (2 : ℝ) ^ t * ((a : ℝ) - (b : ℝ)) +
        ((compConst t a : ℝ) - (compConst t b : ℝ)) / (2 : ℝ) ^ t := by
    field_simp [h2t_pos.ne']
    linarith
  have htri : |(compIter t a : ℝ) - (compIter t b : ℝ)| ≤
      (3 : ℝ) ^ o / (2 : ℝ) ^ t * |(a : ℝ) - (b : ℝ)| +
        |(compConst t a : ℝ) - (compConst t b : ℝ)| / (2 : ℝ) ^ t := by
    rw [hdivR]
    calc |((3 : ℝ) ^ o / (2 : ℝ) ^ t * ((a : ℝ) - (b : ℝ)) +
            ((compConst t a : ℝ) - (compConst t b : ℝ)) / (2 : ℝ) ^ t)|
        ≤ |(3 : ℝ) ^ o / (2 : ℝ) ^ t * ((a : ℝ) - (b : ℝ))| +
            |((compConst t a : ℝ) - (compConst t b : ℝ)) / (2 : ℝ) ^ t| := abs_add_le _ _
      _ = (3 : ℝ) ^ o / (2 : ℝ) ^ t * |(a : ℝ) - (b : ℝ)| +
            |(compConst t a : ℝ) - (compConst t b : ℝ)| / (2 : ℝ) ^ t := by
          rw [abs_mul, abs_of_nonneg (by positivity), abs_div, abs_of_pos h2t_pos]
  refine ⟨hexact, htri, fun hthresh => ?_⟩
  have hthreshR : (3 : ℝ) ^ o * |(a : ℝ) - (b : ℝ)| < (2 : ℝ) ^ t := by
    exact_mod_cast hthresh
  have hamp : (3 : ℝ) ^ o / (2 : ℝ) ^ t * |(a : ℝ) - (b : ℝ)| < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one h2t_pos]
    exact hthreshR
  have hreal_lt : |(compIter t a : ℝ) - (compIter t b : ℝ)| <
      1 + |(compConst t a : ℝ) - (compConst t b : ℝ)| / (2 : ℝ) ^ t := by
    linarith
  have h2tZ_pos : (0 : ℤ) < (2 : ℤ) ^ t := by positivity
  have habsZ : (2 : ℤ) ^ t * |(compIter t a : ℤ) - (compIter t b : ℤ)| <
      (2 : ℤ) ^ t + |(compConst t a : ℤ) - (compConst t b : ℤ)| := by
    have hm := congrArg abs hexact
    rw [abs_mul, abs_of_pos h2tZ_pos] at hm
    have h1 := abs_add_le ((3 : ℤ) ^ o * ((a : ℤ) - (b : ℤ)))
      ((compConst t a : ℤ) - (compConst t b : ℤ))
    have h3o_nn : (0 : ℤ) ≤ (3 : ℤ) ^ o := pow_nonneg (by norm_num) o
    rw [abs_mul, abs_of_nonneg h3o_nn] at h1
    linarith
  have hint_le : |(compIter t a : ℤ) - (compIter t b : ℤ)| ≤
      1 + |(compConst t a : ℤ) - (compConst t b : ℤ)| / (2 : ℤ) ^ t := by
    set d : ℤ := |(compIter t a : ℤ) - (compIter t b : ℤ)|
    set c : ℤ := |(compConst t a : ℤ) - (compConst t b : ℤ)|
    set q : ℤ := (2 : ℤ) ^ t
    have hrem : c < q * (c / q + 1) := by
      have hdm := Int.mul_ediv_add_emod c q
      have hmod := Int.emod_lt_of_pos c h2tZ_pos
      nlinarith
    have hmul : q * d < q * (1 + c / q + 1) := by nlinarith
    have hlt : d < 1 + c / q + 1 := lt_of_mul_lt_mul_left hmul h2tZ_pos.le
    omega
  have hcarry : compConst t a = compConst t b → a = b := by
    intro hce
    rw [hce, sub_self, add_zero] at hexact
    have hdvd : (2 : ℤ) ^ t ∣ (3 : ℤ) ^ o * ((a : ℤ) - (b : ℤ)) :=
      ⟨(compIter t a : ℤ) - (compIter t b : ℤ), hexact.symm⟩
    have hzero : (3 : ℤ) ^ o * ((a : ℤ) - (b : ℤ)) = 0 := by
      rcases hdvd with ⟨k, hk⟩
      have hab : |(3 : ℤ) ^ o * ((a : ℤ) - (b : ℤ))| = (2 : ℤ) ^ t * |k| := by
        rw [hk, abs_mul, abs_of_pos h2tZ_pos]
      have hk0 : |k| = 0 := by
        have h3o_nn : (0 : ℤ) ≤ (3 : ℤ) ^ o := pow_nonneg (by norm_num) o
        rw [abs_mul, abs_of_nonneg h3o_nn] at hab
        nlinarith [abs_nonneg k]
      have hk' : k = 0 := abs_eq_zero.mp hk0
      rw [hk, hk', mul_zero]
    have h3ne : (3 : ℤ) ^ o ≠ 0 := by positivity
    have hab0 : (a : ℤ) - (b : ℤ) = 0 := (mul_eq_zero.mp hzero).resolve_left h3ne
    omega
  exact ⟨hamp, hreal_lt, hint_le, hcarry⟩

/-- Exact real-logarithm dyadic crossing threshold (`[FO2]`: `t* ≈ 2 L ln 2 / ln(4/3)`):
`(3^o · Δ < 2^t) ↔ o ln 3 + ln Δ < t ln 2`, and on balanced `t = 2*o, Δ = 2^L`,
`3^o · 2^L < 2^(2o) ↔ L · ln 2 / ln(4/3) < o`. -/
theorem compIter_log_crossing_threshold (o t L : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ((3 : ℝ) ^ o * Δ < (2 : ℝ) ^ t ↔
      (o : ℝ) * Real.log 3 + Real.log Δ < (t : ℝ) * Real.log 2) ∧
    ((3 : ℝ) ^ o * (2 : ℝ) ^ L < (2 : ℝ) ^ (2 * o) ↔
      (L : ℝ) * Real.log 2 / Real.log (4 / 3 : ℝ) < (o : ℝ)) := by
  have hp1 : 0 < (3 : ℝ) ^ o * Δ := by positivity
  have h1 : (3 : ℝ) ^ o * Δ < (2 : ℝ) ^ t ↔
      (o : ℝ) * Real.log 3 + Real.log Δ < (t : ℝ) * Real.log 2 := by
    rw [← Real.log_lt_log_iff hp1 (by positivity)]
    rw [Real.log_mul (by positivity) hΔ.ne', Real.log_pow, Real.log_pow]
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.log_pow]
    norm_num
  have h2 : (3 : ℝ) ^ o * (2 : ℝ) ^ L < (2 : ℝ) ^ (2 * o) ↔
      (L : ℝ) * Real.log 2 / Real.log (4 / 3 : ℝ) < (o : ℝ) := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    rw [div_lt_iff₀ h43_pos, hlog43]
    constructor <;> intro h <;> linarith
  exact ⟨h1, h2⟩

/-- **Rigorous `D_t ≠ 0` Separation & No-Collision Dichotomy (`[FQ2]`)**:
Whenever `o_a ≠ o_b`:
1. Collision at step `t` forces the exact Diophantine equation `3^{o_a} a + c_a = 3^{o_b} b + c_b`.
2. When `o_b + 1 ≤ o_a`, `2^t (compIter t a - compIter t b) > 3^{o_b} (3a - b - 2^t)` strictly,
   so `b + 2^t ≤ 3a` makes `compIter t a > compIter t b` (impossible to coalesce!), with real gap
   `(compIter t a : ℝ) - compIter t b > (3^{o_b} / 2^t) (3a - b - 2^t)`.
3. Symmetrically, for ANY `a, b` with `compOddCount t a ≠ compOddCount t b` and
   `2^t + max a b ≤ 3 * min a b` (e.g. `|a - b| ≤ a / 2` and `2^t ≤ a / 2`), `compIter t a ≠ compIter t b`
   and `|(compIter t a : ℝ) - compIter t b| > (3^{min o_a o_b} / 2^t) (3 min(a,b) - max(a,b) - 2^t)`. -/
theorem compIter_nonZero_D_gap_dichotomy (t a b : ℕ) :
    (compIter t a = compIter t b →
      3 ^ compOddCount t a * a + compConst t a = 3 ^ compOddCount t b * b + compConst t b) ∧
    (compOddCount t b + 1 ≤ compOddCount t a →
      ((3 : ℤ) ^ compOddCount t b * (3 * (a : ℤ) - (b : ℤ) - (2 : ℤ) ^ t) <
        (2 : ℤ) ^ t * ((compIter t a : ℤ) - (compIter t b : ℤ))) ∧
      ((3 : ℝ) ^ compOddCount t b / (2 : ℝ) ^ t * (3 * (a : ℝ) - (b : ℝ) - (2 : ℝ) ^ t) <
        (compIter t a : ℝ) - (compIter t b : ℝ)) ∧
      (b + 2 ^ t ≤ 3 * a → compIter t b < compIter t a)) ∧
    (compOddCount t a ≠ compOddCount t b → 2 ^ t + max a b ≤ 3 * min a b →
      compIter t a ≠ compIter t b ∧
      (3 : ℝ) ^ min (compOddCount t a) (compOddCount t b) / (2 : ℝ) ^ t *
        (3 * (min a b : ℝ) - (max a b : ℝ) - (2 : ℝ) ^ t) <
        |(compIter t a : ℝ) - (compIter t b : ℝ)|) := by
  have hcol : compIter t a = compIter t b →
      3 ^ compOddCount t a * a + compConst t a = 3 ^ compOddCount t b * b + compConst t b := by
    intro h
    unfold compIter at h
    rw [← comp_affine t a, ← comp_affine t b, h]
  have hasym : ∀ x y : ℕ, compOddCount t y + 1 ≤ compOddCount t x →
      ((3 : ℤ) ^ compOddCount t y * (3 * (x : ℤ) - (y : ℤ) - (2 : ℤ) ^ t) <
        (2 : ℤ) ^ t * ((compIter t x : ℤ) - (compIter t y : ℤ))) ∧
      ((3 : ℝ) ^ compOddCount t y / (2 : ℝ) ^ t * (3 * (x : ℝ) - (y : ℝ) - (2 : ℝ) ^ t) <
        (compIter t x : ℝ) - (compIter t y : ℝ)) ∧
      (y + 2 ^ t ≤ 3 * x → compIter t y < compIter t x) := by
    intro x y hle
    have hpow3 : (3 : ℤ) * (3 : ℤ) ^ compOddCount t y ≤ (3 : ℤ) ^ compOddCount t x := by
      have : 3 * 3 ^ compOddCount t y ≤ 3 ^ compOddCount t x := by
        rw [← Nat.pow_succ']
        exact Nat.pow_le_pow_right (by decide) hle
      exact_mod_cast this
    have hc_lt : (compConst t y : ℤ) < (3 : ℤ) ^ compOddCount t y * (2 : ℤ) ^ t := by
      exact_mod_cast compConst_lt_three_pow_mul_two_pow t y
    have hex := compIter_sub_exact t x y
    have h3x : (3 : ℤ) * (3 : ℤ) ^ compOddCount t y * (x : ℤ) ≤
        (3 : ℤ) ^ compOddCount t x * (x : ℤ) := by nlinarith
    have hgapZ : (3 : ℤ) ^ compOddCount t y * (3 * (x : ℤ) - (y : ℤ) - (2 : ℤ) ^ t) <
        (2 : ℤ) ^ t * ((compIter t x : ℤ) - (compIter t y : ℤ)) := by
      have hcx : (0 : ℤ) ≤ compConst t x := Int.natCast_nonneg _
      nlinarith
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have hgapR : (3 : ℝ) ^ compOddCount t y / (2 : ℝ) ^ t * (3 * (x : ℝ) - (y : ℝ) - (2 : ℝ) ^ t) <
        (compIter t x : ℝ) - (compIter t y : ℝ) := by
      have hgR : (3 : ℝ) ^ compOddCount t y * (3 * (x : ℝ) - (y : ℝ) - (2 : ℝ) ^ t) <
          (2 : ℝ) ^ t * ((compIter t x : ℝ) - (compIter t y : ℝ)) := by exact_mod_cast hgapZ
      rw [div_mul_eq_mul_div, div_lt_iff₀ h2t_pos]
      linarith
    have hno : y + 2 ^ t ≤ 3 * x → compIter t y < compIter t x := by
      intro hxy
      have hxyZ : (y : ℤ) + (2 : ℤ) ^ t ≤ 3 * (x : ℤ) := by exact_mod_cast hxy
      have hnonneg : (0 : ℤ) ≤ (3 : ℤ) ^ compOddCount t y * (3 * (x : ℤ) - (y : ℤ) - (2 : ℤ) ^ t) := by
        have hsub : (0 : ℤ) ≤ 3 * (x : ℤ) - (y : ℤ) - (2 : ℤ) ^ t := by linarith
        exact mul_nonneg (pow_nonneg (by norm_num) _) hsub
      have hmul_pos : (0 : ℤ) < (2 : ℤ) ^ t * ((compIter t x : ℤ) - (compIter t y : ℤ)) := by
        linarith
      have h2tp : (0 : ℤ) < (2 : ℤ) ^ t := by positivity
      have hdiff_pos : (0 : ℤ) < (compIter t x : ℤ) - (compIter t y : ℤ) :=
        pos_of_mul_pos_right hmul_pos h2tp.le
      omega
    exact ⟨hgapZ, hgapR, hno⟩
  refine ⟨hcol, hasym a b, fun hne hdom => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep := hasym b a hlt
    have hmin_eq : min (compOddCount t a) (compOddCount t b) = compOddCount t a :=
      min_eq_left hlt.le
    have hba : a + 2 ^ t ≤ 3 * b := by
      have ha_le : a ≤ max a b := le_max_left a b
      have hb_ge : min a b ≤ b := min_le_right a b
      omega
    have hstrict := hstep.2.2 hba
    have hrhs : (3 : ℝ) ^ min (compOddCount t a) (compOddCount t b) / (2 : ℝ) ^ t *
        (3 * (min a b : ℝ) - (max a b : ℝ) - (2 : ℝ) ^ t) ≤
        (3 : ℝ) ^ compOddCount t a / (2 : ℝ) ^ t * (3 * (b : ℝ) - (a : ℝ) - (2 : ℝ) ^ t) := by
      rw [hmin_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : min (a : ℝ) (b : ℝ) ≤ (b : ℝ) := min_le_right (a : ℝ) (b : ℝ)
      have h2 : (a : ℝ) ≤ max (a : ℝ) (b : ℝ) := le_max_left (a : ℝ) (b : ℝ)
      linarith
    have habs : |(compIter t a : ℝ) - (compIter t b : ℝ)| =
        (compIter t b : ℝ) - (compIter t a : ℝ) := by
      rw [abs_sub_comm, abs_of_pos]
      have : (compIter t a : ℝ) < compIter t b := by exact_mod_cast hstrict
      linarith
    rw [habs]
    exact ⟨ne_of_lt hstrict, lt_of_le_of_lt hrhs hstep.2.1⟩
  · have hstep := hasym a b hgt
    have hmin_eq : min (compOddCount t a) (compOddCount t b) = compOddCount t b :=
      min_eq_right hgt.le
    have hab : b + 2 ^ t ≤ 3 * a := by
      have hb_le : b ≤ max a b := le_max_right a b
      have ha_ge : min a b ≤ a := min_le_left a b
      omega
    have hstrict := hstep.2.2 hab
    have hrhs : (3 : ℝ) ^ min (compOddCount t a) (compOddCount t b) / (2 : ℝ) ^ t *
        (3 * (min a b : ℝ) - (max a b : ℝ) - (2 : ℝ) ^ t) ≤
        (3 : ℝ) ^ compOddCount t b / (2 : ℝ) ^ t * (3 * (a : ℝ) - (b : ℝ) - (2 : ℝ) ^ t) := by
      rw [hmin_eq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : min (a : ℝ) (b : ℝ) ≤ (a : ℝ) := min_le_left (a : ℝ) (b : ℝ)
      have h2 : (b : ℝ) ≤ max (a : ℝ) (b : ℝ) := le_max_right (a : ℝ) (b : ℝ)
      linarith
    have habs : |(compIter t a : ℝ) - (compIter t b : ℝ)| =
        (compIter t a : ℝ) - (compIter t b : ℝ) := by
      rw [abs_of_pos]
      have : (compIter t b : ℝ) < compIter t a := by exact_mod_cast hstrict
      linarith
    rw [habs]
    exact ⟨(ne_of_lt hstrict).symm, lt_of_le_of_lt hrhs hstep.2.1⟩

/-! ## Part 2: Universal Rank-1 `U · V` Infrastructure & All-`K` / All-`M` Nilpotence -/

/-- Rank-1 matrix `1 ⊗ π` over `ℚ` with every row equal to `π`. -/
def outerOne {n : Type*} [Fintype n] (v : n → ℚ) : Matrix n n ℚ :=
  Matrix.of fun _ j => v j

theorem rowStoch_mul_outerOne {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (U : Matrix m n ℚ) (π : k → ℚ) (hU : ∀ i, ∑ r, U i r = 1) :
    U * (Matrix.of fun (_ : n) j => π j) = Matrix.of fun _ j => π j := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, ← Finset.sum_mul, hU i, one_mul]

theorem outerOne_mul_eq {n k : Type*} [Fintype n] [Fintype k] (v : n → ℚ) (M : Matrix n k ℚ) :
    outerOne v * M = Matrix.of fun _ j => Matrix.vecMul v M j := by
  ext i j
  simp only [Matrix.mul_apply, outerOne, Matrix.of_apply, Matrix.vecMul, dotProduct]

theorem outerOne_rank_le_one {N : ℕ} (v : Fin N → ℚ) :
    (outerOne v).rank ≤ 1 := by
  let L : Matrix (Fin N) (Fin 1) ℚ := Matrix.of fun _ _ => 1
  let R : Matrix (Fin 1) (Fin N) ℚ := Matrix.of fun _ j => v j
  have hfac : outerOne v = L * R := by
    ext i j
    simp [outerOne, L, R, Matrix.mul_apply]
  rw [hfac]
  exact le_trans (Matrix.rank_mul_le L R) (le_trans (min_le_right _ _) (Matrix.rank_le_height R))

/-- General rank-1 idempotent expansion theorem: if `A * E = E`, `E * A = E`, and `E * E = E`,
then `(A - E) ^ k = A ^ k - E` for all `k ≥ 1`; in particular `A ^ M = E` implies `(A - E) ^ M = 0`. -/
theorem pow_sub_eq_of_idemp {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [Ring R] {A E : Matrix n n R}
    (hAE : A * E = E) (hEA : E * A = E) (hEE : E * E = E) :
    (∀ k : ℕ, 1 ≤ k → (A - E) ^ k = A ^ k - E) ∧
    (∀ M : ℕ, 1 ≤ M → A ^ M = E → (A - E) ^ M = 0) := by
  have hpowAE : ∀ k : ℕ, A ^ k * E = E := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, hAE, ih]
  have hpow : ∀ k : ℕ, 1 ≤ k → (A - E) ^ k = A ^ k - E := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
        cases k with
        | zero => simp
        | succ k' =>
            have hk' : 1 ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le k')
            rw [pow_succ, ih hk', pow_succ]
            calc (A ^ (k' + 1) - E) * (A - E)
                = A ^ (k' + 1) * A - A ^ (k' + 1) * E - E * A + E * E := by noncomm_ring
              _ = A ^ (k' + 1) * A - E - E + E := by rw [hpowAE (k' + 1), hEA, hEE]
              _ = A ^ (k' + 1) * A - E := by abel
  refine ⟨hpow, fun M hM hAM => ?_⟩
  rw [hpow M hM, hAM, sub_self]

theorem pow_sub_outerOne_of_rowSum {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℚ} {π : n → ℚ} (hrow : ∀ i, ∑ j, A i j = 1) {M : ℕ} (hM : 1 ≤ M)
    (hpow : A ^ M = outerOne π) :
    (Matrix.vecMul π A = π) ∧
    (∑ j, π j = 1) ∧
    (∀ k : ℕ, 1 ≤ k → (A - outerOne π) ^ k = A ^ k - outerOne π) ∧
    ((A - outerOne π) ^ M = 0) := by
  have hAE : A * outerOne π = outerOne π := by
    ext i j
    simp only [Matrix.mul_apply, outerOne, Matrix.of_apply, ← Finset.sum_mul, hrow i, one_mul]
  have hEA : outerOne π * A = outerOne π := by
    calc outerOne π * A
        = A ^ M * A := by rw [hpow]
      _ = A ^ (M + 1) := (pow_succ A M).symm
      _ = A * A ^ M := pow_succ' A M
      _ = A * outerOne π := by rw [hpow]
      _ = outerOne π := hAE
  have hvec : Matrix.vecMul π A = π := by
    ext j
    have i0 : n := Classical.arbitrary n
    have hij := congrArg (fun X => X i0 j) hEA
    simpa only [Matrix.mul_apply, outerOne, Matrix.of_apply, Matrix.vecMul, dotProduct] using hij
  have hsum : ∑ j, π j = 1 := by
    have i0 : n := Classical.arbitrary n
    have hpow_row : ∀ k : ℕ, ∀ x : n, ∑ y : n, (A ^ k) x y = 1 := by
      intro k
      induction k with
      | zero => intro x; simp [Matrix.one_apply]
      | succ k ih =>
          intro x
          rw [pow_succ']
          simp only [Matrix.mul_apply]
          rw [Finset.sum_comm]
          have h1 : ∀ z : n, (∑ y : n, A x z * (A ^ k) z y) = A x z := fun z => by
            rw [← Finset.mul_sum, ih z, mul_one]
          simp_rw [h1, hrow x]
    simpa only [hpow, outerOne, Matrix.of_apply] using hpow_row M i0
  have hEE : outerOne π * outerOne π = outerOne π := by
    ext i j
    simp only [Matrix.mul_apply, outerOne, Matrix.of_apply, ← Finset.sum_mul, hsum, one_mul]
  have hid := pow_sub_eq_of_idemp hAE hEA hEE
  exact ⟨hvec, hsum, hid.1, hid.2 M hM hpow⟩

/-- Associativity lemma for rank factorization `A = U * V`, `V * U = B`:
`(U * V) ^ (t + 1) = U * (V * U) ^ t * V` for all `t : ℕ`. -/
theorem uv_pow_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (U : Matrix m n ℚ) (V : Matrix n m ℚ) (t : ℕ) :
    (U * V) ^ (t + 1) = U * (V * U) ^ t * V := by
  induction t with
  | zero => simp [pow_one]
  | succ t ih =>
      rw [pow_succ, ih]
      simp only [Matrix.mul_assoc, pow_succ]

/-- Universal inductive collapse step via `U · V` factorization:
if `A = U * V`, `V * U = B`, `U` and `V` are non-negative and row-stochastic, and
`B ^ t = outerOne π` with `0 ≤ π` and `∑ π = 1`, then `A ^ (t + 1) = outerOne (π ᵥ* V)` and
`(A - outerOne (π ᵥ* V)) ^ (t + 1) = 0`. -/
theorem uv_collapse_step {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Nonempty m]
    {A : Matrix m m ℚ} {B : Matrix n n ℚ} {U : Matrix m n ℚ} {V : Matrix n m ℚ}
    {π : n → ℚ} {t : ℕ}
    (hUV : A = U * V) (hVU : V * U = B)
    (hU_nn : ∀ i k, 0 ≤ U i k) (hV_nn : ∀ k j, 0 ≤ V k j)
    (hU_row : ∀ i, ∑ k, U i k = 1) (hV_row : ∀ k, ∑ j, V k j = 1)
    (hpi_nn : ∀ k, 0 ≤ π k) (_hpi_sum : ∑ k, π k = 1)
    (hBt : B ^ t = outerOne π) :
    let π' := Matrix.vecMul π V
    (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧
    (∀ j, 0 ≤ π' j) ∧ (∑ j, π' j = 1) ∧
    (A ^ (t + 1) = outerOne π') ∧
    ((A - outerOne π') ^ (t + 1) = 0) := by
  intro π'
  have hAnn : ∀ i j, 0 ≤ A i j := by
    intro i j; rw [hUV]; simp only [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hU_nn i k) (hV_nn k j)
  have hArow : ∀ i, ∑ j, A i j = 1 := by
    intro i; rw [hUV]; simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    have h1 : ∀ k, (∑ j, U i k * V k j) = U i k := fun k => by
      rw [← Finset.mul_sum, hV_row k, mul_one]
    simp_rw [h1, hU_row i]
  have hpi'_nn : ∀ j, 0 ≤ π' j := fun j =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hpi_nn k) (hV_nn k j)
  have hpow : A ^ (t + 1) = outerOne π' := by
    rw [hUV, uv_pow_eq, hVU, hBt]
    calc U * outerOne π * V
        = U * (outerOne π * V) := Matrix.mul_assoc U (outerOne π) V
      _ = U * Matrix.of (fun _ j => π' j) := by rw [outerOne_mul_eq]
      _ = Matrix.of (fun _ j => π' j) := rowStoch_mul_outerOne U π' hU_row
  have hid := pow_sub_outerOne_of_rowSum hArow (Nat.succ_pos t) hpow
  exact ⟨hAnn, hArow, hpi'_nn, hid.2.1, hpow, hid.2.2.2⟩

/-- Universal exact-rank lemma from reduced factorization `A^t = U * W`, `W = L * (rows * W)`,
and `r × r` inverse `(subMat W rows cols) * Inv = 1` when `U` has a left inverse `U_left * U = 1`. -/
theorem exactRank_of_factor_inv {N Np r t : ℕ}
    {A : Matrix (Fin N) (Fin N) ℚ} (U : Matrix (Fin N) (Fin Np) ℚ)
    (U_left : Matrix (Fin Np) (Fin N) ℚ) (W : Matrix (Fin Np) (Fin N) ℚ)
    (L : Matrix (Fin Np) (Fin r) ℚ) (Inv : Matrix (Fin r) (Fin r) ℚ)
    (rows : Fin r → Fin Np) (cols : Fin r → Fin N)
    (hfac : A ^ t = U * W)
    (hUL : U_left * U = 1)
    (hL : W = L * Matrix.of (fun q j => W (rows q) j))
    (hInv : Matrix.of (fun p q => W (rows p) (cols q)) * Inv = 1) :
    (A ^ t).rank = r := by
  let R : Matrix (Fin r) (Fin N) ℚ := Matrix.of fun q j => W (rows q) j
  have hle : (A ^ t).rank ≤ r := by
    rw [hfac, hL, ← Matrix.mul_assoc]
    exact le_trans (Matrix.rank_mul_le (U * L) R)
      (le_trans (min_le_right _ _) (Matrix.rank_le_height R))
  let S : Matrix (Fin r) (Fin N) ℚ :=
    (Matrix.of fun p k => if rows p = k then (1 : ℚ) else 0) * U_left
  let T : Matrix (Fin N) (Fin r) ℚ := Matrix.of fun j q => if cols q = j then (1 : ℚ) else 0
  have hprod : S * (A ^ t) * T * Inv = 1 := by
    have hSA : S * (A ^ t) = R := by
      let P : Matrix (Fin r) (Fin Np) ℚ :=
        Matrix.of fun p k => if rows p = k then (1 : ℚ) else 0
      calc S * (A ^ t)
          = (P * U_left) * (U * W) := by rw [hfac]
        _ = P * ((U_left * U) * W) := by simp only [Matrix.mul_assoc]
        _ = P * W := by rw [hUL, Matrix.one_mul]
        _ = R := by
            ext p j
            simp [P, R, Matrix.mul_apply]
    have hRT : R * T = Matrix.of (fun p q => W (rows p) (cols q)) := by
      ext p q
      simp [Matrix.mul_apply, R, T]
    rw [hSA, hRT, hInv]
  have hge : r ≤ (A ^ t).rank := by
    have h1 : r = (1 : Matrix (Fin r) (Fin r) ℚ).rank := by
      rw [Matrix.rank_one, Fintype.card_fin]
    rw [h1, ← hprod]
    calc (S * A ^ t * T * Inv).rank
        ≤ (S * A ^ t * T).rank := le_trans (Matrix.rank_mul_le _ Inv) (min_le_left _ _)
      _ ≤ (S * A ^ t).rank := le_trans (Matrix.rank_mul_le _ T) (min_le_left _ _)
      _ ≤ (A ^ t).rank := le_trans (Matrix.rank_mul_le S _) (min_le_right _ _)
  exact le_antisymm hle hge

/-! ### Universal ALL-`K ≥ 1` `2`-Adic Terras Forward Nilpotence (`terrasMatQ K`) -/

/-- Exact rational Terras `2`-adic carry-shift transfer matrix `T_K` (`2^K × 2^K` on `ℤ/2^K ℤ`,
for ALL `K : ℕ`). Each residue `x` transitions with probability `1/2` each to
`compStep (x + c * 2^K) % 2^K` (`c ∈ {0, 1}`). -/
def terrasMatQ (K : ℕ) : Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℚ :=
  Matrix.of fun x y =>
    ((if compStep x.val % 2 ^ K = y.val then (1 : ℚ) else 0) +
      (if compStep (x.val + 2 ^ K) % 2 ^ K = y.val then (1 : ℚ) else 0)) / 2

theorem terrasMatQ_nonneg (K : ℕ) (x y : Fin (2 ^ K)) :
    0 ≤ terrasMatQ K x y := by
  unfold terrasMatQ
  simp only [Matrix.of_apply]
  split_ifs <;> norm_num

theorem terrasMatQ_rowSum (K : ℕ) (x : Fin (2 ^ K)) :
    ∑ y : Fin (2 ^ K), terrasMatQ K x y = 1 := by
  unfold terrasMatQ
  simp only [Matrix.of_apply, ← Finset.sum_div, Finset.sum_add_distrib]
  have hs1 : (∑ y : Fin (2 ^ K), if compStep x.val % 2 ^ K = y.val then (1 : ℚ) else 0) = 1 := by
    let y0 : Fin (2 ^ K) := ⟨compStep x.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩
    have hiff : ∀ y : Fin (2 ^ K), (compStep x.val % 2 ^ K = y.val) ↔ y = y0 :=
      fun y => ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
    rw [Finset.sum_congr rfl fun y _ => if_congr (hiff y) rfl rfl]
    simp
  have hs2 : (∑ y : Fin (2 ^ K),
      if compStep (x.val + 2 ^ K) % 2 ^ K = y.val then (1 : ℚ) else 0) = 1 := by
    let y1 : Fin (2 ^ K) := ⟨compStep (x.val + 2 ^ K) % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩
    have hiff : ∀ y : Fin (2 ^ K), (compStep (x.val + 2 ^ K) % 2 ^ K = y.val) ↔ y = y1 :=
      fun y => ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
    rw [Finset.sum_congr rfl fun y _ => if_congr (hiff y) rfl rfl]
    simp
  rw [hs1, hs2]
  norm_num

/-- Left factor `L_K : 2^K × 2^{K-1}` of `terrasMatQ K` (`K ≥ 1`). -/
def terrasLMat (K : ℕ) : Matrix (Fin (2 ^ K)) (Fin (2 ^ (K - 1))) ℚ :=
  Matrix.of fun x z => if compStep x.val % 2 ^ (K - 1) = z.val then 1 else 0

/-- Right factor `R_K : 2^{K-1} × 2^K` of `terrasMatQ K` (`K ≥ 1`), uniform `1/2` over the
two lifts `{z, z + 2^{K-1}}`. -/
def terrasRMat (K : ℕ) : Matrix (Fin (2 ^ (K - 1))) (Fin (2 ^ K)) ℚ :=
  Matrix.of fun z y => if y.val % 2 ^ (K - 1) = z.val then (1 / 2 : ℚ) else 0

private theorem compStep_add_pow_two_pair {K : ℕ} (hK : 1 ≤ K) (x : ℕ) :
    (compStep (x + 2 ^ K) % 2 ^ K = (compStep x + 2 ^ (K - 1)) % 2 ^ K) ∧
    (compStep x % 2 ^ (K - 1) = compStep (x + 2 ^ K) % 2 ^ (K - 1)) := by
  have h2K : 2 ^ K = 2 * 2 ^ (K - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hK, Nat.pow_succ']
  by_cases he : x % 2 = 0
  · have he' : (x + 2 ^ K) % 2 = 0 := by rw [h2K]; omega
    rw [compStep_even he, compStep_even he']
    have hdiv : (x + 2 ^ K) / 2 = x / 2 + 2 ^ (K - 1) := by rw [h2K]; omega
    rw [hdiv]
    refine ⟨rfl, ?_⟩
    rw [Nat.add_mod_right]
  · have ho : x % 2 = 1 := by omega
    have ho' : (x + 2 ^ K) % 2 = 1 := by rw [h2K]; omega
    rw [compStep_odd ho, compStep_odd ho']
    have hdiv : (3 * (x + 2 ^ K) + 1) / 2 = (3 * x + 1) / 2 + 3 * 2 ^ (K - 1) := by
      rw [h2K]; omega
    rw [hdiv]
    have h3 : (3 * x + 1) / 2 + 3 * 2 ^ (K - 1) =
        ((3 * x + 1) / 2 + 2 ^ (K - 1)) + 2 ^ K := by rw [h2K]; ring
    refine ⟨?_, ?_⟩
    · rw [h3, Nat.add_mod_right]
    · have h3' : (3 * x + 1) / 2 + 3 * 2 ^ (K - 1) =
          (3 * x + 1) / 2 + 2 ^ (K - 1) * 3 := by ring
      rw [h3', Nat.add_mul_mod_self_left]

/-- Exact universal `L · R` factorization of `terrasMatQ`:
`terrasMatQ K = terrasLMat K * terrasRMat K` (`∀ K ≥ 1`) AND
`terrasRMat K * terrasLMat K = terrasMatQ (K - 1)` (`∀ K ≥ 2`). -/
theorem terrasMatQ_uv {K : ℕ} (hK : 1 ≤ K) :
    (terrasMatQ K = terrasLMat K * terrasRMat K) ∧
    (2 ≤ K → terrasRMat K * terrasLMat K = terrasMatQ (K - 1)) := by
  have h2K : 2 ^ K = 2 * 2 ^ (K - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hK, Nat.pow_succ']
  have hLR : terrasMatQ K = terrasLMat K * terrasRMat K := by
    ext x y
    unfold terrasMatQ terrasLMat terrasRMat
    simp only [Matrix.mul_apply, Matrix.of_apply]
    let z0 : Fin (2 ^ (K - 1)) := ⟨compStep x.val % 2 ^ (K - 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    have hiff : ∀ z : Fin (2 ^ (K - 1)), (compStep x.val % 2 ^ (K - 1) = z.val) ↔ z = z0 :=
      fun z => ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
    have hsum :
        (∑ z : Fin (2 ^ (K - 1)),
          (if compStep x.val % 2 ^ (K - 1) = z.val then (1 : ℚ) else 0) *
            (if y.val % 2 ^ (K - 1) = z.val then (1 / 2 : ℚ) else 0)) =
          if y.val % 2 ^ (K - 1) = z0.val then (1 / 2 : ℚ) else 0 := by
      have ht : ∀ z : Fin (2 ^ (K - 1)),
          (if compStep x.val % 2 ^ (K - 1) = z.val then (1 : ℚ) else 0) *
            (if y.val % 2 ^ (K - 1) = z.val then (1 / 2 : ℚ) else 0) =
          if z = z0 then (if y.val % 2 ^ (K - 1) = z.val then (1 / 2 : ℚ) else 0) else 0 := by
        intro z
        rw [if_congr (hiff z) rfl rfl]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun z _ => ht z]
      simp
    rw [hsum]
    have hp := compStep_add_pow_two_pair hK x.val
    let a := compStep x.val % 2 ^ K
    have hy : y.val < 2 * 2 ^ (K - 1) := lt_of_lt_of_eq y.isLt h2K
    have haK : a < 2 ^ K := Nat.mod_lt _ (Nat.two_pow_pos K)
    have ha : a < 2 * 2 ^ (K - 1) := lt_of_lt_of_eq haK h2K
    have hmod_sub : a % 2 ^ (K - 1) = compStep x.val % 2 ^ (K - 1) :=
      Nat.mod_mod_of_dvd _ ⟨2, by rw [h2K]; ring⟩
    have ha2 : compStep (x.val + 2 ^ K) % 2 ^ K = (a + 2 ^ (K - 1)) % 2 ^ K := by
      rw [hp.1]
      dsimp only [a]
      have hlt2K : 2 ^ (K - 1) < 2 ^ K := by
        have := Nat.two_pow_pos (K - 1)
        rw [h2K]; omega
      rw [Nat.add_mod, Nat.mod_eq_of_lt hlt2K]
    rw [ha2]
    by_cases hyz : y.val % 2 ^ (K - 1) = z0.val
    · simp only [hyz, ↓reduceIte]
      have hmod_eq : y.val % 2 ^ (K - 1) = a % 2 ^ (K - 1) := by
        rw [hyz]; exact hmod_sub.symm
      have h1_or : a = y.val ∨ (a + 2 ^ (K - 1)) % 2 ^ K = y.val := by
        have hdm1 := Nat.div_add_mod y.val (2 ^ (K - 1))
        have hdm2 := Nat.div_add_mod a (2 ^ (K - 1))
        have hqy : y.val / 2 ^ (K - 1) < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hy)
        have hqa : a / 2 ^ (K - 1) < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ha)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hqy) with hyq | hyq <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hqa) with haq | haq
        · left; rw [hyq, mul_zero, zero_add] at hdm1; rw [haq, mul_zero, zero_add] at hdm2; omega
        · right
          rw [hyq, mul_zero, zero_add] at hdm1
          rw [haq, mul_one] at hdm2
          have hsum_a : a + 2 ^ (K - 1) = y.val + 2 ^ K := by linarith [hdm1, hdm2, h2K]
          rw [hsum_a, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
        · right
          rw [hyq, mul_one] at hdm1
          rw [haq, mul_zero, zero_add] at hdm2
          have hsum_a : a + 2 ^ (K - 1) = y.val := by linarith [hdm1, hdm2]
          rw [hsum_a, Nat.mod_eq_of_lt y.isLt]
        · left
          rw [hyq, mul_one] at hdm1
          rw [haq, mul_one] at hdm2
          omega
      have hne : a ≠ (a + 2 ^ (K - 1)) % 2 ^ K := by
        have hP : 0 < 2 ^ (K - 1) := Nat.two_pow_pos _
        intro h
        have hmod : a % (2 ^ K) = (a + 2 ^ (K - 1)) % (2 ^ K) :=
          (Nat.mod_eq_of_lt haK).trans h
        rcases Nat.lt_or_ge (a + 2 ^ (K - 1)) (2 ^ K) with hlt | hle
        · rw [Nat.mod_eq_of_lt haK, Nat.mod_eq_of_lt hlt] at hmod
          omega
        · have hsub_lt : a + 2 ^ (K - 1) - 2 ^ K < 2 ^ K := by rw [h2K] at haK ⊢; omega
          have heq' : (a + 2 ^ (K - 1)) % 2 ^ K = a + 2 ^ (K - 1) - 2 ^ K := by
            rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hsub_lt]
          have heq2 : a = a + 2 ^ (K - 1) - 2 ^ K := h.trans heq'
          rw [h2K] at hle
          omega
      have ha_def : compStep x.val % 2 ^ K = a := rfl
      rw [ha_def]
      rcases h1_or with h1 | h2
      · have hnot : ¬ ((a + 2 ^ (K - 1)) % 2 ^ K = y.val) := fun hh => hne (h1.trans hh.symm)
        simp only [hnot, ↓reduceIte]
        simp only [h1, ↓reduceIte]; norm_num
      · have hnot : ¬ (a = y.val) := fun hh => hne (hh.trans h2.symm)
        simp only [hnot, ↓reduceIte]
        simp only [h2, ↓reduceIte]; norm_num
    · have ha_def : compStep x.val % 2 ^ K = a := rfl
      rw [ha_def]
      simp only [hyz, ↓reduceIte]
      have hn1 : ¬ (a = y.val) := by
        intro heq; apply hyz; rw [← heq, hmod_sub]
      have hn2 : ¬ ((a + 2 ^ (K - 1)) % 2 ^ K = y.val) := by
        intro heq; apply hyz
        have hmod : ((a + 2 ^ (K - 1)) % 2 ^ K) % 2 ^ (K - 1) = compStep x.val % 2 ^ (K - 1) := by
          rw [Nat.mod_mod_of_dvd _ ⟨2, by rw [h2K]; ring⟩,
            show a + 2 ^ (K - 1) = a + 2 ^ (K - 1) * 1 by ring,
            Nat.add_mul_mod_self_left, hmod_sub]
        rw [← heq, hmod]
      simp only [hn1, hn2, ↓reduceIte]; norm_num
  refine ⟨hLR, fun hK2 => ?_⟩
  ext z w
  unfold terrasRMat terrasLMat terrasMatQ
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have hz_lt : z.val < 2 ^ (K - 1) := z.isLt
  have hp2 : z.val + 2 ^ (K - 1) < 2 ^ K := by rw [h2K]; omega
  let y0 : Fin (2 ^ K) := ⟨z.val, lt_trans hz_lt (by rw [h2K]; omega)⟩
  let y1 : Fin (2 ^ K) := ⟨z.val + 2 ^ (K - 1), hp2⟩
  have hyne : y0 ≠ y1 := by
    intro h
    have hv : y0.val = y1.val := congrArg Fin.val h
    have hpos := Nat.two_pow_pos (K - 1)
    change z.val = z.val + 2 ^ (K - 1) at hv
    omega
  have hdec : ∀ y : Fin (2 ^ K), (y.val % 2 ^ (K - 1) = z.val) ↔ (y = y0 ∨ y = y1) := by
    intro y
    constructor
    · intro hmod
      have hdm := Nat.div_add_mod y.val (2 ^ (K - 1))
      have hyq : y.val / 2 ^ (K - 1) < 2 :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq y.isLt (by rw [h2K]; ring))
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hyq) with hq | hq
      · left; rw [hq, mul_zero, zero_add] at hdm; exact Fin.ext (hdm.symm.trans hmod)
      · right; rw [hq, mul_one, add_comm] at hdm
        exact Fin.ext (hdm.symm.trans (congrArg (· + 2 ^ (K - 1)) hmod))
    · rintro (rfl | rfl)
      · exact Nat.mod_eq_of_lt hz_lt
      · dsimp only [y1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hz_lt]
  have ht : ∀ y : Fin (2 ^ K),
      (if y.val % 2 ^ (K - 1) = z.val then (1 / 2 : ℚ) else 0) *
        (if compStep y.val % 2 ^ (K - 1) = w.val then (1 : ℚ) else 0) =
      if y = y0 ∨ y = y1 then
        (if compStep y.val % 2 ^ (K - 1) = w.val then (1 / 2 : ℚ) else 0) else 0 := by
    intro y
    rw [if_congr (hdec y) rfl rfl]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun y _ => ht y, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun y : Fin (2 ^ K) => y = y0 ∨ y = y1) = {y0, y1} := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
  rw [hfilt, Finset.sum_pair hyne]
  dsimp only [y0, y1]
  split_ifs <;> ring

private theorem compIter_add_pow_two_step {k K x : ℕ} (hk : k ≤ K - 1) (_hK : 1 ≤ K) :
    let o := compOddCount k x
    compParityVec k (x + 2 ^ (K - 1)) = compParityVec k x ∧
    compIter k (x + 2 ^ (K - 1)) = compIter k x + 3 ^ o * 2 ^ (K - 1 - k) := by
  have hsplit : 2 ^ (K - 1) = 2 ^ k * 2 ^ (K - 1 - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [hsplit]
  have hp : compParityVec k (x + 2 ^ k * 2 ^ (K - 1 - k)) = compParityVec k x :=
    compParityVec_add_pow_two k x (2 ^ (K - 1 - k))
  have hi : compIter k (x + 2 ^ k * 2 ^ (K - 1 - k)) =
      compIter k x + 3 ^ compOddCount k x * 2 ^ (K - 1 - k) :=
    compIter_add_pow_two k x (2 ^ (K - 1 - k))
  exact ⟨hp, hi⟩

/-- **Exact Closed-Form `k`-Step Formula for `(terrasMatQ K)^k` (`∀ K ≥ 1, ∀ k ≤ K`)**:
`((terrasMatQ K) ^ k) i j = 2^{-k}` iff `j ≡ compIter k i (mod 2^{K - k})`, and `0` otherwise. -/
theorem terrasMatQ_pow_closed_form {K : ℕ} (hK : 1 ≤ K) :
    ∀ k : ℕ, k ≤ K → ∀ i j : Fin (2 ^ K),
      ((terrasMatQ K) ^ k) i j =
        if j.val % 2 ^ (K - k) = compIter k i.val % 2 ^ (K - k) then 1 / (2 : ℚ) ^ k else 0 := by
  intro k hk
  induction k with
  | zero =>
      intro i j
      simp only [pow_zero, Nat.sub_zero, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt,
        compIter_zero, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hjne : ¬ (j.val = i.val) := fun h => hij (Fin.ext h.symm)
        simp [hij, hjne]
  | succ k ih =>
      have hk_le : k ≤ K - 1 := by omega
      have ihk := ih (by omega)
      intro i j
      rw [pow_succ', Matrix.mul_apply]
      have hpair := compStep_add_pow_two_pair hK i.val
      let z0 : Fin (2 ^ K) := ⟨compStep i.val % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩
      let z1 : Fin (2 ^ K) := ⟨compStep (i.val + 2 ^ K) % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩
      have hzne : z0 ≠ z1 := by
        have hz1_eq : z1.val = (z0.val + 2 ^ (K - 1)) % 2 ^ K := by
          dsimp only [z0, z1]
          rw [hpair.1]
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2K : 2 ^ K = 2 * 2 ^ (K - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hK, Nat.pow_succ']
        have hz0_lt : z0.val < 2 ^ K := z0.isLt
        intro h
        have hv : z0.val = z1.val := congrArg Fin.val h
        rw [hz1_eq] at hv
        have hp2 := Nat.two_pow_pos (K - 1)
        rcases Nat.lt_or_ge (z0.val + 2 ^ (K - 1)) (2 ^ K) with hlt | hle
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have hsub_lt : z0.val + 2 ^ (K - 1) - 2 ^ K < 2 ^ K := by omega
          rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hsub_lt] at hv
          omega
      have ht_only : ∀ z : Fin (2 ^ K),
          terrasMatQ K i z * ((terrasMatQ K) ^ k) z j =
            if z = z0 ∨ z = z1 then (1 / 2 : ℚ) * ((terrasMatQ K) ^ k) z j else 0 := by
        intro z
        unfold terrasMatQ
        simp only [Matrix.of_apply]
        have hiff1 : (compStep i.val % 2 ^ K = z.val) ↔ z = z0 :=
          ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
        have hiff2 : (compStep (i.val + 2 ^ K) % 2 ^ K = z.val) ↔ z = z1 :=
          ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
        rw [if_congr hiff1 rfl rfl, if_congr hiff2 rfl rfl]
        by_cases h1 : z = z0
        · subst h1; simp [hzne]
        · by_cases h2 : z = z1
          · subst h2; simp [hzne.symm]
          · simp [h1, h2]
      rw [Finset.sum_congr rfl fun z _ => ht_only z, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun z : Fin (2 ^ K) => z = z0 ∨ z = z1) = {z0, z1} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
      rw [hfilt, Finset.sum_pair hzne, ihk z0 j, ihk z1 j]
      -- Now use that `compIter k z0` and `compIter k z1` are distinct mod `2^{K-k}` with common mod `2^{K-(k+1)}`
      have hkm1 : K - k = 1 + (K - (k + 1)) := by omega
      have hpow_step : 2 ^ (K - k) = 2 * 2 ^ (K - (k + 1)) := by
        rw [hkm1, pow_add, pow_one]
      have h2K_step : 2 ^ K = 2 ^ (K - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hK, Nat.pow_succ]
      have hz01_rel : z1.val = z0.val + 2 ^ (K - 1) ∨ z0.val = z1.val + 2 ^ (K - 1) := by
        have hz1_eq : z1.val = (z0.val + 2 ^ (K - 1)) % 2 ^ K := by
          dsimp only [z0, z1]
          rw [hpair.1]
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hz0_lt : z0.val < 2 ^ K := z0.isLt
        have hp2 := Nat.two_pow_pos (K - 1)
        rcases Nat.lt_or_ge (z0.val + 2 ^ (K - 1)) (2 ^ K) with hlt | hle
        · left; rw [hz1_eq, Nat.mod_eq_of_lt hlt]
        · right
          have hsub_lt : z0.val + 2 ^ (K - 1) - 2 ^ K < 2 ^ K := by omega
          rw [hz1_eq, Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hsub_lt]
          omega
      -- Both z0 and z1 match compStep i.val modulo 2^{K-1}
      have hcomp_mod_eq : ∀ {M k x : ℕ}, k ≤ M →
          compIter k (x % 2 ^ M) % 2 ^ (M - k) = compIter k x % 2 ^ (M - k) := by
        intro M k x hkM
        have hM_mul : 2 ^ M = 2 ^ k * 2 ^ (M - k) := by
          rw [← pow_add, Nat.add_sub_cancel' hkM]
        have hx_eq : x = x % 2 ^ M + 2 ^ k * (2 ^ (M - k) * (x / 2 ^ M)) := by
          have hdm := (Nat.mod_add_div x (2 ^ M)).symm
          conv_lhs => rw [hdm]
          rw [hM_mul, mul_assoc]
        have hcomp_add := compIter_add_pow_two k (x % 2 ^ M) (2 ^ (M - k) * (x / 2 ^ M))
        change compIter k (x % 2 ^ M + 2 ^ k * (2 ^ (M - k) * (x / 2 ^ M))) =
          compIter k (x % 2 ^ M) + 3 ^ compOddCount k (x % 2 ^ M) * (2 ^ (M - k) * (x / 2 ^ M)) at hcomp_add
        conv_rhs => rw [hx_eq, hcomp_add]
        have hmul_assoc : 3 ^ compOddCount k (x % 2 ^ M) * (2 ^ (M - k) * (x / 2 ^ M)) =
            2 ^ (M - k) * (3 ^ compOddCount k (x % 2 ^ M) * (x / 2 ^ M)) := by ring
        rw [hmul_assoc, Nat.add_mul_mod_self_left]
      let H := 2 ^ (K - (k + 1))
      have hH_pos : 0 < H := Nat.two_pow_pos _
      have h2H : 2 ^ (K - k) = 2 * H := hpow_step
      have hK1k : K - 1 - k = K - (k + 1) := by omega
      have hcomp_z0_H : compIter k z0.val % H = compIter (k + 1) i.val % H := by
        dsimp only [z0]
        have hstep := hcomp_mod_eq (M := K) (k := k) (x := compStep i.val) (by omega)
        have hdvd_H : H ∣ 2 ^ (K - k) := ⟨2, by rw [h2H]; ring⟩
        calc compIter k (compStep i.val % 2 ^ K) % H
            = (compIter k (compStep i.val % 2 ^ K) % 2 ^ (K - k)) % H :=
                (Nat.mod_mod_of_dvd _ hdvd_H).symm
          _ = (compIter k (compStep i.val) % 2 ^ (K - k)) % H := by rw [hstep]
          _ = compIter k (compStep i.val) % H := Nat.mod_mod_of_dvd _ hdvd_H
          _ = compIter (k + 1) i.val % H := by rw [← compIter_succ]
      have hpow3_odd : ∀ m : ℕ, 3 ^ m % 2 = 1 := by
        intro m; induction m with | zero => rfl | succ m hm => rw [pow_succ]; omega
      have hdecomp : ∀ u : ℕ, u % (2 * H) = u % H + H * ((u / H) % 2) := fun u => by
        have hu2 := Nat.div_add_mod u H
        have hu3 := Nat.div_add_mod (u / H) 2
        have hdiff : u = (u % H + H * ((u / H) % 2)) + (2 * H) * ((u / H) / 2) := by
          calc u = H * (u / H) + u % H := hu2.symm
            _ = H * (2 * ((u / H) / 2) + (u / H) % 2) + u % H := by rw [hu3]
            _ = (u % H + H * ((u / H) % 2)) + (2 * H) * ((u / H) / 2) := by ring
        have hlt_lhs : u % H + H * ((u / H) % 2) < 2 * H := by
          have h1 := Nat.mod_lt u hH_pos
          have h2 : (u / H) % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
          nlinarith
        conv_lhs => rw [hdiff]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_lhs]
      have hq_eq : ∀ u : ℕ, (u % (2 * H)) / H = (u / H) % 2 := fun u => by
        rw [hdecomp u, add_comm (u % H), Nat.mul_add_div hH_pos,
          Nat.div_eq_of_lt (Nat.mod_lt u hH_pos), add_zero]
      have hz_diff : compIter k z0.val % H = compIter k z1.val % H ∧
          compIter k z0.val % (2 * H) ≠ compIter k z1.val % (2 * H) := by
        rcases hz01_rel with hz1 | hz0
        · have hs := compIter_add_pow_two_step (x := z0.val) (K := K) hk_le hK
          rw [← hz1] at hs
          have h3o := hpow3_odd (compOddCount k z0.val)
          rw [hs.2, hK1k]
          have h1 : (compIter k z0.val + 3 ^ compOddCount k z0.val * H) % H = compIter k z0.val % H := by
            have heq : compIter k z0.val + 3 ^ compOddCount k z0.val * H =
                compIter k z0.val + H * 3 ^ compOddCount k z0.val := by ring
            rw [heq, Nat.add_mul_mod_self_left]
          refine ⟨h1.symm, fun hne => ?_⟩
          have hne' := congrArg (· / H) hne
          rw [hq_eq, hq_eq, Nat.add_mul_div_right _ _ hH_pos] at hne'
          omega
        · have hs := compIter_add_pow_two_step (x := z1.val) (K := K) hk_le hK
          rw [← hz0] at hs
          have h3o := hpow3_odd (compOddCount k z1.val)
          rw [hs.2, hK1k]
          have h1 : (compIter k z1.val + 3 ^ compOddCount k z1.val * H) % H = compIter k z1.val % H := by
            have heq : compIter k z1.val + 3 ^ compOddCount k z1.val * H =
                compIter k z1.val + H * 3 ^ compOddCount k z1.val := by ring
            rw [heq, Nat.add_mul_mod_self_left]
          refine ⟨h1, fun hne => ?_⟩
          have hne' := congrArg (· / H) hne
          rw [hq_eq, hq_eq, Nat.add_mul_div_right _ _ hH_pos] at hne'
          omega
      have hdich : ∀ r a b : ℕ, a % H = b % H → a % (2 * H) ≠ b % (2 * H) →
          ¬ (r % (2 * H) = a % (2 * H) ∧ r % (2 * H) = b % (2 * H)) ∧
          ((r % (2 * H) = a % (2 * H) ∨ r % (2 * H) = b % (2 * H)) ↔ r % H = a % H) := by
        intro r a b hab hne2
        refine ⟨fun ⟨h1, h2⟩ => hne2 (h1.symm.trans h2), ?_⟩
        have hr_d := hdecomp r
        have ha_d := hdecomp a
        have hb_d := hdecomp b
        rw [hab] at ha_d
        have hpar_r : (r / H) % 2 = 0 ∨ (r / H) % 2 = 1 :=
          Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide)))
        have hpar_a : (a / H) % 2 = 0 ∨ (a / H) % 2 = 1 :=
          Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide)))
        have hpar_b : (b / H) % 2 = 0 ∨ (b / H) % 2 = 1 :=
          Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide)))
        constructor
        · rintro (h | h)
          · have h1 := congrArg (· % H) h
            rw [Nat.mod_mod_of_dvd _ ⟨2, mul_comm 2 H⟩, Nat.mod_mod_of_dvd _ ⟨2, mul_comm 2 H⟩] at h1
            exact h1
          · have h1 := congrArg (· % H) h
            rw [Nat.mod_mod_of_dvd _ ⟨2, mul_comm 2 H⟩, Nat.mod_mod_of_dvd _ ⟨2, mul_comm 2 H⟩] at h1
            exact h1.trans hab.symm
        · intro hr
          rw [hr, hab] at hr_d
          rcases hpar_r with hrr | hrr <;> rcases hpar_a with haa | haa <;> rcases hpar_b with hbb | hbb
          · left; rw [hr_d, ha_d, hrr, haa]
          · left; rw [hr_d, ha_d, hrr, haa]
          · right; rw [hr_d, hb_d, hrr, hbb]
          · exfalso; apply hne2; rw [ha_d, hb_d, haa, hbb]
          · exfalso; apply hne2; rw [ha_d, hb_d, haa, hbb]
          · right; rw [hr_d, hb_d, hrr, hbb]
          · left; rw [hr_d, ha_d, hrr, haa]
          · left; rw [hr_d, ha_d, hrr, haa]
      have hpair_d := hdich j.val (compIter k z0.val) (compIter k z1.val) hz_diff.1 hz_diff.2
      rw [h2H]
      have hc0 := hpair_d.2
      rw [hcomp_z0_H] at hc0
      have hrhs_H : 2 ^ (K - (k + 1)) = H := rfl
      change (1 / 2 : ℚ) * (if j.val % (2 * H) = compIter k z0.val % (2 * H) then 1 / (2 : ℚ) ^ k else 0) +
          (1 / 2 : ℚ) * (if j.val % (2 * H) = compIter k z1.val % (2 * H) then 1 / (2 : ℚ) ^ k else 0) =
        if j.val % H = compIter (k + 1) i.val % H then 1 / (2 : ℚ) ^ (k + 1) else 0
      by_cases h1 : j.val % (2 * H) = compIter k z0.val % (2 * H)
      · have h2 : ¬ (j.val % (2 * H) = compIter k z1.val % (2 * H)) :=
          fun hc => hpair_d.1 ⟨h1, hc⟩
        have hj : j.val % H = compIter (k + 1) i.val % H := hc0.mp (Or.inl h1)
        have hne1 : compIter k z0.val % (2 * H) ≠ compIter k z1.val % (2 * H) := hz_diff.2
        simp only [h1, hj, hne1, ↓reduceIte]
        rw [pow_succ']
        have h2ne : (2 : ℚ) ^ k ≠ 0 := by positivity
        field_simp [h2ne]
        ring
      · by_cases h2 : j.val % (2 * H) = compIter k z1.val % (2 * H)
        · have hj : j.val % H = compIter (k + 1) i.val % H := hc0.mp (Or.inr h2)
          have hne2 : compIter k z1.val % (2 * H) ≠ compIter k z0.val % (2 * H) := hz_diff.2.symm
          simp only [h2, hj, hne2, ↓reduceIte]
          rw [pow_succ']
          have h2ne : (2 : ℚ) ^ k ≠ 0 := by positivity
          field_simp [h2ne]
          ring
        · have hj : ¬ (j.val % H = compIter (k + 1) i.val % H) := fun hh => by
            rcases hc0.mpr hh with c1 | c2
            · exact h1 c1
            · exact h2 c2
          simp only [h1, h2, hj, ↓reduceIte]
          ring

private theorem compIter_two_pow_mul (k w : ℕ) : compIter k (2 ^ k * w) = w := by
  induction k with
  | zero => simp [compIter_zero]
  | succ k ih =>
      rw [compIter_succ, pow_succ', mul_assoc]
      have hev : (2 * (2 ^ k * w)) % 2 = 0 := by omega
      rw [compStep_even hev, Nat.mul_div_right _ (by decide), ih]

/-- **Universal ALL-`K ≥ 1` `2`-Adic Terras Forward Collapse Theorem (`[FM1]` Generalized)**:
For EVERY `K ≥ 1`:
1. `terrasMatQ K` is non-negative and row-stochastic (`∀ i, ∑ j, terrasMatQ K i j = 1`),
2. `(terrasMatQ K) ^ K = unifRankOneMat (2 ^ K)` and `(terrasMatQ K - unifRankOneMat (2 ^ K)) ^ K = 0`,
3. Strict nilpotent index `K`: `∀ k < K, (terrasMatQ K - unifRankOneMat (2 ^ K)) ^ k ≠ 0`,
4. Exact rank decay: `∀ k ≤ K, ((terrasMatQ K) ^ k).rank = 2 ^ (K - k)`. -/
theorem terrasMatQ_collapse_all_K {K : ℕ} (hK : 1 ≤ K) :
    (∀ i j, 0 ≤ terrasMatQ K i j) ∧
    (∀ i, ∑ j, terrasMatQ K i j = 1) ∧
    ((terrasMatQ K) ^ K = unifRankOneMat (2 ^ K)) ∧
    ((terrasMatQ K - unifRankOneMat (2 ^ K)) ^ K = 0) ∧
    (∀ k : ℕ, k < K → (terrasMatQ K - unifRankOneMat (2 ^ K)) ^ k ≠ 0) ∧
    (∀ k : ℕ, k ≤ K → ((terrasMatQ K) ^ k).rank = 2 ^ (K - k)) := by
  have hunif : (terrasMatQ K) ^ K = unifRankOneMat (2 ^ K) := by
    ext i j
    rw [terrasMatQ_pow_closed_form hK K le_rfl i j, Nat.sub_self, pow_zero]
    simp [Nat.mod_one, unifRankOneMat]
  have hid := pow_sub_outerOne_of_rowSum (terrasMatQ_rowSum K) hK hunif
  have houterK : unifRankOneMat (2 ^ K) = outerOne (fun _ : Fin (2 ^ K) => 1 / ((2 ^ K : ℕ) : ℚ)) := rfl
  have hlt : ∀ k : ℕ, k < K → (terrasMatQ K - unifRankOneMat (2 ^ K)) ^ k ≠ 0 := by
    intro k hk hzero
    cases k with
    | zero =>
        have h0 := congrArg (fun M : Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℚ => M ⟨0, Nat.two_pow_pos K⟩ ⟨0, Nat.two_pow_pos K⟩) hzero
        simp only [pow_zero, Matrix.one_apply_eq, Matrix.zero_apply, unifRankOneMat] at h0
        have h2gt : (1 : ℚ) < (2 : ℚ) ^ K := by
          have : 1 < 2 ^ K := Nat.one_lt_pow (Nat.pos_iff_ne_zero.mp hK) (by decide)
          exact_mod_cast this
        have hinv : (1 : ℚ) / ((2 ^ K : ℕ) : ℚ) < 1 := by
          push_cast
          rw [one_div, inv_lt_one_iff₀]; right; exact h2gt
        linarith
    | succ k' =>
        have hkpos : 1 ≤ k' + 1 := Nat.succ_pos k'
        have hpow := hid.2.2.1 (k' + 1) hkpos
        rw [houterK] at hzero
        rw [hzero] at hpow
        symm at hpow
        rw [sub_eq_zero] at hpow
        have h0 := congrArg (fun M : Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℚ => M ⟨0, Nat.two_pow_pos K⟩ ⟨0, Nat.two_pow_pos K⟩) hpow
        rw [terrasMatQ_pow_closed_form hK (k' + 1) hk.le] at h0
        have hc0 : compIter (k' + 1) 0 = 0 := compIter_two_pow_mul (k' + 1) 0
        rw [hc0] at h0
        simp only [Nat.zero_mod, ↓reduceIte, one_div] at h0
        push_cast at h0
        have hneq : (2 : ℚ) ^ (k' + 1) ≠ (2 : ℚ) ^ K := by
          have hn : 2 ^ (k' + 1) < 2 ^ K := Nat.pow_lt_pow_right (by decide) hk
          exact_mod_cast hn.ne
        have h2p := inv_inj.mp h0
        exact hneq h2p
  have hrk : ∀ k : ℕ, k ≤ K → ((terrasMatQ K) ^ k).rank = 2 ^ (K - k) := by
    intro k hk
    let r := 2 ^ (K - k)
    let L : Matrix (Fin (2 ^ K)) (Fin r) ℚ :=
      Matrix.of fun i w => if compIter k i.val % r = w.val then 1 else 0
    let R : Matrix (Fin r) (Fin (2 ^ K)) ℚ :=
      Matrix.of fun w j => if j.val % r = w.val then 1 / (2 : ℚ) ^ k else 0
    have hLR : (terrasMatQ K) ^ k = L * R := by
      ext i j
      rw [terrasMatQ_pow_closed_form hK k hk i j, Matrix.mul_apply]
      let w0 : Fin r := ⟨compIter k i.val % r, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      have hiff : ∀ w : Fin r, (compIter k i.val % r = w.val) ↔ w = w0 :=
        fun w => ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
      have ht : ∀ w : Fin r,
          L i w * R w j = if w = w0 then (if j.val % r = w.val then 1 / (2 : ℚ) ^ k else 0) else 0 := by
        intro w
        dsimp only [L, R]
        simp only [Matrix.of_apply]
        rw [if_congr (hiff w) rfl rfl]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun w _ => ht w]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    have hle : ((terrasMatQ K) ^ k).rank ≤ r := by
      rw [hLR]
      exact le_trans (Matrix.rank_mul_le L R) (le_trans (min_le_right _ _) (Matrix.rank_le_height R))
    have hpow_sp : 2 ^ k * r = 2 ^ K := by
      dsimp only [r]; rw [← pow_add, Nat.add_sub_cancel' hk]
    have hr_le : r ≤ 2 ^ K := by rw [← hpow_sp]; exact Nat.le_mul_of_pos_left r (Nat.two_pow_pos k)
    let S : Matrix (Fin r) (Fin (2 ^ K)) ℚ := Matrix.of fun w i =>
      if i.val = 2 ^ k * w.val then 1 else 0
    let T : Matrix (Fin (2 ^ K)) (Fin r) ℚ := Matrix.of fun j w =>
      if j.val = w.val then (2 : ℚ) ^ k else 0
    have hprod : S * ((terrasMatQ K) ^ k) * T = 1 := by
      ext p q
      have hSA : (S * ((terrasMatQ K) ^ k)) p ⟨q.val, lt_of_lt_of_le q.isLt hr_le⟩ =
          if q.val = p.val then 1 / (2 : ℚ) ^ k else 0 := by
        rw [Matrix.mul_apply]
        let i0 : Fin (2 ^ K) := ⟨2 ^ k * p.val, by
          have hp := p.isLt; rw [← hpow_sp]; exact Nat.mul_lt_mul_of_pos_left hp (Nat.two_pow_pos k)⟩
        have hiff : ∀ i : Fin (2 ^ K), (i.val = 2 ^ k * p.val) ↔ i = i0 :=
          fun i => ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
        have ht : ∀ i : Fin (2 ^ K), S p i * ((terrasMatQ K) ^ k) i ⟨q.val, lt_of_lt_of_le q.isLt hr_le⟩ =
            if i = i0 then ((terrasMatQ K) ^ k) i ⟨q.val, lt_of_lt_of_le q.isLt hr_le⟩ else 0 := by
          intro i; dsimp only [S]; simp only [Matrix.of_apply]
          rw [if_congr (hiff i) rfl rfl]; split_ifs <;> ring
        rw [Finset.sum_congr rfl fun i _ => ht i]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [terrasMatQ_pow_closed_form hK k hk]
        simp only [i0, compIter_two_pow_mul]
        rw [Nat.mod_eq_of_lt q.isLt, Nat.mod_eq_of_lt p.isLt]
      rw [Matrix.mul_apply]
      let j0 : Fin (2 ^ K) := ⟨q.val, lt_of_lt_of_le q.isLt hr_le⟩
      have hiff : ∀ j : Fin (2 ^ K), (j.val = q.val) ↔ j = j0 :=
        fun j => ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
      have ht : ∀ j : Fin (2 ^ K), (S * ((terrasMatQ K) ^ k)) p j * T j q =
          if j = j0 then (S * ((terrasMatQ K) ^ k)) p j * (2 : ℚ) ^ k else 0 := by
        intro j; dsimp only [T]; simp only [Matrix.of_apply]
        rw [if_congr (hiff j) rfl rfl]; split_ifs <;> ring
      rw [Finset.sum_congr rfl fun j _ => ht j]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      change (S * (terrasMatQ K) ^ k) p j0 * (2 : ℚ) ^ k = (1 : Matrix (Fin r) (Fin r) ℚ) p q
      rw [hSA]
      by_cases hpq : p = q
      · subst hpq; simp only [↓reduceIte, Matrix.one_apply_eq]; field_simp
      · have hne : q.val ≠ p.val := fun h => hpq (Fin.ext h.symm)
        simp [hne, hpq]
    have hge : r ≤ ((terrasMatQ K) ^ k).rank := by
      have h1 : r = (1 : Matrix (Fin r) (Fin r) ℚ).rank := by
        rw [Matrix.rank_one, Fintype.card_fin]
      rw [h1, ← hprod]
      calc (S * (terrasMatQ K) ^ k * T).rank
          ≤ (S * (terrasMatQ K) ^ k).rank := le_trans (Matrix.rank_mul_le _ T) (min_le_left _ _)
        _ ≤ ((terrasMatQ K) ^ k).rank := le_trans (Matrix.rank_mul_le S _) (min_le_right _ _)
    exact le_antisymm hle hge
  exact ⟨terrasMatQ_nonneg K, terrasMatQ_rowSum K, hunif, hid.2.2.2, hlt, hrk⟩

/-! ### Universal ALL-`K ≥ 1` Odd-Residue `dyadicBitKer 3 K` Inductive Collapse -/

private theorem twoValBounded_eq_twoVal {f n : ℕ} (hn0 : 0 < n) (hfin : n < 2 ^ f) :
    twoValBounded f n = twoVal n := by
  induction f generalizing n with
  | zero => simp at hfin; omega
  | succ f ih =>
      unfold twoValBounded
      by_cases he : n % 2 = 0
      · have hn2 : 0 < n / 2 := by omega
        have hn2_lt : n / 2 < 2 ^ f := by rw [pow_succ'] at hfin; omega
        simp only [he, ↓reduceIte]
        rw [twoVal_even hn0.ne' he, ih hn2 hn2_lt]
        omega
      · have ho : n % 2 = 1 := by omega
        have ho' : ¬ (n % 2 = 0) := by omega
        simp only [ho', ↓reduceIte]
        rw [twoVal_odd ho]

theorem twoValBounded_three_mul_odd {K r2 : ℕ} (hr2 : r2 < 2 ^ (K - 1)) :
    twoValBounded (K + 4) (3 * (2 * r2 + 1) + 1) = twoVal (3 * (2 * r2 + 1) + 1) := by
  apply twoValBounded_eq_twoVal (by omega)
  have h1 : 2 ^ (K - 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (Nat.sub_le K 1)
  have h2K : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have h2 : 3 * (2 * r2 + 1) + 1 < 6 * 2 ^ K + 4 := by nlinarith
  have h3 : 2 ^ (K + 4) = 16 * 2 ^ K := by rw [pow_add]; ring
  omega

/-- Left factor `A_K : 2^{K-1} × 2^{K-2}` of `dyadicBitKer 3 K` (`K ≥ 2`), summing over
the two `mod 2^{K-2}` target cosets. -/
def dyadicAMat (K : ℕ) : Matrix (Fin (2 ^ (K - 1))) (Fin (2 ^ (K - 2))) ℚ :=
  Matrix.of fun i z =>
    ∑ j : Fin (2 ^ (K - 1)), if j.val % 2 ^ (K - 2) = z.val then dyadicBitKer 3 K i j else 0

/-- Right factor `R_K : 2^{K-2} × 2^{K-1}` of `dyadicBitKer 3 K` (`K ≥ 2`), uniform `1/2` over the
two odd lifts `mod 2^{K-1}`. -/
def dyadicRMat (K : ℕ) : Matrix (Fin (2 ^ (K - 2))) (Fin (2 ^ (K - 1))) ℚ :=
  Matrix.of fun z j => if j.val % 2 ^ (K - 2) = z.val then (1 / 2 : ℚ) else 0

theorem dyadicBitKer_nonneg (a K : ℕ) (_hK : 1 ≤ K) (i j : Fin (2 ^ (K - 1))) :
    0 ≤ dyadicBitKer a K i j := by
  unfold dyadicBitKer scaledIntMat dyadicBitKerNum
  simp only [Matrix.of_apply]
  have hden : (0 : ℚ) ≤ ((2 ^ (K - 1) : ℤ) : ℚ) := by positivity
  refine div_nonneg ?_ hden
  split_ifs <;> positivity

private theorem count_mod_pow_two_eq {a b q : ℕ} (hq : q < 2 ^ a) :
    (Finset.univ.filter (fun j : Fin (2 ^ (a + b)) => j.val % 2 ^ a = q)).card = 2 ^ b := by
  let e : Fin (2 ^ (a + b)) ≃ Fin (2 ^ b) × Fin (2 ^ a) :=
    { toFun := fun j =>
        ⟨⟨j.val / 2 ^ a, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (by rw [pow_add]))⟩,
         ⟨j.val % 2 ^ a, Nat.mod_lt _ (Nat.two_pow_pos a)⟩⟩
      invFun := fun p =>
        ⟨p.1.val * 2 ^ a + p.2.val, by
          have h1 : p.1.val + 1 ≤ 2 ^ b := p.1.isLt
          have h2 : p.2.val < 2 ^ a := p.2.isLt
          rw [pow_add, mul_comm]
          nlinarith⟩
      left_inv := fun j => Fin.ext (by dsimp only; rw [mul_comm, Nat.div_add_mod])
      right_inv := fun p => Prod.ext
        (Fin.ext (by
          dsimp only
          have h2 := p.2.isLt
          have hpa : 0 < 2 ^ a := Nat.two_pow_pos a
          rw [add_comm (p.1.val * 2 ^ a), Nat.add_mul_div_right _ _ hpa, Nat.div_eq_of_lt h2, zero_add]))
        (Fin.ext (by
          dsimp only
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt])) }
  have hcard :
      (Finset.univ.filter (fun j : Fin (2 ^ (a + b)) => j.val % 2 ^ a = q)).card =
      (Finset.univ.filter (fun p : Fin (2 ^ b) × Fin (2 ^ a) => p.2.val = q)).card := by
    refine Finset.card_bij (fun j _ => e j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ h; exact e.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (p.1.val * 2 ^ a + p.2.val) % 2 ^ a = q
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt p.2.isLt]
      exact hp
  rw [hcard]
  let qf : Fin (2 ^ a) := ⟨q, hq⟩
  have hprod :
      Finset.univ.filter (fun p : Fin (2 ^ b) × Fin (2 ^ a) => p.2.val = q) =
        (Finset.univ : Finset (Fin (2 ^ b))) ×ˢ ({qf} : Finset (Fin (2 ^ a))) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, Fin.ext_iff, qf]
  rw [hprod, Finset.card_product, Finset.card_univ, Finset.card_singleton, Fintype.card_fin, mul_one]

private theorem count_mod_pow_two_fin {N a b q : ℕ} (hN : N = 2 ^ (a + b)) (hq : q < 2 ^ a) :
    (Finset.univ.filter (fun j : Fin N => j.val % 2 ^ a = q)).card = 2 ^ b := by
  subst hN
  exact count_mod_pow_two_eq hq

theorem dyadicBitKer_rowSum {K : ℕ} (hK : 1 ≤ K) (i : Fin (2 ^ (K - 1))) :
    ∑ j : Fin (2 ^ (K - 1)), dyadicBitKer 3 K i j = 1 := by
  unfold dyadicBitKer scaledIntMat dyadicBitKerNum
  simp only [Matrix.of_apply, ← Finset.sum_div]
  set y : ℕ := 3 * (2 * i.val + 1) + 1
  set v : ℕ := twoValBounded (K + 4) y
  have hv_eq : v = twoVal y := twoValBounded_three_mul_odd i.isLt
  have hy_pos : 0 < y := by positivity
  have hy_ev : y % 2 = 0 := by dsimp only [y]; omega
  have hv_pos : 1 ≤ v := by
    rw [hv_eq, twoVal_even hy_pos.ne' hy_ev]; omega
  have hden : ((2 ^ (K - 1) : ℤ) : ℚ) ≠ 0 := by positivity
  rw [div_eq_one_iff_eq hden]
  by_cases hvK : v < K
  · simp only [hvK, ↓reduceIte]
    have hpow_dvd : 2 ^ v ∣ y := by
      rw [hv_eq, twoVal_eq_factorization]
      exact Nat.ordProj_dvd y 2
    have hy_div_odd : (y / 2 ^ v) % 2 = 1 := by
      by_contra he
      have he0 : (y / 2 ^ v) % 2 = 0 := by omega
      have h2d : 2 ∣ y / 2 ^ v := Nat.dvd_of_mod_eq_zero he0
      have hvd1 : 2 ^ (v + 1) ∣ y := by
        rcases h2d with ⟨m, hm⟩
        rcases hpow_dvd with ⟨q, hq⟩
        have hqm : q = 2 * m := by
          have : q = y / 2 ^ v := by rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos v)]
          linarith
        refine ⟨m, ?_⟩
        rw [hq, hqm, pow_succ']; ring
      have hfac := (Nat.factorization_le_iff_dvd (by positivity) hy_pos.ne').mpr hvd1 2
      have h2v : (2 ^ (v + 1)).factorization 2 = v + 1 := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two]
        simp
      rw [h2v] at hfac
      rw [hv_eq, twoVal_eq_factorization] at hfac
      omega
    have hKm : K - v = 1 + (K - 1 - v) := by omega
    have h2Kv : 2 ^ (K - v) = 2 * 2 ^ (K - 1 - v) := by rw [hKm, pow_add, pow_one]
    have hq_odd : ((y / 2 ^ v) % 2 ^ (K - v)) % 2 = 1 := by
      have hd2 : 2 ∣ 2 ^ (K - v) := ⟨2 ^ (K - 1 - v), h2Kv⟩
      rw [Nat.mod_mod_of_dvd _ hd2, hy_div_odd]
    set q0 := ((y / 2 ^ v) % 2 ^ (K - v)) / 2
    have hq0_lt : q0 < 2 ^ (K - 1 - v) := by
      have hlt : (y / 2 ^ v) % 2 ^ (K - v) < 2 * 2 ^ (K - 1 - v) := by
        rw [← h2Kv]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      exact Nat.div_lt_of_lt_mul hlt
    have hq_eq : (y / 2 ^ v) % 2 ^ (K - v) = 2 * q0 + 1 := by omega
    have hiff : ∀ j : Fin (2 ^ (K - 1)),
        ((2 * j.val + 1) % 2 ^ (K - v) = (y / 2 ^ v) % 2 ^ (K - v)) ↔
          j.val % 2 ^ (K - 1 - v) = q0 := by
      intro j
      rw [hq_eq]
      have hdm := (Nat.div_add_mod j.val (2 ^ (K - 1 - v))).symm
      have h2j : (2 * j.val + 1) = (2 * (j.val % 2 ^ (K - 1 - v)) + 1) +
          2 ^ (K - v) * (j.val / 2 ^ (K - 1 - v)) := by
        rw [h2Kv]; linarith [mul_assoc 2 (2 ^ (K - 1 - v)) (j.val / 2 ^ (K - 1 - v))]
      have hlt2 : 2 * (j.val % 2 ^ (K - 1 - v)) + 1 < 2 ^ (K - v) := by
        have hm := Nat.mod_lt j.val (Nat.two_pow_pos (K - 1 - v))
        rw [h2Kv]; omega
      rw [h2j, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]
      omega
    have hsum_cast :
        (∑ j : Fin (2 ^ (K - 1)),
          ((if (2 * j.val + 1) % 2 ^ (K - v) = (y / 2 ^ v) % 2 ^ (K - v) then
            (2 ^ (K - 1 - v) : ℤ) else 0 : ℤ) : ℚ)) =
        (∑ j : Fin (2 ^ (K - 1)),
          if j.val % 2 ^ (K - 1 - v) = q0 then ((2 ^ (K - 1 - v) : ℕ) : ℚ) else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [if_congr (hiff j) rfl rfl]
      split_ifs <;> push_cast <;> rfl
    rw [hsum_cast, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsp : K - 1 = (K - 1 - v) + v := by omega
    have hcard' : (Finset.univ.filter (fun j : Fin (2 ^ (K - 1)) => j.val % 2 ^ (K - 1 - v) = q0)).card = 2 ^ v :=
      count_mod_pow_two_fin (show 2 ^ (K - 1) = 2 ^ ((K - 1 - v) + v) from congrArg (2 ^ ·) hsp) hq0_lt
    rw [hcard']
    have hmul2 : 2 ^ v * 2 ^ (K - 1 - v) = 2 ^ (K - 1) := by
      rw [mul_comm, ← pow_add, ← hsp]
    push_cast
    exact_mod_cast hmul2
  · simp only [hvK, ↓reduceIte, Int.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    norm_cast

/-- Universal `A_K * R_D = D_K` and `R_D * A_K = D_{K-1}` factorization of `dyadicBitKer 3 K`
for ALL `K ≥ 2`. -/
theorem dyadicBitKer_uv {K : ℕ} (hK : 2 ≤ K) :
    (dyadicBitKer 3 K = dyadicAMat K * dyadicRMat K) ∧
    (dyadicRMat K * dyadicAMat K = dyadicBitKer 3 (K - 1)) := by
  have hK1 : 1 ≤ K := by omega
  have hK1_pos : 1 ≤ K - 1 := by omega
  have h2sp : 2 ^ (K - 1) = 2 * 2 ^ (K - 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel hK1_pos, show K - 1 - 1 = K - 2 by omega, pow_succ']
  have hj_coset : ∀ i : Fin (2 ^ (K - 1)), ∀ j₁ j₂ : Fin (2 ^ (K - 1)),
      j₁.val % 2 ^ (K - 2) = j₂.val % 2 ^ (K - 2) →
      dyadicBitKer 3 K i j₁ = dyadicBitKer 3 K i j₂ := by
    intro i j₁ j₂ hjmod
    unfold dyadicBitKer scaledIntMat dyadicBitKerNum
    simp only [Matrix.of_apply]
    set y := 3 * (2 * i.val + 1) + 1
    set v := twoValBounded (K + 4) y
    have hv_eq : v = twoVal y := twoValBounded_three_mul_odd i.isLt
    have hv_pos : 1 ≤ v := by
      have hy_pos : 0 < y := by positivity
      have hy_ev : y % 2 = 0 := by dsimp only [y]; omega
      rw [hv_eq, twoVal_even hy_pos.ne' hy_ev]; omega
    by_cases hvK : v < K
    · simp only [hvK, ↓reduceIte]
      have hj2 : (2 * j₁.val + 1) % 2 ^ (K - v) = (2 * j₂.val + 1) % 2 ^ (K - v) := by
        have hle : K - v ≤ K - 1 := by omega
        have hpow_le : K - 1 = 1 + (K - 2) := by omega
        have hdiv : 2 ^ (K - v) ∣ 2 ^ (K - 1) := Nat.pow_dvd_pow 2 hle
        have hj2mod : (2 * j₁.val + 1) % 2 ^ (K - 1) = (2 * j₂.val + 1) % 2 ^ (K - 1) := by
          have h1 : 2 * j₁.val + 1 = 2 * (j₁.val % 2 ^ (K - 2)) + 1 + 2 ^ (K - 1) * (j₁.val / 2 ^ (K - 2)) := by
            calc 2 * j₁.val + 1
                = 2 * (j₁.val % 2 ^ (K - 2) + 2 ^ (K - 2) * (j₁.val / 2 ^ (K - 2))) + 1 := by
                    rw [Nat.mod_add_div]
              _ = 2 * (j₁.val % 2 ^ (K - 2)) + 1 + (2 * 2 ^ (K - 2)) * (j₁.val / 2 ^ (K - 2)) := by ring
              _ = 2 * (j₁.val % 2 ^ (K - 2)) + 1 + 2 ^ (K - 1) * (j₁.val / 2 ^ (K - 2)) := by rw [← h2sp]
          have h2 : 2 * j₂.val + 1 = 2 * (j₂.val % 2 ^ (K - 2)) + 1 + 2 ^ (K - 1) * (j₂.val / 2 ^ (K - 2)) := by
            calc 2 * j₂.val + 1
                = 2 * (j₂.val % 2 ^ (K - 2) + 2 ^ (K - 2) * (j₂.val / 2 ^ (K - 2))) + 1 := by
                    rw [Nat.mod_add_div]
              _ = 2 * (j₂.val % 2 ^ (K - 2)) + 1 + (2 * 2 ^ (K - 2)) * (j₂.val / 2 ^ (K - 2)) := by ring
              _ = 2 * (j₂.val % 2 ^ (K - 2)) + 1 + 2 ^ (K - 1) * (j₂.val / 2 ^ (K - 2)) := by rw [← h2sp]
          rw [h1, h2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, hjmod]
        calc (2 * j₁.val + 1) % 2 ^ (K - v)
            = ((2 * j₁.val + 1) % 2 ^ (K - 1)) % 2 ^ (K - v) := (Nat.mod_mod_of_dvd _ hdiv).symm
          _ = ((2 * j₂.val + 1) % 2 ^ (K - 1)) % 2 ^ (K - v) := by rw [hj2mod]
          _ = (2 * j₂.val + 1) % 2 ^ (K - v) := Nat.mod_mod_of_dvd _ hdiv
      rw [hj2]
    · simp only [hvK, ↓reduceIte]
  have hAR : dyadicBitKer 3 K = dyadicAMat K * dyadicRMat K := by
    ext i j
    unfold dyadicAMat dyadicRMat
    simp only [Matrix.mul_apply, Matrix.of_apply]
    let z0 : Fin (2 ^ (K - 2)) := ⟨j.val % 2 ^ (K - 2), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    have hiff : ∀ z : Fin (2 ^ (K - 2)), (j.val % 2 ^ (K - 2) = z.val) ↔ z = z0 :=
      fun z => ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
    have ht : ∀ z : Fin (2 ^ (K - 2)),
        (∑ j' : Fin (2 ^ (K - 1)), if j'.val % 2 ^ (K - 2) = z.val then dyadicBitKer 3 K i j' else 0) *
          (if j.val % 2 ^ (K - 2) = z.val then (1 / 2 : ℚ) else 0) =
        if z = z0 then
          (∑ j' : Fin (2 ^ (K - 1)), if j'.val % 2 ^ (K - 2) = z0.val then dyadicBitKer 3 K i j' else 0) *
            (1 / 2 : ℚ)
        else 0 := by
      intro z
      rw [if_congr (hiff z) rfl rfl]
      split_ifs with hz
      · subst hz; rfl
      · simp
    rw [Finset.sum_congr rfl fun z _ => ht z]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hcongr : (∑ j' : Fin (2 ^ (K - 1)),
        if j'.val % 2 ^ (K - 2) = z0.val then dyadicBitKer 3 K i j' else 0) =
        ∑ j' : Fin (2 ^ (K - 1)),
          if j'.val % 2 ^ (K - 2) = z0.val then dyadicBitKer 3 K i j else 0 := by
      refine Finset.sum_congr rfl fun j' _ => ?_
      split_ifs with hjm
      · exact hj_coset i j' j hjm
      · rfl
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsp : K - 1 = (K - 2) + 1 := by omega
    have hcard' : (Finset.univ.filter (fun j' : Fin (2 ^ (K - 1)) => j'.val % 2 ^ (K - 2) = z0.val)).card = 2 :=
      count_mod_pow_two_fin (show 2 ^ (K - 1) = 2 ^ ((K - 2) + 1) from congrArg (2 ^ ·) hsp) z0.isLt
    rw [hcard']
    ring
  have hRA : dyadicRMat K * dyadicAMat K = dyadicBitKer 3 (K - 1) := by
    ext z w
    unfold dyadicRMat dyadicAMat
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have hz_lt : z.val < 2 ^ (K - 2) := z.isLt
    have hw_lt : w.val < 2 ^ (K - 2) := w.isLt
    let H := 2 ^ (K - 2)
    have hH : 0 < H := Nat.two_pow_pos _
    have h2K1 : 2 ^ (K - 1) = 2 * H := h2sp
    let i0 : Fin (2 ^ (K - 1)) := ⟨z.val, lt_trans hz_lt (by rw [h2K1]; omega)⟩
    let i1 : Fin (2 ^ (K - 1)) := ⟨z.val + H, by rw [h2K1]; omega⟩
    let j0 : Fin (2 ^ (K - 1)) := ⟨w.val, lt_trans hw_lt (by rw [h2K1]; omega)⟩
    let j1 : Fin (2 ^ (K - 1)) := ⟨w.val + H, by rw [h2K1]; omega⟩
    have hine : i0 ≠ i1 := fun h => by
      have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
    have hjne : j0 ≠ j1 := fun h => by
      have := congrArg Fin.val h; dsimp only [j0, j1] at this; omega
    have hpair_i : ∀ i : Fin (2 ^ (K - 1)), (i.val % H = z.val) ↔ (i = i0 ∨ i = i1) := by
      intro i; constructor
      · intro hmod
        have hiq : i.val / H < 2 :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (by rw [h2K1, mul_comm]))
        have hdm := Nat.div_add_mod i.val H
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hiq) with hq | hq
        · left; rw [hq, mul_zero, zero_add] at hdm; exact Fin.ext (hdm.symm.trans hmod)
        · right; rw [hq, mul_one, add_comm] at hdm
          exact Fin.ext (hdm.symm.trans (congrArg (· + H) hmod))
      · rintro (rfl | rfl)
        · exact Nat.mod_eq_of_lt hz_lt
        · dsimp only [i1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hz_lt]
    have hpair_j : ∀ j : Fin (2 ^ (K - 1)), (j.val % H = w.val) ↔ (j = j0 ∨ j = j1) := by
      intro j; constructor
      · intro hmod
        have hjq : j.val / H < 2 :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (by rw [h2K1, mul_comm]))
        have hdm := Nat.div_add_mod j.val H
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hjq) with hq | hq
        · left; rw [hq, mul_zero, zero_add] at hdm; exact Fin.ext (hdm.symm.trans hmod)
        · right; rw [hq, mul_one, add_comm] at hdm
          exact Fin.ext (hdm.symm.trans (congrArg (· + H) hmod))
      · rintro (rfl | rfl)
        · exact Nat.mod_eq_of_lt hw_lt
        · dsimp only [j1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hw_lt]
    have hinner : ∀ i : Fin (2 ^ (K - 1)),
        (∑ j : Fin (2 ^ (K - 1)), if j.val % H = w.val then dyadicBitKer 3 K i j else 0) =
          2 * dyadicBitKer 3 K i j0 := by
      intro i
      have ht : ∀ j : Fin (2 ^ (K - 1)),
          (if j.val % H = w.val then dyadicBitKer 3 K i j else 0) =
            if j = j0 ∨ j = j1 then dyadicBitKer 3 K i j0 else 0 := by
        intro j
        rw [if_congr (hpair_j j) rfl rfl]
        by_cases hj : j = j0 ∨ j = j1
        · simp only [hj, ↓reduceIte]
          apply hj_coset
          rw [(hpair_j j).mpr hj, Nat.mod_eq_of_lt hw_lt]
        · simp [hj]
      rw [Finset.sum_congr rfl fun j _ => ht j, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun j : Fin (2 ^ (K - 1)) => j = j0 ∨ j = j1) = {j0, j1} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
      rw [hf, Finset.sum_pair hjne]
      ring
    have houter :
        (∑ i : Fin (2 ^ (K - 1)), (if i.val % H = z.val then (1 / 2 : ℚ) else 0) *
          (∑ j : Fin (2 ^ (K - 1)), if j.val % H = w.val then dyadicBitKer 3 K i j else 0)) =
          dyadicBitKer 3 K i0 j0 + dyadicBitKer 3 K i1 j0 := by
      have ht : ∀ i : Fin (2 ^ (K - 1)),
          (if i.val % H = z.val then (1 / 2 : ℚ) else 0) *
            (∑ j : Fin (2 ^ (K - 1)), if j.val % H = w.val then dyadicBitKer 3 K i j else 0) =
          if i = i0 ∨ i = i1 then dyadicBitKer 3 K i j0 else 0 := by
        intro i
        rw [hinner i, if_congr (hpair_i i) rfl rfl]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun i _ => ht i, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun i : Fin (2 ^ (K - 1)) => i = i0 ∨ i = i1) = {i0, i1} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
      rw [hf, Finset.sum_pair hine]
    rw [houter]
    -- Compare dyadicBitKer 3 K i0 j0 + dyadicBitKer 3 K i1 j0 with dyadicBitKer 3 (K - 1) z w
    unfold dyadicBitKer scaledIntMat dyadicBitKerNum
    simp only [Matrix.of_apply]
    set y0 := 3 * (2 * i0.val + 1) + 1
    set y1 := 3 * (2 * i1.val + 1) + 1
    set v0 := twoValBounded (K + 4) y0
    set v1 := twoValBounded (K + 4) y1
    set vp := twoValBounded (K - 1 + 4) (3 * (2 * z.val + 1) + 1)
    have hy0_eq : 3 * (2 * z.val + 1) + 1 = y0 := rfl
    have hy1_eq : y1 = y0 + 3 * (2 * H) := by
      dsimp only [y0, y1, i0, i1]; ring
    have hv0_eq : v0 = twoVal y0 := twoValBounded_three_mul_odd i0.isLt
    have hv1_eq : v1 = twoVal y1 := twoValBounded_three_mul_odd i1.isLt
    have hvp_eq : vp = twoVal y0 := by
      dsimp only [vp]
      change twoValBounded (K - 1 + 4) y0 = twoVal y0
      exact twoValBounded_three_mul_odd z.isLt
    have hy0_pos : 0 < y0 := by positivity
    have hy0_ev : y0 % 2 = 0 := by dsimp only [y0]; omega
    have hv0_pos : 1 ≤ v0 := by rw [hv0_eq, twoVal_even hy0_pos.ne' hy0_ev]; omega
    have hv_eq2 : vp = v0 := hvp_eq.trans hv0_eq.symm
    have hrhs_eq :
        ((if vp < K - 1 then (if (2 * w.val + 1) % 2 ^ (K - 1 - vp) =
            (3 * (2 * z.val + 1) + 1) / 2 ^ vp % 2 ^ (K - 1 - vp) then
          (2 ^ (K - 1 - 1 - vp) : ℤ) else 0) else 1 : ℤ) : ℚ) =
        ((if v0 < K - 1 then (if (2 * w.val + 1) % 2 ^ (K - 1 - v0) =
            (y0 / 2 ^ v0) % 2 ^ (K - 1 - v0) then
          (2 ^ (K - 1 - 1 - v0) : ℤ) else 0) else 1 : ℤ) : ℚ) := by
      rw [hv_eq2, hy0_eq]
    rw [hrhs_eq]
    have h2H_eq : 2 * H = 2 ^ (K - 1) := h2K1.symm
    have hy0_even_H : ∀ m : ℕ, 2 ^ m ∣ y0 → twoVal y0 ≥ m := by
      intro m hm
      rw [twoVal_eq_factorization]
      have hfm := (Nat.factorization_le_iff_dvd (by positivity) hy0_pos.ne').mpr hm 2
      have h2m : (2 ^ m).factorization 2 = m := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two]; simp
      linarith
    have htwo_eq : ∀ {a b : ℕ}, 0 < a → 0 < b →
        (∀ m, 2 ^ m ∣ a ↔ 2 ^ m ∣ b) → twoVal a = twoVal b := by
      intro a b ha hb hiff
      rw [twoVal_eq_factorization, twoVal_eq_factorization]
      have hle1 : a.factorization 2 ≤ b.factorization 2 := by
        have hd : 2 ^ a.factorization 2 ∣ a := Nat.ordProj_dvd a 2
        have hd' : 2 ^ a.factorization 2 ∣ b := (hiff _).mp hd
        have hf := (Nat.factorization_le_iff_dvd (by positivity) hb.ne').mpr hd' 2
        have h2f : (2 ^ a.factorization 2).factorization 2 = a.factorization 2 := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two]; simp
        linarith
      have hle2 : b.factorization 2 ≤ a.factorization 2 := by
        have hd : 2 ^ b.factorization 2 ∣ b := Nat.ordProj_dvd b 2
        have hd' : 2 ^ b.factorization 2 ∣ a := (hiff _).mpr hd
        have hf := (Nat.factorization_le_iff_dvd (by positivity) ha.ne').mpr hd' 2
        have h2f : (2 ^ b.factorization 2).factorization 2 = b.factorization 2 := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two]; simp
        linarith
      omega
    have hpow2_dvd_iff : ∀ a m : ℕ, 0 < a → (2 ^ m ∣ a ↔ m ≤ twoVal a) := by
      intro a m ha; constructor
      · intro hd
        rw [twoVal_eq_factorization]
        have hf := (Nat.factorization_le_iff_dvd (by positivity) ha.ne').mpr hd 2
        have h2m : (2 ^ m).factorization 2 = m := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two]; simp
        linarith
      · intro hm
        rw [twoVal_eq_factorization] at hm
        exact dvd_trans (Nat.pow_dvd_pow 2 hm) (Nat.ordProj_dvd a 2)
    have h2K_den : ((2 ^ (K - 1) : ℤ) : ℚ) = 2 * ((2 ^ (K - 1 - 1) : ℤ) : ℚ) := by
      have : 2 ^ (K - 1) = 2 * 2 ^ (K - 1 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hK1_pos, Nat.pow_succ']
      exact_mod_cast this
    have hden_ne : ((2 ^ (K - 1 - 1) : ℤ) : ℚ) ≠ 0 := by positivity
    by_cases hv0_lt : v0 < K - 1
    · have hv1_eq : v1 = v0 := by
        rw [hv1_eq, hv0_eq]
        apply htwo_eq (by positivity) hy0_pos
        intro m
        rcases le_or_gt m v0 with hm | hm
        · have hd1 : 2 ^ m ∣ 2 * H := by rw [h2H_eq]; exact Nat.pow_dvd_pow 2 (by omega)
          have hd0 : 2 ^ m ∣ y0 := (hpow2_dvd_iff y0 m hy0_pos).mpr (by rw [← hv0_eq]; omega)
          rw [hy1_eq]
          exact ⟨fun h => (Nat.dvd_add_left (dvd_mul_of_dvd_right hd1 3)).mp h,
            fun h => Nat.dvd_add h (dvd_mul_of_dvd_right hd1 3)⟩
        · have hnot0 : ¬ (2 ^ m ∣ y0) := fun hd => by
            have := (hpow2_dvd_iff y0 m hy0_pos).mp hd; omega
          have hnot1 : ¬ (2 ^ m ∣ y1) := by
            by_cases hm2 : m ≤ K - 1
            · have hd1 : 2 ^ m ∣ 2 * H := by rw [h2H_eq]; exact Nat.pow_dvd_pow 2 hm2
              intro hy1d
              rw [hy1_eq] at hy1d
              exact hnot0 ((Nat.dvd_add_left (dvd_mul_of_dvd_right hd1 3)).mp hy1d)
            · have hy1_notK : ¬ (2 ^ (K - 1) ∣ y1) := by
                have hnotK0 : ¬ (2 ^ (K - 1) ∣ y0) := fun hd => by
                  have := (hpow2_dvd_iff y0 (K - 1) hy0_pos).mp hd; omega
                intro h
                rw [hy1_eq, h2H_eq] at h
                exact hnotK0 ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_refl _) 3)).mp h)
              intro hy1d
              exact hy1_notK (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hy1d)
          exact ⟨fun h => absurd h hnot1, fun h => absurd h hnot0⟩
      have hv0_ltK : v0 < K := by omega
      have hv1_ltK : v1 < K := by rw [hv1_eq]; exact hv0_ltK
      simp only [hv0_ltK, hv0_lt, hv1_eq, ↓reduceIte]
      let M := 2 ^ (K - 1 - v0)
      have hM_pos : 0 < M := Nat.two_pow_pos _
      have hKM1 : K - 1 - 1 - v0 = K - 1 - v0 - 1 := by omega
      have h2K_v0 : 2 ^ (K - v0) = 2 * M := by
        dsimp only [M]; rw [show K - v0 = 1 + (K - 1 - v0) by omega, pow_add, pow_one]
      have h2KM1_v0 : 2 ^ (K - 1 - v0) = M := rfl
      have h2sp_v0 : 2 ^ (K - 1) = 2 ^ v0 * M := by
        dsimp only [M]; rw [← pow_add, Nat.add_sub_cancel' hv0_lt.le]
      have hy0_dvd : 2 ^ v0 ∣ y0 := (hpow2_dvd_iff y0 v0 hy0_pos).mpr hv0_eq.le
      have hy1_div : y1 / 2 ^ v0 = y0 / 2 ^ v0 + 3 * M := by
        have h1 : y1 = y0 + 2 ^ v0 * (3 * M) := by
          rw [hy1_eq, h2H_eq, h2sp_v0]; ring
        have h2v : 0 < 2 ^ v0 := Nat.two_pow_pos v0
        rcases hy0_dvd with ⟨q0, hq0⟩
        rw [h1, hq0, ← mul_add, Nat.mul_div_cancel_left _ h2v, Nat.mul_div_cancel_left _ h2v]
      have hne2_M : (y0 / 2 ^ v0) % (2 * M) ≠ (y1 / 2 ^ v0) % (2 * M) := by
        intro heq
        have hy1d : (y1 / 2 ^ v0) % (2 * M) = ((y0 / 2 ^ v0) % (2 * M) + M) % (2 * M) := by
          rw [hy1_div, show y0 / 2 ^ v0 + 3 * M = (y0 / 2 ^ v0 + M) + 2 * M by ring,
            Nat.add_mod_right, Nat.add_mod, Nat.mod_eq_of_lt (show M < 2 * M by linarith [hM_pos])]
        rw [hy1d] at heq
        have hlt2M : (y0 / 2 ^ v0) % (2 * M) < 2 * M := Nat.mod_lt _ (by linarith [hM_pos])
        rcases Nat.lt_or_ge ((y0 / 2 ^ v0) % (2 * M) + M) (2 * M) with hlt | hle
        · rw [Nat.mod_eq_of_lt hlt] at heq; linarith [hM_pos]
        · have hsub_lt : (y0 / 2 ^ v0) % (2 * M) + M - 2 * M < 2 * M := by omega
          rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hsub_lt] at heq
          omega
      have hdich :
          ¬ ((2 * j0.val + 1) % (2 * M) = (y0 / 2 ^ v0) % (2 * M) ∧
              (2 * j0.val + 1) % (2 * M) = (y1 / 2 ^ v0) % (2 * M)) ∧
          (((2 * j0.val + 1) % (2 * M) = (y0 / 2 ^ v0) % (2 * M) ∨
              (2 * j0.val + 1) % (2 * M) = (y1 / 2 ^ v0) % (2 * M)) ↔
            (2 * j0.val + 1) % M = (y0 / 2 ^ v0) % M) := by
        have hab : (y0 / 2 ^ v0) % M = (y1 / 2 ^ v0) % M := by
          rw [hy1_div]; have h : y0 / 2 ^ v0 + 3 * M = y0 / 2 ^ v0 + M * 3 := by ring
          rw [h, Nat.add_mul_mod_self_left]
        have hdecomp : ∀ u : ℕ, u % (2 * M) = u % M + M * ((u / M) % 2) := fun u => by
          have hu2 := Nat.div_add_mod u M
          have hu3 := Nat.div_add_mod (u / M) 2
          have hdiff : u = (u % M + M * ((u / M) % 2)) + (2 * M) * ((u / M) / 2) := by
            calc u = M * (u / M) + u % M := hu2.symm
              _ = M * (2 * ((u / M) / 2) + (u / M) % 2) + u % M := by rw [hu3]
              _ = (u % M + M * ((u / M) % 2)) + (2 * M) * ((u / M) / 2) := by ring
          have hlt_lhs : u % M + M * ((u / M) % 2) < 2 * M := by
            have h1 := Nat.mod_lt u hM_pos
            have h2 : (u / M) % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
            nlinarith
          conv_lhs => rw [hdiff]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_lhs]
        refine ⟨fun ⟨h1, h2⟩ => hne2_M (h1.symm.trans h2), ?_⟩
        have hdm0 := hdecomp (2 * j0.val + 1)
        have hdma := hdecomp (y0 / 2 ^ v0)
        have hdmb := hdecomp (y1 / 2 ^ v0)
        rw [hab] at hdma
        have hp_j := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (Nat.mod_lt ((2 * j0.val + 1) / M) (by decide)))
        have hp_a := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (Nat.mod_lt ((y0 / 2 ^ v0) / M) (by decide)))
        have hp_b := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (Nat.mod_lt ((y1 / 2 ^ v0) / M) (by decide)))
        constructor
        · rintro (h | h)
          · have h1 := congrArg (· % M) h
            rw [Nat.mod_mod_of_dvd _ ⟨2, mul_comm 2 M⟩, Nat.mod_mod_of_dvd _ ⟨2, mul_comm 2 M⟩] at h1
            exact h1
          · have h1 := congrArg (· % M) h
            rw [Nat.mod_mod_of_dvd _ ⟨2, mul_comm 2 M⟩, Nat.mod_mod_of_dvd _ ⟨2, mul_comm 2 M⟩] at h1
            exact h1.trans hab.symm
        · intro hj
          rw [hj, hab] at hdm0
          rcases hp_j with hj0 | hj0 <;> rcases hp_a with ha0 | ha0 <;> rcases hp_b with hb0 | hb0
          · left; rw [hdm0, hdma, hj0, ha0]
          · left; rw [hdm0, hdma, hj0, ha0]
          · right; rw [hdm0, hdmb, hj0, hb0]
          · exfalso; apply hne2_M; rw [hdma, hdmb, ha0, hb0]
          · exfalso; apply hne2_M; rw [hdma, hdmb, ha0, hb0]
          · right; rw [hdm0, hdmb, hj0, hb0]
          · left; rw [hdm0, hdma, hj0, ha0]
          · left; rw [hdm0, hdma, hj0, ha0]
      rw [h2K_v0]
      have hj0_w : j0.val = w.val := rfl
      rw [hj0_w]
      have h2Kv0 : ((2 ^ (K - 1 - v0) : ℤ) : ℚ) = 2 * ((2 ^ (K - 1 - 1 - v0) : ℤ) : ℚ) := by
        have : 2 ^ (K - 1 - v0) = 2 * 2 ^ (K - 1 - 1 - v0) := by
          conv_lhs => rw [show K - 1 - v0 = (K - 1 - 1 - v0) + 1 by omega, pow_succ']
        exact_mod_cast this
      by_cases hc0 : (2 * w.val + 1) % (2 * M) = (y0 / 2 ^ v0) % (2 * M)
      · have hcw : (2 * w.val + 1) % 2 ^ (K - 1 - v0) = (y0 / 2 ^ v0) % 2 ^ (K - 1 - v0) :=
          hdich.2.mp (Or.inl hc0)
        simp only [hc0, hne2_M, hcw, ↓reduceIte, Int.cast_zero, zero_div, add_zero]
        rw [h2Kv0, h2K_den]; field_simp [hden_ne]
      · by_cases hc1 : (2 * w.val + 1) % (2 * M) = (y1 / 2 ^ v0) % (2 * M)
        · have hcw : (2 * w.val + 1) % 2 ^ (K - 1 - v0) = (y0 / 2 ^ v0) % 2 ^ (K - 1 - v0) :=
            hdich.2.mp (Or.inr hc1)
          simp only [hc1, hcw, hne2_M.symm, ↓reduceIte, Int.cast_zero, zero_div, zero_add]
          rw [h2Kv0, h2K_den]; field_simp [hden_ne]
        · have hcw : ¬ ((2 * w.val + 1) % 2 ^ (K - 1 - v0) = (y0 / 2 ^ v0) % 2 ^ (K - 1 - v0)) :=
            fun hh => by
              rcases hdich.2.mpr hh with h | h
              · exact hc0 h
              · exact hc1 h
          simp only [hc0, hc1, hcw, ↓reduceIte, Int.cast_zero, zero_div, add_zero]
    · have hv0_ge : K - 1 ≤ v0 := by omega
      have hnot_vp : ¬ (v0 < K - 1) := hv0_lt
      have hdvd_y0 : 2 ^ (K - 1) ∣ y0 := (hpow2_dvd_iff y0 (K - 1) hy0_pos).mpr (hv0_eq ▸ hv0_ge)
      rcases hdvd_y0 with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hp
        · simp at hq
        · exact hp
      have hy1_q : y1 = 2 ^ (K - 1) * (q + 3) := by
        rw [hy1_eq, hq, h2H_eq]; ring
      by_cases hqp : q % 2 = 0
      · have hv0_K : ¬ (v0 < K) := by
          have hdK : 2 ^ K ∣ y0 := by
            rcases Nat.dvd_of_mod_eq_zero hqp with ⟨q', hq'⟩
            refine ⟨q', ?_⟩
            rw [hq, hq', show 2 ^ K = 2 ^ (K - 1) * 2 by
              conv_lhs => rw [← Nat.sub_add_cancel hK1, pow_succ]]
            ring
          have := (hpow2_dvd_iff y0 K hy0_pos).mp hdK
          omega
        have hv1_eq : v1 = K - 1 := by
          have hd1 : K - 1 ≤ twoVal y1 := (hpow2_dvd_iff y1 (K - 1) (by positivity)).mp ⟨q + 3, hy1_q⟩
          have hnotK : ¬ (K ≤ twoVal y1) := by
            intro h
            have hdK := (hpow2_dvd_iff y1 K (by positivity)).mpr h
            have h2Kp : 2 ^ K = 2 ^ (K - 1) * 2 := by
              conv_lhs => rw [← Nat.sub_add_cancel hK1, pow_succ]
            rw [hy1_q, h2Kp] at hdK
            have hd2 : 2 ∣ q + 3 := (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos (K - 1))).mp hdK
            omega
          rw [hv1_eq]; omega
        have hv1_ltK : v1 < K := by rw [hv1_eq]; omega
        have hcond1 : (2 * j0.val + 1) % 2 ^ (K - v1) = (y1 / 2 ^ v1) % 2 ^ (K - v1) := by
          rw [hv1_eq, show K - (K - 1) = 1 by omega, pow_one, hy1_q,
            Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
          omega
        rw [hv1_eq] at hv1_ltK hcond1
        simp only [hv0_K, hv1_ltK, hv1_eq, hnot_vp, hcond1, Nat.sub_self, pow_zero, ↓reduceIte]
        rw [h2K_den]
        push_cast
        field_simp [hden_ne]
        ring
      · have hqo : q % 2 = 1 := by omega
        have hv0_eq' : v0 = K - 1 := by
          have hnotK : ¬ (K ≤ twoVal y0) := by
            intro h
            have hdK := (hpow2_dvd_iff y0 K hy0_pos).mpr h
            have h2Kp : 2 ^ K = 2 ^ (K - 1) * 2 := by
              conv_lhs => rw [← Nat.sub_add_cancel hK1, pow_succ]
            rw [hq, h2Kp] at hdK
            have hd2 : 2 ∣ q := (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos (K - 1))).mp hdK
            omega
          rw [hv0_eq] at *; omega
        have hv0_ltK : v0 < K := by omega
        have hv1_K : ¬ (v1 < K) := by
          have hdK : 2 ^ K ∣ y1 := by
            have hd2 : 2 ∣ q + 3 := by omega
            rcases hd2 with ⟨q', hq'⟩
            refine ⟨q', ?_⟩
            rw [hy1_q, hq', show 2 ^ K = 2 ^ (K - 1) * 2 by
              conv_lhs => rw [← Nat.sub_add_cancel hK1, pow_succ]]
            ring
          have := (hpow2_dvd_iff y1 K (by positivity)).mp hdK
          omega
        have hcond0 : (2 * j0.val + 1) % 2 ^ (K - v0) = (y0 / 2 ^ v0) % 2 ^ (K - v0) := by
          rw [hv0_eq', show K - (K - 1) = 1 by omega, pow_one, hq,
            Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
          omega
        rw [hv0_eq'] at hv0_ltK hnot_vp hcond0
        simp only [hv0_ltK, hv0_eq', hv1_K, hnot_vp, hcond0, Nat.sub_self, pow_zero, ↓reduceIte]
        rw [h2K_den]
        push_cast
        field_simp [hden_ne]
        ring
  exact ⟨hAR, hRA⟩

/-- **Universal ALL-`K ≥ 1` Odd-Residue `dyadicBitKer 3 K` Inductive Collapse Theorem**:
For EVERY `K ≥ 1`:
1. `dyadicBitKer 3 K` is non-negative and row-stochastic (`∀ i, ∑ j, dyadicBitKer 3 K i j = 1`),
2. `(dyadicBitKer 3 K) ^ (K - 1) = unifRankOneMat (2 ^ (K - 1))`,
3. For all `K ≥ 2`, `(dyadicBitKer 3 K - unifRankOneMat (2 ^ (K - 1))) ^ (K - 1) = 0`, and for
   all `K ≥ 1`, `(dyadicBitKer 3 K - unifRankOneMat (2 ^ (K - 1))) ^ (max 1 (K - 1)) = 0`. -/
theorem dyadicBitKer_collapse_all_K :
    ∀ K : ℕ, 1 ≤ K →
      (∀ i j, 0 ≤ dyadicBitKer 3 K i j) ∧
      (∀ i, ∑ j, dyadicBitKer 3 K i j = 1) ∧
      ((dyadicBitKer 3 K) ^ (K - 1) = unifRankOneMat (2 ^ (K - 1))) ∧
      (2 ≤ K → (dyadicBitKer 3 K - unifRankOneMat (2 ^ (K - 1))) ^ (K - 1) = 0) ∧
      ((dyadicBitKer 3 K - unifRankOneMat (2 ^ (K - 1))) ^ (max 1 (K - 1)) = 0) := by
  intro K hK
  induction K with
  | zero => omega
  | succ K' ih =>
      cases K' with
      | zero =>
          have hm1 : dyadicBitKer 3 1 = unifRankOneMat 1 := by
            ext i j
            have hi : i = 0 := Fin.ext (by omega)
            have hj : j = 0 := Fin.ext (by omega)
            subst hi; subst hj
            unfold dyadicBitKer scaledIntMat dyadicBitKerNum unifRankOneMat twoValBounded
            norm_num
          have hpow10 : (dyadicBitKer 3 1) ^ (1 - 1) = unifRankOneMat (2 ^ (1 - 1)) := by
            ext i j
            have hi := Fin.eq_zero i
            have hj := Fin.eq_zero j
            subst hi hj
            simp [unifRankOneMat]
          have hnil1 : (dyadicBitKer 3 1 - unifRankOneMat (2 ^ (1 - 1))) ^ max 1 (1 - 1) = 0 := by
            change (dyadicBitKer 3 1 - unifRankOneMat 1) ^ 1 = 0
            rw [pow_one, hm1, sub_self]
          exact ⟨dyadicBitKer_nonneg 3 1 (by decide), dyadicBitKer_rowSum (by decide),
            hpow10, fun h => by omega, hnil1⟩
      | succ K'' =>
          have ih' := ih (by omega)
          have hK2 : 2 ≤ K'' + 2 := by omega
          have hK2_1 : 1 ≤ K'' + 2 := by omega
          have huv := dyadicBitKer_uv hK2
          have hA_nn : ∀ i z, 0 ≤ dyadicAMat (K'' + 2) i z := by
            intro i z
            unfold dyadicAMat; simp only [Matrix.of_apply]
            exact Finset.sum_nonneg fun j _ => by
              split_ifs <;> [exact dyadicBitKer_nonneg 3 _ hK2_1 i j; exact le_rfl]
          have hR_nn : ∀ z j, 0 ≤ dyadicRMat (K'' + 2) z j := by
            intro z j; unfold dyadicRMat; simp only [Matrix.of_apply]
            split_ifs <;> norm_num
          have hA_row : ∀ i, ∑ z, dyadicAMat (K'' + 2) i z = 1 := by
            intro i
            unfold dyadicAMat; simp only [Matrix.of_apply]
            rw [Finset.sum_comm]
            have h1 : ∀ j : Fin (2 ^ (K'' + 2 - 1)),
                (∑ z : Fin (2 ^ (K'' + 2 - 2)),
                  if j.val % 2 ^ (K'' + 2 - 2) = z.val then dyadicBitKer 3 (K'' + 2) i j else 0) =
                dyadicBitKer 3 (K'' + 2) i j := by
              intro j
              let z0 : Fin (2 ^ (K'' + 2 - 2)) :=
                ⟨j.val % 2 ^ (K'' + 2 - 2), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
              have hiff : ∀ z : Fin (2 ^ (K'' + 2 - 2)),
                  (j.val % 2 ^ (K'' + 2 - 2) = z.val) ↔ z = z0 :=
                fun z => ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
              rw [Finset.sum_congr rfl fun z _ => if_congr (hiff z) rfl rfl]
              simp
            simp_rw [h1, dyadicBitKer_rowSum hK2_1 i]
          have hR_row : ∀ z, ∑ j, dyadicRMat (K'' + 2) z j = 1 := by
            intro z
            unfold dyadicRMat; simp only [Matrix.of_apply]
            have hsp : K'' + 2 - 1 = (K'' + 2 - 2) + 1 := by omega
            have hcard' : (Finset.univ.filter (fun j : Fin (2 ^ (K'' + 2 - 1)) =>
                j.val % 2 ^ (K'' + 2 - 2) = z.val)).card = 2 :=
              count_mod_pow_two_fin (show 2 ^ (K'' + 2 - 1) = 2 ^ ((K'' + 2 - 2) + 1) from
                congrArg (2 ^ ·) hsp) z.isLt
            rw [← Finset.sum_filter, Finset.sum_const, hcard', nsmul_eq_mul]
            norm_num
          have hBt : (dyadicBitKer 3 (K'' + 1)) ^ K'' =
              outerOne (fun _ : Fin (2 ^ K'') => 1 / (2 : ℚ) ^ K'') := by
            have hprev := ih'.2.2.1
            change (dyadicBitKer 3 (K'' + 1)) ^ K'' = unifRankOneMat (2 ^ K'') at hprev
            rw [hprev]
            ext i j
            simp [unifRankOneMat, outerOne]
          have hpi_sum : ∑ _ : Fin (2 ^ K''), (1 / (2 : ℚ) ^ K'') = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
            push_cast
            exact mul_inv_cancel₀ (by positivity)
          have hstep := uv_collapse_step huv.1 huv.2 hA_nn hR_nn hA_row hR_row
            (fun _ => by positivity) hpi_sum hBt
          have hvec_unif : Matrix.vecMul (fun _ : Fin (2 ^ K'') => 1 / (2 : ℚ) ^ K'')
              (dyadicRMat (K'' + 2)) = fun _ : Fin (2 ^ (K'' + 2 - 1)) => 1 / (2 : ℚ) ^ (K'' + 1) := by
            ext j
            simp only [Matrix.vecMul, dotProduct, dyadicRMat, Matrix.of_apply]
            let z0 : Fin (2 ^ (K'' + 2 - 2)) := ⟨j.val % 2 ^ (K'' + 2 - 2), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
            have hiff : ∀ z : Fin (2 ^ (K'' + 2 - 2)), (j.val % 2 ^ (K'' + 2 - 2) = z.val) ↔ z = z0 :=
              fun z => ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
            have ht : ∀ z : Fin (2 ^ (K'' + 2 - 2)),
                (1 / (2 : ℚ) ^ K'') * (if j.val % 2 ^ (K'' + 2 - 2) = z.val then (1 / 2 : ℚ) else 0) =
                  if z = z0 then (1 / (2 : ℚ) ^ K'') * (1 / 2 : ℚ) else 0 := by
              intro z
              rw [if_congr (hiff z) rfl rfl]
              split_ifs <;> ring
            change (∑ z : Fin (2 ^ (K'' + 2 - 2)),
              (1 / (2 : ℚ) ^ K'') * (if j.val % 2 ^ (K'' + 2 - 2) = z.val then (1 / 2 : ℚ) else 0)) =
              1 / (2 : ℚ) ^ (K'' + 1)
            rw [Finset.sum_congr rfl fun z _ => ht z]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, pow_succ']
            ring
          have houter_eq : outerOne (fun _ : Fin (2 ^ (K'' + 2 - 1)) => 1 / (2 : ℚ) ^ (K'' + 1)) =
              unifRankOneMat (2 ^ (K'' + 2 - 1)) := by
            ext i j
            simp [outerOne, unifRankOneMat]
          have hpow' : (dyadicBitKer 3 (K'' + 2)) ^ (K'' + 2 - 1) =
              unifRankOneMat (2 ^ (K'' + 2 - 1)) := by
            have hp0 := hstep.2.2.2.2.1
            change (dyadicBitKer 3 (K'' + 2)) ^ (K'' + 2 - 1) =
              outerOne (Matrix.vecMul (fun _ : Fin (2 ^ K'') => 1 / (2 : ℚ) ^ K'')
                (dyadicRMat (K'' + 2))) at hp0
            rw [hp0, hvec_unif, houter_eq]
          have hnil' : (dyadicBitKer 3 (K'' + 2) - unifRankOneMat (2 ^ (K'' + 2 - 1))) ^
              (K'' + 2 - 1) = 0 := by
            have hn0 := hstep.2.2.2.2.2
            change (dyadicBitKer 3 (K'' + 2) -
              outerOne (Matrix.vecMul (fun _ : Fin (2 ^ K'') => 1 / (2 : ℚ) ^ K'')
                (dyadicRMat (K'' + 2)))) ^ (K'' + 2 - 1) = 0 at hn0
            rw [hvec_unif, houter_eq] at hn0
            exact hn0
          exact ⟨dyadicBitKer_nonneg 3 _ hK2_1, dyadicBitKer_rowSum hK2_1,
            hpow', fun _ => hnil',
            by rw [show max 1 (K'' + 2 - 1) = K'' + 1 by omega]; exact hnil'⟩

/-! ### Reusable Periodic Dyadic-Tail Identity & Universal ALL-`M` `3`-Adic Nilpotence -/

/-- Universal periodic dyadic-tail identity (`1D` lemma shared by `M = 1` joint collapse and
`mod (2^K · 3^M · p)` prime projection): for ANY `ord2`-periodic function `f : ℕ → ℚ` with
`0 < ord2` and `ord2 ∣ L` (`0 < L`), truncating at `K ≥ 1` plus the geometric `2^{-L}` tail
recovers `∑_{v=1}^{ord2} 2^{ord2 - v} f(v) / (2^{ord2} - 1)` identically! -/
theorem dyadicTailPeriodicSum (f : ℕ → ℚ) (ord2 L : ℕ)
    (hord : 0 < ord2) (hL : 0 < L) (hdiv : ord2 ∣ L) (hper : ∀ n, f (n + ord2) = f n) :
    ∀ K : ℕ, 1 ≤ K →
      (∑ v ∈ Finset.Ico 1 K, (1 / 2 : ℚ) ^ v * f v) +
        (1 / 2 : ℚ) ^ (K - 1) *
          (∑ t0 ∈ Finset.range L, ((2 ^ (L - 1 - t0) : ℕ) : ℚ) * f (K + t0)) /
            ((2 ^ L - 1 : ℕ) : ℚ) =
        (∑ v ∈ Finset.Icc 1 ord2, ((2 ^ (ord2 - v) : ℕ) : ℚ) * f v) /
          ((2 ^ ord2 - 1 : ℕ) : ℚ) := by
  have hperL : ∀ n, f (n + L) = f n := by
    rcases hdiv with ⟨q, hq⟩
    intro n
    rw [hq]
    clear hq
    induction q with
    | zero => simp
    | succ q ih => rw [mul_add, mul_one, ← add_assoc, hper, ih]
  have hbase :
      (∑ t0 ∈ Finset.range L, ((2 ^ (L - 1 - t0) : ℕ) : ℚ) * f (1 + t0)) / ((2 ^ L - 1 : ℕ) : ℚ) =
        (∑ v ∈ Finset.Icc 1 ord2, ((2 ^ (ord2 - v) : ℕ) : ℚ) * f v) / ((2 ^ ord2 - 1 : ℕ) : ℚ) := by
    rcases hdiv with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | qp
      · simp at hq; omega
      · exact qp
    have hnum_eq :
        (∑ t0 ∈ Finset.range (ord2 * q), ((2 ^ (ord2 * q - 1 - t0) : ℕ) : ℚ) * f (1 + t0)) =
          ((∑ b ∈ Finset.range q, ((2 ^ (ord2 * (q - 1 - b)) : ℕ) : ℚ))) *
            (∑ v ∈ Finset.Icc 1 ord2, ((2 ^ (ord2 - v) : ℕ) : ℚ) * f v) := by
      let e : Fin q × Fin ord2 ≃ Fin (ord2 * q) :=
        { toFun := fun p => ⟨p.1.val * ord2 + p.2.val, by
            have h1 : p.1.val + 1 ≤ q := p.1.isLt
            have h2 : p.2.val < ord2 := p.2.isLt
            nlinarith⟩
          invFun := fun t =>
            ⟨⟨t.val / ord2, Nat.div_lt_of_lt_mul t.isLt⟩,
             ⟨t.val % ord2, Nat.mod_lt _ hord⟩⟩
          left_inv := fun p => Prod.ext
            (Fin.ext (by
              dsimp only
              rw [mul_comm p.1.val ord2, Nat.mul_add_div hord, Nat.div_eq_of_lt p.2.isLt, add_zero]))
            (Fin.ext (by
              dsimp only
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]))
          right_inv := fun t => Fin.ext (by dsimp only; rw [mul_comm, Nat.div_add_mod]) }
      have hfinL : (∑ t0 ∈ Finset.range (ord2 * q), ((2 ^ (ord2 * q - 1 - t0) : ℕ) : ℚ) * f (1 + t0)) =
          ∑ t : Fin (ord2 * q), ((2 ^ (ord2 * q - 1 - t.val) : ℕ) : ℚ) * f (1 + t.val) :=
        (Fin.sum_univ_eq_sum_range _ _).symm
      rw [hfinL, ← Fintype.sum_equiv e
        (fun p : Fin q × Fin ord2 =>
          ((2 ^ (ord2 * q - 1 - (p.1.val * ord2 + p.2.val)) : ℕ) : ℚ) *
            f (1 + (p.1.val * ord2 + p.2.val)))
        _
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      have hfper : ∀ m (b : Fin q), f (m + b.val * ord2) = f m := by
        intro m b
        rcases b with ⟨bv, hb⟩
        induction bv with
        | zero => simp
        | succ bv ih =>
            have hadd : m + (bv + 1) * ord2 = (m + bv * ord2) + ord2 := by ring
            dsimp only
            rw [hadd, hper, ih (by omega)]
      have hterm : ∀ b : Fin q,
          (∑ u : Fin ord2, ((2 ^ (ord2 * q - 1 - (b.val * ord2 + u.val)) : ℕ) : ℚ) *
            f (1 + (b.val * ord2 + u.val))) =
          ((2 ^ (ord2 * (q - 1 - b.val)) : ℕ) : ℚ) *
            ∑ v ∈ Finset.Icc 1 ord2, ((2 ^ (ord2 - v) : ℕ) : ℚ) * f v := by
        intro b
        rw [Finset.mul_sum]
        have hIcc : (∑ v ∈ Finset.Icc 1 ord2, ((2 ^ (ord2 * (q - 1 - b.val)) : ℕ) : ℚ) *
            (((2 ^ (ord2 - v) : ℕ) : ℚ) * f v)) =
            ∑ u : Fin ord2, ((2 ^ (ord2 * (q - 1 - b.val)) : ℕ) : ℚ) *
              (((2 ^ (ord2 - (u.val + 1)) : ℕ) : ℚ) * f (u.val + 1)) := by
          let e2 : Fin ord2 ≃ Finset.Icc 1 ord2 :=
            { toFun := fun u => ⟨u.val + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, u.isLt⟩⟩
              invFun := fun v => ⟨v.1 - 1, by
                have hv := Finset.mem_Icc.mp v.property
                exact Nat.lt_of_lt_of_le (Nat.sub_lt hv.1 (by decide)) hv.2⟩
              left_inv := fun u => Fin.ext (by simp)
              right_inv := fun v => Subtype.ext (by
                have hv := Finset.mem_Icc.mp v.property
                exact Nat.sub_add_cancel hv.1) }
          rw [← Finset.sum_attach (Finset.Icc 1 ord2)]
          exact (Fintype.sum_equiv e2
            (fun u : Fin ord2 => ((2 ^ (ord2 * (q - 1 - b.val)) : ℕ) : ℚ) *
              (((2 ^ (ord2 - (u.val + 1)) : ℕ) : ℚ) * f (u.val + 1)))
            (fun v : Finset.Icc 1 ord2 => ((2 ^ (ord2 * (q - 1 - b.val)) : ℕ) : ℚ) *
              (((2 ^ (ord2 - v.1) : ℕ) : ℚ) * f v.1))
            (fun _ => rfl)).symm
        rw [hIcc]
        refine Finset.sum_congr rfl fun u _ => ?_
        have h1 : 1 + (b.val * ord2 + u.val) = (u.val + 1) + b.val * ord2 := by ring
        rw [h1, hfper (u.val + 1) b]
        have hexp : ord2 * q - 1 - (b.val * ord2 + u.val) =
            ord2 * (q - 1 - b.val) + (ord2 - (u.val + 1)) := by
          have hb : b.val + 1 ≤ q := b.isLt
          have hu : u.val + 1 ≤ ord2 := u.isLt
          have hsp : ord2 * (q - 1 - b.val) + ord2 * b.val + ord2 = ord2 * q := by
            calc ord2 * (q - 1 - b.val) + ord2 * b.val + ord2
                = ord2 * ((q - 1 - b.val) + b.val + 1) := by ring
              _ = ord2 * q := by congr 1; omega
          have hm_comm : b.val * ord2 = ord2 * b.val := mul_comm _ _
          omega
        rw [hexp, pow_add]
        push_cast
        ring
      simp_rw [hterm, ← Finset.sum_mul]
      rw [← Fin.sum_univ_eq_sum_range]
    have hgeom : (∑ b ∈ Finset.range q, ((2 ^ (ord2 * (q - 1 - b)) : ℕ) : ℚ)) *
        ((2 ^ ord2 - 1 : ℕ) : ℚ) = ((2 ^ (ord2 * q) - 1 : ℕ) : ℚ) := by
      have hp1 : 1 ≤ 2 ^ ord2 := Nat.one_le_two_pow
      have hpL : 1 ≤ 2 ^ (ord2 * q) := Nat.one_le_two_pow
      rw [Nat.cast_sub hp1, Nat.cast_sub hpL, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      have htel :
          (∑ b ∈ Finset.range q, (2 : ℚ) ^ (ord2 * (q - 1 - b))) * ((2 : ℚ) ^ ord2 - 1) =
            ∑ b ∈ Finset.range q,
              ((2 : ℚ) ^ (ord2 * (q - b)) - (2 : ℚ) ^ (ord2 * (q - 1 - b))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hbq : b < q := Finset.mem_range.mp hb
        have hmul : ord2 * (q - 1 - b) + ord2 = ord2 * (q - b) := by
          have : (q - 1 - b) + 1 = q - b := by omega
          calc ord2 * (q - 1 - b) + ord2 = ord2 * ((q - 1 - b) + 1) := by ring
            _ = ord2 * (q - b) := by rw [this]
        rw [mul_sub, mul_one, ← pow_add, hmul]
      push_cast
      rw [htel]
      have hsub_tel : ∀ n : ℕ, n ≤ q →
          (∑ b ∈ Finset.range n,
            ((2 : ℚ) ^ (ord2 * (q - b)) - (2 : ℚ) ^ (ord2 * (q - 1 - b)))) =
          (2 : ℚ) ^ (ord2 * q) - (2 : ℚ) ^ (ord2 * (q - n)) := by
        intro n hn
        induction n with
        | zero => simp
        | succ n ih =>
            rw [Finset.sum_range_succ, ih (by omega)]
            have : q - (n + 1) = q - 1 - n := by omega
            rw [this]
            ring
      rw [hsub_tel q le_rfl, Nat.sub_self, mul_zero, pow_zero]
    rw [hq, hnum_eq]
    have hden1 : ((2 ^ ord2 - 1 : ℕ) : ℚ) ≠ 0 := by
      have : 1 < 2 ^ ord2 := Nat.one_lt_pow hord.ne' (by decide)
      exact Nat.cast_ne_zero.mpr (by omega)
    have hden2 : ((2 ^ (ord2 * q) - 1 : ℕ) : ℚ) ≠ 0 := by
      have : 1 < 2 ^ (ord2 * q) := Nat.one_lt_pow (by positivity) (by decide)
      exact Nat.cast_ne_zero.mpr (by omega)
    rw [div_eq_div_iff hden2 hden1]
    calc ((∑ b ∈ Finset.range q, ((2 ^ (ord2 * (q - 1 - b)) : ℕ) : ℚ)) *
            ∑ v ∈ Finset.Icc 1 ord2, ((2 ^ (ord2 - v) : ℕ) : ℚ) * f v) *
          ((2 ^ ord2 - 1 : ℕ) : ℚ)
        = ((∑ b ∈ Finset.range q, ((2 ^ (ord2 * (q - 1 - b)) : ℕ) : ℚ)) *
            ((2 ^ ord2 - 1 : ℕ) : ℚ)) *
            ∑ v ∈ Finset.Icc 1 ord2, ((2 ^ (ord2 - v) : ℕ) : ℚ) * f v := by ring
      _ = ((2 ^ (ord2 * q) - 1 : ℕ) : ℚ) *
            ∑ v ∈ Finset.Icc 1 ord2, ((2 ^ (ord2 - v) : ℕ) : ℚ) * f v := by rw [hgeom]
      _ = (∑ v ∈ Finset.Icc 1 ord2, ((2 ^ (ord2 - v) : ℕ) : ℚ) * f v) *
            ((2 ^ (ord2 * q) - 1 : ℕ) : ℚ) := by ring
  intro K hK
  induction K with
  | zero => omega
  | succ K ih =>
      cases K with
      | zero =>
          simp only [Finset.Ico_self, Finset.sum_empty, Nat.sub_self, pow_zero, one_mul, zero_add]
          exact hbase
      | succ K' =>
          have ih' := ih (by omega)
          have hIco : Finset.Ico 1 (K' + 2) = insert (K' + 1) (Finset.Ico 1 (K' + 1)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnot : K' + 1 ∉ Finset.Ico 1 (K' + 1) := by simp
          rw [hIco, Finset.sum_insert hnot]
          have hstep_tail :
              (1 / 2 : ℚ) ^ (K' + 1) * f (K' + 1) +
                (1 / 2 : ℚ) ^ (K' + 2 - 1) *
                  (∑ t0 ∈ Finset.range L, ((2 ^ (L - 1 - t0) : ℕ) : ℚ) * f (K' + 2 + t0)) /
                    ((2 ^ L - 1 : ℕ) : ℚ) =
              (1 / 2 : ℚ) ^ (K' + 1 - 1) *
                (∑ t0 ∈ Finset.range L, ((2 ^ (L - 1 - t0) : ℕ) : ℚ) * f (K' + 1 + t0)) /
                  ((2 ^ L - 1 : ℕ) : ℚ) := by
            have hL1 : L = (L - 1) + 1 := (Nat.sub_add_cancel hL).symm
            have hsplitL :
                (∑ t0 ∈ Finset.range L, ((2 ^ (L - 1 - t0) : ℕ) : ℚ) * f (K' + 1 + t0)) =
                  ((2 ^ (L - 1) : ℕ) : ℚ) * f (K' + 1) +
                    ∑ t1 ∈ Finset.range (L - 1), ((2 ^ (L - 1 - (t1 + 1)) : ℕ) : ℚ) * f (K' + 2 + t1) := by
              conv_lhs => arg 1; rw [hL1]
              rw [Finset.sum_range_succ']
              simp only [Nat.sub_zero, add_zero]
              rw [add_comm]
              congr 1
              refine Finset.sum_congr rfl fun t1 _ => ?_
              have : K' + 1 + (t1 + 1) = K' + 2 + t1 := by omega
              rw [this]
            have hsplitR :
                (∑ t0 ∈ Finset.range L, ((2 ^ (L - 1 - t0) : ℕ) : ℚ) * f (K' + 2 + t0)) =
                  (∑ t1 ∈ Finset.range (L - 1), ((2 ^ (L - 1 - t1) : ℕ) : ℚ) * f (K' + 2 + t1)) +
                    f (K' + 1) := by
              conv_lhs => arg 1; rw [hL1]
              rw [Finset.sum_range_succ]
              simp only [Nat.sub_self, pow_zero, Nat.cast_one, one_mul]
              congr 1
              have hper' : K' + 2 + (L - 1) = (K' + 1) + L := by omega
              rw [hper', hperL (K' + 1)]
            have hrel_sums :
                (∑ t0 ∈ Finset.range L, ((2 ^ (L - 1 - t0) : ℕ) : ℚ) * f (K' + 1 + t0)) =
                  ((2 ^ (L - 1) : ℕ) : ℚ) * f (K' + 1) +
                    (1 / 2 : ℚ) * ((∑ t0 ∈ Finset.range L,
                      ((2 ^ (L - 1 - t0) : ℕ) : ℚ) * f (K' + 2 + t0)) - f (K' + 1)) := by
              rw [hsplitL, hsplitR, add_sub_cancel_right]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t1 ht1 => ?_
              have ht1L : t1 < L - 1 := Finset.mem_range.mp ht1
              have hexp : 2 ^ (L - 1 - t1) = 2 * 2 ^ (L - 1 - (t1 + 1)) := by
                conv_lhs => rw [show L - 1 - t1 = (L - 1 - (t1 + 1)) + 1 by omega, pow_succ']
              rw [hexp, Nat.cast_mul, Nat.cast_ofNat]
              ring
            have hdenL : ((2 ^ L - 1 : ℕ) : ℚ) ≠ 0 := by
              have : 1 < 2 ^ L := Nat.one_lt_pow hL.ne' (by decide)
              exact Nat.cast_ne_zero.mpr (by omega)
            have h2L_eq : ((2 ^ L - 1 : ℕ) : ℚ) = 2 * ((2 ^ (L - 1) : ℕ) : ℚ) - 1 := by
              have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
              have h2 : 2 ^ L = 2 * 2 ^ (L - 1) := by conv_lhs => rw [hL1, pow_succ']
              rw [Nat.cast_sub h1, h2, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
            rw [hrel_sums, show K' + 2 - 1 = K' + 1 by omega, show K' + 1 - 1 = K' by omega]
            field_simp [hdenL]
            rw [pow_succ (1 / 2 : ℚ) K', h2L_eq]
            ring
          linarith

/-! ### Universal ALL-`M ≥ 1` `3`-Adic Krasikov Forward Operator (`krasikovFwdMat M`) -/

/-- Exact rational forward Syracuse transfer matrix `P_M` on `(ℤ / 3^M ℤ)^×` (size `2 · 3^{M-1}`),
for ALL `M ≥ 1`. -/
def krasikovFwdMat (M : ℕ) : Matrix (Fin (2 * 3 ^ (M - 1))) (Fin (2 * 3 ^ (M - 1))) ℚ :=
  let n := 2 * 3 ^ (M - 1)
  let m := 3 ^ M
  let inv2 := (m + 1) / 2
  Matrix.of fun i j =>
    let y0 := (3 * unitThreePowOfFin i.val + 1) % m
    let s := unitThreePowOfFin j.val
    (∑ v ∈ Finset.Icc 1 n,
      if (y0 * powModNat inv2 v m) % m = s then ((2 ^ (n - v) : ℕ) : ℚ) else 0) /
      ((2 ^ n - 1 : ℕ) : ℚ)

theorem krasikovFwdMat_nonneg (M : ℕ) (i j : Fin (2 * 3 ^ (M - 1))) :
    0 ≤ krasikovFwdMat M i j := by
  unfold krasikovFwdMat
  simp only [Matrix.of_apply]
  refine div_nonneg (Finset.sum_nonneg fun v _ => ?_) (by positivity)
  split_ifs <;> positivity

theorem unitThreePow_lt {M k : ℕ} (hM : 1 ≤ M) (hk : k < 2 * 3 ^ (M - 1)) :
    unitThreePowOfFin k < 3 ^ M := by
  unfold unitThreePowOfFin
  have hM1 : 3 ^ M = 3 * 3 ^ (M - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hM, Nat.pow_succ']
  omega

private theorem unitThreePow_mod3 (k : ℕ) : unitThreePowOfFin k % 3 ≠ 0 := by
  unfold unitThreePowOfFin; omega

private theorem unitThreePow_inv {M r : ℕ} (hM : 1 ≤ M) (hr : r < 3 ^ M) (h3 : r % 3 ≠ 0) :
    ∃ j : Fin (2 * 3 ^ (M - 1)), unitThreePowOfFin j.val = r := by
  have hM1 : 3 ^ M = 3 * 3 ^ (M - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hM, Nat.pow_succ']
  let jv := 2 * (r / 3) + (r % 3 - 1)
  have hj_lt : jv < 2 * 3 ^ (M - 1) := by dsimp only [jv]; omega
  refine ⟨⟨jv, hj_lt⟩, ?_⟩
  unfold unitThreePowOfFin
  dsimp only [jv]
  omega

private theorem unitThreePow_inj {k₁ k₂ : ℕ}
    (h : unitThreePowOfFin k₁ = unitThreePowOfFin k₂) : k₁ = k₂ := by
  unfold unitThreePowOfFin at h; omega

theorem krasikovFwdMat_rowSum {M : ℕ} (hM : 1 ≤ M) (i : Fin (2 * 3 ^ (M - 1))) :
    ∑ j : Fin (2 * 3 ^ (M - 1)), krasikovFwdMat M i j = 1 := by
  unfold krasikovFwdMat
  simp only [Matrix.of_apply, ← Finset.sum_div]
  let n := 2 * 3 ^ (M - 1)
  let m := 3 ^ M
  let inv2 := (m + 1) / 2
  let y0 := (3 * unitThreePowOfFin i.val + 1) % m
  have hm_pos : 0 < m := by positivity
  have hm3 : 3 ∣ m := dvd_pow_self 3 (Nat.pos_iff_ne_zero.mp hM)
  have hy0_mod3 : y0 % 3 ≠ 0 := by
    dsimp only [y0]
    have : ((3 * unitThreePowOfFin i.val + 1) % m) % 3 = (3 * unitThreePowOfFin i.val + 1) % 3 :=
      Nat.mod_mod_of_dvd _ hm3
    omega
  have hinv2_mod3 : inv2 % 3 ≠ 0 := by
    dsimp only [inv2, m]
    have hm_mod : 3 ^ M % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hm3
    have hm_odd_all : ∀ t : ℕ, 3 ^ t % 2 = 1 := fun t => by
      induction t with | zero => rfl | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    have hm_odd : 3 ^ M % 2 = 1 := hm_odd_all M
    omega
  have hp_mod3 : ∀ v : ℕ, ((y0 * powModNat inv2 v m) % m) % 3 ≠ 0 := by
    intro v
    have hy0_1 : (3 * unitThreePowOfFin i.val + 1) % 3 = 1 := by omega
    have hm' : ((y0 * powModNat inv2 v m) % m) % 3 = (y0 * powModNat inv2 v m) % 3 :=
      Nat.mod_mod_of_dvd _ hm3
    rw [hm', powModNat_eq, Nat.mul_mod]
    have hy0m : y0 % 3 = 1 := by dsimp only [y0]; rw [Nat.mod_mod_of_dvd _ hm3, hy0_1]
    have hinv_ne : inv2 % 3 = 1 ∨ inv2 % 3 = 2 := by have := Nat.mod_lt inv2 (by decide : 0 < 3); omega
    have hpow : ∀ t : ℕ, (inv2 ^ t) % 3 ≠ 0 := by
      intro t
      induction t with
      | zero => norm_num
      | succ t ih =>
          rw [pow_succ, Nat.mul_mod]
          have ht_ne : inv2 ^ t % 3 = 1 ∨ inv2 ^ t % 3 = 2 := by
            have := Nat.mod_lt (inv2 ^ t) (by decide : 0 < 3); omega
          rcases ht_ne with a | a <;> rcases hinv_ne with b | b <;> rw [a, b] <;> norm_num
    rw [Nat.mod_mod_of_dvd _ hm3]
    change (3 * unitThreePowOfFin i.val + 1) % 3 * (inv2 ^ v % m % 3) % 3 ≠ 0
    rw [hy0_1]
    have hp := hpow v
    rw [Nat.mod_mod_of_dvd _ hm3]
    rcases (by omega : inv2 ^ v % 3 = 1 ∨ inv2 ^ v % 3 = 2) with b | b <;>
      rw [b] <;> norm_num
  rw [Finset.sum_comm]
  have hinner : ∀ v ∈ Finset.Icc 1 (2 * 3 ^ (M - 1)),
      (∑ j : Fin (2 * 3 ^ (M - 1)),
        if ((3 * unitThreePowOfFin i.val + 1) % m * powModNat inv2 v m) % m = unitThreePowOfFin j.val then
          ((2 ^ (2 * 3 ^ (M - 1) - v) : ℕ) : ℚ) else 0) =
      ((2 ^ (2 * 3 ^ (M - 1) - v) : ℕ) : ℚ) := by
    intro v _
    have hlt : (y0 * powModNat inv2 v m) % m < m := Nat.mod_lt _ hm_pos
    rcases unitThreePow_inv hM hlt (hp_mod3 v) with ⟨j0, hj0⟩
    have hiff : ∀ j : Fin (2 * 3 ^ (M - 1)),
        (((3 * unitThreePowOfFin i.val + 1) % m * powModNat inv2 v m) % m = unitThreePowOfFin j.val) ↔ j = j0 := by
      intro j; change (y0 * powModNat inv2 v m) % m = unitThreePowOfFin j.val ↔ j = j0; rw [← hj0]
      exact ⟨fun h => Fin.ext (unitThreePow_inj h.symm), fun h => by rw [h]⟩
    rw [Finset.sum_congr rfl fun j _ => if_congr (hiff j) rfl rfl]
    simp
  rw [Finset.sum_congr rfl hinner]
  have hsum_pow : (∑ v ∈ Finset.Icc 1 n, ((2 ^ (n - v) : ℕ) : ℚ)) = ((2 ^ n - 1 : ℕ) : ℚ) := by
    have hn_pos : 0 < n := by dsimp only [n]; positivity
    have hn1 : 1 ≤ n := hn_pos
    have heq : (∑ v ∈ Finset.Icc 1 n, ((2 ^ (n - v) : ℕ) : ℚ)) =
        ∑ k ∈ Finset.range n, (2 : ℚ) ^ k := by
      symm
      refine Finset.sum_bij' (fun k _ => n - k) (fun v _ => n - v) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
      · intro v hv; simp only [Finset.mem_Icc, Finset.mem_range] at hv ⊢; omega
      · intro k hk; simp only [Finset.mem_range] at hk; omega
      · intro v hv; simp only [Finset.mem_Icc] at hv; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        rw [show n - (n - k) = k by omega]; push_cast; rfl
    rw [heq]
    have htel : ∀ k : ℕ, ∑ t ∈ Finset.range k, (2 : ℚ) ^ t = (2 : ℚ) ^ k - 1 := by
      intro k; induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [htel n, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hden : ((2 ^ n - 1 : ℕ) : ℚ) ≠ 0 := by
    have hn_pos : 0 < n := by dsimp only [n]; positivity
    have : 1 < 2 ^ n := Nat.one_lt_pow hn_pos.ne' (by decide)
    exact Nat.cast_ne_zero.mpr (by omega)
  rw [hsum_pow, div_self hden]

/-- Left factor `U_M : (2 · 3^M) × (2 · 3^{M-1})` of `krasikovFwdMat (M + 1)` (`M ≥ 1`). -/
def fwdUMat (M : ℕ) : Matrix (Fin (2 * 3 ^ M)) (Fin (2 * 3 ^ (M - 1))) ℚ :=
  Matrix.of fun i k => if i.val % (2 * 3 ^ (M - 1)) = k.val then 1 else 0

/-- Right factor `V_M : (2 · 3^{M-1}) × (2 · 3^M)` of `krasikovFwdMat (M + 1)` (`M ≥ 1`). -/
def fwdVMat (M : ℕ) (_hM : 1 ≤ M) : Matrix (Fin (2 * 3 ^ (M - 1))) (Fin (2 * 3 ^ M)) ℚ :=
  let n := 2 * 3 ^ (M - 1)
  let n1 := 2 * 3 ^ M
  have hle : n ≤ n1 := by
    have : 3 ^ (M - 1) ≤ 3 ^ M := Nat.pow_le_pow_right (by decide) (Nat.sub_le M 1)
    exact Nat.mul_le_mul_left 2 this
  Matrix.of fun k j =>
    krasikovFwdMat (M + 1) ⟨k.val, by rw [Nat.add_sub_cancel]; exact lt_of_lt_of_le k.isLt hle⟩ j

private theorem pow_two_three_pow_mod {M : ℕ} (hM : 1 ≤ M) :
    2 ^ (2 * 3 ^ (M - 1)) % 3 ^ M = 1 % 3 ^ M := by
  have hcop : Nat.Coprime 2 (3 ^ M) := (by decide : Nat.Coprime 2 3).pow_right M
  have htot := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) hM] at htot
  simpa [Nat.ModEq, mul_comm] using htot

private theorem inv2_pow_mod_three_pow {M : ℕ} (hM : 1 ≤ M) :
    let m := 3 ^ M
    let inv2 := (m + 1) / 2
    inv2 ^ (2 * 3 ^ (M - 1)) % m = 1 % m := by
  intro m inv2
  have hm_odd : m % 2 = 1 := by
    dsimp only [m]
    clear hM; induction M with | zero => rfl | succ k ih => rw [pow_succ]; omega
  have h2inv : 2 * inv2 % m = 1 % m := by
    have : 2 * inv2 = m + 1 := by dsimp only [inv2]; omega
    rw [this, add_comm, Nat.add_mod_right]
  have hpow_both : (2 * inv2) ^ (2 * 3 ^ (M - 1)) % m = 1 % m := by
    rw [Nat.pow_mod, h2inv, ← Nat.pow_mod, one_pow]
  rw [mul_pow, Nat.mul_mod, show 2 ^ (2 * 3 ^ (M - 1)) % m = 1 % m from
    pow_two_three_pow_mod hM, ← Nat.mul_mod, one_mul] at hpow_both
  exact hpow_both

/-- Universal `U · V` factorization of `krasikovFwdMat`:
for EVERY `M ≥ 1`, `krasikovFwdMat (M + 1) = fwdUMat M * fwdVMat M` AND
`fwdVMat M * fwdUMat M = krasikovFwdMat M`. -/
theorem krasikovFwdMat_uv {M : ℕ} (hM : 1 ≤ M) :
    (krasikovFwdMat (M + 1) = fwdUMat M * fwdVMat M hM) ∧
    (fwdVMat M hM * fwdUMat M = krasikovFwdMat M) := by
  have hn_pos : 0 < 2 * 3 ^ (M - 1) := by positivity
  have h3sp : 3 ^ M = 3 * 3 ^ (M - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hM, Nat.pow_succ']
  have hnsp : 2 * 3 ^ M = 3 * (2 * 3 ^ (M - 1)) := by rw [h3sp]; ring
  have hle : 2 * 3 ^ (M - 1) ≤ 2 * 3 ^ M := by rw [hnsp]; omega
  have hmod_unit : ∀ i : Fin (2 * 3 ^ M),
      unitThreePowOfFin i.val % 3 ^ M = unitThreePowOfFin (i.val % (2 * 3 ^ (M - 1))) := by
    intro i
    have hdm := (Nat.mod_add_div i.val (2 * 3 ^ (M - 1))).symm
    set r0 := i.val % (2 * 3 ^ (M - 1))
    set q := i.val / (2 * 3 ^ (M - 1))
    have hu : unitThreePowOfFin i.val = unitThreePowOfFin r0 + 3 ^ M * q := by
      unfold unitThreePowOfFin
      have hr0 : r0 < 2 * 3 ^ (M - 1) := Nat.mod_lt _ hn_pos
      have hdm2 : i.val = 2 * (r0 / 2 + 3 ^ (M - 1) * q) + r0 % 2 := by
        rw [hdm]; have := (Nat.div_add_mod r0 2).symm; linarith
      have hi_mod2 : i.val % 2 = r0 % 2 := by
        rw [hdm2]; have := Nat.mod_lt r0 (by decide : 0 < 2); omega
      have hi_div2 : i.val / 2 = r0 / 2 + 3 ^ (M - 1) * q := by
        rw [hdm2]; have := Nat.mod_lt r0 (by decide : 0 < 2); omega
      rw [hi_div2, hi_mod2, h3sp]; ring
    have hr0_lt : unitThreePowOfFin r0 < 3 ^ M := unitThreePow_lt hM (Nat.mod_lt _ hn_pos)
    rw [hu, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0_lt]
  have hUV : krasikovFwdMat (M + 1) = fwdUMat M * fwdVMat M hM := by
    ext i j
    unfold fwdUMat fwdVMat
    simp only [Matrix.mul_apply, Matrix.of_apply]
    let k0 : Fin (2 * 3 ^ (M - 1)) := ⟨i.val % (2 * 3 ^ (M - 1)), Nat.mod_lt _ hn_pos⟩
    have hiff : ∀ k : Fin (2 * 3 ^ (M - 1)), (i.val % (2 * 3 ^ (M - 1)) = k.val) ↔ k = k0 :=
      fun k => ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
    have ht : ∀ k : Fin (2 * 3 ^ (M - 1)),
        (if i.val % (2 * 3 ^ (M - 1)) = k.val then (1 : ℚ) else 0) *
          krasikovFwdMat (M + 1) ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ j =
        if k = k0 then krasikovFwdMat (M + 1) ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ j else 0 := by
      intro k; rw [if_congr (hiff k) rfl rfl]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun k _ => ht k]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold krasikovFwdMat
    simp only [Matrix.of_apply]
    have hy : (3 * unitThreePowOfFin k0.val + 1) % 3 ^ (M + 1) =
        (3 * unitThreePowOfFin i.val + 1) % 3 ^ (M + 1) := by
      have hdm := (Nat.mod_add_div (unitThreePowOfFin i.val) (3 ^ M)).symm
      rw [hmod_unit i] at hdm
      have hm1 : 3 ^ (M + 1) = 3 * 3 ^ M := by rw [pow_succ']
      conv_rhs => rw [hdm]
      rw [show 3 * (unitThreePowOfFin k0.val + 3 ^ M * (unitThreePowOfFin i.val / 3 ^ M)) + 1 =
        (3 * unitThreePowOfFin k0.val + 1) + 3 ^ (M + 1) * (unitThreePowOfFin i.val / 3 ^ M) by
        rw [hm1]; ring]
      rw [Nat.add_mul_mod_self_left]
    rw [hy]
  have hVU : fwdVMat M hM * fwdUMat M = krasikovFwdMat M := by
    ext k m'
    unfold fwdVMat fwdUMat
    simp only [Matrix.mul_apply, Matrix.of_apply]
    let n := 2 * 3 ^ (M - 1)
    let n1 := 2 * 3 ^ M
    let m0 := 3 ^ M
    let m1 := 3 ^ (M + 1)
    have hm0_dvd : m0 ∣ m1 := ⟨3, by dsimp only [m0, m1]; rw [pow_succ]⟩
    have hm0_pos : 0 < m0 := by positivity
    have hinv2_mod : ((m1 + 1) / 2) % m0 = ((m0 + 1) / 2) % m0 := by
      have hm1_odd : m1 % 2 = 1 := by
        dsimp only [m1]; clear hM hUV hmod_unit hn_pos
        induction (M + 1) with | zero => rfl | succ t ih => rw [pow_succ]; omega
      have hm0_odd : m0 % 2 = 1 := by
        dsimp only [m0]; clear hM hUV hmod_unit hn_pos
        induction M with | zero => rfl | succ t ih => rw [pow_succ]; omega
      have hcop : Nat.Coprime 2 m0 := (by decide : Nat.Coprime 2 3).pow_right M
      have hm_eq : 2 * ((m1 + 1) / 2) ≡ 2 * ((m0 + 1) / 2) [MOD m0] := by
        have h1 : 2 * ((m1 + 1) / 2) = m1 + 1 := by omega
        have h2 : 2 * ((m0 + 1) / 2) = m0 + 1 := by omega
        rw [h1, h2, Nat.ModEq, show m1 = 3 * m0 by dsimp only [m0, m1]; rw [pow_succ']]
        rw [show 3 * m0 + 1 = 1 + m0 * 3 by ring, Nat.add_mul_mod_self_left,
          add_comm m0 1, Nat.add_mod_right]
      exact (Nat.ModEq.cancel_left_of_coprime hcop.symm hm_eq)
    have hstep_mod : ∀ v : ℕ,
        (((3 * unitThreePowOfFin k.val + 1) % m1 * powModNat ((m1 + 1) / 2) v m1) % m1) % m0 =
          ((3 * unitThreePowOfFin k.val + 1) % m0 * powModNat ((m0 + 1) / 2) v m0) % m0 := by
      intro v
      rw [Nat.mod_mod_of_dvd _ hm0_dvd, powModNat_eq, powModNat_eq,
        Nat.mul_mod, Nat.mod_mod_of_dvd _ hm0_dvd, Nat.mod_mod_of_dvd _ hm0_dvd,
        Nat.pow_mod, hinv2_mod, ← Nat.pow_mod, ← Nat.mul_mod]
    have ht_eq : ∀ j : Fin (2 * 3 ^ M),
        krasikovFwdMat (M + 1) ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ j *
          (if j.val % (2 * 3 ^ (M - 1)) = m'.val then (1 : ℚ) else 0) =
        if j.val % (2 * 3 ^ (M - 1)) = m'.val then
          krasikovFwdMat (M + 1) ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ j else 0 := by
      intro j; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => ht_eq j, ← Finset.sum_filter]
    unfold krasikovFwdMat
    simp only [Matrix.of_apply]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hsplit_v : ∀ v ∈ Finset.Icc 1 n1,
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * 3 ^ M) => j.val % n = m'.val),
          if ((3 * unitThreePowOfFin k.val + 1) % m1 * powModNat ((m1 + 1) / 2) v m1) % m1 =
              unitThreePowOfFin j.val then ((2 ^ (n1 - v) : ℕ) : ℚ) else 0) =
        if ((3 * unitThreePowOfFin k.val + 1) % m0 * powModNat ((m0 + 1) / 2) v m0) % m0 =
            unitThreePowOfFin m'.val then ((2 ^ (n1 - v) : ℕ) : ℚ) else 0 := by
      intro v _
      let target := ((3 * unitThreePowOfFin k.val + 1) % m1 * powModNat ((m1 + 1) / 2) v m1) % m1
      have htar_lt : target < 3 ^ (M + 1) := Nat.mod_lt _ (by positivity)
      have htar_mod3 : target % 3 ≠ 0 := by
        dsimp only [target]
        have h3d : 3 ∣ m1 := dvd_pow_self 3 (Nat.succ_ne_zero M)
        rw [Nat.mod_mod_of_dvd _ h3d, powModNat_eq, Nat.mul_mod,
          Nat.mod_mod_of_dvd _ h3d, Nat.mod_mod_of_dvd _ h3d]
        have hm_odd_all : ∀ t : ℕ, 3 ^ t % 2 = 1 := fun t => by
          induction t with | zero => rfl | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
        have hm1_mod : ((m1 + 1) / 2) % 3 = 2 := by
          have : m1 % 6 = 3 := by
            dsimp only [m1]; rw [pow_succ]
            have := hm_odd_all M
            omega
          omega
        have hk1 : (3 * unitThreePowOfFin k.val + 1) % 3 = 1 := by omega
        have hp2 : ∀ u : ℕ, (((m1 + 1) / 2) ^ u) % 3 ≠ 0 := by
          intro u
          induction u with
          | zero => norm_num
          | succ t ih =>
              rw [pow_succ, Nat.mul_mod, hm1_mod]
              intro h0
              have hx := Nat.mod_lt (((m1 + 1) / 2) ^ t) (by decide : 0 < 3)
              rcases Nat.lt_trichotomy (((m1 + 1) / 2) ^ t % 3) 1 with hlt1 | heq1 | hgt1
              · exact ih (Nat.lt_one_iff.mp hlt1)
              · rw [heq1] at h0; revert h0; decide
              · have : ((m1 + 1) / 2) ^ t % 3 = 2 := Nat.le_antisymm (Nat.le_of_lt_succ hx) hgt1
                rw [this] at h0; revert h0; decide
        rw [hk1, one_mul, Nat.mod_mod]
        exact hp2 v
      rcases unitThreePow_inv (Nat.succ_pos M) htar_lt htar_mod3 with ⟨j0, hj0⟩
      have hiff : ∀ j : Fin (2 * 3 ^ M), target = unitThreePowOfFin j.val ↔ j = j0 := fun j => by
        rw [← hj0]; exact ⟨fun h => Fin.ext (unitThreePow_inj h.symm), fun h => by rw [h]⟩
      rw [Finset.sum_congr rfl fun j _ => if_congr (hiff j) rfl rfl]
      have hj0_mod : (j0.val % n = m'.val) ↔
          (target % m0 = unitThreePowOfFin m'.val) := by
        have hm'lt : unitThreePowOfFin m'.val < m0 := unitThreePow_lt hM m'.isLt
        have hm1_mod : target % m0 = unitThreePowOfFin (j0.val % n) := by
          rw [← hj0]; exact hmod_unit j0
        rw [hm1_mod]
        exact ⟨fun h => by rw [h], fun h => by exact unitThreePow_inj h⟩
      have htar_m0 : target % m0 =
          ((3 * unitThreePowOfFin k.val + 1) % m0 * powModNat ((m0 + 1) / 2) v m0) % m0 :=
        hstep_mod v
      rw [← htar_m0]
      by_cases hm'j : j0 ∈ Finset.univ.filter (fun j : Fin (2 * 3 ^ M) => j.val % n = m'.val)
      · have hsing : (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * 3 ^ M) => j.val % n = m'.val),
            if j = j0 then ((2 ^ (n1 - v) : ℕ) : ℚ) else 0) = ((2 ^ (n1 - v) : ℕ) : ℚ) := by
          simp only [Finset.sum_ite_eq', hm'j, ↓reduceIte]
        have hm'val : j0.val % n = m'.val := (Finset.mem_filter.mp hm'j).2
        simp only [hj0_mod.mp hm'val, ↓reduceIte]
        exact hsing
      · have hnot : ¬ (target % m0 = unitThreePowOfFin m'.val) := by
          intro hh; apply hm'j
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hj0_mod.mpr hh⟩
        simp only [hnot, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj => ?_
        split_ifs with hjj
        · exfalso; apply hm'j; rw [← hjj]; exact hj
        · rfl
    change (∑ v ∈ Finset.Icc 1 n1,
        ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * 3 ^ M) => j.val % n = m'.val),
          if ((3 * unitThreePowOfFin k.val + 1) % m1 * powModNat ((m1 + 1) / 2) v m1) % m1 =
              unitThreePowOfFin j.val then ((2 ^ (n1 - v) : ℕ) : ℚ) else 0) /
        ((2 ^ n1 - 1 : ℕ) : ℚ) =
      (∑ v0 ∈ Finset.Icc 1 n,
        if ((3 * unitThreePowOfFin k.val + 1) % m0 * powModNat ((m0 + 1) / 2) v0 m0) % m0 =
            unitThreePowOfFin m'.val then ((2 ^ (n - v0) : ℕ) : ℚ) else 0) /
        ((2 ^ n - 1 : ℕ) : ℚ)
    rw [Finset.sum_congr rfl hsplit_v]
    -- Now fold Icc 1 (3*n) into q in range 3 and v0 in Icc 1 n
    have hfold :
        (∑ v ∈ Finset.Icc 1 n1,
          if ((3 * unitThreePowOfFin k.val + 1) % m0 * powModNat ((m0 + 1) / 2) v m0) % m0 =
              unitThreePowOfFin m'.val then ((2 ^ (n1 - v) : ℕ) : ℚ) else 0) =
        (1 + (2 : ℚ) ^ n + (2 : ℚ) ^ (2 * n)) *
          ∑ v0 ∈ Finset.Icc 1 n,
            if ((3 * unitThreePowOfFin k.val + 1) % m0 * powModNat ((m0 + 1) / 2) v0 m0) % m0 =
                unitThreePowOfFin m'.val then ((2 ^ (n - v0) : ℕ) : ℚ) else 0 := by
      have hn1_eq : n1 = 3 * n := hnsp
      let e : Fin 3 × Fin n ≃ Finset.Icc 1 n1 :=
        { toFun := fun p => ⟨(p.2.val + 1) + p.1.val * n, Finset.mem_Icc.mpr ⟨by omega, by
            have h1 : p.1.val + 1 ≤ 3 := p.1.isLt
            have h2 : p.2.val + 1 ≤ n := p.2.isLt
            rw [hn1_eq]; nlinarith⟩⟩
          invFun := fun v =>
            let hv := Finset.mem_Icc.mp v.property
            ⟨⟨(v.val - 1) / n, Nat.div_lt_of_lt_mul
                (lt_of_lt_of_eq (Nat.sub_one_lt_of_le hv.1 hv.2) (by rw [hn1_eq, mul_comm]))⟩,
             ⟨(v.val - 1) % n, Nat.mod_lt _ hn_pos⟩⟩
          left_inv := fun p => Prod.ext
            (Fin.ext (by
              dsimp only
              rw [show p.2.val + 1 + p.1.val * n - 1 = n * p.1.val + p.2.val by
                rw [mul_comm p.1.val n]; omega,
                Nat.mul_add_div hn_pos, Nat.div_eq_of_lt p.2.isLt, add_zero]))
            (Fin.ext (by
              dsimp only
              rw [show p.2.val + 1 + p.1.val * n - 1 = p.1.val * n + p.2.val by omega,
                Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt p.2.isLt]))
          right_inv := fun v => Subtype.ext (by
            have hv := Finset.mem_Icc.mp v.property
            dsimp only
            rw [mul_comm ((v.val - 1) / n) n]
            have hdm := Nat.div_add_mod (v.val - 1) n
            have hv1 : 1 ≤ v.val := hv.1
            omega) }
      rw [← Finset.sum_coe_sort (Finset.Icc 1 n1)]
      rw [(Fintype.sum_equiv e
        (fun p : Fin 3 × Fin n =>
          if ((3 * unitThreePowOfFin k.val + 1) % m0 *
              powModNat ((m0 + 1) / 2) ((p.2.val + 1) + p.1.val * n) m0) % m0 =
              unitThreePowOfFin m'.val then ((2 ^ (n1 - ((p.2.val + 1) + p.1.val * n)) : ℕ) : ℚ) else 0)
        (fun x : Finset.Icc 1 n1 =>
          if ((3 * unitThreePowOfFin k.val + 1) % m0 * powModNat ((m0 + 1) / 2) x.1 m0) % m0 =
              unitThreePowOfFin m'.val then ((2 ^ (n1 - x.1) : ℕ) : ℚ) else 0)
        (fun _ => rfl)).symm, Fintype.sum_prod_type]
      have hper_v : ∀ (v0 : ℕ) (q : Fin 3),
          powModNat ((m0 + 1) / 2) (v0 + q.val * n) m0 = powModNat ((m0 + 1) / 2) v0 m0 := by
        intro v0 q
        rw [powModNat_eq, powModNat_eq, pow_add, mul_comm q.val n, pow_mul, Nat.mul_mod (((m0 + 1) / 2) ^ v0),
          Nat.pow_mod (((m0 + 1) / 2) ^ n), inv2_pow_mod_three_pow hM, ← Nat.pow_mod, one_pow]
        have hm01 : 1 < m0 := by dsimp only [m0]; exact Nat.one_lt_pow (by omega) (by decide)
        rw [Nat.mod_eq_of_lt hm01, mul_one, Nat.mod_mod]
      -- simplify `(Fin 3) * (Fin n)`
      have hIcc_n :
          (∑ v0 ∈ Finset.Icc 1 n,
            if ((3 * unitThreePowOfFin k.val + 1) % m0 * powModNat ((m0 + 1) / 2) v0 m0) % m0 =
                unitThreePowOfFin m'.val then ((2 ^ (n - v0) : ℕ) : ℚ) else 0) =
          ∑ p : Fin n,
            if ((3 * unitThreePowOfFin k.val + 1) % m0 * powModNat ((m0 + 1) / 2) (p.val + 1) m0) % m0 =
                unitThreePowOfFin m'.val then ((2 ^ (n - (p.val + 1)) : ℕ) : ℚ) else 0 := by
        let en : Fin n ≃ Finset.Icc 1 n :=
          { toFun := fun p => ⟨p.val + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, p.isLt⟩⟩
            invFun := fun v => ⟨v.val - 1, by
              have hv := Finset.mem_Icc.mp v.property
              exact Nat.sub_lt_left_of_lt_add hv.1 (by omega)⟩
            left_inv := fun p => Fin.ext (by simp)
            right_inv := fun v => Subtype.ext (Nat.sub_add_cancel (Finset.mem_Icc.mp v.property).1) }
        rw [← Finset.sum_attach (Finset.Icc 1 n)]
        exact (Fintype.sum_equiv en _ _ fun _ => rfl).symm
      rw [hIcc_n, Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fin.sum_univ_three]
      simp_rw [hper_v (p.val + 1)]
      have e0 : n1 - (p.val + 1 + 0 * n) = (n - (p.val + 1)) + 2 * n := by
        have := p.isLt; rw [hn1_eq]; omega
      have e1 : n1 - (p.val + 1 + 1 * n) = (n - (p.val + 1)) + n := by
        have := p.isLt; rw [hn1_eq]; omega
      have e2 : n1 - (p.val + 1 + 2 * n) = n - (p.val + 1) := by
        have := p.isLt; rw [hn1_eq]; omega
      simp only [Fin.coe_ofNat_eq_mod, show (2 : ℕ) % 3 = 2 by rfl]
      rw [e0, e1, e2, pow_add, pow_add]
      split_ifs <;> push_cast <;> ring
    rw [hfold]
    have hden3 : ((2 ^ n1 - 1 : ℕ) : ℚ) = (1 + (2 : ℚ) ^ n + (2 : ℚ) ^ (2 * n)) * ((2 ^ n - 1 : ℕ) : ℚ) := by
      have h1 : 1 ≤ 2 ^ n1 := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hn1_eq : n1 = 3 * n := hnsp
      rw [Nat.cast_sub h1, Nat.cast_sub h2, hn1_eq, show 3 * n = n + 2 * n by ring, pow_add]
      push_cast; ring
    have hne : (1 + (2 : ℚ) ^ n + (2 : ℚ) ^ (2 * n)) ≠ 0 := by positivity
    rw [hden3]
    field_simp [hne]
  exact ⟨hUV, hVU⟩

private def fwdSumNum (M i j : ℕ) : ℤ :=
  let n := 2 * 3 ^ (M - 1)
  let m := 3 ^ M
  let inv2 := (m + 1) / 2
  let y0 := (3 * unitThreePowOfFin i + 1) % m
  let s := unitThreePowOfFin j
  ∑ v ∈ Finset.Icc 1 n, if (y0 * powModNat inv2 v m) % m = s then ((2 ^ (n - v) : ℕ) : ℤ) else 0

private theorem krasikovFwdMat_eq_fwdSumNum (M : ℕ) (i j : Fin (2 * 3 ^ (M - 1))) :
    krasikovFwdMat M i j =
      (fwdSumNum M i.val j.val : ℚ) / ((2 ^ (2 * 3 ^ (M - 1)) - 1 : ℕ) : ℚ) := by
  unfold krasikovFwdMat fwdSumNum
  simp only [Matrix.of_apply, Int.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

/-- **Universal ALL-`M ≥ 1` `3`-Adic Krasikov Forward Nilpotence Theorem (`[FM1]` + `U · V`)**:
For EVERY `M ≥ 1`:
1. `krasikovFwdMat M` is non-negative and row-stochastic (`∀ i, ∑ j, krasikovFwdMat M i j = 1`),
2. There exists a unique stationary probability distribution `π_M` on `(ℤ / 3^M ℤ)^×` (`0 ≤ π_M j`,
   `∑ j, π_M j = 1`) such that `(krasikovFwdMat M) ^ M = outerOne π_M` and
   `(krasikovFwdMat M - outerOne π_M) ^ M = 0` (`∀ f, ...` constant rows!).
3. For `M = 1, 2, 3`, `π_M` agrees entrywise with `syr3Mod3Pi`, `syr3Mod9Pi`, and `syr3Mod27Pi`. -/
theorem krasikovFwdMat_collapse_all_M :
    (∀ M : ℕ, 1 ≤ M → ∃ π : Fin (2 * 3 ^ (M - 1)) → ℚ,
      (∀ i j, 0 ≤ krasikovFwdMat M i j) ∧
      (∀ i, ∑ j, krasikovFwdMat M i j = 1) ∧
      (∀ j, 0 ≤ π j) ∧
      (∑ j, π j = 1) ∧
      ((krasikovFwdMat M) ^ M = outerOne π) ∧
      ((krasikovFwdMat M - outerOne π) ^ M = 0) ∧
      (Matrix.vecMul π (krasikovFwdMat M) = π)) ∧
    ((∀ j : Fin 2, ((krasikovFwdMat 1) ^ 1) 0 j = syr3Mod3Pi ⟨unitThreePowOfFin j.val,
      unitThreePow_lt (M := 1) (by decide) j.isLt⟩) ∧
    (∀ j : Fin 6, ((krasikovFwdMat 2) ^ 2) 0 j = syr3Mod9Pi ⟨unitThreePowOfFin j.val,
      unitThreePow_lt (M := 2) (by decide) j.isLt⟩) ∧
    (∀ j : Fin 18, ((krasikovFwdMat 3) ^ 3) 0 j = syr3Mod27Pi ⟨unitThreePowOfFin j.val,
      unitThreePow_lt (M := 3) (by decide) j.isLt⟩)) := by
  have hm1_eq : krasikovFwdMat 1 = outerOne ![1 / 3, 2 / 3] := by
    have h1num : ∀ i j : Fin 2, fwdSumNum 1 i.val j.val = if j.val = 0 then 1 else 2 := by decide
    ext i j
    rw [krasikovFwdMat_eq_fwdSumNum, h1num i j]
    fin_cases i <;> fin_cases j <;> norm_num [outerOne]
  have hall : ∀ M : ℕ, 1 ≤ M → ∃ π : Fin (2 * 3 ^ (M - 1)) → ℚ,
      (∀ i j, 0 ≤ krasikovFwdMat M i j) ∧
      (∀ i, ∑ j, krasikovFwdMat M i j = 1) ∧
      (∀ j, 0 ≤ π j) ∧
      (∑ j, π j = 1) ∧
      ((krasikovFwdMat M) ^ M = outerOne π) ∧
      ((krasikovFwdMat M - outerOne π) ^ M = 0) ∧
      (Matrix.vecMul π (krasikovFwdMat M) = π) := by
    intro M hM
    induction M with
    | zero => omega
    | succ M' ih =>
        cases M' with
        | zero =>
            refine ⟨![1 / 3, 2 / 3], krasikovFwdMat_nonneg 1, krasikovFwdMat_rowSum (by decide), ?_⟩
            have hpow1 : (krasikovFwdMat 1) ^ 1 = outerOne ![1 / 3, 2 / 3] := by
              rw [pow_one, hm1_eq]
            have hid := pow_sub_outerOne_of_rowSum (krasikovFwdMat_rowSum (M := 1) (by decide))
              (by decide) hpow1
            refine ⟨fun j => by fin_cases j <;> norm_num, ?_, hpow1, hid.2.2.2, hid.1⟩
            change ∑ j : Fin 2, (![1 / 3, 2 / 3] : Fin 2 → ℚ) j = 1
            rw [Fin.sum_univ_two]; norm_num
        | succ M'' =>
            have hM' : 1 ≤ M'' + 1 := by omega
            rcases ih hM' with ⟨π, _, _, hpi_nn, hpi_sum, hpow_prev, _, _⟩
            have huv := krasikovFwdMat_uv hM'
            have hU_nn : ∀ i k, 0 ≤ fwdUMat (M'' + 1) i k := by
              intro i k; unfold fwdUMat; simp only [Matrix.of_apply]; split_ifs <;> norm_num
            have hV_nn : ∀ k j, 0 ≤ fwdVMat (M'' + 1) hM' k j := by
              intro k j; unfold fwdVMat; simp only [Matrix.of_apply]
              exact krasikovFwdMat_nonneg _ _ _
            have hU_row : ∀ i, ∑ k, fwdUMat (M'' + 1) i k = 1 := by
              intro i; unfold fwdUMat; simp only [Matrix.of_apply]
              let k0 : Fin (2 * 3 ^ (M'' + 1 - 1)) :=
                ⟨i.val % (2 * 3 ^ (M'' + 1 - 1)), Nat.mod_lt _ (by positivity)⟩
              have hiff : ∀ k : Fin (2 * 3 ^ (M'' + 1 - 1)),
                  (i.val % (2 * 3 ^ (M'' + 1 - 1)) = k.val) ↔ k = k0 :=
                fun k => ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
              rw [Finset.sum_congr rfl fun k _ => if_congr (hiff k) rfl rfl]
              simp
            have hV_row : ∀ k, ∑ j, fwdVMat (M'' + 1) hM' k j = 1 := by
              intro k; unfold fwdVMat; simp only [Matrix.of_apply]
              have hle : 2 * 3 ^ (M'' + 1 - 1) ≤ 2 * 3 ^ (M'' + 1) :=
                Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ 1))
              have hlt : k.val < 2 * 3 ^ (M'' + 2 - 1) := lt_of_lt_of_le k.isLt hle
              exact krasikovFwdMat_rowSum (M := M'' + 2) (by omega) ⟨k.val, hlt⟩
            have hstep := uv_collapse_step huv.1 huv.2 hU_nn hV_nn hU_row hV_row hpi_nn hpi_sum hpow_prev
            have hid := pow_sub_outerOne_of_rowSum hstep.2.1 (Nat.succ_pos _) hstep.2.2.2.2.1
            exact ⟨_, hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1,
              hstep.2.2.2.2.1, hstep.2.2.2.2.2, hid.1⟩
  have hm2_eq : (krasikovFwdMat 2) ^ 2 = outerOne (fun j => syr3Mod9Pi ⟨unitThreePowOfFin j.val,
      unitThreePow_lt (M := 2) (by decide) j.isLt⟩) := by
    have huv := krasikovFwdMat_uv (M := 1) (by decide)
    rw [huv.1, uv_pow_eq]
    rw [pow_one (fwdVMat 1 (by decide) * fwdUMat 1), huv.2, hm1_eq, Matrix.mul_assoc, outerOne_mul_eq]
    have h2num : ∀ j : Fin 6,
        1 * fwdSumNum 2 0 j.val + 2 * fwdSumNum 2 1 j.val =
          3 * syr3Mod9Num ⟨unitThreePowOfFin j.val, unitThreePow_lt (M := 2) (by decide) j.isLt⟩ := by
      decide
    have hvec : Matrix.vecMul ![1 / 3, 2 / 3] (fwdVMat 1 (by decide)) =
        fun j => syr3Mod9Pi ⟨unitThreePowOfFin j.val, unitThreePow_lt (M := 2) (by decide) j.isLt⟩ := by
      ext j
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, fwdVMat, Matrix.of_apply,
        krasikovFwdMat_eq_fwdSumNum]
      have hq := congrArg (fun x : ℤ => (x : ℚ)) (h2num j)
      push_cast at hq
      unfold syr3Mod9Pi
      simp only [Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hden63 : ((2 ^ (2 * 3 ^ (1 + 1 - 1)) - 1 : ℕ) : ℚ) = 63 := by norm_num
      rw [hden63]
      linarith
    rw [hvec]
    ext i j; simp only [Matrix.mul_apply, fwdUMat, Matrix.of_apply, outerOne]
    let k0 : Fin (2 * 3 ^ (1 - 1)) := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩
    have hiff : ∀ k : Fin (2 * 3 ^ (1 - 1)), (i.val % (2 * 3 ^ (1 - 1)) = k.val) ↔ k = k0 :=
      fun k => ⟨fun h => Fin.ext h.symm, fun h => by rw [h]; rfl⟩
    have ht : ∀ k : Fin (2 * 3 ^ (1 - 1)),
        (if i.val % (2 * 3 ^ (1 - 1)) = k.val then (1 : ℚ) else 0) *
          syr3Mod9Pi ⟨unitThreePowOfFin j.val, unitThreePow_lt (M := 2) (by decide) j.isLt⟩ =
        if k = k0 then
          syr3Mod9Pi ⟨unitThreePowOfFin j.val, unitThreePow_lt (M := 2) (by decide) j.isLt⟩ else 0 := by
      intro k; rw [if_congr (hiff k) rfl rfl]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun k _ => ht k]
    simp
  have hm3_eq : (krasikovFwdMat 3) ^ 3 = outerOne (fun j => syr3Mod27Pi ⟨unitThreePowOfFin j.val,
      unitThreePow_lt (M := 3) (by decide) j.isLt⟩) := by
    have huv := krasikovFwdMat_uv (M := 2) (by decide)
    rw [huv.1, uv_pow_eq, huv.2, hm2_eq, Matrix.mul_assoc, outerOne_mul_eq]
    have h3num : ∀ j : Fin 18,
        (∑ k : Fin 6, syr3Mod9Num ⟨unitThreePowOfFin k.val, unitThreePow_lt (M := 2) (by decide) k.isLt⟩ *
          fwdSumNum 3 k.val j.val) =
          63 * syr3Mod27Num ⟨unitThreePowOfFin j.val, unitThreePow_lt (M := 3) (by decide) j.isLt⟩ := by
      decide
    have hvec : Matrix.vecMul (fun j : Fin (2 * 3 ^ (2 - 1)) => syr3Mod9Pi ⟨unitThreePowOfFin j.val,
        unitThreePow_lt (M := 2) (by decide) j.isLt⟩) (fwdVMat 2 (by decide)) =
        fun j => syr3Mod27Pi ⟨unitThreePowOfFin j.val, unitThreePow_lt (M := 3) (by decide) j.isLt⟩ := by
      ext j
      simp only [Matrix.vecMul, dotProduct, fwdVMat, Matrix.of_apply, krasikovFwdMat_eq_fwdSumNum]
      have hden3 : ((2 ^ (2 * 3 ^ (2 + 1 - 1)) - 1 : ℕ) : ℚ) = 262143 := by norm_num
      rw [hden3]
      have hsum_eq : (∑ k : Fin 6,
          syr3Mod9Pi ⟨unitThreePowOfFin k.val, unitThreePow_lt (M := 2) (by decide) k.isLt⟩ *
            ((fwdSumNum 3 k.val j.val : ℚ) / 262143)) =
          ((∑ k : Fin 6, syr3Mod9Num ⟨unitThreePowOfFin k.val, unitThreePow_lt (M := 2) (by decide) k.isLt⟩ *
            fwdSumNum 3 k.val j.val : ℤ) : ℚ) / (63 * 262143 : ℚ) := by
        unfold syr3Mod9Pi
        push_cast
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      change (∑ k : Fin 6, syr3Mod9Pi ⟨unitThreePowOfFin k.val, unitThreePow_lt (M := 2) (by decide) k.isLt⟩ *
          ((fwdSumNum 3 k.val j.val : ℚ) / 262143)) = _
      rw [hsum_eq, h3num j]
      unfold syr3Mod27Pi
      push_cast
      ring
    change fwdUMat 2 * Matrix.of (fun _ j =>
        Matrix.vecMul (fun j : Fin (2 * 3 ^ (2 - 1)) => syr3Mod9Pi ⟨unitThreePowOfFin j.val,
          unitThreePow_lt (M := 2) (by decide) j.isLt⟩) (fwdVMat 2 (by decide)) j) = _
    rw [hvec]
    ext i j; simp only [Matrix.mul_apply, fwdUMat, Matrix.of_apply, outerOne]
    let k0 : Fin (2 * 3 ^ (2 - 1)) := ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩
    have hiff : ∀ k : Fin (2 * 3 ^ (2 - 1)), (i.val % (2 * 3 ^ (2 - 1)) = k.val) ↔ k = k0 :=
      fun k => ⟨fun h => Fin.ext h.symm, fun h => by rw [h]; rfl⟩
    have ht : ∀ k : Fin (2 * 3 ^ (2 - 1)),
        (if i.val % (2 * 3 ^ (2 - 1)) = k.val then (1 : ℚ) else 0) *
          syr3Mod27Pi ⟨unitThreePowOfFin j.val, unitThreePow_lt (M := 3) (by decide) j.isLt⟩ =
        if k = k0 then
          syr3Mod27Pi ⟨unitThreePowOfFin j.val, unitThreePow_lt (M := 3) (by decide) j.isLt⟩ else 0 := by
      intro k; rw [if_congr (hiff k) rfl rfl]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun k _ => ht k]
    simp
  refine ⟨hall, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [pow_one, hm1_eq]
    fin_cases j <;> norm_num [outerOne, syr3Mod3Pi, syr3Mod3Num, unitThreePowOfFin]
  · rw [hm2_eq]; rfl
  · rw [hm3_eq]; rfl

/-! ### Universal ALL-`K ≥ 1, M ≥ 1` Coupled `(2^K · 3^M)` `U · V` Nilpotence -/

private theorem pow2_dvd_iff_twoVal {a m : ℕ} (ha : 0 < a) :
    2 ^ m ∣ a ↔ m ≤ twoVal a := by
  constructor
  · intro hd
    rw [twoVal_eq_factorization]
    have hf := (Nat.factorization_le_iff_dvd (by positivity) ha.ne').mpr hd 2
    have h2m : (2 ^ m).factorization 2 = m := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two]; simp
    linarith
  · intro hm
    rw [twoVal_eq_factorization] at hm
    exact dvd_trans (Nat.pow_dvd_pow 2 hm) (Nat.ordProj_dvd a 2)

private theorem twoVal_eq_of_dvd_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hiff : ∀ m, 2 ^ m ∣ a ↔ 2 ^ m ∣ b) : twoVal a = twoVal b := by
  have h1 : twoVal a ≤ twoVal b :=
    (pow2_dvd_iff_twoVal hb).mp ((hiff _).mp ((pow2_dvd_iff_twoVal ha).mpr le_rfl))
  have h2 : twoVal b ≤ twoVal a :=
    (pow2_dvd_iff_twoVal ha).mp ((hiff _).mpr ((pow2_dvd_iff_twoVal hb).mpr le_rfl))
  omega

private theorem inv2_pow_mod3_ne_zero {M : ℕ} (hM : 1 ≤ M) (v : ℕ) :
    (((3 ^ M + 1) / 2) ^ v) % 3 ≠ 0 := by
  have hm_odd : 3 ^ M % 2 = 1 := by
    clear hM; induction M with | zero => rfl | succ t ih => rw [pow_succ]; omega
  have h3m : 3 ∣ 3 ^ M := dvd_pow_self 3 (by omega)
  have hm_mod3 : 3 ^ M % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3m
  have hinv_mod : ((3 ^ M + 1) / 2) % 3 = 2 := by omega
  induction v with
  | zero => norm_num
  | succ t ih =>
      rw [pow_succ, Nat.mul_mod, hinv_mod]
      intro h0
      have hx := Nat.mod_lt (((3 ^ M + 1) / 2) ^ t) (by decide : 0 < 3)
      rcases Nat.lt_trichotomy (((3 ^ M + 1) / 2) ^ t % 3) 1 with hlt1 | heq1 | hgt1
      · exact ih (Nat.lt_one_iff.mp hlt1)
      · rw [heq1] at h0; revert h0; decide
      · have h2 : ((3 ^ M + 1) / 2) ^ t % 3 = 2 := Nat.le_antisymm (Nat.le_of_lt_succ hx) hgt1
        rw [h2] at h0; revert h0; decide

private theorem unitThreePow_mod_eq {M : ℕ} (hM : 1 ≤ M) (i : Fin (2 * 3 ^ M)) :
    unitThreePowOfFin i.val % 3 ^ M = unitThreePowOfFin (i.val % (2 * 3 ^ (M - 1))) := by
  have hn_pos : 0 < 2 * 3 ^ (M - 1) := by positivity
  have h3sp : 3 ^ M = 3 * 3 ^ (M - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hM, Nat.pow_succ']
  have hdm := (Nat.mod_add_div i.val (2 * 3 ^ (M - 1))).symm
  let r0 := i.val % (2 * 3 ^ (M - 1))
  let q := i.val / (2 * 3 ^ (M - 1))
  have hu : unitThreePowOfFin i.val = unitThreePowOfFin r0 + 3 ^ M * q := by
    unfold unitThreePowOfFin
    have h2r : r0 = 2 * (r0 / 2) + r0 % 2 := (Nat.div_add_mod r0 2).symm
    have hdm2 : i.val = 2 * (r0 / 2 + 3 ^ (M - 1) * q) + r0 % 2 := by
      calc i.val = r0 + (2 * 3 ^ (M - 1)) * q := hdm
        _ = (2 * (r0 / 2) + r0 % 2) + (2 * 3 ^ (M - 1)) * q := by
            conv_lhs => arg 1; rw [h2r]
        _ = 2 * (r0 / 2 + 3 ^ (M - 1) * q) + r0 % 2 := by ring
    have hi_mod2 : i.val % 2 = r0 % 2 := by
      rw [hdm2]; have := Nat.mod_lt r0 (by decide : 0 < 2); omega
    have hi_div2 : i.val / 2 = r0 / 2 + 3 ^ (M - 1) * q := by
      rw [hdm2]; have := Nat.mod_lt r0 (by decide : 0 < 2); omega
    rw [hi_div2, hi_mod2, h3sp]; ring
  have hr0_lt : unitThreePowOfFin r0 < 3 ^ M := unitThreePow_lt hM (Nat.mod_lt _ hn_pos)
  rw [hu, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0_lt]

private theorem jointDenom_pos {K M : ℕ} (_hM : 1 ≤ M) :
    (0 : ℤ) < jointDenom K M := by
  unfold jointDenom
  have hn : 0 < 2 * 3 ^ (M - 1) := by positivity
  have h1 : (1 : ℤ) < 2 ^ (2 * 3 ^ (M - 1)) := by
    have : 1 < 2 ^ (2 * 3 ^ (M - 1)) := Nat.one_lt_pow hn.ne' (by decide)
    exact_mod_cast this
  have h2 : (0 : ℤ) < 2 ^ (K - 1) := by exact_mod_cast Nat.two_pow_pos (K - 1)
  nlinarith

theorem jointBitModKer_nonneg {K M : ℕ} (_hK : 1 ≤ K) (hM : 1 ≤ M)
    (i j : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1)))) :
    0 ≤ jointBitModKer K M i j := by
  unfold jointBitModKer scaledIntMat jointBitModKerNum
  simp only [Matrix.of_apply]
  have hden : (0 : ℚ) ≤ (jointDenom K M : ℚ) := by
    have : (0 : ℤ) < jointDenom K M := jointDenom_pos hM
    exact_mod_cast this.le
  refine div_nonneg ?_ hden
  have hn : (1 : ℤ) ≤ 2 ^ (2 * 3 ^ (M - 1)) := by exact_mod_cast Nat.one_le_two_pow
  split_ifs with h1 h2
  · have : (0 : ℤ) ≤ (2 ^ (2 * 3 ^ (M - 1)) - 1) * 2 ^ (K - 1 - twoValBounded (K + 4) (3 * (2 * (i.val / (2 * 3 ^ (M - 1))) + 1) + 1)) :=
      mul_nonneg (by omega) (by positivity)
    exact_mod_cast this
  · norm_num
  · have hs : (0 : ℤ) ≤ ∑ t₀ ∈ Finset.range (2 * 3 ^ (M - 1)),
        if ((3 * unitThreePowOfFin (i.val % (2 * 3 ^ (M - 1))) + 1) % 3 ^ M *
            powModNat ((3 ^ M + 1) / 2) (K + t₀) (3 ^ M)) % 3 ^ M =
          unitThreePowOfFin (j.val % (2 * 3 ^ (M - 1))) then
          (2 ^ (2 * 3 ^ (M - 1) - 1 - t₀) : ℤ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    exact_mod_cast hs

private def jointProdEquiv (K M : ℕ) (_hM : 1 ≤ M) :
    Fin (2 ^ (K - 1)) × Fin (2 * 3 ^ (M - 1)) ≃ Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))) :=
  let n₃ := 2 * 3 ^ (M - 1)
  { toFun := fun p => ⟨p.1.val * n₃ + p.2.val, by
      have h1 : p.1.val + 1 ≤ 2 ^ (K - 1) := p.1.isLt
      have h2 : p.2.val < n₃ := p.2.isLt
      have hn : 0 < n₃ := by positivity
      show p.1.val * n₃ + p.2.val < 2 ^ (K - 1) * n₃
      nlinarith⟩
    invFun := fun j =>
      ⟨⟨j.val / n₃, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (mul_comm _ _))⟩,
       ⟨j.val % n₃, Nat.mod_lt _ (by positivity)⟩⟩
    left_inv := fun p => Prod.ext
      (Fin.ext (by
        dsimp only
        have hn : 0 < n₃ := by positivity
        rw [mul_comm p.1.val n₃, Nat.mul_add_div hn, Nat.div_eq_of_lt p.2.isLt, add_zero]))
      (Fin.ext (by
        dsimp only
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]))
    right_inv := fun j => Fin.ext (by
      dsimp only
      rw [mul_comm (j.val / n₃) n₃, Nat.div_add_mod]) }

theorem jointBitModKer_rowSum {K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (i : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1)))) :
    ∑ j, jointBitModKer K M i j = 1 := by
  let n₃ := 2 * 3 ^ (M - 1)
  let m₃ := 3 ^ M
  let inv2 := (m₃ + 1) / 2
  have hn_pos : 0 < n₃ := by positivity
  have hm_pos : 0 < m₃ := by positivity
  have hden_pos : (0 : ℤ) < jointDenom K M := jointDenom_pos hM
  have hden_ne : (jointDenom K M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden_pos.ne'
  unfold jointBitModKer scaledIntMat
  simp only [Matrix.of_apply, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hden_ne]
  have he : (∑ j : Fin (2 ^ (K - 1) * n₃), (jointBitModKerNum K M i j : ℚ)) =
      ∑ j₂ : Fin (2 ^ (K - 1)), ∑ j₃ : Fin n₃,
        (jointBitModKerNum K M i ((jointProdEquiv K M hM) (j₂, j₃)) : ℚ) := by
    rw [← Fintype.sum_equiv (jointProdEquiv K M hM) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rw [he]
  have hsplit_idx : ∀ (j₂ : Fin (2 ^ (K - 1))) (j₃ : Fin n₃),
      ((jointProdEquiv K M hM) (j₂, j₃)).val / n₃ = j₂.val ∧
        ((jointProdEquiv K M hM) (j₂, j₃)).val % n₃ = j₃.val := by
    intro j₂ j₃
    constructor
    · change (j₂.val * n₃ + j₃.val) / n₃ = j₂.val
      rw [mul_comm j₂.val n₃, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt j₃.isLt, add_zero]
    · change (j₂.val * n₃ + j₃.val) % n₃ = j₃.val
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j₃.isLt]
  let i₂ := i.val / n₃
  let i₃ := i.val % n₃
  let y₂ := 3 * (2 * i₂ + 1) + 1
  let y₃ := (3 * unitThreePowOfFin i₃ + 1) % m₃
  let v := twoValBounded (K + 4) y₂
  have hy₃_mod3 : ∀ t : ℕ, ((y₃ * powModNat inv2 t m₃) % m₃) % 3 ≠ 0 := by
    intro t
    have h3d : 3 ∣ m₃ := dvd_pow_self 3 (by omega)
    rw [Nat.mod_mod_of_dvd _ h3d, powModNat_eq, Nat.mul_mod,
      Nat.mod_mod_of_dvd _ h3d, Nat.mod_mod_of_dvd _ h3d]
    have hy0_1 : (3 * unitThreePowOfFin i₃ + 1) % 3 = 1 := by omega
    rw [hy0_1, one_mul, Nat.mod_mod]
    exact inv2_pow_mod3_ne_zero hM t
  have hi₂_lt : i₂ < 2 ^ (K - 1) := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm _ _))
  have hv_eq : v = twoVal y₂ := twoValBounded_three_mul_odd hi₂_lt
  have hy₂_pos : 0 < y₂ := by positivity
  have hy₂_ev : y₂ % 2 = 0 := by dsimp only [y₂]; omega
  have hv_pos : 1 ≤ v := by rw [hv_eq, twoVal_even hy₂_pos.ne' hy₂_ev]; omega
  by_cases hvK : v < K
  · have hq₃_lt : (y₃ * powModNat inv2 v m₃) % m₃ < m₃ := Nat.mod_lt _ hm_pos
    rcases unitThreePow_inv hM hq₃_lt (hy₃_mod3 v) with ⟨j₃0, hj₃0⟩
    have hiff3 : ∀ j₃ : Fin n₃,
        unitThreePowOfFin j₃.val = (y₃ * powModNat inv2 v m₃) % m₃ ↔ j₃ = j₃0 := by
      intro j₃; rw [← hj₃0]; exact ⟨fun h => Fin.ext (unitThreePow_inj h), fun h => by rw [h]⟩
    have hinner3 : ∀ j₂ : Fin (2 ^ (K - 1)),
        (∑ j₃ : Fin n₃, (jointBitModKerNum K M i ((jointProdEquiv K M hM) (j₂, j₃)) : ℚ)) =
        if (2 * j₂.val + 1) % 2 ^ (K - v) = (y₂ / 2 ^ v) % 2 ^ (K - v) then
          (((2 ^ n₃ - 1 : ℤ) * 2 ^ (K - 1 - v) : ℤ) : ℚ) else 0 := by
      intro j₂
      have hterm : ∀ j₃ : Fin n₃,
          (jointBitModKerNum K M i ((jointProdEquiv K M hM) (j₂, j₃)) : ℚ) =
          if j₃ = j₃0 then
            if (2 * j₂.val + 1) % 2 ^ (K - v) = (y₂ / 2 ^ v) % 2 ^ (K - v) then
              (((2 ^ n₃ - 1 : ℤ) * 2 ^ (K - 1 - v) : ℤ) : ℚ) else 0
          else 0 := by
        intro j₃
        unfold jointBitModKerNum
        dsimp only
        rw [(hsplit_idx j₂ j₃).1, (hsplit_idx j₂ j₃).2]
        change ((if v < K then
            if (2 * j₂.val + 1) % 2 ^ (K - v) = (y₂ / 2 ^ v) % 2 ^ (K - v) ∧
                unitThreePowOfFin j₃.val = (y₃ * powModNat inv2 v m₃) % m₃ then
              ((2 ^ n₃ - 1 : ℤ) * 2 ^ (K - 1 - v) : ℤ) else 0
          else _ : ℤ) : ℚ) = _
        simp only [hvK, ↓reduceIte, hiff3 j₃]
        by_cases hj3 : j₃ = j₃0 <;> by_cases hj2 : (2 * j₂.val + 1) % 2 ^ (K - v) = (y₂ / 2 ^ v) % 2 ^ (K - v) <;>
          simp [hj3, hj2]
      rw [Finset.sum_congr rfl fun j₃ _ => hterm j₃, Finset.sum_ite_eq']
      simp
    rw [Finset.sum_congr rfl fun j₂ _ => hinner3 j₂]
    have hdv : 2 ^ v ∣ y₂ := (pow2_dvd_iff_twoVal hy₂_pos).mpr hv_eq.le
    have hy_div_odd : (y₂ / 2 ^ v) % 2 = 1 := by
      rcases hdv with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with rfl | hp
        · simp at hq
        · exact hp
      rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos v)]
      rcases Nat.mod_two_eq_zero_or_one q with hqm | hqm
      · exfalso
        have hvd1 : 2 ^ (v + 1) ∣ y₂ := by
          rcases Nat.dvd_of_mod_eq_zero hqm with ⟨r, hr⟩
          refine ⟨r, ?_⟩
          rw [hq, hr, pow_succ']; ring
        have := (pow2_dvd_iff_twoVal hy₂_pos).mp hvd1
        omega
      · exact hqm
    have hKm : K - v = 1 + (K - 1 - v) := by omega
    have h2Kv : 2 ^ (K - v) = 2 * 2 ^ (K - 1 - v) := by rw [hKm, pow_add, pow_one]
    have hq_odd : ((y₂ / 2 ^ v) % 2 ^ (K - v)) % 2 = 1 := by
      have hd2 : 2 ∣ 2 ^ (K - v) := ⟨2 ^ (K - 1 - v), h2Kv⟩
      rw [Nat.mod_mod_of_dvd _ hd2, hy_div_odd]
    let q0 := ((y₂ / 2 ^ v) % 2 ^ (K - v)) / 2
    have hq0_lt : q0 < 2 ^ (K - 1 - v) := by
      have hlt : (y₂ / 2 ^ v) % 2 ^ (K - v) < 2 * 2 ^ (K - 1 - v) := by
        rw [← h2Kv]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      exact Nat.div_lt_of_lt_mul hlt
    have hq_eq : (y₂ / 2 ^ v) % 2 ^ (K - v) = 2 * q0 + 1 := by omega
    have hiff2 : ∀ j₂ : Fin (2 ^ (K - 1)),
        ((2 * j₂.val + 1) % 2 ^ (K - v) = (y₂ / 2 ^ v) % 2 ^ (K - v)) ↔
          j₂.val % 2 ^ (K - 1 - v) = q0 := by
      intro j₂; rw [hq_eq]
      have h2j : 2 * j₂.val + 1 = (2 * (j₂.val % 2 ^ (K - 1 - v)) + 1) +
          2 ^ (K - v) * (j₂.val / 2 ^ (K - 1 - v)) := by
        have hdm := (Nat.div_add_mod j₂.val (2 ^ (K - 1 - v))).symm
        rw [h2Kv]; linarith [mul_assoc 2 (2 ^ (K - 1 - v)) (j₂.val / 2 ^ (K - 1 - v))]
      have hlt2 : 2 * (j₂.val % 2 ^ (K - 1 - v)) + 1 < 2 ^ (K - v) := by
        have hm := Nat.mod_lt j₂.val (Nat.two_pow_pos (K - 1 - v))
        rw [h2Kv]; omega
      rw [h2j, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]
      omega
    rw [Finset.sum_congr rfl fun j₂ _ => if_congr (hiff2 j₂) rfl rfl]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsp : K - 1 = (K - 1 - v) + v := by omega
    have hcard' : (Finset.univ.filter (fun j₂ : Fin (2 ^ (K - 1)) => j₂.val % 2 ^ (K - 1 - v) = q0)).card = 2 ^ v :=
      count_mod_pow_two_fin (show 2 ^ (K - 1) = 2 ^ ((K - 1 - v) + v) from congrArg (2 ^ ·) hsp) hq0_lt
    rw [hcard']
    have hmul2 : 2 ^ v * 2 ^ (K - 1 - v) = 2 ^ (K - 1) := by rw [mul_comm, ← pow_add, ← hsp]
    unfold jointDenom
    push_cast
    calc ((2 : ℚ) ^ v) * (((2 : ℚ) ^ n₃ - 1) * ((2 : ℚ) ^ (K - 1 - v)))
        = ((2 : ℚ) ^ n₃ - 1) * (((2 : ℚ) ^ v) * ((2 : ℚ) ^ (K - 1 - v))) := by ring
      _ = ((2 : ℚ) ^ n₃ - 1) * ((2 : ℚ) ^ (K - 1)) := by
          rw [show ((2 : ℚ) ^ v) * ((2 : ℚ) ^ (K - 1 - v)) = ((2 ^ (K - 1) : ℕ) : ℚ) by
            exact_mod_cast hmul2]
          push_cast; rfl
      _ = ((2 : ℚ) ^ (2 * 3 ^ (M - 1)) - 1) * ((2 : ℚ) ^ (K - 1)) := rfl
  · have hinner3 : ∀ j₂ : Fin (2 ^ (K - 1)),
        (∑ j₃ : Fin n₃, (jointBitModKerNum K M i ((jointProdEquiv K M hM) (j₂, j₃)) : ℚ)) =
        (((2 ^ n₃ - 1 : ℤ) : ℚ)) := by
      intro j₂
      have hterm : ∀ j₃ : Fin n₃,
          (jointBitModKerNum K M i ((jointProdEquiv K M hM) (j₂, j₃)) : ℚ) =
          ∑ t₀ ∈ Finset.range n₃,
            if unitThreePowOfFin j₃.val = (y₃ * powModNat inv2 (K + t₀) m₃) % m₃ then
              ((2 ^ (n₃ - 1 - t₀) : ℤ) : ℚ) else 0 := by
        intro j₃
        unfold jointBitModKerNum
        dsimp only
        rw [(hsplit_idx j₂ j₃).1, (hsplit_idx j₂ j₃).2]
        change ((if v < K then _ else ∑ t₀ ∈ Finset.range n₃,
            if (y₃ * powModNat inv2 (K + t₀) m₃) % m₃ = unitThreePowOfFin j₃.val then
              (2 ^ (n₃ - 1 - t₀) : ℤ) else 0 : ℤ) : ℚ) = _
        simp only [hvK, ↓reduceIte, Int.cast_sum]
        refine Finset.sum_congr rfl fun t₀ _ => ?_
        rw [if_congr eq_comm rfl rfl]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun j₃ _ => hterm j₃, Finset.sum_comm]
      have ht0_eq : ∀ t₀ ∈ Finset.range n₃,
          (∑ j₃ : Fin n₃, if unitThreePowOfFin j₃.val = (y₃ * powModNat inv2 (K + t₀) m₃) % m₃ then
            ((2 ^ (n₃ - 1 - t₀) : ℤ) : ℚ) else 0) = ((2 ^ (n₃ - 1 - t₀) : ℤ) : ℚ) := by
        intro t₀ _
        have hlt : (y₃ * powModNat inv2 (K + t₀) m₃) % m₃ < m₃ := Nat.mod_lt _ hm_pos
        rcases unitThreePow_inv hM hlt (hy₃_mod3 (K + t₀)) with ⟨j₃0, hj₃0⟩
        have hiff : ∀ j₃ : Fin n₃,
            unitThreePowOfFin j₃.val = (y₃ * powModNat inv2 (K + t₀) m₃) % m₃ ↔ j₃ = j₃0 := by
          intro j₃; rw [← hj₃0]; exact ⟨fun h => Fin.ext (unitThreePow_inj h), fun h => by rw [h]⟩
        rw [Finset.sum_congr rfl fun j₃ _ => if_congr (hiff j₃) rfl rfl]
        simp
      rw [Finset.sum_congr rfl ht0_eq]
      have hgeom : (∑ t₀ ∈ Finset.range n₃, ((2 ^ (n₃ - 1 - t₀) : ℤ) : ℚ)) =
          ((2 ^ n₃ - 1 : ℤ) : ℚ) := by
        have heq : (∑ t₀ ∈ Finset.range n₃, ((2 ^ (n₃ - 1 - t₀) : ℤ) : ℚ)) =
            ∑ k ∈ Finset.range n₃, (2 : ℚ) ^ k := by
          symm
          refine Finset.sum_bij' (fun k _ => n₃ - 1 - k) (fun t₀ _ => n₃ - 1 - t₀) ?_ ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
          · intro t₀ ht; simp only [Finset.mem_range] at ht ⊢; omega
          · intro k hk; simp only [Finset.mem_range] at hk; omega
          · intro t₀ ht; simp only [Finset.mem_range] at ht; omega
          · intro k hk; simp only [Finset.mem_range] at hk
            rw [show n₃ - 1 - (n₃ - 1 - k) = k by omega]; norm_cast
        rw [heq]
        have htel : ∀ k : ℕ, ∑ t ∈ Finset.range k, (2 : ℚ) ^ t = (2 : ℚ) ^ k - 1 := by
          intro k; induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
        rw [htel n₃]
        push_cast; ring
      exact hgeom
    rw [Finset.sum_congr rfl fun j₂ _ => hinner3 j₂]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, jointDenom]
    push_cast; ring

private theorem jointM1_tail_num_eq_rat (a b : Fin 2) :
    ((if unitThreePowOfFin a.val = 1 * (2 ^ b.val % 3) % 3 then (3 : ℚ) else 0) +
      ((if 1 * (2 ^ ((b.val + 1) % 2) % 3) % 3 = unitThreePowOfFin a.val then (2 : ℚ) else 0) +
       (if 1 * (2 ^ b.val % 3) % 3 = unitThreePowOfFin a.val then (1 : ℚ) else 0))) =
    2 * ((if 1 * (2 ^ b.val % 3) % 3 = unitThreePowOfFin a.val then (2 : ℚ) else 0) +
         (if 1 * (2 ^ ((b.val + 1) % 2) % 3) % 3 = unitThreePowOfFin a.val then (1 : ℚ) else 0)) := by
  fin_cases a <;> fin_cases b <;> norm_num [unitThreePowOfFin]

/-- `2`-adic left factor `A_{K,1} : (2^{K-1}·2) × (2^{K-2}·2)` of `jointBitModKer K 1` (`K ≥ 2`). -/
def jointA1Mat (K : ℕ) (hK : 2 ≤ K) :
    Matrix (Fin (2 ^ (K - 1) * (2 * 3 ^ 0))) (Fin (2 ^ (K - 2) * (2 * 3 ^ 0))) ℚ :=
  have hle : 2 ^ (K - 2) * (2 * 3 ^ 0) ≤ 2 ^ (K - 1) * (2 * 3 ^ 0) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  Matrix.of fun i z => 2 * jointBitModKer K 1 i ⟨z.val, lt_of_lt_of_le z.isLt hle⟩

/-- `2`-adic right factor `R_{K,1} : (2^{K-2}·2) × (2^{K-1}·2)` of `jointBitModKer K 1` (`K ≥ 2`). -/
def jointR1Mat (K : ℕ) (_hK : 2 ≤ K) :
    Matrix (Fin (2 ^ (K - 2) * (2 * 3 ^ 0))) (Fin (2 ^ (K - 1) * (2 * 3 ^ 0))) ℚ :=
  let n₃ := 2 * 3 ^ 0
  let H := 2 ^ (K - 2)
  Matrix.of fun z j => if j.val % (H * n₃) = z.val then (1 / 2 : ℚ) else 0

private theorem jointBitModKer_uv_M1_AR {K : ℕ} (hK : 2 ≤ K) :
    jointBitModKer K 1 = jointA1Mat K hK * jointR1Mat K hK := by
  have hK1_pos : 1 ≤ K - 1 := by omega
  let H := 2 ^ (K - 2)
  have hH_pos : 0 < H := Nat.two_pow_pos _
  have h2sp : 2 ^ (K - 1) = 2 * H := by
    conv_lhs => rw [← Nat.sub_add_cancel hK1_pos, show K - 1 - 1 = K - 2 by omega, Nat.pow_succ']
  have hle : 2 ^ (K - 2) * (2 * 3 ^ 0) ≤ 2 ^ (K - 1) * (2 * 3 ^ 0) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hj_coset : ∀ (i j₁ j₂ : Fin (2 ^ (K - 1) * (2 * 3 ^ 0))),
      j₁.val % (H * (2 * 3 ^ 0)) = j₂.val % (H * (2 * 3 ^ 0)) →
      jointBitModKer K 1 i j₁ = jointBitModKer K 1 i j₂ := by
    intro i j₁ j₂ hmod
    have hsplit_j : ∀ j : Fin (2 ^ (K - 1) * (2 * 3 ^ 0)),
        j.val % (H * 2) = (j.val / 2 % H) * 2 + j.val % 2 ∧
        (j.val / 2 % H) * 2 + j.val % 2 < H * 2 := by
      intro j
      have hdm := (Nat.div_add_mod j.val 2).symm
      have hdmH := (Nat.div_add_mod (j.val / 2) H).symm
      have hj_eq : j.val = (j.val / 2 / H) * (H * 2) + ((j.val / 2 % H) * 2 + j.val % 2) := by
        calc j.val = 2 * (j.val / 2) + j.val % 2 := hdm
          _ = 2 * (H * (j.val / 2 / H) + j.val / 2 % H) + j.val % 2 := by
              conv_lhs => rw [hdmH]
          _ = (j.val / 2 / H) * (H * 2) + ((j.val / 2 % H) * 2 + j.val % 2) := by ring
      have hlt : (j.val / 2 % H) * 2 + j.val % 2 < H * 2 := by
        have h1 := Nat.mod_lt (j.val / 2) hH_pos
        have h2 := Nat.mod_lt j.val (by decide : 0 < 2)
        omega
      refine ⟨?_, hlt⟩
      conv_lhs => rw [hj_eq, mul_comm (j.val / 2 / H) (H * 2), Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hs1 := hsplit_j j₁
    have hs2 := hsplit_j j₂
    have hmod_r : (j₁.val / 2 % H) * 2 + j₁.val % 2 = (j₂.val / 2 % H) * 2 + j₂.val % 2 := by
      have hm1 : j₁.val % (H * 2) = j₁.val % (H * (2 * 3 ^ 0)) := rfl
      have hm2 : j₂.val % (H * 2) = j₂.val % (H * (2 * 3 ^ 0)) := rfl
      rw [← hs1.1, ← hs2.1, hm1, hm2]; exact hmod
    have h1m := Nat.mod_lt j₁.val (by decide : 0 < 2)
    have h2m := Nat.mod_lt j₂.val (by decide : 0 < 2)
    have h_j2_mod : j₁.val / 2 % H = j₂.val / 2 % H := by omega
    have h_j3_eq : j₁.val % 2 = j₂.val % 2 := by omega
    unfold jointBitModKer scaledIntMat jointBitModKerNum
    simp only [Matrix.of_apply]
    congr 1; congr 1
    let i₂ := i.val / 2
    let y₂ := 3 * (2 * i₂ + 1) + 1
    let v := twoValBounded (K + 4) y₂
    have hi₂_lt : i₂ < 2 ^ (K - 1) := by
      have : i.val < 2 ^ (K - 1) * 2 := i.isLt
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq this (mul_comm _ _))
    have hy₂_pos : 0 < y₂ := by positivity
    have hy₂_ev : y₂ % 2 = 0 := by dsimp only [y₂]; omega
    have hv_pos : 1 ≤ v := by
      dsimp only [v]
      rw [twoValBounded_three_mul_odd hi₂_lt, twoVal_even hy₂_pos.ne' hy₂_ev]
      omega
    change (if v < K then
        if (2 * (j₁.val / 2) + 1) % 2 ^ (K - v) = (y₂ / 2 ^ v) % 2 ^ (K - v) ∧
            unitThreePowOfFin (j₁.val % 2) =
              ((3 * unitThreePowOfFin (i.val % 2) + 1) % 3 * powModNat 2 v 3) % 3 then
          ((2 ^ 2 - 1 : ℤ) * 2 ^ (K - 1 - v) : ℤ) else 0
      else
        ∑ t₀ ∈ Finset.range 2,
          if ((3 * unitThreePowOfFin (i.val % 2) + 1) % 3 * powModNat 2 (K + t₀) 3) % 3 =
              unitThreePowOfFin (j₁.val % 2) then
            (2 ^ (2 - 1 - t₀) : ℤ) else 0) =
      (if v < K then
        if (2 * (j₂.val / 2) + 1) % 2 ^ (K - v) = (y₂ / 2 ^ v) % 2 ^ (K - v) ∧
            unitThreePowOfFin (j₂.val % 2) =
              ((3 * unitThreePowOfFin (i.val % 2) + 1) % 3 * powModNat 2 v 3) % 3 then
          ((2 ^ 2 - 1 : ℤ) * 2 ^ (K - 1 - v) : ℤ) else 0
      else
        ∑ t₀ ∈ Finset.range 2,
          if ((3 * unitThreePowOfFin (i.val % 2) + 1) % 3 * powModNat 2 (K + t₀) 3) % 3 =
              unitThreePowOfFin (j₂.val % 2) then
            (2 ^ (2 - 1 - t₀) : ℤ) else 0)
    rw [← h_j3_eq]
    by_cases hvK : v < K
    · simp only [hvK, ↓reduceIte, h_j3_eq]
      have hdvd : 2 ^ (K - v) ∣ 2 * H := by
        rw [← h2sp]; exact Nat.pow_dvd_pow 2 (by omega)
      have hs2_eq : (2 * (j₁.val / 2) + 1) % 2 ^ (K - v) = (2 * (j₂.val / 2) + 1) % 2 ^ (K - v) := by
        have hcong : ∀ k : ℕ, (2 * k + 1) % 2 ^ (K - v) = (2 * (k % H) + 1) % 2 ^ (K - v) := fun k => by
          have hdm := (Nat.div_add_mod k H).symm
          calc (2 * k + 1) % 2 ^ (K - v)
              = ((2 * (k % H) + 1) + (2 * H) * (k / H)) % 2 ^ (K - v) := by
                congr 1; (conv_lhs => rw [hdm]); ring
            _ = (2 * (k % H) + 1) % 2 ^ (K - v) := by
                rcases hdvd with ⟨d, hd⟩
                rw [hd, mul_assoc, Nat.add_mul_mod_self_left]
        rw [hcong (j₁.val / 2), hcong (j₂.val / 2), h_j2_mod]
      rw [hs2_eq]
    · simp only [hvK, ↓reduceIte, h_j3_eq]
  ext i j
  unfold jointA1Mat jointR1Mat
  simp only [Matrix.mul_apply, Matrix.of_apply]
  let z0 : Fin (2 ^ (K - 2) * (2 * 3 ^ 0)) :=
    ⟨j.val % (H * (2 * 3 ^ 0)), Nat.mod_lt _ (by positivity)⟩
  have hiff : ∀ z : Fin (2 ^ (K - 2) * (2 * 3 ^ 0)),
      (j.val % (H * (2 * 3 ^ 0)) = z.val) ↔ z = z0 :=
    fun z => ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
  have ht : ∀ z : Fin (2 ^ (K - 2) * (2 * 3 ^ 0)),
      2 * jointBitModKer K 1 i ⟨z.val, lt_of_lt_of_le z.isLt hle⟩ *
        (if j.val % (H * (2 * 3 ^ 0)) = z.val then (1 / 2 : ℚ) else 0) =
      if z = z0 then jointBitModKer K 1 i ⟨z.val, lt_of_lt_of_le z.isLt hle⟩ else 0 := by
    intro z; rw [if_congr (hiff z) rfl rfl]; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun z _ => ht z]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact (hj_coset i ⟨z0.val, lt_of_lt_of_le z0.isLt hle⟩ j (Nat.mod_mod _ _)).symm

private theorem jointM1_tail_identity {K : ℕ} (_hK : 2 ≤ K)
    (w : Fin (2 ^ (K - 2) * (2 * 3 ^ 0))) (K0 : ℕ) :
    ((if (2 * (w.val / 2) + 1) % 2 ^ 1 = 1 ∧
        unitThreePowOfFin (w.val % 2) = (1 * powModNat 2 K0 3) % 3 then (3 : ℚ) else 0) +
      ∑ t₀ ∈ Finset.range 2,
        if (1 * powModNat 2 (K0 + 1 + t₀) 3) % 3 = unitThreePowOfFin (w.val % 2) then
          ((2 ^ (1 - t₀) : ℤ) : ℚ) else 0) /
      (2 * (jointDenom (K - 1) 1 : ℚ)) =
    (∑ t₀ ∈ Finset.range 2,
        if (1 * powModNat 2 (K0 + t₀) 3) % 3 = unitThreePowOfFin (w.val % 2) then
          ((2 ^ (1 - t₀) : ℤ) : ℚ) else 0) /
      (jointDenom (K - 1) 1 : ℚ) := by
  have hdenp_ne : (jointDenom (K - 1) 1 : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (jointDenom_pos (K := K - 1) (M := 1) le_rfl).ne'
  have hw1 : (2 * (w.val / 2) + 1) % 2 ^ 1 = 1 := by omega
  have hpow4 : ∀ u : ℕ, (2 ^ (2 * u)) % 3 = 1 := fun u => by
    induction u with
    | zero => rfl
    | succ u ih =>
        rw [show 2 * (u + 1) = 2 * u + 2 by ring, pow_add, Nat.mul_mod, ih]
        decide
  have hp_mod : ∀ n : ℕ, powModNat 2 n 3 = 2 ^ (n % 2) % 3 := fun n => by
    rw [powModNat_eq]
    have hdm := (Nat.div_add_mod n 2).symm
    conv_lhs => rw [hdm, pow_add, Nat.mul_mod, hpow4 (n / 2), one_mul, Nat.mod_mod]
  have hp0 := hp_mod K0
  have hp1 := hp_mod (K0 + 1)
  have hp2 := hp_mod (K0 + 2)
  have hsum2 : ∀ f : ℕ → ℚ, (∑ t₀ ∈ Finset.range 2, f t₀) = f 0 + f 1 := fun f => by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [hsum2, hsum2, hw1]
  have he1 : (K0 + 1 + 0) = K0 + 1 := rfl
  have he2 : (K0 + 1 + 1) = K0 + 2 := by ring
  have he3 : (K0 + 0) = K0 := rfl
  have hm1 : (K0 + 1) % 2 = (K0 % 2 + 1) % 2 := by omega
  have hm2 : (K0 + 2) % 2 = K0 % 2 := by omega
  rw [he1, he2, he3, hp0, hp1, hp2, hm1, hm2]
  have h10 : ((2 ^ (1 - 0) : ℤ) : ℚ) = 2 := by norm_num
  have h11 : ((2 ^ (1 - 1) : ℤ) : ℚ) = 1 := by norm_num
  have hiff1 : (1 = 1 ∧ unitThreePowOfFin (w.val % 2) = 1 * (2 ^ (K0 % 2) % 3) % 3) ↔
      (unitThreePowOfFin (w.val % 2) = 1 * (2 ^ (K0 % 2) % 3) % 3) := and_iff_right rfl
  rw [h10, h11, if_congr hiff1 rfl rfl,
    jointM1_tail_num_eq_rat ⟨w.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨K0 % 2, Nat.mod_lt _ (by decide)⟩]
  field_simp [hdenp_ne]

theorem jointBitModKer_uv_M1 {K : ℕ} (hK : 2 ≤ K) :
    (jointBitModKer K 1 = jointA1Mat K hK * jointR1Mat K hK) ∧
    (jointR1Mat K hK * jointA1Mat K hK = jointBitModKer (K - 1) 1) := by
  refine ⟨jointBitModKer_uv_M1_AR hK, ?_⟩
  have hK1 : 1 ≤ K := by omega
  have hK1_pos : 1 ≤ K - 1 := by omega
  let H := 2 ^ (K - 2)
  have hH_pos : 0 < H := Nat.two_pow_pos _
  have h2sp : 2 ^ (K - 1) = 2 * H := by
    conv_lhs => rw [← Nat.sub_add_cancel hK1_pos, show K - 1 - 1 = K - 2 by omega, Nat.pow_succ']
  have hn3_eq : 2 * 3 ^ 0 = 2 := by norm_num
  have hle : 2 ^ (K - 2) * (2 * 3 ^ 0) ≤ 2 ^ (K - 1) * (2 * 3 ^ 0) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  ext z w
  unfold jointR1Mat jointA1Mat
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have hz_lt : z.val < H * (2 * 3 ^ 0) := z.isLt
  have hsp_dim : 2 ^ (K - 1) * (2 * 3 ^ 0) = 2 * (H * (2 * 3 ^ 0)) := by rw [h2sp]; ring
  let BH := H * (2 * 3 ^ 0)
  have hBH_pos : 0 < BH := by positivity
  let i0 : Fin (2 ^ (K - 1) * (2 * 3 ^ 0)) := ⟨z.val, lt_trans hz_lt (by rw [hsp_dim]; omega)⟩
  let i1 : Fin (2 ^ (K - 1) * (2 * 3 ^ 0)) := ⟨z.val + BH, by rw [hsp_dim]; omega⟩
  have hine : i0 ≠ i1 := fun h => by
    have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
  have hpair_i : ∀ i : Fin (2 ^ (K - 1) * (2 * 3 ^ 0)),
      (i.val % BH = z.val) ↔ (i = i0 ∨ i = i1) := by
    intro i; constructor
    · intro hmod
      have hiq : i.val / BH < 2 := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (by rw [hsp_dim, mul_comm]))
      have hdm := Nat.div_add_mod i.val BH
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hiq) with hq | hq
      · left; rw [hq, mul_zero, zero_add] at hdm; exact Fin.ext (hdm.symm.trans hmod)
      · right; rw [hq, mul_one, add_comm] at hdm
        exact Fin.ext (hdm.symm.trans (congrArg (· + BH) hmod))
    · rintro (rfl | rfl)
      · exact Nat.mod_eq_of_lt hz_lt
      · dsimp only [i1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hz_lt]
  have hsum_pair :
      (∑ i : Fin (2 ^ (K - 1) * (2 * 3 ^ 0)),
        (if i.val % (H * (2 * 3 ^ 0)) = z.val then (1 / 2 : ℚ) else 0) *
          (2 * jointBitModKer K 1 i ⟨w.val, lt_of_lt_of_le w.isLt hle⟩)) =
      jointBitModKer K 1 i0 ⟨w.val, lt_of_lt_of_le w.isLt hle⟩ +
        jointBitModKer K 1 i1 ⟨w.val, lt_of_lt_of_le w.isLt hle⟩ := by
    have ht : ∀ i : Fin (2 ^ (K - 1) * (2 * 3 ^ 0)),
        (if i.val % (H * (2 * 3 ^ 0)) = z.val then (1 / 2 : ℚ) else 0) *
          (2 * jointBitModKer K 1 i ⟨w.val, lt_of_lt_of_le w.isLt hle⟩) =
        if i = i0 ∨ i = i1 then jointBitModKer K 1 i ⟨w.val, lt_of_lt_of_le w.isLt hle⟩ else 0 := by
      intro i
      change (if i.val % BH = z.val then (1 / 2 : ℚ) else 0) * _ = _
      rw [if_congr (hpair_i i) rfl rfl]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i _ => ht i]
    have hsplit : ∀ i : Fin (2 ^ (K - 1) * (2 * 3 ^ 0)),
        (if i = i0 ∨ i = i1 then jointBitModKer K 1 i ⟨w.val, lt_of_lt_of_le w.isLt hle⟩ else 0) =
        (if i = i0 then jointBitModKer K 1 i0 ⟨w.val, lt_of_lt_of_le w.isLt hle⟩ else 0) +
          (if i = i1 then jointBitModKer K 1 i1 ⟨w.val, lt_of_lt_of_le w.isLt hle⟩ else 0) := by
      intro i
      by_cases h0 : i = i0 <;> by_cases h1 : i = i1
      · exfalso; exact hine (h0.symm.trans h1)
      · subst h0; simp [hine]
      · subst h1; simp [hine.symm]
      · simp [h0, h1]
    rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib]
    simp
  rw [hsum_pair]
  have hi0_div : i0.val / 2 = z.val / 2 := rfl
  have hi1_div : i1.val / 2 = z.val / 2 + H := by
    have hnat : ∀ a : ℕ, (a + H * (2 * 3 ^ 0)) / 2 = a / 2 + H := fun a => by
      rw [show H * (2 * 3 ^ 0) = 2 * H by ring, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    exact hnat z.val
  have hi0_mod : i0.val % 2 = z.val % 2 := rfl
  have hi1_mod : i1.val % 2 = z.val % 2 := by
    have hnat : ∀ a : ℕ, (a + H * (2 * 3 ^ 0)) % 2 = a % 2 := fun a => by
      rw [show H * (2 * 3 ^ 0) = 2 * H by ring, Nat.add_mul_mod_self_left]
    exact hnat z.val
  let y0 := 3 * (2 * (i0.val / 2) + 1) + 1
  let y1 := 3 * (2 * (i1.val / 2) + 1) + 1
  let v0 := twoValBounded (K + 4) y0
  let v1 := twoValBounded (K + 4) y1
  let vp := twoValBounded (K - 1 + 4) (3 * (2 * (z.val / 2) + 1) + 1)
  have hy0_eq : 3 * (2 * (z.val / 2) + 1) + 1 = y0 := rfl
  have hy1_eq : y1 = y0 + 3 * (2 * H) := by dsimp only [y0, y1]; rw [hi1_div]; ring
  have hv0_eq : v0 = twoVal y0 := twoValBounded_three_mul_odd (Nat.div_lt_of_lt_mul (by
    exact show i0.val < 2 * 2 ^ (K - 1) by exact i0.isLt.trans_eq (mul_comm _ _)))
  have hv1_eq : v1 = twoVal y1 := twoValBounded_three_mul_odd (Nat.div_lt_of_lt_mul (by
    exact show i1.val < 2 * 2 ^ (K - 1) by exact i1.isLt.trans_eq (mul_comm _ _)))
  have hvp_eq : vp = twoVal y0 := by
    dsimp only [vp]; rw [hy0_eq]
    have hltz : z.val / 2 < 2 ^ (K - 1 - 1) := by
      have : z.val < 2 ^ (K - 1 - 1) * 2 := by
        rw [show K - 1 - 1 = K - 2 by omega]; exact z.isLt
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq this (mul_comm _ _))
    have h1 := twoValBounded_three_mul_odd hltz
    rw [hy0_eq] at h1; exact h1
  have hy0_pos : 0 < y0 := by positivity
  have hy0_ev : y0 % 2 = 0 := by dsimp only [y0]; omega
  have hv0_pos : 1 ≤ v0 := by rw [hv0_eq, twoVal_even hy0_pos.ne' hy0_ev]; omega
  have hv_eq2 : vp = v0 := hvp_eq.trans hv0_eq.symm
  have h2H_eq : 2 * H = 2 ^ (K - 1) := h2sp.symm
  have hden_eq : (jointDenom K 1 : ℚ) = 2 * (jointDenom (K - 1) 1 : ℚ) := by
    unfold jointDenom
    have h1 : 2 ^ (K - 1) = 2 * 2 ^ (K - 1 - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hK1_pos, Nat.pow_succ']
    have : (2 ^ (2 * 3 ^ (1 - 1)) - 1 : ℤ) * (2 ^ (K - 1) : ℤ) =
        2 * ((2 ^ (2 * 3 ^ (1 - 1)) - 1 : ℤ) * (2 ^ (K - 1 - 1) : ℤ)) := by
      rw [show (2 ^ (K - 1) : ℤ) = 2 * (2 ^ (K - 1 - 1) : ℤ) by exact_mod_cast h1]; ring
    exact_mod_cast this
  have hdenp_ne : (jointDenom (K - 1) 1 : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (jointDenom_pos (K := K - 1) (M := 1) le_rfl).ne'
  unfold jointBitModKer scaledIntMat
  simp only [Matrix.of_apply, ← add_div]
  rw [hden_eq]
  -- Evaluate both sides over denominator `jointDenom (K - 1) 1`
  have hlhs_expand :
      ((jointBitModKerNum K 1 i0 ⟨w.val, lt_of_lt_of_le w.isLt hle⟩ : ℤ) : ℚ) +
        ((jointBitModKerNum K 1 i1 ⟨w.val, lt_of_lt_of_le w.isLt hle⟩ : ℤ) : ℚ) =
      (if v0 < K then
        if (2 * (w.val / 2) + 1) % 2 ^ (K - v0) = (y0 / 2 ^ v0) % 2 ^ (K - v0) ∧
            unitThreePowOfFin (w.val % 2) = (1 * powModNat 2 v0 3) % 3 then
          ((3 * 2 ^ (K - 1 - v0) : ℤ) : ℚ) else 0
       else ∑ t₀ ∈ Finset.range 2,
          if (1 * powModNat 2 (K + t₀) 3) % 3 = unitThreePowOfFin (w.val % 2) then
            ((2 ^ (1 - t₀) : ℤ) : ℚ) else 0) +
      (if v1 < K then
        if (2 * (w.val / 2) + 1) % 2 ^ (K - v1) = (y1 / 2 ^ v1) % 2 ^ (K - v1) ∧
            unitThreePowOfFin (w.val % 2) = (1 * powModNat 2 v1 3) % 3 then
          ((3 * 2 ^ (K - 1 - v1) : ℤ) : ℚ) else 0
       else ∑ t₀ ∈ Finset.range 2,
          if (1 * powModNat 2 (K + t₀) 3) % 3 = unitThreePowOfFin (w.val % 2) then
            ((2 ^ (1 - t₀) : ℤ) : ℚ) else 0) := by
    have hs_y3 : ∀ u : Fin 2, (3 * unitThreePowOfFin u.val + 1) % 3 ^ 1 = 1 := fun u => by
      fin_cases u <;> decide
    have h0' : ((jointBitModKerNum K 1 i0 ⟨w.val, lt_of_lt_of_le w.isLt hle⟩ : ℤ) : ℚ) =
        (if v0 < K then
          if (2 * (w.val / 2) + 1) % 2 ^ (K - v0) = (y0 / 2 ^ v0) % 2 ^ (K - v0) ∧
              unitThreePowOfFin (w.val % 2) = (1 * powModNat 2 v0 3) % 3 then
            ((3 * 2 ^ (K - 1 - v0) : ℤ) : ℚ) else 0
         else ∑ t₀ ∈ Finset.range 2,
            if (1 * powModNat 2 (K + t₀) 3) % 3 = unitThreePowOfFin (w.val % 2) then
              ((2 ^ (1 - t₀) : ℤ) : ℚ) else 0) := by
      unfold jointBitModKerNum
      dsimp only
      have hy3_0 : (3 * unitThreePowOfFin (i0.val % 2) + 1) % 3 = 1 := by
        have hlt : i0.val % 2 < 2 := Nat.mod_lt _ (by decide)
        exact hs_y3 ⟨i0.val % 2, hlt⟩
      change ((if v0 < K then
          if (2 * (w.val / 2) + 1) % 2 ^ (K - v0) = (y0 / 2 ^ v0) % 2 ^ (K - v0) ∧
              unitThreePowOfFin (w.val % 2) = ((3 * unitThreePowOfFin (i0.val % 2) + 1) % 3 * powModNat 2 v0 3) % 3 then
            ((2 ^ 2 - 1 : ℤ) * 2 ^ (K - 1 - v0)) else 0
        else ∑ t₀ ∈ Finset.range 2,
          if ((3 * unitThreePowOfFin (i0.val % 2) + 1) % 3 * powModNat 2 (K + t₀) 3) % 3 =
              unitThreePowOfFin (w.val % 2) then (2 ^ (2 - 1 - t₀) : ℤ) else 0 : ℤ) : ℚ) = _
      rw [hy3_0]
      split_ifs <;> simp [Int.cast_sum]
    have h1' : ((jointBitModKerNum K 1 i1 ⟨w.val, lt_of_lt_of_le w.isLt hle⟩ : ℤ) : ℚ) =
        (if v1 < K then
          if (2 * (w.val / 2) + 1) % 2 ^ (K - v1) = (y1 / 2 ^ v1) % 2 ^ (K - v1) ∧
              unitThreePowOfFin (w.val % 2) = (1 * powModNat 2 v1 3) % 3 then
            ((3 * 2 ^ (K - 1 - v1) : ℤ) : ℚ) else 0
         else ∑ t₀ ∈ Finset.range 2,
            if (1 * powModNat 2 (K + t₀) 3) % 3 = unitThreePowOfFin (w.val % 2) then
              ((2 ^ (1 - t₀) : ℤ) : ℚ) else 0) := by
      unfold jointBitModKerNum
      dsimp only
      have hy3_1 : (3 * unitThreePowOfFin (i1.val % 2) + 1) % 3 = 1 := by
        have hlt : i1.val % 2 < 2 := Nat.mod_lt _ (by decide)
        exact hs_y3 ⟨i1.val % 2, hlt⟩
      change ((if v1 < K then
          if (2 * (w.val / 2) + 1) % 2 ^ (K - v1) = (y1 / 2 ^ v1) % 2 ^ (K - v1) ∧
              unitThreePowOfFin (w.val % 2) = ((3 * unitThreePowOfFin (i1.val % 2) + 1) % 3 * powModNat 2 v1 3) % 3 then
            ((2 ^ 2 - 1 : ℤ) * 2 ^ (K - 1 - v1)) else 0
        else ∑ t₀ ∈ Finset.range 2,
          if ((3 * unitThreePowOfFin (i1.val % 2) + 1) % 3 * powModNat 2 (K + t₀) 3) % 3 =
              unitThreePowOfFin (w.val % 2) then (2 ^ (2 - 1 - t₀) : ℤ) else 0 : ℤ) : ℚ) = _
      rw [hy3_1]
      split_ifs <;> simp [Int.cast_sum]
    rw [h0', h1']
  have hrhs_expand :
      ((jointBitModKerNum (K - 1) 1 z w : ℤ) : ℚ) =
      if v0 < K - 1 then
        if (2 * (w.val / 2) + 1) % 2 ^ (K - 1 - v0) = (y0 / 2 ^ v0) % 2 ^ (K - 1 - v0) ∧
            unitThreePowOfFin (w.val % 2) = (1 * powModNat 2 v0 3) % 3 then
          ((3 * 2 ^ (K - 1 - 1 - v0) : ℤ) : ℚ) else 0
      else ∑ t₀ ∈ Finset.range 2,
        if (1 * powModNat 2 (K - 1 + t₀) 3) % 3 = unitThreePowOfFin (w.val % 2) then
          ((2 ^ (1 - t₀) : ℤ) : ℚ) else 0 := by
    unfold jointBitModKerNum
    dsimp only
    have hy3_z : (3 * unitThreePowOfFin (z.val % (2 * 3 ^ (1 - 1))) + 1) % 3 ^ 1 = 1 := by
      have hm1 : ∀ a : ℕ, (3 * unitThreePowOfFin (a % (2 * 3 ^ (1 - 1))) + 1) % 3 ^ 1 = 1 := fun a => by
        rw [show (2 * 3 ^ (1 - 1) : ℕ) = 2 by norm_num, show (3 ^ 1 : ℕ) = 3 by norm_num]
        rcases Nat.mod_two_eq_zero_or_one a with h | h <;> rw [h] <;> decide
      exact hm1 z.val
    have hm_inv2 : ((3 ^ 1 + 1) / 2 : ℕ) = 2 := by norm_num
    have h_m1 : (2 * 3 ^ (1 - 1) : ℕ) = 2 := by norm_num
    have h_p3 : (3 ^ 1 : ℕ) = 3 := by norm_num
    change ((if vp < K - 1 then
        if (2 * (w.val / 2) + 1) % 2 ^ (K - 1 - vp) =
            ((3 * (2 * (z.val / 2) + 1) + 1) / 2 ^ vp) % 2 ^ (K - 1 - vp) ∧
            unitThreePowOfFin (w.val % 2) =
              ((3 * unitThreePowOfFin (z.val % (2 * 3 ^ (1 - 1))) + 1) % 3 ^ 1 * powModNat 2 vp 3) % 3 then
          ((2 ^ 2 - 1 : ℤ) * 2 ^ (K - 1 - 1 - vp)) else 0
      else ∑ t₀ ∈ Finset.range 2,
        if ((3 * unitThreePowOfFin (z.val % (2 * 3 ^ (1 - 1))) + 1) % 3 ^ 1 * powModNat 2 (K - 1 + t₀) 3) % 3 =
            unitThreePowOfFin (w.val % 2) then (2 ^ (2 - 1 - t₀) : ℤ) else 0 : ℤ) : ℚ) = _
    rw [hy3_z, hv_eq2, hy0_eq]
    split_ifs <;> simp [Int.cast_sum]
  rw [hlhs_expand, hrhs_expand]
  by_cases hv0_lt : v0 < K - 1
  · have hv1_eq : v1 = v0 := by
      rw [hv1_eq, hv0_eq]
      apply twoVal_eq_of_dvd_iff (by positivity) hy0_pos
      intro m
      rcases le_or_gt m v0 with hm | hm
      · have hd1 : 2 ^ m ∣ 2 * H := by rw [h2H_eq]; exact Nat.pow_dvd_pow 2 (by omega)
        have hd0 : 2 ^ m ∣ y0 := (pow2_dvd_iff_twoVal hy0_pos).mpr (by rw [← hv0_eq]; omega)
        rw [hy1_eq]
        exact ⟨fun h => (Nat.dvd_add_left (dvd_mul_of_dvd_right hd1 3)).mp h,
          fun h => Nat.dvd_add h (dvd_mul_of_dvd_right hd1 3)⟩
      · have hnot0 : ¬ (2 ^ m ∣ y0) := fun hd => by
          have := (pow2_dvd_iff_twoVal hy0_pos).mp hd; omega
        have hnot1 : ¬ (2 ^ m ∣ y1) := by
          by_cases hm2 : m ≤ K - 1
          · have hd1 : 2 ^ m ∣ 2 * H := by rw [h2H_eq]; exact Nat.pow_dvd_pow 2 hm2
            intro hy1d; rw [hy1_eq] at hy1d
            exact hnot0 ((Nat.dvd_add_left (dvd_mul_of_dvd_right hd1 3)).mp hy1d)
          · have hy1_notK : ¬ (2 ^ (K - 1) ∣ y1) := by
              have hnotK0 : ¬ (2 ^ (K - 1) ∣ y0) := fun hd => by
                have := (pow2_dvd_iff_twoVal hy0_pos).mp hd; omega
              intro h; rw [hy1_eq, h2H_eq] at h
              exact hnotK0 ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_refl _) 3)).mp h)
            intro hy1d
            exact hy1_notK (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hy1d)
        exact ⟨fun h => absurd h hnot1, fun h => absurd h hnot0⟩
    have hv0_ltK : v0 < K := by omega
    simp only [hv0_ltK, hv0_lt, hv1_eq, ↓reduceIte]
    let M := 2 ^ (K - 1 - v0)
    have hM_pos : 0 < M := Nat.two_pow_pos _
    have h2K_v0 : 2 ^ (K - v0) = 2 * M := by
      dsimp only [M]; rw [show K - v0 = 1 + (K - 1 - v0) by omega, pow_add, pow_one]
    have h2sp_v0 : 2 ^ (K - 1) = 2 ^ v0 * M := by
      dsimp only [M]; rw [← pow_add, Nat.add_sub_cancel' hv0_lt.le]
    have hy0_dvd : 2 ^ v0 ∣ y0 := (pow2_dvd_iff_twoVal hy0_pos).mpr hv0_eq.le
    have hy1_div : y1 / 2 ^ v0 = y0 / 2 ^ v0 + 3 * M := by
      have h1 : y1 = y0 + 2 ^ v0 * (3 * M) := by rw [hy1_eq, h2H_eq, h2sp_v0]; ring
      have h2v : 0 < 2 ^ v0 := Nat.two_pow_pos v0
      rcases hy0_dvd with ⟨q0, hq0⟩
      rw [h1, hq0, ← mul_add, Nat.mul_div_cancel_left _ h2v, Nat.mul_div_cancel_left _ h2v]
    have hne2_M : (y0 / 2 ^ v0) % (2 * M) ≠ (y1 / 2 ^ v0) % (2 * M) := by
      intro heq
      have hy1d : (y1 / 2 ^ v0) % (2 * M) = ((y0 / 2 ^ v0) % (2 * M) + M) % (2 * M) := by
        rw [hy1_div, show y0 / 2 ^ v0 + 3 * M = (y0 / 2 ^ v0 + M) + 2 * M by ring,
          Nat.add_mod_right, Nat.add_mod, Nat.mod_eq_of_lt (show M < 2 * M by linarith [hM_pos])]
      rw [hy1d] at heq
      rcases Nat.lt_or_ge ((y0 / 2 ^ v0) % (2 * M) + M) (2 * M) with hlt | hle'
      · rw [Nat.mod_eq_of_lt hlt] at heq; linarith [hM_pos]
      · have hlt2M : (y0 / 2 ^ v0) % (2 * M) < 2 * M := Nat.mod_lt _ (by linarith [hM_pos])
        have hsub_lt : (y0 / 2 ^ v0) % (2 * M) + M - 2 * M < 2 * M := by omega
        rw [Nat.mod_eq_sub_mod hle', Nat.mod_eq_of_lt hsub_lt] at heq
        omega
    have hdich :
        ((2 * (w.val / 2) + 1) % (2 * M) = (y0 / 2 ^ v0) % (2 * M) ∨
          (2 * (w.val / 2) + 1) % (2 * M) = (y1 / 2 ^ v0) % (2 * M)) ↔
          (2 * (w.val / 2) + 1) % M = (y0 / 2 ^ v0) % M := by
      have hab : (y0 / 2 ^ v0) % M = (y1 / 2 ^ v0) % M := by
        rw [hy1_div]; have h : y0 / 2 ^ v0 + 3 * M = y0 / 2 ^ v0 + M * 3 := by ring
        rw [h, Nat.add_mul_mod_self_left]
      have hdecomp : ∀ u : ℕ, u % (2 * M) = u % M + M * ((u / M) % 2) := fun u => by
        have hu2 := Nat.div_add_mod u M
        have hu3 := Nat.div_add_mod (u / M) 2
        have hdiff : u = (u % M + M * ((u / M) % 2)) + (2 * M) * ((u / M) / 2) := by
          calc u = M * (u / M) + u % M := hu2.symm
            _ = M * (2 * ((u / M) / 2) + (u / M) % 2) + u % M := by rw [hu3]
            _ = (u % M + M * ((u / M) % 2)) + (2 * M) * ((u / M) / 2) := by ring
        have hlt_lhs : u % M + M * ((u / M) % 2) < 2 * M := by
          have h1 := Nat.mod_lt u hM_pos
          have h2 : (u / M) % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
          nlinarith
        conv_lhs => rw [hdiff]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_lhs]
      have hdm0 := hdecomp (2 * (w.val / 2) + 1)
      have hdma := hdecomp (y0 / 2 ^ v0)
      have hdmb := hdecomp (y1 / 2 ^ v0)
      rw [hab] at hdma
      have hp_j := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (Nat.mod_lt ((2 * (w.val / 2) + 1) / M) (by decide)))
      have hp_a := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (Nat.mod_lt ((y0 / 2 ^ v0) / M) (by decide)))
      have hp_b := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (Nat.mod_lt ((y1 / 2 ^ v0) / M) (by decide)))
      constructor
      · rintro (h | h)
        · have h1 := congrArg (· % M) h
          rw [Nat.mod_mod_of_dvd _ ⟨2, mul_comm 2 M⟩, Nat.mod_mod_of_dvd _ ⟨2, mul_comm 2 M⟩] at h1
          exact h1
        · have h1 := congrArg (· % M) h
          rw [Nat.mod_mod_of_dvd _ ⟨2, mul_comm 2 M⟩, Nat.mod_mod_of_dvd _ ⟨2, mul_comm 2 M⟩] at h1
          exact h1.trans hab.symm
      · intro hj
        rw [hj, hab] at hdm0
        rcases hp_j with hj0 | hj0 <;> rcases hp_a with ha0 | ha0 <;> rcases hp_b with hb0 | hb0
        · left; rw [hdm0, hdma, hj0, ha0]
        · left; rw [hdm0, hdma, hj0, ha0]
        · right; rw [hdm0, hdmb, hj0, hb0]
        · exfalso; apply hne2_M; rw [hdma, hdmb, ha0, hb0]
        · exfalso; apply hne2_M; rw [hdma, hdmb, ha0, hb0]
        · right; rw [hdm0, hdmb, hj0, hb0]
        · left; rw [hdm0, hdma, hj0, ha0]
        · left; rw [hdm0, hdma, hj0, ha0]
    rw [h2K_v0]
    have h2Kv0 : ((3 * 2 ^ (K - 1 - v0) : ℤ) : ℚ) = 2 * ((3 * 2 ^ (K - 1 - 1 - v0) : ℤ) : ℚ) := by
      have : 2 ^ (K - 1 - v0) = 2 * 2 ^ (K - 1 - 1 - v0) := by
        conv_lhs => rw [show K - 1 - v0 = (K - 1 - 1 - v0) + 1 by omega, pow_succ']
      exact_mod_cast (show (3 : ℤ) * 2 ^ (K - 1 - v0) = 2 * (3 * 2 ^ (K - 1 - 1 - v0)) by
        have : (2 ^ (K - 1 - v0) : ℤ) = 2 * 2 ^ (K - 1 - 1 - v0) := by exact_mod_cast this
        rw [this]; ring)
    by_cases hs3 : unitThreePowOfFin (w.val % 2) = (1 * powModNat 2 v0 3) % 3
    · simp only [hs3, and_true]
      by_cases hc0 : (2 * (w.val / 2) + 1) % (2 * M) = (y0 / 2 ^ v0) % (2 * M)
      · have hcw : (2 * (w.val / 2) + 1) % 2 ^ (K - 1 - v0) = (y0 / 2 ^ v0) % 2 ^ (K - 1 - v0) :=
          hdich.mp (Or.inl hc0)
        simp only [hc0, hne2_M, hcw, ↓reduceIte, add_zero]
        rw [h2Kv0]; field_simp [hdenp_ne]
      · by_cases hc1 : (2 * (w.val / 2) + 1) % (2 * M) = (y1 / 2 ^ v0) % (2 * M)
        · have hcw : (2 * (w.val / 2) + 1) % 2 ^ (K - 1 - v0) = (y0 / 2 ^ v0) % 2 ^ (K - 1 - v0) :=
            hdich.mp (Or.inr hc1)
          simp only [hc1, hcw, hne2_M.symm, ↓reduceIte, zero_add]
          rw [h2Kv0]; field_simp [hdenp_ne]
        · have hcw : ¬ ((2 * (w.val / 2) + 1) % 2 ^ (K - 1 - v0) = (y0 / 2 ^ v0) % 2 ^ (K - 1 - v0)) :=
            fun hh => by
              rcases hdich.mpr hh with h | h
              · exact hc0 h
              · exact hc1 h
          simp only [hc0, hc1, hcw, ↓reduceIte, add_zero, zero_div]
    · simp only [hs3, and_false, ↓reduceIte, add_zero, zero_div]
  · have hv0_ge : K - 1 ≤ v0 := by omega
    have hdvd_y0 : 2 ^ (K - 1) ∣ y0 := (pow2_dvd_iff_twoVal hy0_pos).mpr (hv0_eq ▸ hv0_ge)
    rcases hdvd_y0 with ⟨q, hq⟩
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hp
      · simp at hq
      · exact hp
    have hy1_q : y1 = 2 ^ (K - 1) * (q + 3) := by rw [hy1_eq, hq, h2H_eq]; ring
    by_cases hqp : q % 2 = 0
    · have hv0_K : ¬ (v0 < K) := by
        have h2K_y0 : 2 ^ K ∣ y0 := by
          rcases Nat.dvd_of_mod_eq_zero hqp with ⟨r, hr⟩
          refine ⟨r, ?_⟩
          rw [show K = (K - 1) + 1 by omega, pow_succ, hq, hr]; ring
        have := (pow2_dvd_iff_twoVal hy0_pos).mp h2K_y0
        omega
      have hv1_K1 : v1 = K - 1 := by
        have h1_pos : 0 < y1 := by positivity
        have hdvd : 2 ^ (K - 1) ∣ y1 := ⟨q + 3, hy1_q⟩
        have hnd : ¬ (2 ^ K ∣ y1) := by
          intro h2k
          have h2K : 2 ^ K = 2 ^ (K - 1) * 2 := by
            conv_lhs => rw [← Nat.sub_add_cancel hK1, pow_succ]
          rw [h2K, hy1_q] at h2k
          have h2dv := (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos (K - 1))).mp h2k
          omega
        have hle2 : twoVal y1 < K := by
          by_contra hcon; exact hnd ((pow2_dvd_iff_twoVal h1_pos).mpr (by omega))
        have hge := (pow2_dvd_iff_twoVal h1_pos).mp hdvd
        rw [hv1_eq]; omega
      have hy1_odd : (y1 / 2 ^ (K - 1)) % 2 = 1 := by
        rw [hy1_q, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]; omega
      have hy1_odd_pow1 : (y1 / 2 ^ (K - 1)) % 2 ^ 1 = 1 := by simp only [pow_one]; exact hy1_odd
      have hk_rw : ∀ t₀, K + t₀ = (K - 1) + 1 + t₀ := fun t₀ => by omega
      simp only [hv0_lt, hv0_K, hv1_K1, show K - 1 < K by omega, ↓reduceIte,
        show K - (K - 1) = 1 by omega, Nat.sub_self, pow_zero, mul_one,
        show ((3 : ℤ) : ℚ) = 3 from rfl]
      simp_rw [hk_rw]
      rw [hy1_odd_pow1, add_comm]
      exact jointM1_tail_identity hK w (K - 1)
    · have hv0_K1 : v0 = K - 1 := by
        have hnd : ¬ (2 ^ K ∣ y0) := by
          intro h2k
          have h2K : 2 ^ K = 2 ^ (K - 1) * 2 := by
            conv_lhs => rw [← Nat.sub_add_cancel hK1, pow_succ]
          rw [h2K, hq] at h2k
          have h2dv := (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos (K - 1))).mp h2k
          omega
        have hle2 : twoVal y0 < K := by
          by_contra hcon; exact hnd ((pow2_dvd_iff_twoVal hy0_pos).mpr (by omega))
        omega
      have hv1_K : ¬ (v1 < K) := by
        have h2K_y1 : 2 ^ K ∣ y1 := by
          rcases Nat.dvd_of_mod_eq_zero (show (q + 3) % 2 = 0 by omega) with ⟨r, hr⟩
          refine ⟨r, ?_⟩
          rw [show K = (K - 1) + 1 by omega, pow_succ, hy1_q, hr]; ring
        have := (pow2_dvd_iff_twoVal (by positivity : 0 < y1)).mp h2K_y1
        omega
      have hy0_odd : (y0 / 2 ^ (K - 1)) % 2 = 1 := by
        rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]; omega
      have hy0_odd_pow1 : (y0 / 2 ^ (K - 1)) % 2 ^ 1 = 1 := by simp only [pow_one]; exact hy0_odd
      have hk_rw : ∀ t₀, K + t₀ = (K - 1) + 1 + t₀ := fun t₀ => by omega
      have hnot_v0 : ¬ (K - 1 < K - 1) := lt_irrefl _
      simp only [hv0_K1, hv1_K, show K - 1 < K by omega, hnot_v0, ↓reduceIte,
        show K - (K - 1) = 1 by omega, Nat.sub_self, pow_zero, mul_one,
        show ((3 : ℤ) : ℚ) = 3 from rfl]
      simp_rw [hk_rw]
      rw [hy0_odd_pow1]
      exact jointM1_tail_identity hK w (K - 1)

/-- `3`-adic left factor `U_{K,M} : (2^{K-1}·2·3^M) × (2^{K-1}·2·3^{M-1})` of `jointBitModKer K (M + 1)`. -/
def jointUMat (K M : ℕ) :
    Matrix (Fin (2 ^ (K - 1) * (2 * 3 ^ M))) (Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1)))) ℚ :=
  let n₃ := 2 * 3 ^ (M - 1)
  let n₃' := 2 * 3 ^ M
  Matrix.of fun i k =>
    if i.val / n₃' = k.val / n₃ ∧ (i.val % n₃') % n₃ = k.val % n₃ then 1 else 0

/-- `3`-adic right factor `V_{K,M} : (2^{K-1}·2·3^{M-1}) × (2^{K-1}·2·3^M)` of `jointBitModKer K (M + 1)`. -/
def jointVMat (K M : ℕ) (_hM : 1 ≤ M) :
    Matrix (Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1)))) (Fin (2 ^ (K - 1) * (2 * 3 ^ M))) ℚ :=
  let n₃ := 2 * 3 ^ (M - 1)
  let n₃' := 2 * 3 ^ M
  have hn_le : n₃ ≤ n₃' := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ 1))
  Matrix.of fun k j =>
    jointBitModKer K (M + 1) ⟨(k.val / n₃) * n₃' + k.val % n₃, by
      have hk1 : k.val / n₃ < 2 ^ (K - 1) :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm _ _))
      have hk2 : k.val % n₃ < n₃' := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hn_le
      show (k.val / n₃) * n₃' + k.val % n₃ < 2 ^ (K - 1) * (2 * 3 ^ (M + 1 - 1))
      rw [show 2 * 3 ^ (M + 1 - 1) = n₃' by rfl]
      nlinarith⟩ j

theorem jointBitModKer_uv_M {K M : ℕ} (_hK : 1 ≤ K) (hM : 1 ≤ M) :
    (jointBitModKer K (M + 1) = jointUMat K M * jointVMat K M hM) ∧
    (jointVMat K M hM * jointUMat K M = jointBitModKer K M) := by
  let n₃ := 2 * 3 ^ (M - 1)
  let n₃' := 2 * 3 ^ M
  let m₀ := 3 ^ M
  let m₁ := 3 ^ (M + 1)
  have hn_pos : 0 < n₃ := by positivity
  have hn'_pos : 0 < n₃' := by positivity
  have hm₀_pos : 0 < m₀ := by positivity
  have h3sp : 3 ^ M = 3 * 3 ^ (M - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hM, Nat.pow_succ']
  have hnsp : n₃' = 3 * n₃ := by dsimp only [n₃, n₃']; rw [h3sp]; ring
  have hn_le : n₃ ≤ n₃' := by rw [hnsp]; omega
  have hUV : jointBitModKer K (M + 1) = jointUMat K M * jointVMat K M hM := by
    ext i j
    unfold jointUMat jointVMat
    simp only [Matrix.mul_apply, Matrix.of_apply]
    let k0 : Fin (2 ^ (K - 1) * n₃) :=
      ⟨(i.val / n₃') * n₃ + (i.val % n₃') % n₃, by
        have h1 : i.val / n₃' < 2 ^ (K - 1) :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm _ _))
        have h2 : (i.val % n₃') % n₃ < n₃ := Nat.mod_lt _ hn_pos
        nlinarith⟩
    have hiff : ∀ k : Fin (2 ^ (K - 1) * n₃),
        (i.val / n₃' = k.val / n₃ ∧ (i.val % n₃') % n₃ = k.val % n₃) ↔ k = k0 := by
      intro k; constructor
      · rintro ⟨h1, h2⟩
        apply Fin.ext
        have hdm := (Nat.div_add_mod k.val n₃).symm
        calc k.val = n₃ * (k.val / n₃) + k.val % n₃ := hdm
          _ = (k.val / n₃) * n₃ + k.val % n₃ := by ring
          _ = k0.val := by rw [← h1, ← h2]
      · rintro rfl
        have hk2 : (i.val % n₃') % n₃ < n₃ := Nat.mod_lt _ hn_pos
        constructor
        · change i.val / n₃' = ((i.val / n₃') * n₃ + (i.val % n₃') % n₃) / n₃
          rw [mul_comm (i.val / n₃') n₃, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hk2, add_zero]
        · change (i.val % n₃') % n₃ = ((i.val / n₃') * n₃ + (i.val % n₃') % n₃) % n₃
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk2]
    have hk_lt : ∀ k : Fin (2 ^ (K - 1) * n₃),
        (k.val / n₃) * n₃' + k.val % n₃ < 2 ^ (K - 1) * (2 * 3 ^ (M + 1 - 1)) := fun k => by
      have hk1 : k.val / n₃ < 2 ^ (K - 1) := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm _ _))
      have hk2 : k.val % n₃ < n₃' := lt_of_lt_of_le (Nat.mod_lt _ hn_pos) hn_le
      show (k.val / n₃) * n₃' + k.val % n₃ < 2 ^ (K - 1) * (2 * 3 ^ (M + 1 - 1))
      rw [show 2 * 3 ^ (M + 1 - 1) = n₃' by rfl]
      nlinarith
    have ht : ∀ k : Fin (2 ^ (K - 1) * n₃),
        (if i.val / n₃' = k.val / n₃ ∧ (i.val % n₃') % n₃ = k.val % n₃ then (1 : ℚ) else 0) *
          jointBitModKer K (M + 1) ⟨(k.val / n₃) * n₃' + k.val % n₃, hk_lt k⟩ j =
        if k = k0 then jointBitModKer K (M + 1) ⟨(k.val / n₃) * n₃' + k.val % n₃, hk_lt k⟩ j else 0 := by
      intro k; rw [if_congr (hiff k) rfl rfl]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun k _ => ht k]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hk0_div : k0.val / n₃ = i.val / n₃' := by
      have hk2 : (i.val % n₃') % n₃ < n₃ := Nat.mod_lt _ hn_pos
      change ((i.val / n₃') * n₃ + (i.val % n₃') % n₃) / n₃ = i.val / n₃'
      rw [mul_comm (i.val / n₃') n₃, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hk2, add_zero]
    have hk0_mod : k0.val % n₃ = (i.val % n₃') % n₃ := by
      have hk2 : (i.val % n₃') % n₃ < n₃ := Nat.mod_lt _ hn_pos
      change ((i.val / n₃') * n₃ + (i.val % n₃') % n₃) % n₃ = (i.val % n₃') % n₃
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk2]
    unfold jointBitModKer scaledIntMat jointBitModKerNum
    simp only [Matrix.of_apply]
    congr 1; congr 1
    have hidx_div : ((k0.val / n₃) * n₃' + k0.val % n₃) / n₃' = i.val / n₃' := by
      have hk2 : k0.val % n₃ < n₃' := lt_of_lt_of_le (Nat.mod_lt _ hn_pos) hn_le
      rw [mul_comm (k0.val / n₃) n₃', Nat.mul_add_div hn'_pos, Nat.div_eq_of_lt hk2, add_zero, hk0_div]
    have hidx_mod : ((k0.val / n₃) * n₃' + k0.val % n₃) % n₃' = (i.val % n₃') % n₃ := by
      have hk2 : k0.val % n₃ < n₃' := lt_of_lt_of_le (Nat.mod_lt _ hn_pos) hn_le
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk2, hk0_mod]
    have hy3_eq :
        (3 * unitThreePowOfFin (((k0.val / n₃) * n₃' + k0.val % n₃) % n₃') + 1) % m₁ =
          (3 * unitThreePowOfFin (i.val % n₃') + 1) % m₁ := by
      rw [hidx_mod]
      have hmu := unitThreePow_mod_eq hM ⟨i.val % n₃', Nat.mod_lt _ hn'_pos⟩
      have hdm := (Nat.mod_add_div (unitThreePowOfFin (i.val % n₃')) m₀).symm
      rw [hmu] at hdm
      have hm1 : m₁ = 3 * m₀ := by dsimp only [m₀, m₁]; rw [pow_succ']
      conv_rhs => rw [hdm]
      rw [show 3 * (unitThreePowOfFin (i.val % n₃' % n₃) + m₀ * (unitThreePowOfFin (i.val % n₃') / m₀)) + 1 =
          (3 * unitThreePowOfFin (i.val % n₃' % n₃) + 1) + m₁ * (unitThreePowOfFin (i.val % n₃') / m₀) by
          rw [hm1]; ring]
      rw [Nat.add_mul_mod_self_left]
    have hnat : ∀ (a₁ a₂ b₁ b₂ : ℕ), a₁ = a₂ →
        (3 * unitThreePowOfFin b₁ + 1) % m₁ = (3 * unitThreePowOfFin b₂ + 1) % m₁ →
        (if twoValBounded (K + 4) (3 * (2 * a₁ + 1) + 1) < K then
          if (2 * (j.val / n₃') + 1) % 2 ^ (K - twoValBounded (K + 4) (3 * (2 * a₁ + 1) + 1)) =
              (3 * (2 * a₁ + 1) + 1) / 2 ^ twoValBounded (K + 4) (3 * (2 * a₁ + 1) + 1) %
                2 ^ (K - twoValBounded (K + 4) (3 * (2 * a₁ + 1) + 1)) ∧
              unitThreePowOfFin (j.val % n₃') =
                (3 * unitThreePowOfFin b₁ + 1) % m₁ *
                  powModNat ((m₁ + 1) / 2) (twoValBounded (K + 4) (3 * (2 * a₁ + 1) + 1)) m₁ % m₁ then
            ((2 ^ n₃' - 1 : ℤ) * 2 ^ (K - 1 - twoValBounded (K + 4) (3 * (2 * a₁ + 1) + 1)) : ℤ)
          else 0
        else
          ∑ t₀ ∈ Finset.range n₃',
            if (3 * unitThreePowOfFin b₁ + 1) % m₁ * powModNat ((m₁ + 1) / 2) (K + t₀) m₁ % m₁ =
                unitThreePowOfFin (j.val % n₃') then (2 ^ (n₃' - 1 - t₀) : ℤ) else 0) =
        (if twoValBounded (K + 4) (3 * (2 * a₂ + 1) + 1) < K then
          if (2 * (j.val / n₃') + 1) % 2 ^ (K - twoValBounded (K + 4) (3 * (2 * a₂ + 1) + 1)) =
              (3 * (2 * a₂ + 1) + 1) / 2 ^ twoValBounded (K + 4) (3 * (2 * a₂ + 1) + 1) %
                2 ^ (K - twoValBounded (K + 4) (3 * (2 * a₂ + 1) + 1)) ∧
              unitThreePowOfFin (j.val % n₃') =
                (3 * unitThreePowOfFin b₂ + 1) % m₁ *
                  powModNat ((m₁ + 1) / 2) (twoValBounded (K + 4) (3 * (2 * a₂ + 1) + 1)) m₁ % m₁ then
            ((2 ^ n₃' - 1 : ℤ) * 2 ^ (K - 1 - twoValBounded (K + 4) (3 * (2 * a₂ + 1) + 1)) : ℤ)
          else 0
        else
          ∑ t₀ ∈ Finset.range n₃',
            if (3 * unitThreePowOfFin b₂ + 1) % m₁ * powModNat ((m₁ + 1) / 2) (K + t₀) m₁ % m₁ =
                unitThreePowOfFin (j.val % n₃') then (2 ^ (n₃' - 1 - t₀) : ℤ) else 0) := by
      intro a₁ a₂ b₁ b₂ ha hb; rw [ha, hb]
    exact hnat _ _ _ _ hidx_div.symm hy3_eq.symm
  have hVU : jointVMat K M hM * jointUMat K M = jointBitModKer K M := by
    ext k m'
    unfold jointVMat jointUMat
    simp only [Matrix.mul_apply, Matrix.of_apply]
    let eJ : Fin (2 ^ (K - 1)) × Fin n₃' ≃ Fin (2 ^ (K - 1) * n₃') :=
      jointProdEquiv K (M + 1) (Nat.succ_pos M)
    have hsplit_j : ∀ j : Fin (2 ^ (K - 1) * n₃'),
        (j.val / n₃' = m'.val / n₃ ∧ (j.val % n₃') % n₃ = m'.val % n₃) ↔
          ∃ j₃ : Fin n₃', j = eJ (⟨m'.val / n₃,
            Nat.div_lt_of_lt_mul (lt_of_lt_of_eq m'.isLt (mul_comm _ _))⟩, j₃) ∧
            j₃.val % n₃ = m'.val % n₃ := by
      intro j; constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨j.val % n₃', Nat.mod_lt _ hn'_pos⟩, Fin.ext ?_, h2⟩
        dsimp only [eJ, jointProdEquiv]
        change j.val = (m'.val / n₃) * n₃' + j.val % n₃'
        rw [← h1, mul_comm (j.val / n₃') n₃', Nat.div_add_mod]
      · rintro ⟨j₃, rfl, h2⟩
        have h1 : (eJ (⟨m'.val / n₃, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq m'.isLt (mul_comm _ _))⟩, j₃)).val / n₃' =
            m'.val / n₃ := by
          change ((m'.val / n₃) * n₃' + j₃.val) / n₃' = m'.val / n₃
          rw [mul_comm (m'.val / n₃) n₃', Nat.mul_add_div hn'_pos, Nat.div_eq_of_lt j₃.isLt, add_zero]
        have h3 : (eJ (⟨m'.val / n₃, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq m'.isLt (mul_comm _ _))⟩, j₃)).val % n₃' =
            j₃.val := by
          change ((m'.val / n₃) * n₃' + j₃.val) % n₃' = j₃.val
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j₃.isLt]
        exact ⟨h1, by rw [h3]; exact h2⟩
    let k' : Fin (2 ^ (K - 1) * n₃') := ⟨(k.val / n₃) * n₃' + k.val % n₃, by
      have hk1 : k.val / n₃ < 2 ^ (K - 1) := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm _ _))
      have hk2 : k.val % n₃ < n₃' := lt_of_lt_of_le (Nat.mod_lt _ hn_pos) hn_le
      have hdm : k.val / n₃ + 1 ≤ 2 ^ (K - 1) := hk1
      nlinarith⟩
    let m₂ : Fin (2 ^ (K - 1)) := ⟨m'.val / n₃, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq m'.isLt (mul_comm _ _))⟩
    have hsum_j :
        (∑ j : Fin (2 ^ (K - 1) * n₃'),
          jointBitModKer K (M + 1) k' j *
            (if j.val / n₃' = m'.val / n₃ ∧ (j.val % n₃') % n₃ = m'.val % n₃ then (1 : ℚ) else 0)) =
        ∑ j₃ : Fin n₃', if j₃.val % n₃ = m'.val % n₃ then
          jointBitModKer K (M + 1) k' (eJ (m₂, j₃)) else 0 := by
      rw [← Fintype.sum_equiv eJ _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hterm : ∀ j₂ : Fin (2 ^ (K - 1)), ∀ j₃ : Fin n₃',
          jointBitModKer K (M + 1) k' (eJ (j₂, j₃)) *
            (if (eJ (j₂, j₃)).val / n₃' = m'.val / n₃ ∧ ((eJ (j₂, j₃)).val % n₃') % n₃ = m'.val % n₃ then
              (1 : ℚ) else 0) =
          if j₂ = m₂ then (if j₃.val % n₃ = m'.val % n₃ then
            jointBitModKer K (M + 1) k' (eJ (m₂, j₃)) else 0) else 0 := by
        intro j₂ j₃
        have hd : (eJ (j₂, j₃)).val / n₃' = j₂.val := by
          change (j₂.val * n₃' + j₃.val) / n₃' = j₂.val
          rw [mul_comm j₂.val n₃', Nat.mul_add_div hn'_pos, Nat.div_eq_of_lt j₃.isLt, add_zero]
        have hm : (eJ (j₂, j₃)).val % n₃' = j₃.val := by
          change (j₂.val * n₃' + j₃.val) % n₃' = j₃.val
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j₃.isLt]
        rw [hd, hm]
        by_cases h2 : j₂ = m₂ <;> by_cases h3 : j₃.val % n₃ = m'.val % n₃
        · subst h2; simp [m₂, h3]
        · simp [h3, h2]
        · have hne : j₂.val ≠ m'.val / n₃ := fun hh => h2 (Fin.ext hh)
          simp [hne, h2]
        · have hne : j₂.val ≠ m'.val / n₃ := fun hh => h2 (Fin.ext hh)
          simp [hne, h2]
      rw [Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₃ _ => hterm j₂ j₃]
      simp [Finset.sum_ite_eq']
    rw [hsum_j]
    have hk'_div : k'.val / n₃' = k.val / n₃ := by
      have hk2 : k.val % n₃ < n₃' := lt_of_lt_of_le (Nat.mod_lt _ hn_pos) hn_le
      change ((k.val / n₃) * n₃' + k.val % n₃) / n₃' = k.val / n₃
      rw [mul_comm (k.val / n₃) n₃', Nat.mul_add_div hn'_pos, Nat.div_eq_of_lt hk2, add_zero]
    have hk'_mod : k'.val % n₃' = k.val % n₃ := by
      have hk2 : k.val % n₃ < n₃' := lt_of_lt_of_le (Nat.mod_lt _ hn_pos) hn_le
      change ((k.val / n₃) * n₃' + k.val % n₃) % n₃' = k.val % n₃
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk2]
    have hm₀_dvd : m₀ ∣ m₁ := ⟨3, by dsimp only [m₀, m₁]; rw [pow_succ']; ring⟩
    have hinv2_mod : ((m₁ + 1) / 2) % m₀ = ((m₀ + 1) / 2) % m₀ := by
      have hm1_odd : m₁ % 2 = 1 := by
        dsimp only [m₁]
        induction (M + 1) with | zero => rfl | succ t ih => rw [pow_succ]; omega
      have hm0_odd : m₀ % 2 = 1 := by
        dsimp only [m₀]
        induction M with | zero => rfl | succ t ih => rw [pow_succ]; omega
      have hcop : Nat.Coprime 2 m₀ := (by decide : Nat.Coprime 2 3).pow_right M
      have hm_eq : 2 * ((m₁ + 1) / 2) ≡ 2 * ((m₀ + 1) / 2) [MOD m₀] := by
        have h1 : 2 * ((m₁ + 1) / 2) = m₁ + 1 := by omega
        have h2 : 2 * ((m₀ + 1) / 2) = m₀ + 1 := by omega
        rw [h1, h2, Nat.ModEq, show m₁ = 3 * m₀ by dsimp only [m₀, m₁]; rw [pow_succ'],
          show 3 * m₀ + 1 = 1 + m₀ * 3 by ring, Nat.add_mul_mod_self_left, add_comm m₀ 1, Nat.add_mod_right]
      exact (Nat.ModEq.cancel_left_of_coprime hcop.symm hm_eq)
    let y₂ := 3 * (2 * (k.val / n₃) + 1) + 1
    let y₃₀ := (3 * unitThreePowOfFin (k.val % n₃) + 1) % m₀
    let y₃₁ := (3 * unitThreePowOfFin (k.val % n₃) + 1) % m₁
    have hy3_mod : y₃₁ % m₀ = y₃₀ := Nat.mod_mod_of_dvd _ hm₀_dvd
    have hstep_mod : ∀ v : ℕ,
        ((y₃₁ * powModNat ((m₁ + 1) / 2) v m₁) % m₁) % m₀ =
          (y₃₀ * powModNat ((m₀ + 1) / 2) v m₀) % m₀ := by
      intro v
      rw [Nat.mod_mod_of_dvd _ hm₀_dvd, powModNat_eq, powModNat_eq, Nat.mul_mod,
        hy3_mod, Nat.mod_mod_of_dvd _ hm₀_dvd, Nat.pow_mod, hinv2_mod, ← Nat.pow_mod, ← Nat.mul_mod]
    have htar_props : ∀ v : ℕ,
        let t := (y₃₁ * powModNat ((m₁ + 1) / 2) v m₁) % m₁
        t < m₁ ∧ t % 3 ≠ 0 := by
      intro v; dsimp only
      refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
      have h3d : 3 ∣ m₁ := dvd_pow_self 3 (Nat.succ_ne_zero M)
      rw [Nat.mod_mod_of_dvd _ h3d, powModNat_eq, Nat.mul_mod, Nat.mod_mod_of_dvd _ h3d, Nat.mod_mod_of_dvd _ h3d]
      have hk1 : (3 * unitThreePowOfFin (k.val % n₃) + 1) % 3 = 1 := by omega
      rw [hk1, one_mul, Nat.mod_mod]
      exact inv2_pow_mod3_ne_zero (Nat.succ_pos M) v
    let v := twoValBounded (K + 4) y₂
    have heJ_idx : ∀ j₃ : Fin n₃',
        (eJ (m₂, j₃)).val / n₃' = m'.val / n₃ ∧ (eJ (m₂, j₃)).val % n₃' = j₃.val := by
      intro j₃; constructor
      · change (m₂.val * n₃' + j₃.val) / n₃' = m'.val / n₃
        rw [mul_comm m₂.val n₃', Nat.mul_add_div hn'_pos, Nat.div_eq_of_lt j₃.isLt, add_zero]
      · change (m₂.val * n₃' + j₃.val) % n₃' = j₃.val
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j₃.isLt]
    have hcongr_j₃ :
        (∑ j₃ : Fin n₃', if j₃.val % n₃ = m'.val % n₃ then
          jointBitModKer K (M + 1) k' (eJ (m₂, j₃)) else 0) =
        (∑ j₃ : Fin n₃', if j₃.val % n₃ = m'.val % n₃ then
          (((if v < K then
              if (2 * (m'.val / n₃) + 1) % 2 ^ (K - v) = (y₂ / 2 ^ v) % 2 ^ (K - v) ∧
                  unitThreePowOfFin j₃.val = (y₃₁ * powModNat ((m₁ + 1) / 2) v m₁) % m₁ then
                ((2 ^ n₃' - 1 : ℤ) * 2 ^ (K - 1 - v) : ℤ) else 0
            else ∑ t₀ ∈ Finset.range n₃',
              if (y₃₁ * powModNat ((m₁ + 1) / 2) (K + t₀) m₁) % m₁ = unitThreePowOfFin j₃.val then
                (2 ^ (n₃' - 1 - t₀) : ℤ) else 0 : ℤ) : ℚ)) else 0) / (jointDenom K (M + 1) : ℚ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j₃ _ => ?_
      have heJ_div : ∀ j₃ : Fin n₃', (eJ (m₂, j₃)).val / (2 * 3 ^ (M + 1 - 1)) = m'.val / n₃ :=
        fun j₃ => (heJ_idx j₃).1
      have heJ_mod : ∀ j₃ : Fin n₃', (eJ (m₂, j₃)).val % (2 * 3 ^ (M + 1 - 1)) = j₃.val :=
        fun j₃ => (heJ_idx j₃).2
      have hk'_div' : k'.val / (2 * 3 ^ (M + 1 - 1)) = k.val / n₃ := hk'_div
      have hk'_mod' : k'.val % (2 * 3 ^ (M + 1 - 1)) = k.val % n₃ := hk'_mod
      unfold jointBitModKer scaledIntMat jointBitModKerNum
      simp only [Matrix.of_apply]
      rw [heJ_div j₃, heJ_mod j₃, hk'_div', hk'_mod']
      split_ifs <;> (try exact (zero_div _).symm) <;> rfl
    rw [hcongr_j₃]
    unfold jointBitModKer scaledIntMat jointBitModKerNum
    simp only [Matrix.of_apply]
    by_cases hvK : v < K
    · simp only [hvK, ↓reduceIte]
      rcases htar_props v with ⟨hlt, hmod3⟩
      rcases unitThreePow_inv (Nat.succ_pos M) hlt hmod3 with ⟨j₃0, hj₃0⟩
      have hiff3 : ∀ j₃ : Fin n₃',
          unitThreePowOfFin j₃.val = (y₃₁ * powModNat ((m₁ + 1) / 2) v m₁) % m₁ ↔ j₃ = j₃0 := by
        intro j₃; rw [← hj₃0]; exact ⟨fun h => Fin.ext (unitThreePow_inj h), fun h => by rw [h]⟩
      have hj30_mod : j₃0.val % n₃ = m'.val % n₃ ↔
          unitThreePowOfFin (m'.val % n₃) = (y₃₀ * powModNat ((m₀ + 1) / 2) v m₀) % m₀ := by
        have hm'lt : unitThreePowOfFin (m'.val % n₃) < m₀ :=
          unitThreePow_lt hM (Nat.mod_lt _ hn_pos)
        have hm1_mod : ((y₃₁ * powModNat ((m₁ + 1) / 2) v m₁) % m₁) % m₀ =
            unitThreePowOfFin (j₃0.val % n₃) := by
          rw [← hj₃0]; exact unitThreePow_mod_eq hM j₃0
        rw [hstep_mod v] at hm1_mod
        rw [hm1_mod]
        exact ⟨fun h => by rw [h], fun h => unitThreePow_inj h.symm⟩
      have hsum_j3 :
          (∑ j₃ : Fin n₃', if j₃.val % n₃ = m'.val % n₃ then
            (if (2 * (m'.val / n₃) + 1) % 2 ^ (K - v) = (y₂ / 2 ^ v) % 2 ^ (K - v) ∧
                unitThreePowOfFin j₃.val = (y₃₁ * powModNat ((m₁ + 1) / 2) v m₁) % m₁ then
              (((2 ^ n₃' - 1 : ℤ) * 2 ^ (K - 1 - v) : ℤ) : ℚ) else 0) else 0) =
          if (2 * (m'.val / n₃) + 1) % 2 ^ (K - v) = (y₂ / 2 ^ v) % 2 ^ (K - v) ∧
              unitThreePowOfFin (m'.val % n₃) = (y₃₀ * powModNat ((m₀ + 1) / 2) v m₀) % m₀ then
            (((2 ^ n₃' - 1 : ℤ) * 2 ^ (K - 1 - v) : ℤ) : ℚ) else 0 := by
        have hterm : ∀ j₃ : Fin n₃',
            (if j₃.val % n₃ = m'.val % n₃ then
              (if (2 * (m'.val / n₃) + 1) % 2 ^ (K - v) = (y₂ / 2 ^ v) % 2 ^ (K - v) ∧
                  unitThreePowOfFin j₃.val = (y₃₁ * powModNat ((m₁ + 1) / 2) v m₁) % m₁ then
                (((2 ^ n₃' - 1 : ℤ) * 2 ^ (K - 1 - v) : ℤ) : ℚ) else 0) else 0) =
            if j₃ = j₃0 then
              (if (2 * (m'.val / n₃) + 1) % 2 ^ (K - v) = (y₂ / 2 ^ v) % 2 ^ (K - v) ∧
                  j₃0.val % n₃ = m'.val % n₃ then
                (((2 ^ n₃' - 1 : ℤ) * 2 ^ (K - 1 - v) : ℤ) : ℚ) else 0) else 0 := by
          intro j₃
          rw [if_congr Iff.rfl (if_congr (and_congr_right fun _ => hiff3 j₃) rfl rfl) rfl]
          by_cases heq : j₃ = j₃0
          · subst heq; by_cases hm : j₃.val % n₃ = m'.val % n₃ <;> simp [hm]
          · simp [heq]
        rw [Finset.sum_congr rfl fun j₃ _ => hterm j₃, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, hj30_mod]
      have hterm_cast :
          (∑ j₃ : Fin n₃', if j₃.val % n₃ = m'.val % n₃ then
            ((if (2 * (m'.val / n₃) + 1) % 2 ^ (K - v) = (y₂ / 2 ^ v) % 2 ^ (K - v) ∧
                unitThreePowOfFin j₃.val = (y₃₁ * powModNat ((m₁ + 1) / 2) v m₁) % m₁ then
              ((2 ^ n₃' - 1 : ℤ) * 2 ^ (K - 1 - v) : ℤ) else 0 : ℤ) : ℚ) else 0) =
          (∑ j₃ : Fin n₃', if j₃.val % n₃ = m'.val % n₃ then
            (if (2 * (m'.val / n₃) + 1) % 2 ^ (K - v) = (y₂ / 2 ^ v) % 2 ^ (K - v) ∧
                unitThreePowOfFin j₃.val = (y₃₁ * powModNat ((m₁ + 1) / 2) v m₁) % m₁ then
              (((2 ^ n₃' - 1 : ℤ) * 2 ^ (K - 1 - v) : ℤ) : ℚ) else 0) else 0) := by
        refine Finset.sum_congr rfl fun j₃ _ => ?_; split_ifs <;> simp
      change _ / (jointDenom K (M + 1) : ℚ) = _
      rw [hterm_cast, hsum_j3]
      unfold jointDenom
      split_ifs with hcond
      · push_cast
        have hd1 : ((2 : ℚ) ^ n₃' - 1) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast (Nat.one_lt_pow hn'_pos.ne' (by decide)).ne')
        have hd0 : ((2 : ℚ) ^ n₃ - 1) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast (Nat.one_lt_pow hn_pos.ne' (by decide)).ne')
        have h2k : (2 : ℚ) ^ (K - 1) ≠ 0 := by positivity
        change ((2 : ℚ) ^ n₃' - 1) * (2 : ℚ) ^ (K - 1 - v) /
            (((2 : ℚ) ^ n₃' - 1) * (2 : ℚ) ^ (K - 1)) =
          ((2 : ℚ) ^ n₃ - 1) * (2 : ℚ) ^ (K - 1 - v) /
            (((2 : ℚ) ^ n₃ - 1) * (2 : ℚ) ^ (K - 1))
        field_simp [hd1, hd0, h2k]
      · simp
    · simp only [hvK, ↓reduceIte, Int.cast_sum]
      have hcongr_sum :
          (∑ j₃ : Fin n₃', if j₃.val % n₃ = m'.val % n₃ then
            (∑ t₀ ∈ Finset.range n₃',
              ((if (y₃₁ * powModNat ((m₁ + 1) / 2) (K + t₀) m₁) % m₁ = unitThreePowOfFin j₃.val then
                (2 ^ (n₃' - 1 - t₀) : ℤ) else 0 : ℤ) : ℚ)) else 0) =
          ∑ t₀ ∈ Finset.range n₃',
            ∑ j₃ : Fin n₃', if j₃.val % n₃ = m'.val % n₃ then
              (if (y₃₁ * powModNat ((m₁ + 1) / 2) (K + t₀) m₁) % m₁ = unitThreePowOfFin j₃.val then
                ((2 ^ (n₃' - 1 - t₀) : ℤ) : ℚ) else 0) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t₀ _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j₃ _ => ?_
        split_ifs <;> simp
      rw [hcongr_sum]
      have hsplit_t0 : ∀ t₀ ∈ Finset.range n₃',
          (∑ j₃ : Fin n₃', if j₃.val % n₃ = m'.val % n₃ then
            (if (y₃₁ * powModNat ((m₁ + 1) / 2) (K + t₀) m₁) % m₁ = unitThreePowOfFin j₃.val then
              ((2 ^ (n₃' - 1 - t₀) : ℤ) : ℚ) else 0) else 0) =
          if (y₃₀ * powModNat ((m₀ + 1) / 2) (K + t₀) m₀) % m₀ = unitThreePowOfFin (m'.val % n₃) then
            ((2 ^ (n₃' - 1 - t₀) : ℤ) : ℚ) else 0 := by
        intro t₀ _
        rcases htar_props (K + t₀) with ⟨hlt, hmod3⟩
        rcases unitThreePow_inv (Nat.succ_pos M) hlt hmod3 with ⟨j₃0, hj₃0⟩
        have hiff : ∀ j₃ : Fin n₃',
            (y₃₁ * powModNat ((m₁ + 1) / 2) (K + t₀) m₁) % m₁ = unitThreePowOfFin j₃.val ↔ j₃ = j₃0 := by
          intro j₃; rw [← hj₃0]; exact ⟨fun h => Fin.ext (unitThreePow_inj h.symm), fun h => by rw [h]⟩
        have hj30_mod : j₃0.val % n₃ = m'.val % n₃ ↔
            (y₃₀ * powModNat ((m₀ + 1) / 2) (K + t₀) m₀) % m₀ = unitThreePowOfFin (m'.val % n₃) := by
          have hm1_mod : ((y₃₁ * powModNat ((m₁ + 1) / 2) (K + t₀) m₁) % m₁) % m₀ =
              unitThreePowOfFin (j₃0.val % n₃) := by
            rw [← hj₃0]; exact unitThreePow_mod_eq hM j₃0
          rw [hstep_mod (K + t₀)] at hm1_mod
          have hm'lt : unitThreePowOfFin (m'.val % n₃) < m₀ :=
            unitThreePow_lt hM (Nat.mod_lt _ hn_pos)
          rw [hm1_mod]
          exact ⟨fun h => by rw [h], fun h => unitThreePow_inj h⟩
        have hterm : ∀ j₃ : Fin n₃',
            (if j₃.val % n₃ = m'.val % n₃ then
              (if (y₃₁ * powModNat ((m₁ + 1) / 2) (K + t₀) m₁) % m₁ = unitThreePowOfFin j₃.val then
                ((2 ^ (n₃' - 1 - t₀) : ℤ) : ℚ) else 0) else 0) =
            if j₃ = j₃0 then
              (if j₃0.val % n₃ = m'.val % n₃ then ((2 ^ (n₃' - 1 - t₀) : ℤ) : ℚ) else 0) else 0 := by
          intro j₃; rw [if_congr (hiff j₃) rfl rfl]
          by_cases heq : j₃ = j₃0
          · subst heq; by_cases hm : j₃.val % n₃ = m'.val % n₃ <;> simp [hm]
          · simp [heq]
        rw [Finset.sum_congr rfl fun j₃ _ => hterm j₃, Finset.sum_ite_eq']
        simp [hj30_mod]
      rw [Finset.sum_congr rfl hsplit_t0]
      -- Now fold range n₃' = range (3 * n₃) via (Fin 3 × Fin n₃)
      have hfold :
          (∑ t₀ ∈ Finset.range n₃',
            if (y₃₀ * powModNat ((m₀ + 1) / 2) (K + t₀) m₀) % m₀ = unitThreePowOfFin (m'.val % n₃) then
              ((2 ^ (n₃' - 1 - t₀) : ℤ) : ℚ) else 0) =
          (1 + (2 : ℚ) ^ n₃ + (2 : ℚ) ^ (2 * n₃)) *
            ∑ t₁ ∈ Finset.range n₃,
              if (y₃₀ * powModNat ((m₀ + 1) / 2) (K + t₁) m₀) % m₀ = unitThreePowOfFin (m'.val % n₃) then
                ((2 ^ (n₃ - 1 - t₁) : ℤ) : ℚ) else 0 := by
        let e : Fin 3 × Fin n₃ ≃ Fin n₃' :=
          { toFun := fun p => ⟨p.1.val * n₃ + p.2.val, by
              have h1 : p.1.val + 1 ≤ 3 := p.1.isLt
              have h2 : p.2.val < n₃ := p.2.isLt
              rw [hnsp]; nlinarith⟩
            invFun := fun t =>
              ⟨⟨t.val / n₃, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.isLt (by rw [hnsp, mul_comm]))⟩,
               ⟨t.val % n₃, Nat.mod_lt _ hn_pos⟩⟩
            left_inv := fun p => Prod.ext
              (Fin.ext (by
                dsimp only
                rw [mul_comm p.1.val n₃, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt p.2.isLt, add_zero]))
              (Fin.ext (by
                dsimp only
                rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]))
            right_inv := fun t => Fin.ext (by dsimp only; rw [mul_comm (t.val / n₃) n₃, Nat.div_add_mod]) }
        rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
          ← Fintype.sum_equiv e (fun p : Fin 3 × Fin n₃ =>
            if (y₃₀ * powModNat ((m₀ + 1) / 2) (K + (p.1.val * n₃ + p.2.val)) m₀) % m₀ =
                unitThreePowOfFin (m'.val % n₃) then
              ((2 ^ (n₃' - 1 - (p.1.val * n₃ + p.2.val)) : ℤ) : ℚ) else 0)
            _ (fun _ => rfl), Fintype.sum_prod_type]
        have hper_t : ∀ (t₁ : ℕ) (q : Fin 3),
            powModNat ((m₀ + 1) / 2) (K + (q.val * n₃ + t₁)) m₀ =
              powModNat ((m₀ + 1) / 2) (K + t₁) m₀ := by
          intro t₁ q
          rw [powModNat_eq, powModNat_eq, show K + (q.val * n₃ + t₁) = (K + t₁) + n₃ * q.val by ring,
            pow_add, pow_mul, Nat.mul_mod (((m₀ + 1) / 2) ^ (K + t₁)),
            Nat.pow_mod (((m₀ + 1) / 2) ^ n₃), inv2_pow_mod_three_pow hM, ← Nat.pow_mod, one_pow]
          have hm01 : 1 < m₀ := by dsimp only [m₀]; exact Nat.one_lt_pow (by omega) (by decide)
          rw [Nat.mod_eq_of_lt hm01, mul_one, Nat.mod_mod]
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [Fin.sum_univ_three]
        simp_rw [hper_t t₁.val]
        have e0 : n₃' - 1 - (0 * n₃ + t₁.val) = (n₃ - 1 - t₁.val) + 2 * n₃ := by
          have := t₁.isLt; rw [hnsp]; omega
        have e1 : n₃' - 1 - (1 * n₃ + t₁.val) = (n₃ - 1 - t₁.val) + n₃ := by
          have := t₁.isLt; rw [hnsp]; omega
        have e2 : n₃' - 1 - (2 * n₃ + t₁.val) = n₃ - 1 - t₁.val := by
          have := t₁.isLt; rw [hnsp]; omega
        simp only [Fin.coe_ofNat_eq_mod, show (2 : ℕ) % 3 = 2 by rfl]
        rw [e0, e1, e2]
        split_ifs <;> push_cast
        · rw [pow_add, pow_add]; ring
        · ring
      have hvK' : ¬ twoValBounded (K + 4) (3 * (2 * (k.val / (2 * 3 ^ (M - 1))) + 1) + 1) < K := hvK
      simp only [hvK', ↓reduceIte, Int.cast_sum]
      have hcast_r :
          (∑ t₀ ∈ Finset.range n₃,
            ((if (y₃₀ * powModNat ((m₀ + 1) / 2) (K + t₀) m₀) % m₀ = unitThreePowOfFin (m'.val % n₃) then
              (2 ^ (n₃ - 1 - t₀) : ℤ) else 0 : ℤ) : ℚ)) =
          ∑ t₀ ∈ Finset.range n₃,
            if (y₃₀ * powModNat ((m₀ + 1) / 2) (K + t₀) m₀) % m₀ = unitThreePowOfFin (m'.val % n₃) then
              ((2 ^ (n₃ - 1 - t₀) : ℤ) : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun t₀ _ => ?_; split_ifs <;> simp
      change (∑ x ∈ Finset.range n₃',
          if (y₃₀ * powModNat ((m₀ + 1) / 2) (K + x) m₀) % m₀ = unitThreePowOfFin (m'.val % n₃) then
            ((2 ^ (n₃' - 1 - x) : ℤ) : ℚ) else 0) / (jointDenom K (M + 1) : ℚ) =
        (∑ t₀ ∈ Finset.range n₃,
          ((if (y₃₀ * powModNat ((m₀ + 1) / 2) (K + t₀) m₀) % m₀ = unitThreePowOfFin (m'.val % n₃) then
            (2 ^ (n₃ - 1 - t₀) : ℤ) else 0 : ℤ) : ℚ)) / (jointDenom K M : ℚ)
      rw [hfold, hcast_r]
      unfold jointDenom
      have hden3 : (((2 ^ n₃' - 1 : ℤ) * 2 ^ (K - 1) : ℤ) : ℚ) =
          (1 + (2 : ℚ) ^ n₃ + (2 : ℚ) ^ (2 * n₃)) * (((2 ^ n₃ - 1 : ℤ) * 2 ^ (K - 1) : ℤ) : ℚ) := by
        push_cast
        have h3pow : (2 : ℚ) ^ n₃' = (2 : ℚ) ^ n₃ * (2 : ℚ) ^ (2 * n₃) := by
          rw [hnsp, show 3 * n₃ = n₃ + 2 * n₃ by ring, pow_add]
        rw [h3pow]
        ring
      have hne : (1 + (2 : ℚ) ^ n₃ + (2 : ℚ) ^ (2 * n₃)) ≠ 0 := by positivity
      have hden0_ne : (((2 ^ n₃ - 1 : ℤ) * 2 ^ (K - 1) : ℤ) : ℚ) ≠ 0 := by
        exact Int.cast_ne_zero.mpr (by simpa [jointDenom] using (jointDenom_pos (K := K) hM).ne')
      change _ / (((2 ^ n₃' - 1 : ℤ) * 2 ^ (K - 1) : ℤ) : ℚ) =
        _ / (((2 ^ n₃ - 1 : ℤ) * 2 ^ (K - 1) : ℤ) : ℚ)
      rw [hden3]
      field_simp [hne, hden0_ne]
  exact ⟨hUV, hVU⟩

/-- Explicit stationary probability vector `π_M` on `(ℤ / 3^M ℤ)^×` for `krasikovFwdMat M`. -/
def krasikovPi (M : ℕ) : Fin (2 * 3 ^ (M - 1)) → ℚ :=
  fun j => (krasikovFwdMat M ^ M) ⟨0, by positivity⟩ j

theorem krasikovPi_spec {M : ℕ} (hM : 1 ≤ M) :
    (∀ j, 0 ≤ krasikovPi M j) ∧
    (∑ j, krasikovPi M j = 1) ∧
    ((krasikovFwdMat M) ^ M = outerOne (krasikovPi M)) ∧
    (Matrix.vecMul (krasikovPi M) (krasikovFwdMat M) = krasikovPi M) := by
  rcases krasikovFwdMat_collapse_all_M.1 M hM with ⟨π, _, _, hnn, hsum, hpow, _, hvec⟩
  have hpi_eq : krasikovPi M = π := by
    ext j
    have h0 := congrArg (fun X => X ⟨0, by positivity⟩ j) hpow
    simpa only [krasikovPi, outerOne, Matrix.of_apply] using h0
  rw [hpi_eq]
  exact ⟨hnn, hsum, hpow, hvec⟩

/-- Explicit product stationary probability distribution `unif_{2^{K-1}} ⊗ π_M` on
`(ℤ / 2^K ℤ)^× × (ℤ / 3^M ℤ)^×`. -/
def jointPiVec (K M : ℕ) : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))) → ℚ :=
  fun j => (1 / (2 ^ (K - 1) : ℚ)) *
    krasikovPi M ⟨j.val % (2 * 3 ^ (M - 1)), Nat.mod_lt _ (by positivity)⟩

theorem jointPiVec_spec {K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) :
    (∀ j, 0 ≤ jointPiVec K M j) ∧
    (∑ j, jointPiVec K M j = 1) ∧
    (Matrix.vecMul (jointPiVec K M) (jointBitModKer K M) = jointPiVec K M) := by
  let n₃ := 2 * 3 ^ (M - 1)
  let m₃ := 3 ^ M
  let inv2 := (m₃ + 1) / 2
  have hn_pos : 0 < n₃ := by positivity
  have hpi := krasikovPi_spec hM
  have hnn : ∀ j, 0 ≤ jointPiVec K M j := fun j =>
    mul_nonneg (by positivity) (hpi.1 _)
  have hsum : ∑ j, jointPiVec K M j = 1 := by
    rw [← Fintype.sum_equiv (jointProdEquiv K M hM) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have ht : ∀ (j₂ : Fin (2 ^ (K - 1))) (j₃ : Fin n₃),
        jointPiVec K M ((jointProdEquiv K M hM) (j₂, j₃)) =
          (1 / (2 ^ (K - 1) : ℚ)) * krasikovPi M j₃ := by
      intro j₂ j₃
      unfold jointPiVec
      congr 2; apply Fin.ext
      change (j₂.val * n₃ + j₃.val) % n₃ = j₃.val
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j₃.isLt]
    rw [Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₃ _ => ht j₂ j₃]
    have hpi_sum : ∑ j₃ : Fin n₃, krasikovPi M j₃ = 1 := hpi.2.1
    have hrow2 : ∀ j₂ : Fin (2 ^ (K - 1)),
        (∑ j₃ : Fin n₃, (1 / (2 ^ (K - 1) : ℚ)) * krasikovPi M j₃) = 1 / (2 ^ (K - 1) : ℚ) := fun j₂ => by
      rw [← Finset.mul_sum, hpi_sum, mul_one]
    rw [Finset.sum_congr rfl fun j₂ _ => hrow2 j₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have h2 : (2 : ℚ) ^ (K - 1) ≠ 0 := by positivity
    push_cast
    field_simp [h2]
  have hcol : ∀ (i₃ : Fin n₃) (j : Fin (2 ^ (K - 1) * n₃)),
      (∑ i₂ : Fin (2 ^ (K - 1)), jointBitModKer K M ((jointProdEquiv K M hM) (i₂, i₃)) j) =
        krasikovFwdMat M i₃ ⟨j.val % n₃, Nat.mod_lt _ hn_pos⟩ := by
    intro i₃ j
    let s₂ := 2 * (j.val / n₃) + 1
    let s₃ := unitThreePowOfFin (j.val % n₃)
    let y₃ := (3 * unitThreePowOfFin i₃.val + 1) % m₃
    let finv : Fin (2 ^ (K - 1)) → Fin (2 ^ (K - 1)) := fun i₂ =>
      ⟨((3 * (2 * i₂.val + 1) + 1) % 2 ^ K) / 2, by
        have h2K : 2 ^ K = 2 * 2 ^ (K - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ']
        have hlt : (3 * (2 * i₂.val + 1) + 1) % 2 ^ K < 2 * 2 ^ (K - 1) := by
          rw [← h2K]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
        exact Nat.div_lt_of_lt_mul hlt⟩
    have hinj : Function.Injective finv := by
      have hinj_le : ∀ a b : Fin (2 ^ (K - 1)), a.val ≤ b.val → finv a = finv b → a = b := by
        intro a b hle hab
        have hdiv : ((3 * (2 * a.val + 1) + 1) % 2 ^ K) / 2 = ((3 * (2 * b.val + 1) + 1) % 2 ^ K) / 2 :=
          congrArg Fin.val hab
        have hev : ∀ u : ℕ, ((3 * (2 * u + 1) + 1) % 2 ^ K) % 2 = 0 := fun u => by
          have hd2 : 2 ∣ 2 ^ K := ⟨2 ^ (K - 1), by conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ']⟩
          rw [Nat.mod_mod_of_dvd _ hd2]; omega
        have hmod : (3 * (2 * a.val + 1) + 1) % 2 ^ K = (3 * (2 * b.val + 1) + 1) % 2 ^ K := by
          have h1 := Nat.div_add_mod ((3 * (2 * a.val + 1) + 1) % 2 ^ K) 2
          have h2 := Nat.div_add_mod ((3 * (2 * b.val + 1) + 1) % 2 ^ K) 2
          rw [hev a.val, add_zero] at h1; rw [hev b.val, add_zero] at h2
          omega
        have hdiff : (3 * (2 * b.val + 1) + 1) - (3 * (2 * a.val + 1) + 1) = 2 * (3 * (b.val - a.val)) := by
          omega
        have hdvd : 2 ^ K ∣ 2 * (3 * (b.val - a.val)) := by
          rw [← hdiff]
          exact (Nat.modEq_iff_dvd' (by omega)).mp hmod
        have h2K : 2 ^ K = 2 * 2 ^ (K - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ']
        rw [h2K] at hdvd
        have hdvd1 : 2 ^ (K - 1) ∣ 3 * (b.val - a.val) :=
          (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
        have hcop : Nat.Coprime (2 ^ (K - 1)) 3 := (by decide : Nat.Coprime 2 3).pow_left (K - 1)
        have hdvd2 : 2 ^ (K - 1) ∣ b.val - a.val := hcop.dvd_of_dvd_mul_left hdvd1
        have hlt_sub : b.val - a.val < 2 ^ (K - 1) := by omega
        have hzero : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 hlt_sub
        exact Fin.ext (by omega)
      intro a b hab
      rcases le_total a.val b.val with hle | hle
      · exact hinj_le a b hle hab
      · exact (hinj_le b a hle hab.symm).symm
    have hbij : Function.Bijective finv := (Fintype.bijective_iff_injective_and_card finv).mpr ⟨hinj, rfl⟩
    let ef := Equiv.ofBijective finv hbij
    rw [← Fintype.sum_equiv ef.symm (fun e => jointBitModKer K M ((jointProdEquiv K M hM) (ef.symm e, i₃)) j)
      (fun i₂ => jointBitModKer K M ((jointProdEquiv K M hM) (i₂, i₃)) j) (fun _ => rfl)]
    have hf_val : ∀ i₂ : Fin (2 ^ (K - 1)),
        2 * (finv i₂).val = (3 * (2 * i₂.val + 1) + 1) % 2 ^ K := fun i₂ => by
      have hd2 : 2 ∣ 2 ^ K := ⟨2 ^ (K - 1), by conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ']⟩
      have hev : ((3 * (2 * i₂.val + 1) + 1) % 2 ^ K) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ hd2]; omega
      have hdm := Nat.div_add_mod ((3 * (2 * i₂.val + 1) + 1) % 2 ^ K) 2
      rw [hev, add_zero] at hdm
      exact hdm
    have hsplit_idx : ∀ (i₂ : Fin (2 ^ (K - 1))),
        ((jointProdEquiv K M hM) (i₂, i₃)).val / n₃ = i₂.val ∧
          ((jointProdEquiv K M hM) (i₂, i₃)).val % n₃ = i₃.val := by
      intro i₂; constructor
      · change (i₂.val * n₃ + i₃.val) / n₃ = i₂.val
        rw [mul_comm i₂.val n₃, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt i₃.isLt, add_zero]
      · change (i₂.val * n₃ + i₃.val) % n₃ = i₃.val
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i₃.isLt]
    let ev_fn : ℕ → ℕ := fun v => 2 ^ (v - 1) * (s₂ % 2 ^ (K - v))
    have hev_prop : ∀ v ∈ Finset.Ico 1 K,
        0 < ev_fn v ∧ ev_fn v < 2 ^ (K - 1) ∧ twoVal (2 * ev_fn v) = v ∧
          (2 * ev_fn v) / 2 ^ v = s₂ % 2 ^ (K - v) := by
      intro v hv
      have hv1 : 1 ≤ v := (Finset.mem_Ico.mp hv).1
      have hvK : v < K := (Finset.mem_Ico.mp hv).2
      have hm_lt : s₂ % 2 ^ (K - v) < 2 ^ (K - v) := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hpow_mul : 2 ^ (v - 1) * 2 ^ (K - v) = 2 ^ (K - 1) := by
        rw [← pow_add, show v - 1 + (K - v) = K - 1 by omega]
      have hlt : ev_fn v < 2 ^ (K - 1) := by
        dsimp only [ev_fn]
        calc 2 ^ (v - 1) * (s₂ % 2 ^ (K - v))
            < 2 ^ (v - 1) * 2 ^ (K - v) := Nat.mul_lt_mul_of_pos_left hm_lt (Nat.two_pow_pos _)
          _ = 2 ^ (K - 1) := hpow_mul
      have h2eq : 2 * ev_fn v = 2 ^ v * (s₂ % 2 ^ (K - v)) := by
        dsimp only [ev_fn]
        calc 2 * (2 ^ (v - 1) * (s₂ % 2 ^ (K - v)))
            = (2 * 2 ^ (v - 1)) * (s₂ % 2 ^ (K - v)) := by ring
          _ = 2 ^ v * (s₂ % 2 ^ (K - v)) := by
              rw [show 2 * 2 ^ (v - 1) = 2 ^ v by conv_rhs => rw [← Nat.sub_add_cancel hv1, pow_succ']]
      have hodd : (s₂ % 2 ^ (K - v)) % 2 = 1 := by
        have hd2 : 2 ∣ 2 ^ (K - v) := ⟨2 ^ (K - v - 1), by
          conv_lhs => rw [show K - v = (K - v - 1) + 1 by omega, pow_succ']⟩
        rw [Nat.mod_mod_of_dvd _ hd2]; omega
      have hpos_m : 0 < s₂ % 2 ^ (K - v) := by omega
      have hpos_ev : 0 < ev_fn v := Nat.mul_pos (Nat.two_pow_pos _) hpos_m
      have htv : twoVal (2 * ev_fn v) = v := by
        rw [h2eq]
        have h2e_pos : 0 < 2 ^ v * (s₂ % 2 ^ (K - v)) := by positivity
        have hle1 : v ≤ twoVal (2 ^ v * (s₂ % 2 ^ (K - v))) :=
          (pow2_dvd_iff_twoVal h2e_pos).mp ⟨_, rfl⟩
        have hlt1 : twoVal (2 ^ v * (s₂ % 2 ^ (K - v))) < v + 1 := by
          by_contra hcon
          have hdvd := (pow2_dvd_iff_twoVal h2e_pos).mpr (show v + 1 ≤ twoVal (2 ^ v * (s₂ % 2 ^ (K - v))) by omega)
          have h2m : 2 ^ v * 2 ∣ 2 ^ v * (s₂ % 2 ^ (K - v)) := by
            rwa [← pow_succ]
          have hd2 := (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos v)).mp h2m
          omega
        omega
      refine ⟨hpos_ev, hlt, htv, ?_⟩
      rw [h2eq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos v)]
    have hval_split : ∀ e : Fin (2 ^ (K - 1)),
        jointBitModKer K M ((jointProdEquiv K M hM) (ef.symm e, i₃)) j =
        (if e.val = 0 then
          ((1 / 2 : ℚ) ^ (K - 1)) * (∑ t₀ ∈ Finset.range n₃,
            if (y₃ * powModNat inv2 (K + t₀) m₃) % m₃ = s₃ then ((2 ^ (n₃ - 1 - t₀) : ℕ) : ℚ) else 0) /
            ((2 ^ n₃ - 1 : ℕ) : ℚ)
        else 0) +
        ∑ v ∈ Finset.Ico 1 K,
          if e.val = ev_fn v then
            (if (y₃ * powModNat inv2 v m₃) % m₃ = s₃ then (1 / 2 : ℚ) ^ v else 0)
          else 0 := by
      intro e
      let i₂ := ef.symm e
      let y₂ := 3 * (2 * i₂.val + 1) + 1
      let v₂ := twoValBounded (K + 4) y₂
      have hy₂_pos : 0 < y₂ := by positivity
      have hv₂_eq : v₂ = twoVal y₂ := twoValBounded_three_mul_odd i₂.isLt
      have hy₂_mod : y₂ % 2 ^ K = 2 * e.val := by
        have hfe := hf_val i₂
        have hfinv : finv i₂ = e := Equiv.apply_symm_apply ef e
        rw [hfinv] at hfe
        exact hfe.symm
      have hden_eq : (jointDenom K M : ℚ) = ((2 ^ n₃ - 1 : ℕ) : ℚ) * ((2 : ℚ) ^ (K - 1)) := by
        unfold jointDenom
        have h1 : 1 ≤ 2 ^ n₃ := Nat.one_le_two_pow
        push_cast [Nat.cast_sub h1]; rfl
      have hdenn_ne : ((2 ^ n₃ - 1 : ℕ) : ℚ) ≠ 0 := by
        have : 1 < 2 ^ n₃ := Nat.one_lt_pow hn_pos.ne' (by decide)
        exact Nat.cast_ne_zero.mpr (by omega)
      have h2K1_ne : (2 : ℚ) ^ (K - 1) ≠ 0 := by positivity
      unfold jointBitModKer scaledIntMat jointBitModKerNum
      simp only [Matrix.of_apply]
      rw [(hsplit_idx i₂).1, (hsplit_idx i₂).2]
      change (((if v₂ < K then
          if s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) ∧
              s₃ = (y₃ * powModNat inv2 v₂ m₃) % m₃ then
            ((2 ^ n₃ - 1 : ℤ) * 2 ^ (K - 1 - v₂) : ℤ) else 0
        else
          ∑ t₀ ∈ Finset.range n₃,
            if (y₃ * powModNat inv2 (K + t₀) m₃) % m₃ = s₃ then
              (2 ^ (n₃ - 1 - t₀) : ℤ) else 0 : ℤ) : ℚ) / (jointDenom K M : ℚ)) = _
      by_cases he0 : e.val = 0
      · have hnot_mem : ∀ v ∈ Finset.Ico 1 K, e.val ≠ ev_fn v := by
          intro v hv hEq
          have hpos := (hev_prop v hv).1
          omega
        have hsum_zero : (∑ v ∈ Finset.Ico 1 K,
            if e.val = ev_fn v then
              (if (y₃ * powModNat inv2 v m₃) % m₃ = s₃ then (1 / 2 : ℚ) ^ v else 0)
            else 0) = 0 := Finset.sum_eq_zero fun v hv => by simp [hnot_mem v hv]
        have h2K_dvd : 2 ^ K ∣ y₂ := Nat.dvd_of_mod_eq_zero (by rw [hy₂_mod, he0])
        have hv₂_ge : ¬ v₂ < K := by
          have := (pow2_dvd_iff_twoVal hy₂_pos).mp h2K_dvd
          omega
        rw [hsum_zero, add_zero]
        simp only [he0, ↓reduceIte, hv₂_ge]
        rw [hden_eq, Int.cast_sum]
        have hcast :
            (∑ t₀ ∈ Finset.range n₃,
              ((if (y₃ * powModNat inv2 (K + t₀) m₃) % m₃ = s₃ then (2 ^ (n₃ - 1 - t₀) : ℤ) else 0 : ℤ) : ℚ)) =
            ∑ t₀ ∈ Finset.range n₃,
              if (y₃ * powModNat inv2 (K + t₀) m₃) % m₃ = s₃ then ((2 ^ (n₃ - 1 - t₀) : ℕ) : ℚ) else 0 := by
          refine Finset.sum_congr rfl fun t₀ _ => ?_; split_ifs <;> simp
        rw [hcast, one_div, inv_pow]
        field_simp [hdenn_ne, h2K1_ne]
      · have he_pos : 0 < 2 * e.val := by omega
        have he_lt : 2 * e.val < 2 ^ K := by
          have h2K : 2 ^ K = 2 * 2 ^ (K - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ']
          rw [h2K]; have := e.isLt; omega
        have hdvd_mod : ∀ m : ℕ, m ≤ K → (2 ^ m ∣ y₂ ↔ 2 ^ m ∣ 2 * e.val) := by
          intro m hm
          have hdm := (Nat.div_add_mod y₂ (2 ^ K)).symm
          rw [hy₂_mod] at hdm
          have h2m_dvd_K : 2 ^ m ∣ 2 ^ K := Nat.pow_dvd_pow 2 hm
          constructor
          · intro h; rw [hdm] at h
            exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h2m_dvd_K _)).mp h
          · intro h; rw [hdm]
            exact Nat.dvd_add (dvd_mul_of_dvd_left h2m_dvd_K _) h
        have hnd_K : ¬ (2 ^ K ∣ 2 * e.val) := Nat.not_dvd_of_pos_of_lt he_pos he_lt
        have hv₂_lt : v₂ < K := by
          by_contra hcon
          exact hnd_K ((hdvd_mod K le_rfl).mp ((pow2_dvd_iff_twoVal hy₂_pos).mpr (by omega)))
        have hv₂_eq_e : v₂ = twoVal (2 * e.val) := by
          rw [hv₂_eq]
          have h1 : twoVal y₂ ≤ twoVal (2 * e.val) := by
            have := (hdvd_mod v₂ hv₂_lt.le).mp ((pow2_dvd_iff_twoVal hy₂_pos).mpr hv₂_eq.le)
            rw [← hv₂_eq]; exact (pow2_dvd_iff_twoVal he_pos).mp this
          have h2 : twoVal (2 * e.val) ≤ twoVal y₂ := by
            have hle_K : twoVal (2 * e.val) ≤ K := by
              by_contra hcon
              exact hnd_K ((pow2_dvd_iff_twoVal he_pos).mpr (by omega))
            exact (pow2_dvd_iff_twoVal hy₂_pos).mp ((hdvd_mod _ hle_K).mpr ((pow2_dvd_iff_twoVal he_pos).mpr le_rfl))
          omega
        have hy₂_ev : y₂ % 2 = 0 := by dsimp only [y₂]; omega
        have hv₂_pos : 1 ≤ v₂ := by rw [hv₂_eq, twoVal_even hy₂_pos.ne' hy₂_ev]; omega
        have hv₂_mem : v₂ ∈ Finset.Ico 1 K := Finset.mem_Ico.mpr ⟨hv₂_pos, hv₂_lt⟩
        have hq2_eq : (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) = (2 * e.val) / 2 ^ v₂ := by
          have hdm := (Nat.div_add_mod y₂ (2 ^ K)).symm
          rw [hy₂_mod] at hdm
          have hsp : 2 ^ K = 2 ^ v₂ * 2 ^ (K - v₂) := by
            rw [← pow_add, Nat.add_sub_cancel' hv₂_lt.le]
          have h2v_dvd : 2 ^ v₂ ∣ 2 * e.val := (hdvd_mod v₂ hv₂_lt.le).mp ((pow2_dvd_iff_twoVal hy₂_pos).mpr hv₂_eq.le)
          rcases h2v_dvd with ⟨r, hr⟩
          have hr_lt : r < 2 ^ (K - v₂) := by
            have : 2 ^ v₂ * r < 2 ^ v₂ * 2 ^ (K - v₂) := by rw [← hr, ← hsp]; exact he_lt
            exact Nat.lt_of_mul_lt_mul_left this
          have hdiv_e : (2 * e.val) / 2 ^ v₂ = r := by
            rw [hr, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
          have hdiv_y : y₂ / 2 ^ v₂ = 2 ^ (K - v₂) * (y₂ / 2 ^ K) + r := by
            have h1 : y₂ = 2 ^ v₂ * (2 ^ (K - v₂) * (y₂ / 2 ^ K) + r) := by
              (conv_lhs => rw [hdm]); rw [hsp, hr]; ring
            (conv_lhs => rw [h1])
            rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
          rw [hdiv_y, hdiv_e, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr_lt]
        have hsum_v :
            (∑ v ∈ Finset.Ico 1 K,
              if e.val = ev_fn v then
                (if (y₃ * powModNat inv2 v m₃) % m₃ = s₃ then (1 / 2 : ℚ) ^ v else 0)
              else 0) =
            if e.val = ev_fn v₂ then
              (if (y₃ * powModNat inv2 v₂ m₃) % m₃ = s₃ then (1 / 2 : ℚ) ^ v₂ else 0)
            else 0 := by
          have ht : ∀ v ∈ Finset.Ico 1 K,
              (if e.val = ev_fn v then
                (if (y₃ * powModNat inv2 v m₃) % m₃ = s₃ then (1 / 2 : ℚ) ^ v else 0)
              else 0) =
              if v = v₂ then
                (if e.val = ev_fn v₂ then
                  (if (y₃ * powModNat inv2 v₂ m₃) % m₃ = s₃ then (1 / 2 : ℚ) ^ v₂ else 0)
                else 0)
              else 0 := by
            intro v hv
            by_cases hvv : v = v₂
            · subst hvv; simp
            · have hne_ev : e.val ≠ ev_fn v := by
                intro hEq
                have htv := (hev_prop v hv).2.2.1
                rw [← hEq, ← hv₂_eq_e] at htv
                exact hvv htv.symm
              simp [hvv, hne_ev]
          rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq']
          simp [hv₂_mem]
        have heq_iff : (s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂)) ↔ e.val = ev_fn v₂ := by
          rw [hq2_eq]
          constructor
          · intro h
            have h2v : 2 ^ v₂ ∣ 2 * e.val := (hdvd_mod v₂ hv₂_lt.le).mp ((pow2_dvd_iff_twoVal hy₂_pos).mpr hv₂_eq.le)
            have h2eq : 2 * e.val = 2 ^ v₂ * ((2 * e.val) / 2 ^ v₂) := (Nat.mul_div_cancel' h2v).symm
            rw [← h] at h2eq
            have h2ev : 2 * ev_fn v₂ = 2 ^ v₂ * (s₂ % 2 ^ (K - v₂)) := by
              dsimp only [ev_fn]
              calc 2 * (2 ^ (v₂ - 1) * (s₂ % 2 ^ (K - v₂)))
                  = (2 * 2 ^ (v₂ - 1)) * (s₂ % 2 ^ (K - v₂)) := by ring
                _ = 2 ^ v₂ * (s₂ % 2 ^ (K - v₂)) := by
                    rw [show 2 * 2 ^ (v₂ - 1) = 2 ^ v₂ by conv_rhs => rw [← Nat.sub_add_cancel hv₂_pos, pow_succ']]
            omega
          · intro h
            rw [h, (hev_prop v₂ hv₂_mem).2.2.2]
        simp only [he0, ↓reduceIte, zero_add, hsum_v, hv₂_lt]
        rw [if_congr (and_congr heq_iff eq_comm) rfl rfl]
        by_cases hc1 : e.val = ev_fn v₂ <;> by_cases hc2 : (y₃ * powModNat inv2 v₂ m₃) % m₃ = s₃
        · simp only [hc1, hc2, ↓reduceIte, true_and]
          rw [hden_eq]
          have hpow_k : 2 ^ v₂ * 2 ^ (K - 1 - v₂) = 2 ^ (K - 1) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          have h1 : 1 ≤ 2 ^ n₃ := Nat.one_le_two_pow
          push_cast [Nat.cast_sub h1]
          have h2q : ((2 : ℚ) ^ v₂) * ((2 : ℚ) ^ (K - 1 - v₂)) = ((2 : ℚ) ^ (K - 1)) := by
            exact_mod_cast hpow_k
          have hdenq : ((2 : ℚ) ^ n₃ - 1) ≠ 0 := by simpa [Nat.cast_sub h1] using hdenn_ne
          rw [one_div, inv_pow]
          field_simp [hdenq, h2K1_ne]
          rw [mul_comm, h2q]
        · simp [hc1, hc2]
        · simp [hc1, hc2]
        · simp [hc1, hc2]
    rw [Finset.sum_congr rfl fun e _ => hval_split e, Finset.sum_add_distrib]
    have hsum0 :
        (∑ e : Fin (2 ^ (K - 1)),
          if e.val = 0 then
            ((1 / 2 : ℚ) ^ (K - 1)) * (∑ t₀ ∈ Finset.range n₃,
              if (y₃ * powModNat inv2 (K + t₀) m₃) % m₃ = s₃ then ((2 ^ (n₃ - 1 - t₀) : ℕ) : ℚ) else 0) /
              ((2 ^ n₃ - 1 : ℕ) : ℚ)
          else 0) =
        ((1 / 2 : ℚ) ^ (K - 1)) * (∑ t₀ ∈ Finset.range n₃,
          if (y₃ * powModNat inv2 (K + t₀) m₃) % m₃ = s₃ then ((2 ^ (n₃ - 1 - t₀) : ℕ) : ℚ) else 0) /
          ((2 ^ n₃ - 1 : ℕ) : ℚ) := by
      have ht0 : ∀ e : Fin (2 ^ (K - 1)),
          (if e.val = 0 then
            ((1 / 2 : ℚ) ^ (K - 1)) * (∑ t₀ ∈ Finset.range n₃,
              if (y₃ * powModNat inv2 (K + t₀) m₃) % m₃ = s₃ then ((2 ^ (n₃ - 1 - t₀) : ℕ) : ℚ) else 0) /
              ((2 ^ n₃ - 1 : ℕ) : ℚ)
          else 0) =
          if e = ⟨0, Nat.two_pow_pos _⟩ then
            ((1 / 2 : ℚ) ^ (K - 1)) * (∑ t₀ ∈ Finset.range n₃,
              if (y₃ * powModNat inv2 (K + t₀) m₃) % m₃ = s₃ then ((2 ^ (n₃ - 1 - t₀) : ℕ) : ℚ) else 0) /
              ((2 ^ n₃ - 1 : ℕ) : ℚ)
          else 0 := fun e => if_congr ⟨fun h => Fin.ext h, fun h => by rw [h]⟩ rfl rfl
      rw [Finset.sum_congr rfl fun e _ => ht0 e, Finset.sum_ite_eq']
      simp
    have hsum_v :
        (∑ e : Fin (2 ^ (K - 1)), ∑ v ∈ Finset.Ico 1 K,
          if e.val = ev_fn v then
            (if (y₃ * powModNat inv2 v m₃) % m₃ = s₃ then (1 / 2 : ℚ) ^ v else 0)
          else 0) =
        ∑ v ∈ Finset.Ico 1 K,
          if (y₃ * powModNat inv2 v m₃) % m₃ = s₃ then (1 / 2 : ℚ) ^ v else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      let e₀ : Fin (2 ^ (K - 1)) := ⟨ev_fn v, (hev_prop v hv).2.1⟩
      have ht : ∀ e : Fin (2 ^ (K - 1)),
          (if e.val = ev_fn v then
            (if (y₃ * powModNat inv2 v m₃) % m₃ = s₃ then (1 / 2 : ℚ) ^ v else 0)
          else 0) =
          if e = e₀ then
            (if (y₃ * powModNat inv2 v m₃) % m₃ = s₃ then (1 / 2 : ℚ) ^ v else 0)
          else 0 := fun e => if_congr ⟨fun h => Fin.ext h, fun h => by rw [h]⟩ rfl rfl
      rw [Finset.sum_congr rfl fun e _ => ht e, Finset.sum_ite_eq']
      simp
    rw [hsum0, hsum_v, add_comm]
    let f : ℕ → ℚ := fun t => if (y₃ * powModNat inv2 t m₃) % m₃ = s₃ then 1 else 0
    have hper : ∀ t : ℕ, f (t + n₃) = f t := by
      intro t
      dsimp only [f]
      have hm01 : 1 < m₃ := by dsimp only [m₃]; exact Nat.one_lt_pow (by omega) (by decide)
      rw [powModNat_eq, powModNat_eq, pow_add, Nat.mul_mod (inv2 ^ t),
        inv2_pow_mod_three_pow hM, Nat.mod_eq_of_lt hm01, mul_one, Nat.mod_mod]
    have hform_tail := dyadicTailPeriodicSum f n₃ n₃ hn_pos hn_pos (dvd_refl n₃) hper K hK
    have hlhs :
        (∑ v ∈ Finset.Ico 1 K, (if (y₃ * powModNat inv2 v m₃) % m₃ = s₃ then (1 / 2 : ℚ) ^ v else 0)) +
          ((1 / 2 : ℚ) ^ (K - 1)) * (∑ t₀ ∈ Finset.range n₃,
            if (y₃ * powModNat inv2 (K + t₀) m₃) % m₃ = s₃ then ((2 ^ (n₃ - 1 - t₀) : ℕ) : ℚ) else 0) /
            ((2 ^ n₃ - 1 : ℕ) : ℚ) =
        (∑ v ∈ Finset.Ico 1 K, (1 / 2 : ℚ) ^ v * f v) +
          (1 / 2 : ℚ) ^ (K - 1) * (∑ t₀ ∈ Finset.range n₃, ((2 ^ (n₃ - 1 - t₀) : ℕ) : ℚ) * f (K + t₀)) /
            ((2 ^ n₃ - 1 : ℕ) : ℚ) := by
      congr 1
      · refine Finset.sum_congr rfl fun v _ => ?_; dsimp only [f]; split_ifs <;> ring
      · congr 1; congr 1
        refine Finset.sum_congr rfl fun t₀ _ => ?_; dsimp only [f]; split_ifs <;> ring
    rw [hlhs, hform_tail]
    unfold krasikovFwdMat
    simp only [Matrix.of_apply]
    change (∑ i ∈ Finset.Icc 1 n₃, ((2 ^ (n₃ - i) : ℕ) : ℚ) * f i) / ((2 ^ n₃ - 1 : ℕ) : ℚ) =
      (∑ x ∈ Finset.Icc 1 n₃,
        if (y₃ * powModNat inv2 x m₃) % m₃ = s₃ then ((2 ^ (n₃ - x) : ℕ) : ℚ) else 0) /
        ((2 ^ n₃ - 1 : ℕ) : ℚ)
    congr 1; refine Finset.sum_congr rfl fun v _ => ?_; dsimp only [f]; split_ifs <;> simp
  have hvec : Matrix.vecMul (jointPiVec K M) (jointBitModKer K M) = jointPiVec K M := by
    ext j
    simp only [Matrix.vecMul, dotProduct]
    rw [← Fintype.sum_equiv (jointProdEquiv K M hM) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have ht : ∀ (i₂ : Fin (2 ^ (K - 1))) (i₃ : Fin n₃),
        jointPiVec K M ((jointProdEquiv K M hM) (i₂, i₃)) *
            jointBitModKer K M ((jointProdEquiv K M hM) (i₂, i₃)) j =
          ((1 / (2 ^ (K - 1) : ℚ)) * krasikovPi M i₃) *
            jointBitModKer K M ((jointProdEquiv K M hM) (i₂, i₃)) j := by
      intro i₂ i₃; congr 1; unfold jointPiVec; congr 2; apply Fin.ext
      change (i₂.val * n₃ + i₃.val) % n₃ = i₃.val
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i₃.isLt]
    rw [Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun i₃ _ => ht i₂ i₃]
    rw [Finset.sum_comm]
    have hstep_i3 : ∀ i₃ : Fin n₃,
        (∑ i₂ : Fin (2 ^ (K - 1)),
          ((1 / (2 ^ (K - 1) : ℚ)) * krasikovPi M i₃) *
            jointBitModKer K M ((jointProdEquiv K M hM) (i₂, i₃)) j) =
        ((1 / (2 ^ (K - 1) : ℚ)) * krasikovPi M i₃) *
          krasikovFwdMat M i₃ ⟨j.val % n₃, Nat.mod_lt _ hn_pos⟩ := by
      intro i₃
      rw [← Finset.mul_sum, hcol i₃ j]
    rw [Finset.sum_congr rfl fun i₃ _ => hstep_i3 i₃]
    have hfact :
        (∑ i₃ : Fin n₃, ((1 / (2 ^ (K - 1) : ℚ)) * krasikovPi M i₃) *
          krasikovFwdMat M i₃ ⟨j.val % n₃, Nat.mod_lt _ hn_pos⟩) =
        (1 / (2 ^ (K - 1) : ℚ)) * ∑ i₃ : Fin n₃,
          krasikovPi M i₃ * krasikovFwdMat M i₃ ⟨j.val % n₃, Nat.mod_lt _ hn_pos⟩ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₃ _ => by ring
    rw [hfact]
    have hv := congrFun hpi.2.2.2 ⟨j.val % n₃, Nat.mod_lt _ hn_pos⟩
    simp only [Matrix.vecMul, dotProduct] at hv
    rw [hv]
    rfl
  exact ⟨hnn, hsum, hvec⟩

/-- **Universal ALL-`K ≥ 1, M ≥ 1` Coupled `(2^K · 3^M)` Jordan Collapse Theorem**:
For EVERY `K ≥ 1` and EVERY `M ≥ 1`, let `P := jointBitModKer K M` and `π := jointPiVec K M = unif_{2^{K-1}} ⊗ π_M`:
1. `P` is non-negative and row-stochastic (`∀ i, ∑ j, P i j = 1`),
2. `0 ≤ π j`, `∑ j, π j = 1`, and `π ᵥ* P = π` (`unif ⊗ π_M` is stationary),
3. `P ^ (K + M - 1) = outerOne π` (exact rank-1 coalescence in `K + M - 1` steps), and
4. `(P - outerOne π) ^ (K + M - 1) = 0` (complete Jordan nilpotency at horizon `K + M - 1`). -/
theorem jointBitModKer_collapse_all_KM :
    ∀ K M : ℕ, 1 ≤ K → 1 ≤ M →
      (∀ i j, 0 ≤ jointBitModKer K M i j) ∧
      (∀ i, ∑ j, jointBitModKer K M i j = 1) ∧
      (∀ j, 0 ≤ jointPiVec K M j) ∧
      (∑ j, jointPiVec K M j = 1) ∧
      (Matrix.vecMul (jointPiVec K M) (jointBitModKer K M) = jointPiVec K M) ∧
      ((jointBitModKer K M) ^ (K + M - 1) = outerOne (jointPiVec K M)) ∧
      ((jointBitModKer K M - outerOne (jointPiVec K M)) ^ (K + M - 1) = 0) := by
  have hM1_exist : ∀ K : ℕ, 1 ≤ K → ∃ π : Fin (2 ^ (K - 1) * (2 * 3 ^ 0)) → ℚ,
      (∀ j, 0 ≤ π j) ∧ (∑ j, π j = 1) ∧ (jointBitModKer K 1) ^ K = outerOne π := by
    intro K hK
    induction K with
    | zero => omega
    | succ K' ih =>
        cases K' with
        | zero =>
            refine ⟨![1 / 3, 2 / 3], fun j => by fin_cases j <;> norm_num, ?_, ?_⟩
            · change ∑ j : Fin 2, (![1 / 3, 2 / 3] : Fin 2 → ℚ) j = 1
              rw [Fin.sum_univ_two]; norm_num
            · rw [pow_one]
              have h1num : ∀ i j : Fin (2 ^ (0 + 1 - 1) * (2 * 3 ^ 0)),
                  jointBitModKerNum (0 + 1) 1 i j = if j.val = 0 then 1 else 2 := by decide
              ext i j
              unfold jointBitModKer scaledIntMat
              simp only [Matrix.of_apply, h1num i j, jointDenom, outerOne]
              fin_cases i <;> fin_cases j <;> norm_num
        | succ K'' =>
            have hK' : 1 ≤ K'' + 1 := by omega
            have hK2 : 2 ≤ K'' + 2 := by omega
            rcases ih hK' with ⟨π, hpi_nn, hpi_sum, hpow_prev⟩
            have huv := jointBitModKer_uv_M1 hK2
            have hAnn : ∀ i z, 0 ≤ jointA1Mat (K'' + 2) hK2 i z := fun i z => by
              unfold jointA1Mat; simp only [Matrix.of_apply]
              exact mul_nonneg (by norm_num) (jointBitModKer_nonneg (by omega) le_rfl _ _)
            have hRnn : ∀ z j, 0 ≤ jointR1Mat (K'' + 2) hK2 z j := fun z j => by
              unfold jointR1Mat; simp only [Matrix.of_apply]; split_ifs <;> norm_num
            have hRrow : ∀ z, ∑ j, jointR1Mat (K'' + 2) hK2 z j = 1 := by
              intro z
              unfold jointR1Mat; simp only [Matrix.of_apply]
              let H := 2 ^ (K'' + 2 - 2)
              let BH := H * (2 * 3 ^ 0)
              have h2K : 2 ^ (K'' + 2 - 1) * (2 * 3 ^ 0) = 2 * BH := by
                have : 2 ^ (K'' + 2 - 1) = 2 * H := by
                  dsimp only [H]
                  rw [show K'' + 2 - 1 = (K'' + 2 - 2) + 1 by omega, pow_succ']
                rw [this]; ring
              let j0 : Fin (2 ^ (K'' + 2 - 1) * (2 * 3 ^ 0)) := ⟨z.val, lt_of_lt_of_le z.isLt (by
                exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))⟩
              let j1 : Fin (2 ^ (K'' + 2 - 1) * (2 * 3 ^ 0)) := ⟨z.val + BH, by
                have hz := z.isLt; change z.val < BH at hz; rw [h2K]; omega⟩
              have hjne : j0 ≠ j1 := fun h => by
                have := congrArg Fin.val h; dsimp only [j0, j1] at this
                have hBH : 0 < BH := by positivity
                omega
              have hpair : ∀ j : Fin (2 ^ (K'' + 2 - 1) * (2 * 3 ^ 0)),
                  (j.val % BH = z.val) ↔ (j = j0 ∨ j = j1) := by
                intro j; constructor
                · intro hmod
                  have hq : j.val / BH < 2 :=
                    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (by rw [h2K, mul_comm]))
                  have hdm := Nat.div_add_mod j.val BH
                  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq) with h0 | h1
                  · left; rw [h0, mul_zero, zero_add] at hdm; exact Fin.ext (hdm.symm.trans hmod)
                  · right; rw [h1, mul_one, add_comm] at hdm
                    exact Fin.ext (hdm.symm.trans (congrArg (· + BH) hmod))
                · rintro (rfl | rfl)
                  · exact Nat.mod_eq_of_lt z.isLt
                  · dsimp only [j1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]
              have hsplit : ∀ j : Fin (2 ^ (K'' + 2 - 1) * (2 * 3 ^ 0)),
                  (if j.val % (H * (2 * 3 ^ 0)) = z.val then (1 / 2 : ℚ) else 0) =
                  (if j = j0 then (1 / 2 : ℚ) else 0) + (if j = j1 then (1 / 2 : ℚ) else 0) := by
                intro j
                change (if j.val % BH = z.val then (1 / 2 : ℚ) else 0) = _
                rw [if_congr (hpair j) rfl rfl]
                by_cases h0 : j = j0 <;> by_cases h1 : j = j1
                · exfalso; exact hjne (h0.symm.trans h1)
                · subst h0; simp [hjne]
                · subst h1; simp [hjne.symm]
                · simp [h0, h1]
              rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib]
              simp; norm_num
            have hArow : ∀ i, ∑ z, jointA1Mat (K'' + 2) hK2 i z = 1 := by
              intro i
              have h1 := jointBitModKer_rowSum (K := K'' + 2) (M := 1) (by omega) le_rfl i
              rw [huv.1] at h1
              calc ∑ z, jointA1Mat (K'' + 2) hK2 i z
                  = ∑ z, jointA1Mat (K'' + 2) hK2 i z * ∑ j, jointR1Mat (K'' + 2) hK2 z j := by
                    refine Finset.sum_congr rfl fun z _ => by rw [hRrow z, mul_one]
                _ = ∑ z, ∑ j, jointA1Mat (K'' + 2) hK2 i z * jointR1Mat (K'' + 2) hK2 z j := by
                    refine Finset.sum_congr rfl fun z _ => Finset.mul_sum _ _ _
                _ = ∑ j, ∑ z, jointA1Mat (K'' + 2) hK2 i z * jointR1Mat (K'' + 2) hK2 z j := Finset.sum_comm
                _ = ∑ j, (jointA1Mat (K'' + 2) hK2 * jointR1Mat (K'' + 2) hK2) i j := by
                    refine Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_apply]
                _ = 1 := h1
            have hstep := uv_collapse_step huv.1 huv.2 hAnn hRnn hArow hRrow hpi_nn hpi_sum hpow_prev
            exact ⟨_, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1⟩
  have hKM_exist : ∀ K M : ℕ, 1 ≤ K → 1 ≤ M → ∃ π : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))) → ℚ,
      (∀ j, 0 ≤ π j) ∧ (∑ j, π j = 1) ∧ (jointBitModKer K M) ^ (K + M - 1) = outerOne π := by
    intro K M hK hM
    induction M with
    | zero => omega
    | succ M' ih =>
        cases M' with
        | zero =>
            rw [show K + 1 - 1 = K by omega]
            exact hM1_exist K hK
        | succ M'' =>
            have hM' : 1 ≤ M'' + 1 := by omega
            rcases ih hM' with ⟨π, hpi_nn, hpi_sum, hpow_prev⟩
            have huv := jointBitModKer_uv_M hK hM'
            have hUnn : ∀ i k, 0 ≤ jointUMat K (M'' + 1) i k := fun i k => by
              unfold jointUMat; simp only [Matrix.of_apply]; split_ifs <;> norm_num
            have hVnn : ∀ k j, 0 ≤ jointVMat K (M'' + 1) hM' k j := fun k j => by
              unfold jointVMat; simp only [Matrix.of_apply]; exact jointBitModKer_nonneg hK (by omega) _ _
            have hUrow : ∀ i, ∑ k, jointUMat K (M'' + 1) i k = 1 := by
              intro i
              unfold jointUMat; simp only [Matrix.of_apply]
              let n₃ := 2 * 3 ^ (M'' + 1 - 1)
              let n₃' := 2 * 3 ^ (M'' + 1)
              have hn_pos : 0 < n₃ := by positivity
              let k0 : Fin (2 ^ (K - 1) * n₃) :=
                ⟨(i.val / n₃') * n₃ + (i.val % n₃') % n₃, by
                  have h1 : i.val / n₃' < 2 ^ (K - 1) :=
                    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm _ _))
                  have h2 : (i.val % n₃') % n₃ < n₃ := Nat.mod_lt _ hn_pos
                  nlinarith⟩
              have hiff : ∀ k : Fin (2 ^ (K - 1) * n₃),
                  (i.val / n₃' = k.val / n₃ ∧ (i.val % n₃') % n₃ = k.val % n₃) ↔ k = k0 := by
                intro k; constructor
                · rintro ⟨h1, h2⟩; apply Fin.ext
                  have hdm := (Nat.div_add_mod k.val n₃).symm
                  calc k.val = n₃ * (k.val / n₃) + k.val % n₃ := hdm
                    _ = (k.val / n₃) * n₃ + k.val % n₃ := by ring
                    _ = k0.val := by rw [← h1, ← h2]
                · rintro rfl
                  have hk2 : (i.val % n₃') % n₃ < n₃ := Nat.mod_lt _ hn_pos
                  constructor
                  · change i.val / n₃' = ((i.val / n₃') * n₃ + (i.val % n₃') % n₃) / n₃
                    rw [mul_comm (i.val / n₃') n₃, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hk2, add_zero]
                  · change (i.val % n₃') % n₃ = ((i.val / n₃') * n₃ + (i.val % n₃') % n₃) % n₃
                    rw [mul_comm (i.val / n₃') n₃, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hk2]
              rw [Finset.sum_congr rfl fun k _ => if_congr (hiff k) rfl rfl]
              simp
            have hVrow : ∀ k, ∑ j, jointVMat K (M'' + 1) hM' k j = 1 := by
              intro k
              unfold jointVMat; simp only [Matrix.of_apply]
              exact jointBitModKer_rowSum (K := K) (M := M'' + 2) hK (by omega) _
            have hstep := uv_collapse_step huv.1 huv.2 hUnn hVnn hUrow hVrow hpi_nn hpi_sum hpow_prev
            rw [show K + (M'' + 1) - 1 + 1 = K + (M'' + 2) - 1 by omega] at hstep
            exact ⟨_, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1⟩
  intro K M hK hM
  have hpi := jointPiVec_spec hK hM
  rcases hKM_exist K M hK hM with ⟨π, _, hpi_sum, hpow⟩
  have hpow_vec : ∀ t : ℕ, Matrix.vecMul (jointPiVec K M) ((jointBitModKer K M) ^ t) = jointPiVec K M := by
    intro t
    induction t with
    | zero => simp [Matrix.vecMul_one]
    | succ t ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hpi.2.2]
  have hpi_eq : π = jointPiVec K M := by
    have hv := hpow_vec (K + M - 1)
    rw [hpow] at hv
    ext j
    have hvj := congrFun hv j
    simp only [Matrix.vecMul, dotProduct, outerOne, Matrix.of_apply, ← Finset.sum_mul, hpi.2.1, one_mul] at hvj
    exact hvj
  rw [hpi_eq] at hpow
  have hid := pow_sub_outerOne_of_rowSum (jointBitModKer_rowSum hK hM) (by omega : 1 ≤ K + M - 1) hpow
  exact ⟨jointBitModKer_nonneg hK hM, jointBitModKer_rowSum hK hM,
    hpi.1, hpi.2.1, hpi.2.2, hpow, hid.2.2.2⟩

/-!
## §3. Joint `(2^K · 3^M)` Strict Jordan Nilpotent Index `K + M - 1 > max(K, M)` & `mod (2^K · 3^M · p)` Lift
-/

/-- Left inverse `U_left K M` (`(2^{K-1}·2·3^{M-1}) × (2^{K-1}·2·3^M)`) of `jointUMat K M`. -/
def jointU_left (K M : ℕ) :
    Matrix (Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1)))) (Fin (2 ^ (K - 1) * (2 * 3 ^ M))) ℚ :=
  let n₃ := 2 * 3 ^ (M - 1)
  let n₃' := 2 * 3 ^ M
  Matrix.of fun k i => if (k.val / n₃) * n₃' + k.val % n₃ = i.val then 1 else 0

private theorem jointU_left_mul {K M : ℕ} (hM : 1 ≤ M) :
    jointU_left K M * jointUMat K M = 1 := by
  let n₃ := 2 * 3 ^ (M - 1)
  let n₃' := 2 * 3 ^ M
  have hn_pos : 0 < n₃ := by positivity
  have h3sp : 3 ^ M = 3 * 3 ^ (M - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hM, Nat.pow_succ']
  have hnsp : n₃' = 3 * n₃ := by dsimp only [n₃, n₃']; rw [h3sp]; ring
  have hn_le : n₃ ≤ n₃' := by rw [hnsp]; omega
  ext k₁ k₂
  unfold jointU_left jointUMat
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have hk_lt : (k₁.val / n₃) * n₃' + k₁.val % n₃ < 2 ^ (K - 1) * n₃' := by
    have h1 : k₁.val / n₃ < 2 ^ (K - 1) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k₁.isLt (mul_comm _ _))
    have h2 : k₁.val % n₃ < n₃' := lt_of_lt_of_le (Nat.mod_lt _ hn_pos) hn_le
    nlinarith
  let i0 : Fin (2 ^ (K - 1) * n₃') := ⟨(k₁.val / n₃) * n₃' + k₁.val % n₃, hk_lt⟩
  have hiff : ∀ i : Fin (2 ^ (K - 1) * n₃'), ((k₁.val / n₃) * n₃' + k₁.val % n₃ = i.val) ↔ i = i0 :=
    fun i => ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
  have ht : ∀ i : Fin (2 ^ (K - 1) * n₃'),
      (if (k₁.val / n₃) * n₃' + k₁.val % n₃ = i.val then (1 : ℚ) else 0) *
        (if i.val / n₃' = k₂.val / n₃ ∧ (i.val % n₃') % n₃ = k₂.val % n₃ then 1 else 0) =
      if i = i0 then
        (if i0.val / n₃' = k₂.val / n₃ ∧ (i0.val % n₃') % n₃ = k₂.val % n₃ then 1 else 0)
      else 0 := by
    intro i; rw [if_congr (hiff i) rfl rfl]
    by_cases heq : i = i0
    · subst heq; simp
    · simp [heq]
  rw [Finset.sum_congr rfl fun i _ => ht i]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hn'_pos : 0 < n₃' := by positivity
  have hi_div : i0.val / n₃' = k₁.val / n₃ := by
    have h2 : k₁.val % n₃ < n₃' := lt_of_lt_of_le (Nat.mod_lt _ hn_pos) hn_le
    change ((k₁.val / n₃) * n₃' + k₁.val % n₃) / n₃' = k₁.val / n₃
    rw [mul_comm (k₁.val / n₃) n₃', Nat.mul_add_div hn'_pos, Nat.div_eq_of_lt h2, add_zero]
  have hi_mod : (i0.val % n₃') % n₃ = k₁.val % n₃ := by
    have h2 : k₁.val % n₃ < n₃' := lt_of_lt_of_le (Nat.mod_lt _ hn_pos) hn_le
    change (((k₁.val / n₃) * n₃' + k₁.val % n₃) % n₃') % n₃ = k₁.val % n₃
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2, Nat.mod_mod]
  rw [hi_div, hi_mod]
  have hk_iff : (k₁.val / n₃ = k₂.val / n₃ ∧ k₁.val % n₃ = k₂.val % n₃) ↔ k₁ = k₂ := by
    constructor
    · rintro ⟨h1, h2⟩; apply Fin.ext
      rw [← Nat.div_add_mod k₁.val n₃, ← Nat.div_add_mod k₂.val n₃, h1, h2]
    · rintro rfl; exact ⟨rfl, rfl⟩
  rw [if_congr hk_iff rfl rfl]

private theorem rank_one_of_outerOne {N : ℕ} (hN : 0 < N) (π : Fin N → ℚ)
    (hsum : ∑ j, π j = 1) : (outerOne π).rank = 1 := by
  have hne : ∃ j₀ : Fin N, π j₀ ≠ 0 := by
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
    exact ⟨j₀, hj₀⟩
  rcases hne with ⟨j₀, hj₀⟩
  let U : Matrix (Fin N) (Fin 1) ℚ := Matrix.of fun _ _ => 1
  let U_left : Matrix (Fin 1) (Fin N) ℚ := Matrix.of fun _ i => if i.val = 0 then 1 else 0
  let W : Matrix (Fin 1) (Fin N) ℚ := Matrix.of fun _ j => π j
  let Inv : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => (π j₀)⁻¹
  have hfac : (outerOne π) ^ 1 = U * W := by
    rw [pow_one]; ext i j; simp [outerOne, U, W, Matrix.mul_apply]
  have hUL : U_left * U = 1 := by
    ext p q
    have hp : p = 0 := Fin.ext (by omega)
    have hq : q = 0 := Fin.ext (by omega)
    subst hp hq
    dsimp only [U_left, U]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ↓reduceIte]
    have ht : ∀ x : Fin N, (if x.val = 0 then (1 : ℚ) else 0) * 1 =
        if x = ⟨0, hN⟩ then 1 else 0 := fun x => by
      rw [mul_one]; exact if_congr ⟨fun h => Fin.ext h, fun h => by rw [h]⟩ rfl rfl
    rw [Finset.sum_congr rfl fun x _ => ht x]
    simp
  have hL : W = (1 : Matrix (Fin 1) (Fin 1) ℚ) * Matrix.of (fun q j => W (![0] q) j) := by
    rw [Matrix.one_mul]; ext q j; simp [W]
  have hInv : Matrix.of (fun p q => W (![0] p) (![j₀] q)) * Inv = 1 := by
    ext p q
    have hp : p = 0 := Fin.ext (by omega)
    have hq : q = 0 := Fin.ext (by omega)
    subst hp hq
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ↓reduceIte,
      Fin.sum_univ_one, Matrix.cons_val_zero, W, Inv]
    exact mul_inv_cancel₀ hj₀
  have := exactRank_of_factor_inv U U_left W 1 Inv ![0] ![j₀] hfac hUL hL hInv
  simpa only [pow_one] using this

private theorem outerOne_mul_assoc {N : ℕ} {P : Matrix (Fin N) (Fin N) ℚ} {π : Fin N → ℚ}
    (hrow : ∀ i, ∑ j, P i j = 1) (hsum : ∑ j, π j = 1) (hvec : Matrix.vecMul π P = π) :
    (P * outerOne π = outerOne π) ∧
    (outerOne π * P = outerOne π) ∧
    (outerOne π * outerOne π = outerOne π) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, outerOne, Matrix.of_apply, ← Finset.sum_mul, hrow i, one_mul]
  · ext i j
    simp only [Matrix.mul_apply, outerOne, Matrix.of_apply]
    exact congrFun hvec j
  · ext i j
    simp only [Matrix.mul_apply, outerOne, Matrix.of_apply, ← Finset.sum_mul, hsum, one_mul]

private theorem pow_sub_ne_zero_of_rank_ge_two {N : ℕ} {P : Matrix (Fin N) (Fin N) ℚ}
    {π : Fin N → ℚ} (hrow : ∀ i, ∑ j, P i j = 1) (hsum : ∑ j, π j = 1)
    (hvec : Matrix.vecMul π P = π) {t : ℕ} (ht : 1 ≤ t) (hr : 2 ≤ (P ^ t).rank) :
    (P - outerOne π) ^ t ≠ 0 := by
  rcases outerOne_mul_assoc hrow hsum hvec with ⟨hPE, hEP, hEE⟩
  have hPtE : ∀ k : ℕ, 1 ≤ k → P ^ k * outerOne π = outerOne π := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · rw [pow_one]; exact hPE
        · rw [pow_succ', mul_assoc, ih hk_pos, hPE]
  have hsub_pow : ∀ k : ℕ, 1 ≤ k → (P - outerOne π) ^ k = P ^ k - outerOne π := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · rw [pow_one, pow_one]
        · rw [pow_succ, ih hk_pos, sub_mul, mul_sub, mul_sub, hPtE k hk_pos,
            hEP, hEE, pow_succ]
          abel
  intro hzero
  rw [hsub_pow t ht, sub_eq_zero] at hzero
  have hrle : (P ^ t).rank ≤ 1 := hzero ▸ outerOne_rank_le_one π
  omega

private def intMatMul {m k n : ℕ} (A : Fin m → Fin k → ℤ) (B : Fin k → Fin n → ℤ) :
    Fin m → Fin n → ℤ :=
  fun i j => ∑ t : Fin k, if A i t = 0 ∨ B t j = 0 then 0 else A i t * B t j

private theorem intMatMul_eq {m k n : ℕ} (A : Fin m → Fin k → ℤ) (B : Fin k → Fin n → ℤ)
    (i : Fin m) (j : Fin n) :
    intMatMul A B i j = ∑ t : Fin k, A i t * B t j := by
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with h
  · rcases h with h0 | h0 <;> simp [h0]
  · rfl

private def scaledZ {m n : ℕ} (d : ℚ) (A : Fin m → Fin n → ℤ) : Matrix (Fin m) (Fin n) ℚ :=
  Matrix.of fun i j => (A i j : ℚ) / d

private theorem scaledZ_mul_eq {m k n : ℕ} {dA dB dC : ℚ} (_hdA : dA ≠ 0) (_hdB : dB ≠ 0)
    (hdC : dC ≠ 0) (c : ℤ) (hc : (c : ℚ) ≠ 0)
    (hden : dA * dB = (c : ℚ) * dC)
    (A : Fin m → Fin k → ℤ) (B : Fin k → Fin n → ℤ) (C : Fin m → Fin n → ℤ)
    (h : ∀ i j, intMatMul A B i j = c * C i j) :
    scaledZ dA A * scaledZ dB B = scaledZ dC C := by
  ext i j
  unfold scaledZ
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have hlhs : (∑ t : Fin k, ((A i t : ℚ) / dA) * ((B t j : ℚ) / dB)) =
      ((∑ t : Fin k, A i t * B t j : ℤ) : ℚ) / (dA * dB) := by
    have hsplit : (∑ t : Fin k, ((A i t : ℚ) / dA) * ((B t j : ℚ) / dB)) =
        ∑ t : Fin k, ((A i t : ℚ) * (B t j : ℚ)) / (dA * dB) :=
      Finset.sum_congr rfl fun t _ => by ring
    rw [hsplit, ← Finset.sum_div]
    congr 1; push_cast; rfl
  rw [hlhs, ← intMatMul_eq, h i j, hden]
  push_cast
  field_simp [hc, hdC]

private def jointVNum (K M : ℕ) (_hM : 1 ≤ M) :
    Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))) → Fin (2 ^ (K - 1) * (2 * 3 ^ M)) → ℤ :=
  let n₃ := 2 * 3 ^ (M - 1)
  let n₃' := 2 * 3 ^ M
  have hn_le : n₃ ≤ n₃' := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ 1))
  fun k j =>
    jointBitModKerNum K (M + 1) ⟨(k.val / n₃) * n₃' + k.val % n₃, by
      have hk1 : k.val / n₃ < 2 ^ (K - 1) :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm _ _))
      have hk2 : k.val % n₃ < n₃' := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hn_le
      show (k.val / n₃) * n₃' + k.val % n₃ < 2 ^ (K - 1) * (2 * 3 ^ (M + 1 - 1))
      rw [show 2 * 3 ^ (M + 1 - 1) = n₃' by rfl]
      nlinarith⟩ j

private theorem jointVMat_eq_scaledZ (K M : ℕ) (hM : 1 ≤ M) :
    jointVMat K M hM = scaledZ (jointDenom K (M + 1) : ℚ) (jointVNum K M hM) := rfl

private theorem jointBitModKer_eq_scaledZ (K M : ℕ) :
    jointBitModKer K M = scaledZ (jointDenom K M : ℚ) (jointBitModKerNum K M) := rfl

private theorem jointCascadeBase {K M r₁ : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (L₁ : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))) → Fin r₁ → ℤ) (dL₁ : ℤ)
    (hdL₁ : dL₁ ≠ 0) (rows₁ : Fin r₁ → Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))))
    (hsub : ∀ p q : Fin r₁, L₁ (rows₁ p) q = if p = q then dL₁ else 0)
    (hnonbasis : ∀ i : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))),
      (∀ p : Fin r₁, rows₁ p ≠ i) → ∀ j : Fin (2 ^ (K - 1) * (2 * 3 ^ M)),
        dL₁ * jointVNum K M hM i j =
          ∑ q : Fin r₁, if L₁ i q = 0 then 0 else L₁ i q * jointVNum K M hM (rows₁ q) j) :
    jointBitModKer K (M + 1) ^ 1 =
      jointUMat K M * (scaledZ (dL₁ : ℚ) L₁ *
        (scaledZ (1 : ℚ) (fun a b : Fin r₁ => if a = b then (1 : ℤ) else 0) *
         scaledZ (jointDenom K (M + 1) : ℚ) (fun q j => jointVNum K M hM (rows₁ q) j))) := by
  let Np := 2 ^ (K - 1) * (2 * 3 ^ (M - 1))
  let N := 2 ^ (K - 1) * (2 * 3 ^ M)
  have hdL_q : (dL₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdL₁
  have hdu_q : (jointDenom K (M + 1) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (jointDenom_pos (K := K) (Nat.succ_pos M)).ne'
  have hid : scaledZ (1 : ℚ) (fun a b : Fin r₁ => if a = b then (1 : ℤ) else 0) =
      (1 : Matrix (Fin r₁) (Fin r₁) ℚ) := by
    ext a b; simp [scaledZ, Matrix.one_apply]
  rw [pow_one, (jointBitModKer_uv_M hK hM).1, hid, Matrix.one_mul, jointVMat_eq_scaledZ]
  congr 1
  symm
  refine scaledZ_mul_eq hdL_q hdu_q hdu_q dL₁ hdL_q (by ring) _ _ _ ?_
  intro i j
  rw [intMatMul_eq]
  have heq : (∑ q : Fin r₁, L₁ i q * jointVNum K M hM (rows₁ q) j) =
      ∑ q : Fin r₁, if L₁ i q = 0 then 0 else L₁ i q * jointVNum K M hM (rows₁ q) j := by
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h0
    · simp [h0]
    · rfl
  rw [heq]
  by_cases hi : ∃ p : Fin r₁, rows₁ p = i
  · rcases hi with ⟨p, rfl⟩
    have ht : ∀ q : Fin r₁,
        (if L₁ (rows₁ p) q = 0 then 0 else L₁ (rows₁ p) q * jointVNum K M hM (rows₁ q) j) =
        if q = p then dL₁ * jointVNum K M hM (rows₁ p) j else 0 := by
      intro q
      rw [hsub p q]
      by_cases hqp : q = p
      · subst hqp; simp [hdL₁]
      · have hpq : p ≠ q := fun h => hqp h.symm
        simp [hpq, hqp]
    rw [Finset.sum_congr rfl fun q _ => ht q, Finset.sum_ite_eq']
    simp
  · have hfa : ∀ p : Fin r₁, rows₁ p ≠ i := fun p hp => hi ⟨p, hp⟩
    exact (hnonbasis i hfa j).symm

private theorem jointCascadeStep {K M r₁ r r' t : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (Q_tbl : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))) → Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))) → ℤ)
    (hQ : ∀ i k, Q_tbl i k = jointBitModKerNum K M i k)
    (rows₁ : Fin r₁ → Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))))
    (L : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))) → Fin r → ℤ) (dL : ℤ) (hdL : dL ≠ 0)
    (M_lift : Fin r → Fin r₁ → ℤ) (dM : ℤ)
    (L' : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))) → Fin r' → ℤ)
    (M_step : Fin r' → Fin r → ℤ) (m_den c_rat : ℤ)
    (hm_den : m_den ≠ 0) (hc_rat : c_rat ≠ 0)
    (hden : jointDenom K M * dL = c_rat * m_den)
    (hstep : ∀ i q, intMatMul Q_tbl L i q = c_rat * intMatMul L' M_step i q)
    (hfac : jointBitModKer K (M + 1) ^ t =
      jointUMat K M * (scaledZ (dL : ℚ) L *
        (scaledZ (dM : ℚ) M_lift *
          scaledZ (jointDenom K (M + 1) : ℚ) (fun q j => jointVNum K M hM (rows₁ q) j)))) :
    jointBitModKer K (M + 1) ^ (t + 1) =
      jointUMat K M * (scaledZ (1 : ℚ) L' *
        (scaledZ ((m_den * dM : ℤ) : ℚ) (intMatMul M_step M_lift) *
          scaledZ (jointDenom K (M + 1) : ℚ) (fun q j => jointVNum K M hM (rows₁ q) j))) := by
  have hd_prev : (jointDenom K M : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (jointDenom_pos (K := K) hM).ne'
  have hdL_q : (dL : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdL
  have hm_q : (m_den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm_den
  have hc_q : (c_rat : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc_rat
  have hQ_mat : jointBitModKer K M = scaledZ (jointDenom K M : ℚ) Q_tbl := by
    ext i k; simp [jointBitModKer_eq_scaledZ, scaledZ, hQ i k]
  have hQL : jointBitModKer K M * scaledZ (dL : ℚ) L = scaledZ (1 : ℚ) L' * scaledZ (m_den : ℚ) M_step := by
    rw [hQ_mat]
    have hlhs : scaledZ (jointDenom K M : ℚ) Q_tbl * scaledZ (dL : ℚ) L =
        scaledZ (m_den : ℚ) (intMatMul L' M_step) := by
      refine scaledZ_mul_eq hd_prev hdL_q hm_q c_rat hc_q ?_ _ _ _ hstep
      exact_mod_cast hden
    have hrhs : scaledZ (1 : ℚ) L' * scaledZ (m_den : ℚ) M_step =
        scaledZ (m_den : ℚ) (intMatMul L' M_step) := by
      refine scaledZ_mul_eq one_ne_zero hm_q hm_q 1 one_ne_zero (by ring) _ _ _ ?_
      intro i j; simp
    exact hlhs.trans hrhs.symm
  calc jointBitModKer K (M + 1) ^ (t + 1)
      = jointBitModKer K (M + 1) * jointBitModKer K (M + 1) ^ t := pow_succ' _ t
    _ = (jointUMat K M * jointVMat K M hM) *
          (jointUMat K M * (scaledZ (dL : ℚ) L *
            (scaledZ (dM : ℚ) M_lift *
              scaledZ (jointDenom K (M + 1) : ℚ) (fun q j => jointVNum K M hM (rows₁ q) j)))) := by
        rw [hfac, (jointBitModKer_uv_M hK hM).1]
    _ = jointUMat K M * ((jointBitModKer K M * scaledZ (dL : ℚ) L) *
          (scaledZ (dM : ℚ) M_lift *
            scaledZ (jointDenom K (M + 1) : ℚ) (fun q j => jointVNum K M hM (rows₁ q) j))) := by
        rw [← (jointBitModKer_uv_M hK hM).2]
        simp only [Matrix.mul_assoc]
    _ = jointUMat K M * (scaledZ (1 : ℚ) L' *
          ((scaledZ (m_den : ℚ) M_step * scaledZ (dM : ℚ) M_lift) *
            scaledZ (jointDenom K (M + 1) : ℚ) (fun q j => jointVNum K M hM (rows₁ q) j))) := by
        rw [hQL]; simp only [Matrix.mul_assoc]
    _ = _ := by
        congr 2; congr 1
        by_cases hdM0 : dM = 0
        · subst hdM0
          ext i j; simp [scaledZ, Matrix.mul_apply]
        · have hdM_q : (dM : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdM0
          have hdm_q : ((m_den * dM : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero hm_den hdM0)
          refine scaledZ_mul_eq hm_q hdM_q hdm_q 1 one_ne_zero ?_ _ _ _ (fun _ _ => by simp)
          push_cast; ring

private theorem jointCascadeRank {K M r₁ r t : ℕ} (hM : 1 ≤ M)
    (rows₁ : Fin r₁ → Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))))
    (L : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))) → Fin r → ℤ) (dL : ℤ) (hdL : dL ≠ 0)
    (M_lift : Fin r → Fin r₁ → ℤ) (dM : ℤ) (hdM : dM ≠ 0)
    (rows : Fin r → Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))))
    (cols : Fin r → Fin (2 ^ (K - 1) * (2 * 3 ^ M)))
    (Inv : Fin r → Fin r → ℤ) (S_tot : ℤ) (hStot : S_tot ≠ 0)
    (hLsub : ∀ p q : Fin r, L (rows p) q = if p = q then dL else 0)
    (hinv : ∀ p q : Fin r,
      intMatMul (intMatMul M_lift (fun a x => jointVNum K M hM (rows₁ a) (cols x))) Inv p q =
        if p = q then S_tot else 0)
    (hfac : jointBitModKer K (M + 1) ^ t =
      jointUMat K M * (scaledZ (dL : ℚ) L *
        (scaledZ (dM : ℚ) M_lift *
          scaledZ (jointDenom K (M + 1) : ℚ) (fun q j => jointVNum K M hM (rows₁ q) j)))) :
    (jointBitModKer K (M + 1) ^ t).rank = r := by
  let R := scaledZ (dM : ℚ) M_lift *
    scaledZ (jointDenom K (M + 1) : ℚ) (fun q j => jointVNum K M hM (rows₁ q) j)
  let W := scaledZ (dL : ℚ) L * R
  have hLsub_q : Matrix.of (fun q p => scaledZ (dL : ℚ) L (rows q) p) = 1 := by
    ext q p
    simp only [Matrix.of_apply, scaledZ, Matrix.one_apply, hLsub q p]
    have hdL_q : (dL : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdL
    split_ifs <;> simp [div_self hdL_q]
  have hW_sub : Matrix.of (fun q j => W (rows q) j) = R := by
    have h1 : Matrix.of (fun q j => W (rows q) j) =
        Matrix.of (fun q p => scaledZ (dL : ℚ) L (rows q) p) * R := by
      ext q j; simp [W, Matrix.mul_apply]
    rw [h1, hLsub_q, Matrix.one_mul]
  have hL_eq : W = scaledZ (dL : ℚ) L * Matrix.of (fun q j => W (rows q) j) := by
    rw [hW_sub]
  have hdu_q : (jointDenom K (M + 1) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (jointDenom_pos (K := K) (Nat.succ_pos M)).ne'
  have hdM_q : (dM : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdM
  have hStot_q : (S_tot : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hStot
  have hdm_den : ((dM * jointDenom K (M + 1) : ℤ) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (mul_ne_zero hdM (jointDenom_pos (K := K) (Nat.succ_pos M)).ne')
  have hS_eq : Matrix.of (fun p q => W (rows p) (cols q)) =
      scaledZ ((dM * jointDenom K (M + 1) : ℤ) : ℚ)
        (intMatMul M_lift (fun a x => jointVNum K M hM (rows₁ a) (cols x))) := by
    have hr_sub : Matrix.of (fun p q => W (rows p) (cols q)) =
        scaledZ (dM : ℚ) M_lift *
          scaledZ (jointDenom K (M + 1) : ℚ) (fun a x => jointVNum K M hM (rows₁ a) (cols x)) := by
      ext p q
      have hw : W (rows p) (cols q) = R p (cols q) := congrArg (fun M => M p (cols q)) hW_sub
      rw [Matrix.of_apply, hw]
      simp [R, scaledZ, Matrix.mul_apply]
    rw [hr_sub]
    refine scaledZ_mul_eq hdM_q hdu_q hdm_den 1 one_ne_zero ?_ _ _ _ (fun _ _ => by simp)
    push_cast; ring
  let Inv_Q : Matrix (Fin r) (Fin r) ℚ :=
    Matrix.of fun i j => ((Inv i j : ℚ) * ((dM * jointDenom K (M + 1) : ℤ) : ℚ)) / (S_tot : ℚ)
  have hInv_eq : Matrix.of (fun p q => W (rows p) (cols q)) * Inv_Q = 1 := by
    rw [hS_eq]
    ext p q
    simp only [scaledZ, Inv_Q, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    have hsum : (∑ x : Fin r, ((intMatMul M_lift (fun a x' => jointVNum K M hM (rows₁ a) (cols x')) p x : ℚ) /
          ((dM * jointDenom K (M + 1) : ℤ) : ℚ)) *
          ((Inv x q : ℚ) * ((dM * jointDenom K (M + 1) : ℤ) : ℚ) / (S_tot : ℚ))) =
        ((intMatMul (intMatMul M_lift (fun a x' => jointVNum K M hM (rows₁ a) (cols x'))) Inv p q : ℤ) : ℚ) /
          (S_tot : ℚ) := by
      have hterm : (∑ x : Fin r, ((intMatMul M_lift (fun a x' => jointVNum K M hM (rows₁ a) (cols x')) p x : ℚ) /
            ((dM * jointDenom K (M + 1) : ℤ) : ℚ)) *
            ((Inv x q : ℚ) * ((dM * jointDenom K (M + 1) : ℤ) : ℚ) / (S_tot : ℚ))) =
          ∑ x : Fin r, ((intMatMul M_lift (fun a x' => jointVNum K M hM (rows₁ a) (cols x')) p x : ℚ) *
            (Inv x q : ℚ)) / (S_tot : ℚ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        field_simp [hdm_den, hStot_q]
      rw [hterm, ← Finset.sum_div, intMatMul_eq]
      push_cast
      rfl
    rw [hsum, hinv p q]
    split_ifs <;> simp [div_self hStot_q]
  exact exactRank_of_factor_inv (jointUMat K M) (jointU_left K M) W
    (scaledZ (dL : ℚ) L) Inv_Q rows cols hfac (jointU_left_mul hM) hL_eq hInv_eq

-- Explicit Q matrices for M = 2 (`24×24` and `12×12`) to speed up cascade kernel checks
private def q22Table : Fin 12 → Fin 12 → ℤ := ![![32, 1, 2, 16, 8, 4, 32, 1, 2, 16, 8, 4], ![8, 16, 32, 4, 2, 1, 8, 16, 32, 4, 2, 1], ![32, 1, 2, 16, 8, 4, 32, 1, 2, 16, 8, 4], ![8, 16, 32, 4, 2, 1, 8, 16, 32, 4, 2, 1], ![32, 1, 2, 16, 8, 4, 32, 1, 2, 16, 8, 4], ![8, 16, 32, 4, 2, 1, 8, 16, 32, 4, 2, 1], ![0, 63, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 63], ![0, 63, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 63], ![0, 63, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 63]]
private def q32Table : Fin 24 → Fin 24 → ℤ := ![![63, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0], ![0, 0, 63, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 63, 0, 0, 0], ![63, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0], ![0, 0, 63, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 63, 0, 0, 0], ![63, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0], ![0, 0, 63, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 63, 0, 0, 0], ![0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0], ![0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0], ![0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0], ![1, 2, 4, 32, 16, 8, 1, 2, 4, 32, 16, 8, 1, 2, 4, 32, 16, 8, 1, 2, 4, 32, 16, 8], ![16, 32, 1, 8, 4, 2, 16, 32, 1, 8, 4, 2, 16, 32, 1, 8, 4, 2, 16, 32, 1, 8, 4, 2], ![1, 2, 4, 32, 16, 8, 1, 2, 4, 32, 16, 8, 1, 2, 4, 32, 16, 8, 1, 2, 4, 32, 16, 8], ![16, 32, 1, 8, 4, 2, 16, 32, 1, 8, 4, 2, 16, 32, 1, 8, 4, 2, 16, 32, 1, 8, 4, 2], ![1, 2, 4, 32, 16, 8, 1, 2, 4, 32, 16, 8, 1, 2, 4, 32, 16, 8, 1, 2, 4, 32, 16, 8], ![16, 32, 1, 8, 4, 2, 16, 32, 1, 8, 4, 2, 16, 32, 1, 8, 4, 2, 16, 32, 1, 8, 4, 2], ![0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126], ![0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126], ![0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126]]

private theorem q22Table_eq : ∀ i k : Fin 12, q22Table i k = jointBitModKerNum 2 2 i k := by decide
private theorem q32Table_eq : ∀ i k : Fin 24, q32Table i k = jointBitModKerNum 3 2 i k := by decide

-- Case `(2,2)`: `[12, 4, 2, 1]`, nilpotent index `3`
private def rows22_1 : Fin 4 → Fin 4 := ![0, 1, 2, 3]
private def cols22_1 : Fin 4 → Fin 12 := ![0, 1, 2, 5]
private def lMat22_1 : Fin 4 → Fin 4 → ℤ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
private def invMat22_1 : Fin 4 → Fin 4 → ℤ := ![![16, -1, 0, -1], ![0, 0, 8, 0], ![-4, 16, -4, 0], ![0, 0, 0, 8]]
private def rows22_2 : Fin 2 → Fin 4 := ![0, 2]
private def cols22_2 : Fin 2 → Fin 12 := ![0, 2]
private def lMat22_2 : Fin 4 → Fin 2 → ℤ := ![![1, 0], ![1, 0], ![0, 1], ![0, 1]]
private def invMat22_2 : Fin 2 → Fin 2 → ℤ := ![![24, -9], ![-6, 18]]
private def mMat22_2 : Fin 2 → Fin 4 → ℤ := ![![2, 1, 2, 1], ![0, 3, 0, 3]]

theorem jointBitModKer_22_strict_nilpotent :
    ((jointBitModKer 2 2 ^ 0).rank = 12) ∧
    ((jointBitModKer 2 2 ^ 1).rank = 4) ∧
    ((jointBitModKer 2 2 ^ 2).rank = 2) ∧
    ((jointBitModKer 2 2 ^ 3).rank = 1) ∧
    ((∀ t ≤ 2, (jointBitModKer 2 2 - outerOne (jointPiVec 2 2)) ^ t ≠ 0) ∧
     (jointBitModKer 2 2 - outerOne (jointPiVec 2 2)) ^ 3 = 0) := by
  have h1 := jointCascadeBase (K := 2) (M := 1) (by decide) (by decide) lMat22_1 1 (by decide) rows22_1
    (by decide) (by decide)
  have h2 := jointCascadeStep (K := 2) (M := 1) (by decide) (by decide) (jointBitModKerNum 2 1) (fun _ _ => rfl)
    rows22_1 lMat22_1 1 (by decide) _ 1 lMat22_2 mMat22_2 6 1 (by decide) (by decide) (by decide)
    (by decide) h1
  have hr0 : (jointBitModKer 2 2 ^ 0).rank = 12 := by simp
  have hr1 : (jointBitModKer 2 2 ^ 1).rank = 4 :=
    jointCascadeRank (by decide) rows22_1 lMat22_1 1 (by decide) _ 1 (by decide) rows22_1 cols22_1
      invMat22_1 504 (by decide) (by decide) (by decide) h1
  have hr2 : (jointBitModKer 2 2 ^ 2).rank = 2 :=
    jointCascadeRank (by decide) rows22_1 lMat22_2 1 (by decide) _ 6 (by decide) rows22_2 cols22_2
      invMat22_2 1512 (by decide) (by decide) (by decide) h2
  rcases jointBitModKer_collapse_all_KM 2 2 (by decide) (by decide) with
    ⟨_, hrow, _, hsum, hvec, hpow, hnil⟩
  have hr3 : (jointBitModKer 2 2 ^ 3).rank = 1 := by
    have hpow3 : jointBitModKer 2 2 ^ 3 = outerOne (jointPiVec 2 2) := hpow
    rw [hpow3]
    exact rank_one_of_outerOne (by decide) _ hsum
  refine ⟨hr0, hr1, hr2, hr3, ?_, ?_⟩
  · intro t ht
    rcases Nat.le_succ_iff.mp ht with ht1 | rfl
    · rcases Nat.le_succ_iff.mp ht1 with ht0 | rfl
      · rw [Nat.le_zero.mp ht0, pow_zero]
        intro h0
        have := congrArg (fun M => M ⟨0, by decide⟩ ⟨0, by decide⟩) h0
        norm_num at this
      · exact pow_sub_ne_zero_of_rank_ge_two hrow hsum hvec (by decide) (hr1.symm ▸ by decide)
    · exact pow_sub_ne_zero_of_rank_ge_two hrow hsum hvec (by decide) (hr2.symm ▸ by decide)
  · simpa using hnil

-- Case `(3,2)`: `[24, 7, 3, 2, 1]`, nilpotent index `4`
private def rows32_1 : Fin 7 → Fin 8 := ![0, 1, 2, 3, 4, 5, 7]
private def cols32_1 : Fin 7 → Fin 24 := ![0, 1, 2, 3, 5, 7, 11]
private def lMat32_1 : Fin 8 → Fin 7 → ℤ := ![![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![-1, 0, -1, 0, -1, 4, 0], ![0, 0, 0, 0, 0, 0, 1]]
private def invMat32_1 : Fin 7 → Fin 7 → ℤ := ![![8, 0, 0, 0, 0, 0, 0], ![0, 0, 4, 0, 0, 0, 0], ![0, 8, 0, 0, 0, 0, 0], ![0, -1, 0, -1, 16, -1, -1], ![0, 0, 0, 4, 0, 0, 0], ![-4, 0, -4, 0, -4, 16, 0], ![0, 0, 0, 0, 0, 0, 4]]
private def rows32_2 : Fin 3 → Fin 8 := ![0, 2, 4]
private def cols32_2 : Fin 3 → Fin 24 := ![0, 2, 5]
private def lMat32_2 : Fin 8 → Fin 3 → ℤ := ![![1, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1], ![-1, -1, 3], ![-1, -1, 3]]
private def invMat32_2 : Fin 3 → Fin 3 → ℤ := ![![33, 0, -3], ![-8, 16, 0], ![-8, -8, 24]]
private def mMat32_2 : Fin 3 → Fin 7 → ℤ := ![![0, 0, 0, 0, 0, 6, 0], ![0, 3, 0, 0, 0, 3, 0], ![0, 1, 0, 1, 0, 3, 1]]
private def rows32_3 : Fin 2 → Fin 8 := ![0, 2]
private def cols32_3 : Fin 2 → Fin 24 := ![0, 2]
private def lMat32_3 : Fin 8 → Fin 2 → ℤ := ![![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 0], ![1, 0], ![2, -1], ![2, -1]]
private def invMat32_3 : Fin 2 → Fin 2 → ℤ := ![![-18, 33], ![36, -24]]
private def mMat32_3 : Fin 2 → Fin 3 → ℤ := ![![0, 0, 2], ![1, 0, 1]]

theorem jointBitModKer_32_strict_nilpotent :
    ((jointBitModKer 3 2 ^ 0).rank = 24) ∧
    ((jointBitModKer 3 2 ^ 1).rank = 7) ∧
    ((jointBitModKer 3 2 ^ 2).rank = 3) ∧
    ((jointBitModKer 3 2 ^ 3).rank = 2) ∧
    ((jointBitModKer 3 2 ^ 4).rank = 1) ∧
    ((∀ t ≤ 3, (jointBitModKer 3 2 - outerOne (jointPiVec 3 2)) ^ t ≠ 0) ∧
     (jointBitModKer 3 2 - outerOne (jointPiVec 3 2)) ^ 4 = 0) := by
  have h1 := jointCascadeBase (K := 3) (M := 1) (by decide) (by decide) lMat32_1 1 (by decide) rows32_1
    (by decide) (by decide)
  have h2 := jointCascadeStep (K := 3) (M := 1) (by decide) (by decide) (jointBitModKerNum 3 1) (fun _ _ => rfl)
    rows32_1 lMat32_1 1 (by decide) _ 1 lMat32_2 mMat32_2 6 2 (by decide) (by decide) (by decide)
    (by decide) h1
  have h3 := jointCascadeStep (K := 3) (M := 1) (by decide) (by decide) (jointBitModKerNum 3 1) (fun _ _ => rfl)
    rows32_1 lMat32_2 1 (by decide) _ 6 lMat32_3 mMat32_3 2 6 (by decide) (by decide) (by decide)
    (by decide) h2
  have hr0 : (jointBitModKer 3 2 ^ 0).rank = 24 := by simp
  have hr1 : (jointBitModKer 3 2 ^ 1).rank = 7 :=
    jointCascadeRank (by decide) rows32_1 lMat32_1 1 (by decide) _ 1 (by decide) rows32_1 cols32_1
      invMat32_1 504 (by decide) (by decide) (by decide) h1
  have hr2 : (jointBitModKer 3 2 ^ 2).rank = 3 :=
    jointCascadeRank (by decide) rows32_1 lMat32_2 1 (by decide) _ 6 (by decide) rows32_2 cols32_2
      invMat32_2 3024 (by decide) (by decide) (by decide) h2
  have hr3 : (jointBitModKer 3 2 ^ 3).rank = 2 :=
    jointCascadeRank (by decide) rows32_1 lMat32_3 1 (by decide) _ 12 (by decide) rows32_3 cols32_3
      invMat32_3 3024 (by decide) (by decide) (by decide) h3
  rcases jointBitModKer_collapse_all_KM 3 2 (by decide) (by decide) with
    ⟨_, hrow, _, hsum, hvec, hpow, hnil⟩
  have hr4 : (jointBitModKer 3 2 ^ 4).rank = 1 := by
    have hpow4 : jointBitModKer 3 2 ^ 4 = outerOne (jointPiVec 3 2) := hpow
    rw [hpow4]
    exact rank_one_of_outerOne (by decide) _ hsum
  refine ⟨hr0, hr1, hr2, hr3, hr4, ?_, ?_⟩
  · intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · rw [pow_zero]; intro h0
      have := congrArg (fun M => M ⟨0, by decide⟩ ⟨0, by decide⟩) h0
      norm_num at this
    · have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases ht_cases with rfl | rfl | rfl
      · exact pow_sub_ne_zero_of_rank_ge_two hrow hsum hvec (by decide) (hr1.symm ▸ by decide)
      · exact pow_sub_ne_zero_of_rank_ge_two hrow hsum hvec (by decide) (hr2.symm ▸ by decide)
      · exact pow_sub_ne_zero_of_rank_ge_two hrow hsum hvec (by decide) (hr3.symm ▸ by decide)
  · simpa using hnil

-- Case `(2,3)`: `[36, 12, 4, 2, 1]`, nilpotent index `4`
private def rows23_1 : Fin 12 → Fin 12 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
private def cols23_1 : Fin 12 → Fin 36 := ![0, 1, 2, 3, 5, 7, 8, 11, 12, 13, 14, 17]
private def lMat23_1 : Fin 12 → Fin 12 → ℤ := ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
private def invMat23_1 : Fin 12 → Fin 12 → ℤ := ![![16, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0], ![-4, 0, 0, 16, 0, 0, -4, 0, 0, 0, 0, 0], ![0, 0, 32, -2, 0, 0, 0, 0, 0, -2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0], ![0, 0, -4, 0, 0, 16, 0, 0, -4, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0], ![0, 0, 0, 0, 16, -1, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0], ![0, 16, 0, 0, -4, 0, 0, 0, 0, 0, -4, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]]
private def rows23_2 : Fin 4 → Fin 12 := ![0, 1, 6, 7]
private def cols23_2 : Fin 4 → Fin 36 := ![0, 2, 7, 8]
private def lMat23_2 : Fin 12 → Fin 4 → ℤ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]
private def invMat23_2 : Fin 4 → Fin 4 → ℤ := ![![192, -516, 94, -4], ![-304, 1153, -280, 1], ![0, 0, 64, -1], ![4, -16, 4, 32]]
private def mMat23_2 : Fin 4 → Fin 12 → ℤ := ![![32, 1, 2, 16, 8, 4, 32, 1, 2, 16, 8, 4], ![8, 16, 32, 4, 2, 1, 8, 16, 32, 4, 2, 1], ![0, 63, 0, 0, 0, 0, 0, 63, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 63, 0, 0, 0, 0, 0, 63]]
private def rows23_3 : Fin 2 → Fin 12 := ![0, 6]
private def cols23_3 : Fin 2 → Fin 36 := ![0, 2]
private def lMat23_3 : Fin 12 → Fin 2 → ℤ := ![![1, 0], ![1, 0], ![1, 0], ![1, 0], ![1, 0], ![1, 0], ![0, 1], ![0, 1], ![0, 1], ![0, 1], ![0, 1], ![0, 1]]
private def invMat23_3 : Fin 2 → Fin 2 → ℤ := ![![57393, -107667], ![-79884, 223524]]
private def mMat23_3 : Fin 2 → Fin 4 → ℤ := ![![2, 1, 2, 1], ![0, 3, 0, 3]]

theorem jointBitModKer_23_strict_nilpotent :
    ((jointBitModKer 2 3 ^ 0).rank = 36) ∧
    ((jointBitModKer 2 3 ^ 1).rank = 12) ∧
    ((jointBitModKer 2 3 ^ 2).rank = 4) ∧
    ((jointBitModKer 2 3 ^ 3).rank = 2) ∧
    ((jointBitModKer 2 3 ^ 4).rank = 1) ∧
    ((∀ t ≤ 3, (jointBitModKer 2 3 - outerOne (jointPiVec 2 3)) ^ t ≠ 0) ∧
     (jointBitModKer 2 3 - outerOne (jointPiVec 2 3)) ^ 4 = 0) := by
  have h1 := jointCascadeBase (K := 2) (M := 2) (by decide) (by decide) lMat23_1 1 (by decide) rows23_1
    (by decide) (by decide)
  have h2 := jointCascadeStep (K := 2) (M := 2) (by decide) (by decide) q22Table q22Table_eq
    rows23_1 lMat23_1 1 (by decide) _ 1 lMat23_2 mMat23_2 126 1 (by decide) (by decide) (by decide)
    (by decide) h1
  have h3 := jointCascadeStep (K := 2) (M := 2) (by decide) (by decide) q22Table q22Table_eq
    rows23_1 lMat23_2 1 (by decide) _ 126 lMat23_3 mMat23_3 6 21 (by decide) (by decide) (by decide)
    (by decide) h2
  have hr0 : (jointBitModKer 2 3 ^ 0).rank = 36 := by simp
  have hr1 : (jointBitModKer 2 3 ^ 1).rank = 12 :=
    jointCascadeRank (by decide) rows23_1 lMat23_1 1 (by decide) _ 1 (by decide) rows23_1 cols23_1
      invMat23_1 2097144 (by decide) (by decide) (by decide) h1
  have hr2 : (jointBitModKer 2 3 ^ 2).rank = 4 :=
    jointCascadeRank (by decide) rows23_1 lMat23_2 1 (by decide) _ 126 (by decide) rows23_2 cols23_2
      invMat23_2 264240144 (by decide) (by decide) (by decide) h2
  have hr3 : (jointBitModKer 2 3 ^ 3).rank = 2 :=
    jointCascadeRank (by decide) rows23_1 lMat23_3 1 (by decide) _ 756 (by decide) rows23_3 cols23_3
      invMat23_3 202936430592 (by decide) (by decide) (by decide) h3
  rcases jointBitModKer_collapse_all_KM 2 3 (by decide) (by decide) with
    ⟨_, hrow, _, hsum, hvec, hpow, hnil⟩
  have hr4 : (jointBitModKer 2 3 ^ 4).rank = 1 := by
    have hpow4 : jointBitModKer 2 3 ^ 4 = outerOne (jointPiVec 2 3) := hpow
    rw [hpow4]
    exact rank_one_of_outerOne (by decide) _ hsum
  refine ⟨hr0, hr1, hr2, hr3, hr4, ?_, ?_⟩
  · intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · rw [pow_zero]; intro h0
      have := congrArg (fun M => M ⟨0, by decide⟩ ⟨0, by decide⟩) h0
      norm_num at this
    · have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases ht_cases with rfl | rfl | rfl
      · exact pow_sub_ne_zero_of_rank_ge_two hrow hsum hvec (by decide) (hr1.symm ▸ by decide)
      · exact pow_sub_ne_zero_of_rank_ge_two hrow hsum hvec (by decide) (hr2.symm ▸ by decide)
      · exact pow_sub_ne_zero_of_rank_ge_two hrow hsum hvec (by decide) (hr3.symm ▸ by decide)
  · simpa using hnil

-- Case `(4,2)`: `[48, 14, 5, 3, 2, 1]`, nilpotent index `5`
private def rows42_1 : Fin 14 → Fin 16 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15]
private def cols42_1 : Fin 14 → Fin 48 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 17, 19, 23]
private def lMat42_1 : Fin 16 → Fin 14 → ℤ := ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![-1, 0, 0, 0, -1, 4, 0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, -1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 4, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
private def invMat42_1 : Fin 14 → Fin 14 → ℤ := ![![4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-8, 0, 0, 0, -8, 32, 0, 0, -8, 0, 0, 0, 0, 0], ![0, -1, 0, -1, 16, -1, 0, -1, 0, -1, 0, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -2, 0, 0, 0, -2, 0, 0, 0, -2, 0, 8, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]]
private def rows42_2 : Fin 5 → Fin 16 := ![0, 2, 4, 6, 10]
private def cols42_2 : Fin 5 → Fin 48 := ![0, 1, 2, 5, 11]
private def lMat42_2 : Fin 16 → Fin 5 → ℤ := ![![1, 0, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 1, 0], ![-1, 2, 0, 0, 0], ![-1, 2, 0, 0, 0], ![0, 0, 0, 0, 1], ![0, 0, 0, 0, 1], ![0, -2, 3, 0, 0], ![0, -2, 3, 0, 0], ![0, -9, 12, -1, -1], ![0, -9, 12, -1, -1]]
private def invMat42_2 : Fin 5 → Fin 5 → ℤ := ![![16, 4, -6, 0, 0], ![-8, 16, 0, 0, 0], ![0, 0, 0, 0, 8], ![0, 0, 0, 4, 0], ![0, -36, 48, -4, -4]]
private def mMat42_2 : Fin 5 → Fin 14 → ℤ := ![![0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 12, 0], ![0, 1, 0, 1, 0, 9, 0, 1, 0, 1, 0, 1, 9, 1], ![0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0], ![0, 12, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0]]
private def rows42_3 : Fin 3 → Fin 16 := ![0, 2, 6]
private def cols42_3 : Fin 3 → Fin 48 := ![0, 2, 5]
private def lMat42_3 : Fin 16 → Fin 3 → ℤ := ![![1, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 1, 0], ![0, 1, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1], ![-1, 2, 0], ![-1, 2, 0], ![2, -1, 0], ![2, -1, 0], ![0, 1, 0], ![0, 1, 0], ![-2, 4, -1], ![-2, 4, -1]]
private def invMat42_3 : Fin 3 → Fin 3 → ℤ := ![![66, -36, 0], ![-16, 8, 16], ![-16, 32, -8]]
private def mMat42_3 : Fin 3 → Fin 5 → ℤ := ![![0, 0, 2, 0, 0], ![0, -2, 4, 0, 0], ![0, 1, 0, 0, 1]]
private def rows42_4 : Fin 2 → Fin 16 := ![0, 6]
private def cols42_4 : Fin 2 → Fin 48 := ![0, 2]
private def lMat42_4 : Fin 16 → Fin 2 → ℤ := ![![1, 0], ![1, 0], ![1, 0], ![1, 0], ![1, 0], ![1, 0], ![0, 1], ![0, 1], ![1, 0], ![1, 0], ![1, 0], ![1, 0], ![1, 0], ![1, 0], ![2, -1], ![2, -1]]
private def invMat42_4 : Fin 2 → Fin 2 → ℤ := ![![-36, 66], ![72, -48]]
private def mMat42_4 : Fin 2 → Fin 3 → ℤ := ![![0, 1, 0], ![1, 0, 0]]

theorem jointBitModKer_42_strict_nilpotent :
    ((jointBitModKer 4 2 ^ 0).rank = 48) ∧
    ((jointBitModKer 4 2 ^ 1).rank = 14) ∧
    ((jointBitModKer 4 2 ^ 2).rank = 5) ∧
    ((jointBitModKer 4 2 ^ 3).rank = 3) ∧
    ((jointBitModKer 4 2 ^ 4).rank = 2) ∧
    ((jointBitModKer 4 2 ^ 5).rank = 1) ∧
    ((∀ t ≤ 4, (jointBitModKer 4 2 - outerOne (jointPiVec 4 2)) ^ t ≠ 0) ∧
     (jointBitModKer 4 2 - outerOne (jointPiVec 4 2)) ^ 5 = 0) := by
  have h1 := jointCascadeBase (K := 4) (M := 1) (by decide) (by decide) lMat42_1 1 (by decide) rows42_1
    (by decide) (by decide)
  have h2 := jointCascadeStep (K := 4) (M := 1) (by decide) (by decide) (jointBitModKerNum 4 1) (fun _ _ => rfl)
    rows42_1 lMat42_1 1 (by decide) _ 1 lMat42_2 mMat42_2 24 1 (by decide) (by decide) (by decide)
    (by decide) h1
  have h3 := jointCascadeStep (K := 4) (M := 1) (by decide) (by decide) (jointBitModKerNum 4 1) (fun _ _ => rfl)
    rows42_1 lMat42_2 1 (by decide) _ 24 lMat42_3 mMat42_3 2 12 (by decide) (by decide) (by decide)
    (by decide) h2
  have h4 := jointCascadeStep (K := 4) (M := 1) (by decide) (by decide) (jointBitModKerNum 4 1) (fun _ _ => rfl)
    rows42_1 lMat42_3 1 (by decide) _ 48 lMat42_4 mMat42_4 1 24 (by decide) (by decide) (by decide)
    (by decide) h3
  have hr0 : (jointBitModKer 4 2 ^ 0).rank = 48 := by simp
  have hr1 : (jointBitModKer 4 2 ^ 1).rank = 14 :=
    jointCascadeRank (by decide) rows42_1 lMat42_1 1 (by decide) _ 1 (by decide) rows42_1 cols42_1
      invMat42_1 504 (by decide) (by decide) (by decide) h1
  have hr2 : (jointBitModKer 4 2 ^ 2).rank = 5 :=
    jointCascadeRank (by decide) rows42_1 lMat42_2 1 (by decide) _ 24 (by decide) rows42_2 cols42_2
      invMat42_2 12096 (by decide) (by decide) (by decide) h2
  have hr3 : (jointBitModKer 4 2 ^ 3).rank = 3 :=
    jointCascadeRank (by decide) rows42_1 lMat42_3 1 (by decide) _ 48 (by decide) rows42_3 cols42_3
      invMat42_3 24192 (by decide) (by decide) (by decide) h3
  have hr4 : (jointBitModKer 4 2 ^ 4).rank = 2 :=
    jointCascadeRank (by decide) rows42_1 lMat42_4 1 (by decide) _ 48 (by decide) rows42_4 cols42_4
      invMat42_4 24192 (by decide) (by decide) (by decide) h4
  rcases jointBitModKer_collapse_all_KM 4 2 (by decide) (by decide) with
    ⟨_, hrow, _, hsum, hvec, hpow, hnil⟩
  have hr5 : (jointBitModKer 4 2 ^ 5).rank = 1 := by
    have hpow5 : jointBitModKer 4 2 ^ 5 = outerOne (jointPiVec 4 2) := hpow
    rw [hpow5]
    exact rank_one_of_outerOne (by decide) _ hsum
  refine ⟨hr0, hr1, hr2, hr3, hr4, hr5, ?_, ?_⟩
  · intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · rw [pow_zero]; intro h0
      have := congrArg (fun M => M ⟨0, by decide⟩ ⟨0, by decide⟩) h0
      norm_num at this
    · have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
      rcases ht_cases with rfl | rfl | rfl | rfl
      · exact pow_sub_ne_zero_of_rank_ge_two hrow hsum hvec (by decide) (hr1.symm ▸ by decide)
      · exact pow_sub_ne_zero_of_rank_ge_two hrow hsum hvec (by decide) (hr2.symm ▸ by decide)
      · exact pow_sub_ne_zero_of_rank_ge_two hrow hsum hvec (by decide) (hr3.symm ▸ by decide)
      · exact pow_sub_ne_zero_of_rank_ge_two hrow hsum hvec (by decide) (hr4.symm ▸ by decide)
  · simpa using hnil

-- Case `(3,3)`: `[72, 21, 7, 3, 2, 1]`, nilpotent index `5`
private def rows33_1 : Fin 21 → Fin 24 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23]
private def cols33_1 : Fin 21 → Fin 72 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 17, 19, 23, 25, 29, 31, 35]
private def lMat33_1 : Fin 24 → Fin 21 → ℤ := ![![4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0], ![-4, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, -4, 0, 0, 16, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0], ![0, 0, 0, 0, -4, 0, 0, 0, 0, 0, -4, 0, 0, 16, 0, 0, -4, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]]
private def invMat33_1 : Fin 21 → Fin 21 → ℤ := ![![32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -4, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 64, -4, 0, 0, 0, -4, 0], ![0, -8, 0, 0, 0, 0, 0, -8, 0, 0, 0, 0, 128, -8, 0, 0, 0, -8, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, -4, 0, 0, -1, 0, 0, -4, 0, 0, -1, 0, 64, 0, -1, 0, -4], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-16, 0, 0, 0, 0, 0, -16, 0, 0, 0, 0, 0, -16, 0, 0, 64, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0], ![0, 0, 0, 0, -16, 0, 0, 0, 0, 0, -16, 0, 0, 64, 0, 0, -16, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16]]
private def rows33_2 : Fin 7 → Fin 24 := ![0, 1, 6, 7, 12, 13, 19]
private def cols33_2 : Fin 7 → Fin 72 := ![0, 2, 3, 7, 8, 11, 17]
private def lMat33_2 : Fin 24 → Fin 7 → ℤ := ![![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![-1, 0, -1, 0, -1, 4, 0], ![0, 0, 0, 0, 0, 0, 1], ![-1, 0, -1, 0, -1, 4, 0], ![0, 0, 0, 0, 0, 0, 1], ![-1, 0, -1, 0, -1, 4, 0], ![0, 0, 0, 0, 0, 0, 1]]
private def invMat33_2 : Fin 7 → Fin 7 → ℤ := ![![66, 0, 0, 0, 2, -8, 0], ![-16, -8, -64, -8, 128, -8, -8], ![0, 129, 8, 1, -16, 1, 1], ![0, 0, 64, -1, 0, 0, -1], ![0, -16, 0, 32, 0, 0, 0], ![-16, 0, -16, 0, -16, 64, 0], ![0, 0, 0, 0, 0, 0, 16]]
private def mMat33_2 : Fin 7 → Fin 21 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 504, 0, 0, 0, 0, 0], ![0, 0, 126, 0, 0, 0, 0, 0, 126, 0, 0, 0, 0, 0, 126, 0, 0, 0, 126, 0, 0], ![0, 252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 252, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 63, 0, 0, 252, 0, 0, 63, 0, 0, 0, 0, 0, 63, 0, 0, 0, 63, 0, 0], ![0, 4, 12, 64, 0, 16, 0, 4, 12, 64, 0, 16, 0, 132, 12, 72, 0, 4, 12, 64, 16], ![0, 64, 3, 16, 0, 4, 0, 64, 3, 16, 0, 4, 0, 96, 3, 144, 0, 64, 3, 16, 4], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 252, 0, 0, 0, 0, 0, 0, 0, 0, 252]]
private def rows33_3 : Fin 3 → Fin 24 := ![0, 6, 12]
private def cols33_3 : Fin 3 → Fin 72 := ![0, 2, 8]
private def lMat33_3 : Fin 24 → Fin 3 → ℤ := ![![1, 0, 0], ![1, 0, 0], ![1, 0, 0], ![1, 0, 0], ![1, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 1, 0], ![0, 1, 0], ![0, 1, 0], ![0, 1, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1], ![0, 0, 1], ![0, 0, 1], ![0, 0, 1], ![0, 0, 1], ![-1, -1, 3], ![-1, -1, 3], ![-1, -1, 3], ![-1, -1, 3], ![-1, -1, 3], ![-1, -1, 3]]
private def invMat33_3 : Fin 3 → Fin 3 → ℤ := ![![12465, -16335, -531], ![-19500, 36852, 132], ![-768, -1536, 3072]]
private def mMat33_3 : Fin 3 → Fin 7 → ℤ := ![![0, 0, 0, 0, 0, 6, 0], ![0, 3, 0, 0, 0, 3, 0], ![0, 1, 0, 1, 0, 3, 1]]
private def rows33_4 : Fin 2 → Fin 24 := ![0, 6]
private def cols33_4 : Fin 2 → Fin 72 := ![0, 2]
private def lMat33_4 : Fin 24 → Fin 2 → ℤ := ![![1, 0], ![1, 0], ![1, 0], ![1, 0], ![1, 0], ![1, 0], ![0, 1], ![0, 1], ![0, 1], ![0, 1], ![0, 1], ![0, 1], ![1, 0], ![1, 0], ![1, 0], ![1, 0], ![1, 0], ![1, 0], ![2, -1], ![2, -1], ![2, -1], ![2, -1], ![2, -1], ![2, -1]]
private def invMat33_4 : Fin 2 → Fin 2 → ℤ := ![![-107667, 82530], ![223524, -151704]]
private def mMat33_4 : Fin 2 → Fin 3 → ℤ := ![![0, 0, 2], ![1, 0, 1]]

private theorem sum_support4 {n : ℕ} (g f : Fin n → ℤ) (a₁ a₂ a₃ a₄ : Fin n)
    (hd : a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₁ ≠ a₄ ∧ a₂ ≠ a₃ ∧ a₂ ≠ a₄ ∧ a₃ ≠ a₄)
    (hz : ∀ q : Fin n, q ≠ a₁ → q ≠ a₂ → q ≠ a₃ → q ≠ a₄ → g q = 0) :
    (∑ q : Fin n, if g q = 0 then 0 else g q * f q) =
      g a₁ * f a₁ + g a₂ * f a₂ + g a₃ * f a₃ + g a₄ * f a₄ := by
  have heq : (∑ q : Fin n, if g q = 0 then 0 else g q * f q) = ∑ q : Fin n, g q * f q := by
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h <;> simp [h]
  rw [heq]
  have hsub : (∑ q : Fin n, g q * f q) =
      ∑ q ∈ ({a₁, a₂, a₃, a₄} : Finset (Fin n)), g q * f q := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro q _ hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    rw [hz q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2, zero_mul]
  rw [hsub, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  · simp [hd.2.2.2.2.2]
  · simp [hd.2.2.2.1, hd.2.2.2.2.1]
  · simp [hd.1, hd.2.1, hd.2.2.1]

private def v33Cols1 : Fin 21 → Fin 21 → ℤ := ![![262143, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 262143, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 262143, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 262143, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 262143, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 262143, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 524286, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 524286, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 524286, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 524286, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 524286, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 524286, 0, 0, 0, 0, 0, 0], ![1, 2, 4, 32, 65536, 8, 64, 8192, 256, 32768, 4096, 128, 16384, 2048, 512, 2, 8, 8192, 32768, 128, 512], ![16, 32, 64, 512, 4, 128, 1024, 131072, 4096, 2, 65536, 2048, 1, 32768, 8192, 32, 128, 131072, 2, 2048, 8192], ![4096, 8192, 16384, 131072, 1024, 32768, 1, 128, 4, 512, 64, 2, 256, 32, 8, 8192, 32768, 128, 512, 2, 8], ![65536, 131072, 1, 8, 16384, 2, 16, 2048, 64, 8192, 1024, 32, 4096, 512, 128, 131072, 2, 2048, 8192, 32, 128], ![64, 128, 256, 2048, 16, 512, 4096, 2, 16384, 8, 1, 8192, 4, 131072, 32768, 128, 512, 2, 8, 8192, 32768], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 524286, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 524286, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 524286, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 524286]]

private theorem v33Cols1_eq :
    ∀ a x : Fin 21, v33Cols1 a x = jointVNum 3 2 (by decide) (rows33_1 a) (cols33_1 x) := by
  decide

private theorem intMatMul_one_left {m n : ℕ} (B : Fin m → Fin n → ℤ) :
    intMatMul (fun a b : Fin m => if a = b then (1 : ℤ) else 0) B = B := by
  ext i j
  rw [intMatMul_eq]
  have ht : ∀ t : Fin m, (if i = t then (1 : ℤ) else 0) * B t j = if t = i then B i j else 0 := by
    intro t; by_cases h : t = i
    · subst h; simp
    · have h' : i ≠ t := fun hn => h hn.symm
      simp [h, h']
  rw [Finset.sum_congr rfl fun t _ => ht t, Finset.sum_ite_eq']
  simp

private theorem v33_hnb : ∀ i : Fin 24, (∀ p : Fin 21, rows33_1 p ≠ i) → ∀ j : Fin 72,
    (4 : ℤ) * jointVNum 3 2 (by decide) i j =
      ∑ q : Fin 21, if lMat33_1 i q = 0 then 0 else lMat33_1 i q * jointVNum 3 2 (by decide) (rows33_1 q) j := by
  have h17 : ∀ (a : Fin 8) (b : Fin 9),
      (4 : ℤ) * jointVNum 3 2 (by decide) 17 ⟨a.val * 9 + b.val, by have := a.isLt; have := b.isLt; omega⟩ =
        1 * jointVNum 3 2 (by decide) 2 ⟨a.val * 9 + b.val, by have := a.isLt; have := b.isLt; omega⟩ +
        1 * jointVNum 3 2 (by decide) 8 ⟨a.val * 9 + b.val, by have := a.isLt; have := b.isLt; omega⟩ +
        1 * jointVNum 3 2 (by decide) 14 ⟨a.val * 9 + b.val, by have := a.isLt; have := b.isLt; omega⟩ +
        1 * jointVNum 3 2 (by decide) 20 ⟨a.val * 9 + b.val, by have := a.isLt; have := b.isLt; omega⟩ := by
    decide
  have h18 : ∀ (a : Fin 8) (b : Fin 9),
      (4 : ℤ) * jointVNum 3 2 (by decide) 18 ⟨a.val * 9 + b.val, by have := a.isLt; have := b.isLt; omega⟩ =
        (-4 : ℤ) * jointVNum 3 2 (by decide) 0 ⟨a.val * 9 + b.val, by have := a.isLt; have := b.isLt; omega⟩ +
        (-4 : ℤ) * jointVNum 3 2 (by decide) 6 ⟨a.val * 9 + b.val, by have := a.isLt; have := b.isLt; omega⟩ +
        (-4 : ℤ) * jointVNum 3 2 (by decide) 12 ⟨a.val * 9 + b.val, by have := a.isLt; have := b.isLt; omega⟩ +
        (16 : ℤ) * jointVNum 3 2 (by decide) 15 ⟨a.val * 9 + b.val, by have := a.isLt; have := b.isLt; omega⟩ := by
    decide
  have h22 : ∀ (a : Fin 8) (b : Fin 9),
      (4 : ℤ) * jointVNum 3 2 (by decide) 22 ⟨a.val * 9 + b.val, by have := a.isLt; have := b.isLt; omega⟩ =
        (-4 : ℤ) * jointVNum 3 2 (by decide) 4 ⟨a.val * 9 + b.val, by have := a.isLt; have := b.isLt; omega⟩ +
        (-4 : ℤ) * jointVNum 3 2 (by decide) 10 ⟨a.val * 9 + b.val, by have := a.isLt; have := b.isLt; omega⟩ +
        (16 : ℤ) * jointVNum 3 2 (by decide) 13 ⟨a.val * 9 + b.val, by have := a.isLt; have := b.isLt; omega⟩ +
        (-4 : ℤ) * jointVNum 3 2 (by decide) 16 ⟨a.val * 9 + b.val, by have := a.isLt; have := b.isLt; omega⟩ := by
    decide
  intro i hi j
  have hi_cases : i = 17 ∨ i = 18 ∨ i = 22 := by revert i hi; decide
  let a : Fin 8 := ⟨j.val / 9, Nat.div_lt_of_lt_mul j.isLt⟩
  let b : Fin 9 := ⟨j.val % 9, Nat.mod_lt _ (by decide)⟩
  have hj_eq : (⟨a.val * 9 + b.val, by have := a.isLt; have := b.isLt; omega⟩ : Fin 72) = j := by
    apply Fin.ext; dsimp only [a, b]; rw [mul_comm (j.val / 9) 9, Nat.div_add_mod]
  rcases hi_cases with rfl | rfl | rfl
  · rw [sum_support4 _ _ 2 8 14 18 (by decide) (by decide)]
    have hV := h17 a b; rw [hj_eq] at hV; exact hV
  · rw [sum_support4 _ _ 0 6 12 15 (by decide) (by decide)]
    have hV := h18 a b; rw [hj_eq] at hV; exact hV
  · rw [sum_support4 _ _ 4 10 13 16 (by decide) (by decide)]
    have hV := h22 a b; rw [hj_eq] at hV; exact hV

private theorem joint33_h1 :
    jointBitModKer 3 (2 + 1) ^ 1 =
      jointUMat 3 2 * (scaledZ (4 : ℚ) lMat33_1 *
        (scaledZ (1 : ℚ) (fun a b : Fin 21 => if a = b then (1 : ℤ) else 0) *
         scaledZ (jointDenom 3 (2 + 1) : ℚ) (fun q j => jointVNum 3 2 (by decide) (rows33_1 q) j))) :=
  jointCascadeBase (K := 3) (M := 2) (by decide) (by decide) lMat33_1 4 (by decide) rows33_1
    (by decide) v33_hnb

private theorem joint33_h2 :
    jointBitModKer 3 (2 + 1) ^ 2 =
      jointUMat 3 2 * (scaledZ (1 : ℚ) lMat33_2 *
        (scaledZ ((504 * 1 : ℤ) : ℚ) (intMatMul mMat33_2 fun a b => if a = b then 1 else 0) *
         scaledZ (jointDenom 3 (2 + 1) : ℚ) (fun q j => jointVNum 3 2 (by decide) (rows33_1 q) j))) :=
  jointCascadeStep (K := 3) (M := 2) (by decide) (by decide) q32Table q32Table_eq
    rows33_1 lMat33_1 4 (by decide) _ 1 lMat33_2 mMat33_2 504 2 (by decide) (by decide) (by decide)
    (by decide) joint33_h1

private theorem joint33_h3 :
    jointBitModKer 3 (2 + 1) ^ 3 =
      jointUMat 3 2 * (scaledZ (1 : ℚ) lMat33_3 *
        (scaledZ ((6 * (504 * 1) : ℤ) : ℚ) (intMatMul mMat33_3 (intMatMul mMat33_2 fun a b => if a = b then 1 else 0)) *
         scaledZ (jointDenom 3 (2 + 1) : ℚ) (fun q j => jointVNum 3 2 (by decide) (rows33_1 q) j))) :=
  jointCascadeStep (K := 3) (M := 2) (by decide) (by decide) q32Table q32Table_eq
    rows33_1 lMat33_2 1 (by decide) _ 504 lMat33_3 mMat33_3 6 42 (by decide) (by decide) (by decide)
    (by decide) joint33_h2

private theorem joint33_h4 :
    jointBitModKer 3 (2 + 1) ^ 4 =
      jointUMat 3 2 * (scaledZ (1 : ℚ) lMat33_4 *
        (scaledZ ((2 * (6 * (504 * 1)) : ℤ) : ℚ)
          (intMatMul mMat33_4 (intMatMul mMat33_3 (intMatMul mMat33_2 fun a b => if a = b then 1 else 0))) *
         scaledZ (jointDenom 3 (2 + 1) : ℚ) (fun q j => jointVNum 3 2 (by decide) (rows33_1 q) j))) :=
  jointCascadeStep (K := 3) (M := 2) (by decide) (by decide) q32Table q32Table_eq
    rows33_1 lMat33_3 1 (by decide) _ 3024 lMat33_4 mMat33_4 2 126 (by decide) (by decide) (by decide)
    (by decide) joint33_h3

theorem jointBitModKer_33_strict_nilpotent :
    ((jointBitModKer 3 3 ^ 0).rank = 72) ∧
    ((jointBitModKer 3 3 ^ 1).rank = 21) ∧
    ((jointBitModKer 3 3 ^ 2).rank = 7) ∧
    ((jointBitModKer 3 3 ^ 3).rank = 3) ∧
    ((jointBitModKer 3 3 ^ 4).rank = 2) ∧
    ((jointBitModKer 3 3 ^ 5).rank = 1) ∧
    ((∀ t ≤ 4, (jointBitModKer 3 3 - outerOne (jointPiVec 3 3)) ^ t ≠ 0) ∧
     (jointBitModKer 3 3 - outerOne (jointPiVec 3 3)) ^ 5 = 0) := by
  have hvc1 : (fun a x => jointVNum 3 2 (by decide) (rows33_1 a) (cols33_1 x)) = v33Cols1 :=
    funext fun a => funext fun x => (v33Cols1_eq a x).symm
  have hvc2 : (fun a x => jointVNum 3 2 (by decide) (rows33_1 a) (cols33_2 x)) =
      (fun a x => v33Cols1 a ((![0, 2, 3, 7, 8, 9, 14] : Fin 7 → Fin 21) x)) := by
    have hidx : ∀ x : Fin 7, cols33_2 x = cols33_1 ((![0, 2, 3, 7, 8, 9, 14] : Fin 7 → Fin 21) x) := by decide
    ext a x; rw [hidx x, v33Cols1_eq]
  have hvc3 : (fun a x => jointVNum 3 2 (by decide) (rows33_1 a) (cols33_3 x)) =
      (fun a x => v33Cols1 a ((![0, 2, 8] : Fin 3 → Fin 21) x)) := by
    have hidx : ∀ x : Fin 3, cols33_3 x = cols33_1 ((![0, 2, 8] : Fin 3 → Fin 21) x) := by decide
    ext a x; rw [hidx x, v33Cols1_eq]
  have hvc4 : (fun a x => jointVNum 3 2 (by decide) (rows33_1 a) (cols33_4 x)) =
      (fun a x => v33Cols1 a ((![0, 2] : Fin 2 → Fin 21) x)) := by
    have hidx : ∀ x : Fin 2, cols33_4 x = cols33_1 ((![0, 2] : Fin 2 → Fin 21) x) := by decide
    ext a x; rw [hidx x, v33Cols1_eq]
  have hr0 : (jointBitModKer 3 3 ^ 0).rank = 72 := by simp
  have hr1 : (jointBitModKer 3 3 ^ 1).rank = 21 :=
    jointCascadeRank (by decide) rows33_1 lMat33_1 4 (by decide) _ 1 (by decide) rows33_1 cols33_1
      invMat33_1 8388576 (by decide) (by decide) (by rw [hvc1, intMatMul_one_left]; decide) joint33_h1
  have hr2 : (jointBitModKer 3 3 ^ 2).rank = 7 :=
    jointCascadeRank (by decide) rows33_1 lMat33_2 1 (by decide) _ 504 (by decide) rows33_2 cols33_2
      invMat33_2 2113921152 (by decide) (by decide) (by rw [hvc2]; decide) joint33_h2
  have hr3 : (jointBitModKer 3 3 ^ 3).rank = 3 :=
    jointCascadeRank (by decide) rows33_1 lMat33_3 1 (by decide) _ 3024 (by decide) rows33_3 cols33_3
      invMat33_3 202936430592 (by decide) (by decide) (by rw [hvc3]; decide) joint33_h3
  have hr4 : (jointBitModKer 3 3 ^ 4).rank = 2 :=
    jointCascadeRank (by decide) rows33_1 lMat33_4 1 (by decide) _ 6048 (by decide) rows33_4 cols33_4
      invMat33_4 811745722368 (by decide) (by decide) (by rw [hvc4]; decide) joint33_h4
  rcases jointBitModKer_collapse_all_KM 3 3 (by decide) (by decide) with
    ⟨_, hrow, _, hsum, hvec, hpow, hnil⟩
  have hr5 : (jointBitModKer 3 3 ^ 5).rank = 1 := by
    have hpow5 : jointBitModKer 3 3 ^ 5 = outerOne (jointPiVec 3 3) := hpow
    rw [hpow5]
    exact rank_one_of_outerOne (by decide) _ hsum
  refine ⟨hr0, hr1, hr2, hr3, hr4, hr5, ?_, ?_⟩
  · intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · rw [pow_zero]; intro h0
      have := congrArg (fun M => M ⟨0, by decide⟩ ⟨0, by decide⟩) h0
      norm_num at this
    · have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
      rcases ht_cases with rfl | rfl | rfl | rfl
      · exact pow_sub_ne_zero_of_rank_ge_two hrow hsum hvec (by decide) (hr1.symm ▸ by decide)
      · exact pow_sub_ne_zero_of_rank_ge_two hrow hsum hvec (by decide) (hr2.symm ▸ by decide)
      · exact pow_sub_ne_zero_of_rank_ge_two hrow hsum hvec (by decide) (hr3.symm ▸ by decide)
      · exact pow_sub_ne_zero_of_rank_ge_two hrow hsum hvec (by decide) (hr4.symm ▸ by decide)
  · simpa using hnil

/-!
## §3.2 One-Step Flush Collapse (`v ≥ K`) & Pre-Flush `(6,3)` Cluster Partitions (`[FN1] + [FT1]`)
-/

private theorem twoAdicCollatzStep_bijective (K : ℕ) (hK : 1 ≤ K) :
    let finv : Fin (2 ^ (K - 1)) → Fin (2 ^ (K - 1)) := fun i₂ =>
      ⟨((3 * (2 * i₂.val + 1) + 1) % 2 ^ K) / 2, by
        have h2K : 2 ^ K = 2 * 2 ^ (K - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ']
        have hlt : (3 * (2 * i₂.val + 1) + 1) % 2 ^ K < 2 * 2 ^ (K - 1) := by
          rw [← h2K]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
        exact Nat.div_lt_of_lt_mul hlt⟩
    Function.Bijective finv ∧
    (∀ i₂ : Fin (2 ^ (K - 1)), 2 * (finv i₂).val = (3 * (2 * i₂.val + 1) + 1) % 2 ^ K) := by
  intro finv
  have hinj : Function.Injective finv := by
    have hinj_le : ∀ a b : Fin (2 ^ (K - 1)), a.val ≤ b.val → finv a = finv b → a = b := by
      intro a b hle hab
      have hdiv : ((3 * (2 * a.val + 1) + 1) % 2 ^ K) / 2 =
          ((3 * (2 * b.val + 1) + 1) % 2 ^ K) / 2 := congrArg Fin.val hab
      have hev : ∀ u : ℕ, ((3 * (2 * u + 1) + 1) % 2 ^ K) % 2 = 0 := fun u => by
        have hd2 : 2 ∣ 2 ^ K := ⟨2 ^ (K - 1), by conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ']⟩
        rw [Nat.mod_mod_of_dvd _ hd2]; omega
      have hmod : (3 * (2 * a.val + 1) + 1) % 2 ^ K = (3 * (2 * b.val + 1) + 1) % 2 ^ K := by
        have h1 := Nat.div_add_mod ((3 * (2 * a.val + 1) + 1) % 2 ^ K) 2
        have h2 := Nat.div_add_mod ((3 * (2 * b.val + 1) + 1) % 2 ^ K) 2
        rw [hev a.val, add_zero] at h1; rw [hev b.val, add_zero] at h2
        omega
      have hdiff : (3 * (2 * b.val + 1) + 1) - (3 * (2 * a.val + 1) + 1) = 2 * (3 * (b.val - a.val)) := by
        omega
      have hdvd : 2 ^ K ∣ 2 * (3 * (b.val - a.val)) := by
        rw [← hdiff]; exact (Nat.modEq_iff_dvd' (by omega)).mp hmod
      have h2K : 2 ^ K = 2 * 2 ^ (K - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ']
      rw [h2K] at hdvd
      have hdvd1 : 2 ^ (K - 1) ∣ 3 * (b.val - a.val) :=
        (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
      have hcop : Nat.Coprime (2 ^ (K - 1)) 3 := (by decide : Nat.Coprime 2 3).pow_left (K - 1)
      have hdvd2 : 2 ^ (K - 1) ∣ b.val - a.val := hcop.dvd_of_dvd_mul_left hdvd1
      have hzero : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
      exact Fin.ext (by omega)
    intro a b hab
    rcases le_total a.val b.val with hle | hle
    · exact hinj_le a b hle hab
    · exact (hinj_le b a hle hab.symm).symm
  have hbij : Function.Bijective finv := (Fintype.bijective_iff_injective_and_card finv).mpr ⟨hinj, rfl⟩
  refine ⟨hbij, fun i₂ => ?_⟩
  have hd2 : 2 ∣ 2 ^ K := ⟨2 ^ (K - 1), by conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ']⟩
  have hev : ((3 * (2 * i₂.val + 1) + 1) % 2 ^ K) % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd _ hd2]; omega
  have hdm := Nat.div_add_mod ((3 * (2 * i₂.val + 1) + 1) % 2 ^ K) 2
  rw [hev, add_zero] at hdm
  exact hdm

private theorem sum_twoAdicStepKer {K : ℕ} (hK : 1 ≤ K) {s₂ : ℕ} (hs2 : s₂ % 2 = 1)
    (fv : ℕ → ℚ) (ftail : ℚ) :
    (∑ i₂ : Fin (2 ^ (K - 1)),
      let y₂ := 3 * (2 * i₂.val + 1) + 1
      let v₂ := twoValBounded (K + 4) y₂
      if v₂ < K then
        if s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) then fv v₂ else 0
      else ftail) =
    ftail + ∑ v ∈ Finset.Ico 1 K, fv v := by
  have hstep := twoAdicCollatzStep_bijective K hK
  let finv : Fin (2 ^ (K - 1)) → Fin (2 ^ (K - 1)) := fun i₂ =>
    ⟨((3 * (2 * i₂.val + 1) + 1) % 2 ^ K) / 2, by
      have h2K : 2 ^ K = 2 * 2 ^ (K - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ']
      have hlt : (3 * (2 * i₂.val + 1) + 1) % 2 ^ K < 2 * 2 ^ (K - 1) := by
        rw [← h2K]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      exact Nat.div_lt_of_lt_mul hlt⟩
  let ef := Equiv.ofBijective finv hstep.1
  have hf_val := hstep.2
  rw [← Fintype.sum_equiv ef.symm
    (fun e =>
      let y₂ := 3 * (2 * (ef.symm e).val + 1) + 1
      let v₂ := twoValBounded (K + 4) y₂
      if v₂ < K then
        if s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) then fv v₂ else 0
      else ftail)
    (fun i₂ =>
      let y₂ := 3 * (2 * i₂.val + 1) + 1
      let v₂ := twoValBounded (K + 4) y₂
      if v₂ < K then
        if s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) then fv v₂ else 0
      else ftail)
    (fun _ => rfl)]
  let ev_fn : ℕ → ℕ := fun v => 2 ^ (v - 1) * (s₂ % 2 ^ (K - v))
  have hev_prop : ∀ v ∈ Finset.Ico 1 K,
      0 < ev_fn v ∧ ev_fn v < 2 ^ (K - 1) ∧ twoVal (2 * ev_fn v) = v ∧
        (2 * ev_fn v) / 2 ^ v = s₂ % 2 ^ (K - v) := by
    intro v hv
    have hv1 : 1 ≤ v := (Finset.mem_Ico.mp hv).1
    have hvK : v < K := (Finset.mem_Ico.mp hv).2
    have hm_lt : s₂ % 2 ^ (K - v) < 2 ^ (K - v) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hpow_mul : 2 ^ (v - 1) * 2 ^ (K - v) = 2 ^ (K - 1) := by
      rw [← pow_add, show v - 1 + (K - v) = K - 1 by omega]
    have hlt : ev_fn v < 2 ^ (K - 1) := by
      dsimp only [ev_fn]
      calc 2 ^ (v - 1) * (s₂ % 2 ^ (K - v))
          < 2 ^ (v - 1) * 2 ^ (K - v) := Nat.mul_lt_mul_of_pos_left hm_lt (Nat.two_pow_pos _)
        _ = 2 ^ (K - 1) := hpow_mul
    have h2eq : 2 * ev_fn v = 2 ^ v * (s₂ % 2 ^ (K - v)) := by
      dsimp only [ev_fn]
      calc 2 * (2 ^ (v - 1) * (s₂ % 2 ^ (K - v)))
          = (2 * 2 ^ (v - 1)) * (s₂ % 2 ^ (K - v)) := by ring
        _ = 2 ^ v * (s₂ % 2 ^ (K - v)) := by
            rw [show 2 * 2 ^ (v - 1) = 2 ^ v by conv_rhs => rw [← Nat.sub_add_cancel hv1, pow_succ']]
    have hodd : (s₂ % 2 ^ (K - v)) % 2 = 1 := by
      have hd2 : 2 ∣ 2 ^ (K - v) := ⟨2 ^ (K - v - 1), by
        conv_lhs => rw [show K - v = (K - v - 1) + 1 by omega, pow_succ']⟩
      rw [Nat.mod_mod_of_dvd _ hd2]; exact hs2
    have hpos_m : 0 < s₂ % 2 ^ (K - v) := by omega
    have hpos_ev : 0 < ev_fn v := Nat.mul_pos (Nat.two_pow_pos _) hpos_m
    have htv : twoVal (2 * ev_fn v) = v := by
      rw [h2eq]
      have h2e_pos : 0 < 2 ^ v * (s₂ % 2 ^ (K - v)) := by positivity
      have hle1 : v ≤ twoVal (2 ^ v * (s₂ % 2 ^ (K - v))) :=
        (pow2_dvd_iff_twoVal h2e_pos).mp ⟨_, rfl⟩
      have hlt1 : twoVal (2 ^ v * (s₂ % 2 ^ (K - v))) < v + 1 := by
        by_contra hcon
        have hdvd := (pow2_dvd_iff_twoVal h2e_pos).mpr (show v + 1 ≤ twoVal (2 ^ v * (s₂ % 2 ^ (K - v))) by omega)
        have h2m : 2 ^ v * 2 ∣ 2 ^ v * (s₂ % 2 ^ (K - v)) := by rwa [← pow_succ]
        have hd2 := (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos v)).mp h2m
        omega
      omega
    refine ⟨hpos_ev, hlt, htv, ?_⟩
    rw [h2eq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos v)]
  have hval_split : ∀ e : Fin (2 ^ (K - 1)),
      (let y₂ := 3 * (2 * (ef.symm e).val + 1) + 1
       let v₂ := twoValBounded (K + 4) y₂
       if v₂ < K then
         if s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) then fv v₂ else 0
       else ftail) =
      (if e.val = 0 then ftail else 0) +
      ∑ v ∈ Finset.Ico 1 K, if e.val = ev_fn v then fv v else 0 := by
    intro e
    dsimp only
    let i₂ := ef.symm e
    let y₂ := 3 * (2 * i₂.val + 1) + 1
    let v₂ := twoValBounded (K + 4) y₂
    have hy₂_pos : 0 < y₂ := by positivity
    have hv₂_eq : v₂ = twoVal y₂ := twoValBounded_three_mul_odd i₂.isLt
    have hy₂_mod : y₂ % 2 ^ K = 2 * e.val := by
      have hfe := hf_val i₂
      have hfinv : finv i₂ = e := Equiv.apply_symm_apply ef e
      change 2 * (finv i₂).val = y₂ % 2 ^ K at hfe
      rw [hfinv] at hfe
      exact hfe.symm
    by_cases he0 : e.val = 0
    · have hnot_mem : ∀ v ∈ Finset.Ico 1 K, e.val ≠ ev_fn v := fun v hv hEq => by
        have := (hev_prop v hv).1; omega
      have hsum_zero : (∑ v ∈ Finset.Ico 1 K, if e.val = ev_fn v then fv v else 0) = 0 :=
        Finset.sum_eq_zero fun v hv => by simp [hnot_mem v hv]
      have h2K_dvd : 2 ^ K ∣ y₂ := Nat.dvd_of_mod_eq_zero (by rw [hy₂_mod, he0])
      have hv₂_ge : ¬ v₂ < K := by
        have := (pow2_dvd_iff_twoVal hy₂_pos).mp h2K_dvd
        omega
      have hsum0 : (∑ v ∈ Finset.Ico 1 K, if 0 = ev_fn v then fv v else 0) = 0 := by
        simpa [he0] using hsum_zero
      change (if v₂ < K then _ else ftail) = (if e.val = 0 then ftail else 0) + _
      simp [hv₂_ge, he0, hsum0]
    · have he_pos : 0 < 2 * e.val := by omega
      have he_lt : 2 * e.val < 2 ^ K := by
        have h2K : 2 ^ K = 2 * 2 ^ (K - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ']
        rw [h2K]; have := e.isLt; omega
      have hdvd_mod : ∀ m : ℕ, m ≤ K → (2 ^ m ∣ y₂ ↔ 2 ^ m ∣ 2 * e.val) := by
        intro m hm
        have hdm := (Nat.div_add_mod y₂ (2 ^ K)).symm
        rw [hy₂_mod] at hdm
        have h2m_dvd_K : 2 ^ m ∣ 2 ^ K := Nat.pow_dvd_pow 2 hm
        constructor
        · intro h; rw [hdm] at h; exact (Nat.dvd_add_right (dvd_mul_of_dvd_left h2m_dvd_K _)).mp h
        · intro h; rw [hdm]; exact Nat.dvd_add (dvd_mul_of_dvd_left h2m_dvd_K _) h
      have hnd_K : ¬ (2 ^ K ∣ 2 * e.val) := Nat.not_dvd_of_pos_of_lt he_pos he_lt
      have hv₂_lt : v₂ < K := by
        by_contra hcon
        exact hnd_K ((hdvd_mod K le_rfl).mp ((pow2_dvd_iff_twoVal hy₂_pos).mpr (by omega)))
      have hv₂_eq_e : v₂ = twoVal (2 * e.val) := by
        rw [hv₂_eq]
        have h1 : twoVal y₂ ≤ twoVal (2 * e.val) := by
          have := (hdvd_mod v₂ hv₂_lt.le).mp ((pow2_dvd_iff_twoVal hy₂_pos).mpr hv₂_eq.le)
          rw [← hv₂_eq]; exact (pow2_dvd_iff_twoVal he_pos).mp this
        have h2 : twoVal (2 * e.val) ≤ twoVal y₂ := by
          have hle_K : twoVal (2 * e.val) ≤ K := by
            by_contra hcon; exact hnd_K ((pow2_dvd_iff_twoVal he_pos).mpr (by omega))
          exact (pow2_dvd_iff_twoVal hy₂_pos).mp ((hdvd_mod _ hle_K).mpr ((pow2_dvd_iff_twoVal he_pos).mpr le_rfl))
        omega
      have hy₂_ev : y₂ % 2 = 0 := by dsimp only [y₂]; omega
      have hv₂_pos : 1 ≤ v₂ := by rw [hv₂_eq, twoVal_even hy₂_pos.ne' hy₂_ev]; omega
      have hv₂_mem : v₂ ∈ Finset.Ico 1 K := Finset.mem_Ico.mpr ⟨hv₂_pos, hv₂_lt⟩
      have hq2_eq : (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) = (2 * e.val) / 2 ^ v₂ := by
        have hdm := (Nat.div_add_mod y₂ (2 ^ K)).symm
        rw [hy₂_mod] at hdm
        have hsp : 2 ^ K = 2 ^ v₂ * 2 ^ (K - v₂) := by rw [← pow_add, Nat.add_sub_cancel' hv₂_lt.le]
        have h2v_dvd : 2 ^ v₂ ∣ 2 * e.val := (hdvd_mod v₂ hv₂_lt.le).mp ((pow2_dvd_iff_twoVal hy₂_pos).mpr hv₂_eq.le)
        rcases h2v_dvd with ⟨r, hr⟩
        have hr_lt : r < 2 ^ (K - v₂) := by
          have : 2 ^ v₂ * r < 2 ^ v₂ * 2 ^ (K - v₂) := by rw [← hr, ← hsp]; exact he_lt
          exact Nat.lt_of_mul_lt_mul_left this
        have hdiv_e : (2 * e.val) / 2 ^ v₂ = r := by rw [hr, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
        have hdiv_y : y₂ / 2 ^ v₂ = 2 ^ (K - v₂) * (y₂ / 2 ^ K) + r := by
          have h1 : y₂ = 2 ^ v₂ * (2 ^ (K - v₂) * (y₂ / 2 ^ K) + r) := by
            (conv_lhs => rw [hdm]); rw [hsp, hr]; ring
          (conv_lhs => rw [h1])
          rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
        rw [hdiv_y, hdiv_e, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr_lt]
      have hsum_v : (∑ v ∈ Finset.Ico 1 K, if e.val = ev_fn v then fv v else 0) =
          if e.val = ev_fn v₂ then fv v₂ else 0 := by
        have ht : ∀ v ∈ Finset.Ico 1 K, (if e.val = ev_fn v then fv v else 0) =
            if v = v₂ then (if e.val = ev_fn v₂ then fv v₂ else 0) else 0 := by
          intro v hv
          by_cases hvv : v = v₂
          · subst hvv; simp
          · have hne_ev : e.val ≠ ev_fn v := fun hEq => by
              have htv := (hev_prop v hv).2.2.1
              rw [← hEq, ← hv₂_eq_e] at htv
              exact hvv htv.symm
            simp [hvv, hne_ev]
        rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq']
        simp [hv₂_mem]
      have heq_iff : (s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂)) ↔ e.val = ev_fn v₂ := by
        rw [hq2_eq]
        constructor
        · intro h
          have h2v : 2 ^ v₂ ∣ 2 * e.val := (hdvd_mod v₂ hv₂_lt.le).mp ((pow2_dvd_iff_twoVal hy₂_pos).mpr hv₂_eq.le)
          have h2eq : 2 * e.val = 2 ^ v₂ * ((2 * e.val) / 2 ^ v₂) := (Nat.mul_div_cancel' h2v).symm
          rw [← h] at h2eq
          have h2ev : 2 * ev_fn v₂ = 2 ^ v₂ * (s₂ % 2 ^ (K - v₂)) := by
            dsimp only [ev_fn]
            calc 2 * (2 ^ (v₂ - 1) * (s₂ % 2 ^ (K - v₂)))
                = (2 * 2 ^ (v₂ - 1)) * (s₂ % 2 ^ (K - v₂)) := by ring
              _ = 2 ^ v₂ * (s₂ % 2 ^ (K - v₂)) := by
                  rw [show 2 * 2 ^ (v₂ - 1) = 2 ^ v₂ by conv_rhs => rw [← Nat.sub_add_cancel hv₂_pos, pow_succ']]
          omega
        · intro h; rw [h, (hev_prop v₂ hv₂_mem).2.2.2]
      have hv_lt' : twoValBounded (K + 4) (3 * (2 * (ef.symm e).val + 1) + 1) < K := hv₂_lt
      simp only [he0, ↓reduceIte, zero_add, hsum_v, hv_lt']
      change (if s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) then fv v₂ else 0) = _
      exact if_congr heq_iff rfl rfl
  rw [Finset.sum_congr rfl fun e _ => hval_split e, Finset.sum_add_distrib]
  have hsum0 : (∑ e : Fin (2 ^ (K - 1)), if e.val = 0 then ftail else 0) = ftail := by
    let z0 : Fin (2 ^ (K - 1)) := ⟨0, Nat.two_pow_pos _⟩
    have ht : ∀ e : Fin (2 ^ (K - 1)), (if e.val = 0 then ftail else 0) =
        if e = z0 then ftail else 0 := fun e =>
      if_congr ⟨fun h => Fin.ext h, fun h => by rw [h]⟩ rfl rfl
    rw [Finset.sum_congr rfl fun e _ => ht e, Finset.sum_ite_eq']
    simp [Finset.mem_univ]
  have hsum_tail : (∑ e : Fin (2 ^ (K - 1)), ∑ v ∈ Finset.Ico 1 K,
      if e.val = ev_fn v then fv v else 0) = ∑ v ∈ Finset.Ico 1 K, fv v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hlt := (hev_prop v hv).2.1
    let ev0 : Fin (2 ^ (K - 1)) := ⟨ev_fn v, hlt⟩
    have ht : ∀ e : Fin (2 ^ (K - 1)), (if e.val = ev_fn v then fv v else 0) =
        if e = ev0 then fv v else 0 := fun e =>
      if_congr ⟨fun h => Fin.ext h, fun h => by rw [h]⟩ rfl rfl
    rw [Finset.sum_congr rfl fun e _ => ht e]; simp
  rw [hsum0, hsum_tail]

private theorem cond_true_eq {α : Type*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

private theorem cond_false_eq {α : Type*} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by simp [h]

private theorem jointBitModKer_colSum_proj {K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (i₃ : Fin (2 * 3 ^ (M - 1))) (j : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1)))) :
    (∑ i₂ : Fin (2 ^ (K - 1)), jointBitModKer K M ((jointProdEquiv K M hM) (i₂, i₃)) j) =
      krasikovFwdMat M i₃ ⟨j.val % (2 * 3 ^ (M - 1)), Nat.mod_lt _ (by positivity)⟩ := by
  let n₃ := 2 * 3 ^ (M - 1)
  let m₃ := 3 ^ M
  let inv2 := (m₃ + 1) / 2
  have hn_pos : 0 < n₃ := by positivity
  let s₂ := 2 * (j.val / n₃) + 1
  let s₃ := unitThreePowOfFin (j.val % n₃)
  let y₃ := (3 * unitThreePowOfFin i₃.val + 1) % m₃
  let fv : ℕ → ℚ := fun v =>
    if (y₃ * powModNat inv2 v m₃) % m₃ = s₃ then (1 / 2 : ℚ) ^ v else 0
  let ftail : ℚ := ((1 / 2 : ℚ) ^ (K - 1)) * (∑ t₀ ∈ Finset.range n₃,
      if (y₃ * powModNat inv2 (K + t₀) m₃) % m₃ = s₃ then ((2 ^ (n₃ - 1 - t₀) : ℕ) : ℚ) else 0) /
    ((2 ^ n₃ - 1 : ℕ) : ℚ)
  have hterm : ∀ i₂ : Fin (2 ^ (K - 1)),
      jointBitModKer K M ((jointProdEquiv K M hM) (i₂, i₃)) j =
      (let y₂ := 3 * (2 * i₂.val + 1) + 1
       let v₂ := twoValBounded (K + 4) y₂
       if v₂ < K then
         if s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) then fv v₂ else 0
       else ftail) := by
    intro i₂
    have hs_div : ((jointProdEquiv K M hM) (i₂, i₃)).val / n₃ = i₂.val := by
      change (i₂.val * n₃ + i₃.val) / n₃ = i₂.val
      rw [mul_comm i₂.val n₃, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt i₃.isLt, add_zero]
    have hs_mod : ((jointProdEquiv K M hM) (i₂, i₃)).val % n₃ = i₃.val := by
      change (i₂.val * n₃ + i₃.val) % n₃ = i₃.val
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i₃.isLt]
    unfold jointBitModKer scaledIntMat jointBitModKerNum
    simp only [Matrix.of_apply]
    change (((if twoValBounded (K + 4) (3 * (2 * ((jointProdEquiv K M hM (i₂, i₃)).val / n₃) + 1) + 1) < K then _ else _) : ℤ) : ℚ) /
        (jointDenom K M : ℚ) = _
    rw [hs_div, hs_mod]
    dsimp only [s₂, s₃, y₃, fv, ftail]
    have hden_eq : (jointDenom K M : ℚ) = ((2 ^ n₃ - 1 : ℕ) : ℚ) * ((2 : ℚ) ^ (K - 1)) := by
      unfold jointDenom
      have h1 : 1 ≤ 2 ^ n₃ := Nat.one_le_two_pow
      push_cast [Nat.cast_sub h1]; rfl
    have hdenn_ne : ((2 ^ n₃ - 1 : ℕ) : ℚ) ≠ 0 := by
      have : 1 < 2 ^ n₃ := Nat.one_lt_pow hn_pos.ne' (by decide)
      exact Nat.cast_ne_zero.mpr (by omega)
    have h2K1_ne : (2 : ℚ) ^ (K - 1) ≠ 0 := by positivity
    let y₂ := 3 * (2 * i₂.val + 1) + 1
    let v₂ := twoValBounded (K + 4) y₂
    change ((if v₂ < K then
          if s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) ∧
              s₃ = (y₃ * powModNat inv2 v₂ m₃) % m₃ then
            ((2 ^ n₃ - 1 : ℤ) * 2 ^ (K - 1 - v₂) : ℤ)
          else 0
        else
          ∑ t₀ ∈ Finset.range n₃,
            if (y₃ * powModNat inv2 (K + t₀) m₃) % m₃ = s₃ then (2 ^ (n₃ - 1 - t₀) : ℤ) else 0 : ℤ) : ℚ) /
        (jointDenom K M : ℚ) =
      if v₂ < K then
        if s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) then fv v₂ else 0
      else ftail
    by_cases hv : v₂ < K
    · rw [cond_true_eq hv, cond_true_eq hv]
      have hv_pos : 1 ≤ v₂ := by
        have hy₂_pos : 0 < y₂ := by positivity
        have hy₂_ev : y₂ % 2 = 0 := by dsimp only [y₂]; omega
        dsimp only [v₂]; rw [twoValBounded_three_mul_odd i₂.isLt, twoVal_even hy₂_pos.ne' hy₂_ev]; omega
      by_cases hc2 : s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂)
      · rw [cond_true_eq hc2]
        by_cases hc3 : (y₃ * powModNat inv2 v₂ m₃) % m₃ = s₃
        · have hboth : s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) ∧
              s₃ = (y₃ * powModNat inv2 v₂ m₃) % m₃ := ⟨hc2, hc3.symm⟩
          rw [cond_true_eq hboth]
          dsimp only [fv]
          rw [cond_true_eq hc3, hden_eq]
          have h1 : 1 ≤ 2 ^ n₃ := Nat.one_le_two_pow
          push_cast [Nat.cast_sub h1]
          have hdenq : ((2 : ℚ) ^ n₃ - 1) ≠ 0 := by simpa [Nat.cast_sub h1] using hdenn_ne
          have h2q : ((2 : ℚ) ^ v₂) * ((2 : ℚ) ^ (K - 1 - v₂)) = ((2 : ℚ) ^ (K - 1)) := by
            exact_mod_cast (show 2 ^ v₂ * 2 ^ (K - 1 - v₂) = 2 ^ (K - 1) by
              rw [← pow_add, Nat.add_sub_cancel' (by omega)])
          rw [one_div, inv_pow]; field_simp [hdenq, h2K1_ne]; rw [mul_comm, h2q]
        · have hnot : ¬ (s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) ∧
              s₃ = (y₃ * powModNat inv2 v₂ m₃) % m₃) := fun h => hc3 h.2.symm
          rw [cond_false_eq hnot]
          dsimp only [fv]
          rw [cond_false_eq hc3]
          exact zero_div _
      · have hnot : ¬ (s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) ∧
            s₃ = (y₃ * powModNat inv2 v₂ m₃) % m₃) := fun h => hc2 h.1
        rw [cond_false_eq hnot, cond_false_eq hc2]
        exact zero_div _
    · rw [cond_false_eq hv, cond_false_eq hv, hden_eq, Int.cast_sum]
      have hcast : (∑ t₀ ∈ Finset.range n₃,
            ((if (y₃ * powModNat inv2 (K + t₀) m₃) % m₃ = s₃ then (2 ^ (n₃ - 1 - t₀) : ℤ) else 0 : ℤ) : ℚ)) =
          ∑ t₀ ∈ Finset.range n₃,
            if (y₃ * powModNat inv2 (K + t₀) m₃) % m₃ = s₃ then ((2 ^ (n₃ - 1 - t₀) : ℕ) : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun t₀ _ => ?_; split_ifs <;> simp
      rw [hcast]
      dsimp only [ftail]
      rw [one_div, inv_pow]; field_simp [hdenn_ne, h2K1_ne]
  rw [Finset.sum_congr rfl fun i₂ _ => hterm i₂, sum_twoAdicStepKer hK (by omega)]
  let f : ℕ → ℚ := fun t => if (y₃ * powModNat inv2 t m₃) % m₃ = s₃ then 1 else 0
  have hper : ∀ t : ℕ, f (t + n₃) = f t := fun t => by
    dsimp only [f]
    have hm1 : 1 < m₃ := by dsimp only [m₃]; exact Nat.one_lt_pow (by omega) (by decide)
    have hpow : powModNat inv2 (t + n₃) m₃ = powModNat inv2 t m₃ := by
      rw [powModNat_eq, powModNat_eq, pow_add, Nat.mul_mod, inv2_pow_mod_three_pow hM,
        Nat.mod_eq_of_lt hm1, mul_one, Nat.mod_mod]
    rw [hpow]
  have hdt := dyadicTailPeriodicSum f n₃ n₃ hn_pos hn_pos dvd_rfl hper K hK
  have hlhs : ftail + ∑ v ∈ Finset.Ico 1 K, fv v =
      (∑ v ∈ Finset.Ico 1 K, (1 / 2 : ℚ) ^ v * f v) +
        (1 / 2 : ℚ) ^ (K - 1) * (∑ t₀ ∈ Finset.range n₃, ((2 ^ (n₃ - 1 - t₀) : ℕ) : ℚ) * f (K + t₀)) /
          ((2 ^ n₃ - 1 : ℕ) : ℚ) := by
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_; dsimp only [fv, f]; split_ifs <;> ring
    · dsimp only [ftail]
      congr 2
      refine Finset.sum_congr rfl fun t₀ _ => ?_; dsimp only [f]; split_ifs <;> ring
  rw [hlhs, hdt]
  unfold krasikovFwdMat
  simp only [Matrix.of_apply]
  change (∑ v ∈ Finset.Icc 1 n₃, ((2 ^ (n₃ - v) : ℕ) : ℚ) * f v) / ((2 ^ n₃ - 1 : ℕ) : ℚ) =
    (∑ x ∈ Finset.Icc 1 n₃,
      if (y₃ * powModNat inv2 x m₃) % m₃ = s₃ then ((2 ^ (n₃ - x) : ℕ) : ℚ) else 0) /
      ((2 ^ n₃ - 1 : ℕ) : ℚ)
  congr 1; refine Finset.sum_congr rfl fun v _ => ?_; dsimp only [f]; split_ifs <;> simp

/-- **General One-Step Flush Collapse Theorem (`v ≥ K`)**:
For every `K ≥ 1, M ≥ 1`:
1. There is a unique `2`-adic odd flush class `i₂ ∈ Fin (2^(K-1))` with `2 ^ K ∣ 3 * (2 * i₂ + 1) + 1`;
2. At any row `i` in the flush class, the row of `jointBitModKer K M` is already completely uniform
   across all `2`-adic coordinates `j₂`, and collapses to the full stationary law `jointPiVec K M`
   in only `M + 1` steps (bypassing the remaining `K - 2` `2`-adic steps). -/
theorem jointBitModKer_one_step_flush_collapse :
    ∀ K M : ℕ, 1 ≤ K → 1 ≤ M →
      (∃! i₂ : Fin (2 ^ (K - 1)), 2 ^ K ∣ 3 * (2 * i₂.val + 1) + 1) ∧
      (∀ i : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))),
        2 ^ K ∣ 3 * (2 * (i.val / (2 * 3 ^ (M - 1))) + 1) + 1 →
        (∀ j j' : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))),
          j.val % (2 * 3 ^ (M - 1)) = j'.val % (2 * 3 ^ (M - 1)) →
          jointBitModKer K M i j = jointBitModKer K M i j') ∧
        (∀ j, (jointBitModKer K M ^ (M + 1)) i j = jointPiVec K M j)) := by
  intro K M hK hM
  let n₃ := 2 * 3 ^ (M - 1)
  let m₃ := 3 ^ M
  let inv2 := (m₃ + 1) / 2
  have hn_pos : 0 < n₃ := by positivity
  let finv : Fin (2 ^ (K - 1)) → Fin (2 ^ (K - 1)) := fun i₂ =>
    ⟨((3 * (2 * i₂.val + 1) + 1) % 2 ^ K) / 2, by
      have h2K : 2 ^ K = 2 * 2 ^ (K - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hK, pow_succ']
      have hlt : (3 * (2 * i₂.val + 1) + 1) % 2 ^ K < 2 * 2 ^ (K - 1) := by
        rw [← h2K]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      exact Nat.div_lt_of_lt_mul hlt⟩
  have hstep := twoAdicCollatzStep_bijective K hK
  let ef := Equiv.ofBijective finv hstep.1
  have hf_val := hstep.2
  have huniq : ∃! i₂ : Fin (2 ^ (K - 1)), 2 ^ K ∣ 3 * (2 * i₂.val + 1) + 1 := by
    let z0 : Fin (2 ^ (K - 1)) := ⟨0, Nat.two_pow_pos _⟩
    refine ⟨ef.symm z0, ?_, ?_⟩
    · have hfe := hf_val (ef.symm z0)
      change 2 * (finv (ef.symm z0)).val = (3 * (2 * (ef.symm z0).val + 1) + 1) % 2 ^ K at hfe
      have hfinv : finv (ef.symm z0) = z0 := Equiv.apply_symm_apply ef z0
      rw [hfinv] at hfe
      exact Nat.dvd_of_mod_eq_zero hfe.symm
    · intro i₂ hi₂
      have hfe := hf_val i₂
      change 2 * (finv i₂).val = (3 * (2 * i₂.val + 1) + 1) % 2 ^ K at hfe
      rw [Nat.dvd_iff_mod_eq_zero.mp hi₂] at hfe
      have heq : finv i₂ = z0 := Fin.ext (by dsimp only [z0]; omega)
      calc i₂ = ef.symm (finv i₂) := (Equiv.symm_apply_apply ef i₂).symm
        _ = ef.symm z0 := by rw [heq]
  refine ⟨huniq, fun i hi => ?_⟩
  let w : Fin n₃ → ℚ := fun k₃ =>
    (∑ t₀ ∈ Finset.range n₃,
      if ((3 * unitThreePowOfFin (i.val % n₃) + 1) % m₃ * powModNat inv2 (K + t₀) m₃) % m₃ =
          unitThreePowOfFin k₃.val then ((2 ^ (n₃ - 1 - t₀) : ℤ) : ℚ) else 0) /
      ((2 ^ n₃ - 1 : ℤ) : ℚ)
  have hrow_eq : ∀ j : Fin (2 ^ (K - 1) * n₃),
      jointBitModKer K M i j =
        (1 / (2 : ℚ) ^ (K - 1)) * w ⟨j.val % n₃, Nat.mod_lt _ hn_pos⟩ := by
    intro j
    let y₂ := 3 * (2 * (i.val / n₃) + 1) + 1
    have hy₂_pos : 0 < y₂ := by positivity
    have hhi_lt : i.val / n₃ < 2 ^ (K - 1) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm _ _))
    have hv_ge : ¬ twoValBounded (K + 4) y₂ < K := by
      have htv := twoValBounded_three_mul_odd hhi_lt
      have hdvd_y₂ : 2 ^ K ∣ y₂ := hi
      have hk_le := (pow2_dvd_iff_twoVal hy₂_pos).mp hdvd_y₂
      change twoValBounded (K + 4) y₂ = twoVal y₂ at htv
      omega
    unfold jointBitModKer scaledIntMat jointBitModKerNum
    simp only [Matrix.of_apply]
    change (((if twoValBounded (K + 4) y₂ < K then _ else _) : ℤ) : ℚ) / (jointDenom K M : ℚ) = _
    simp only [hv_ge, ↓reduceIte, Int.cast_sum]
    have hden_eq : (jointDenom K M : ℚ) = ((2 ^ n₃ - 1 : ℤ) : ℚ) * ((2 : ℚ) ^ (K - 1)) := by
      unfold jointDenom; push_cast; rfl
    have hdenn_ne : ((2 ^ n₃ - 1 : ℤ) : ℚ) ≠ 0 := by
      have hn1 : (1 : ℚ) < (2 : ℚ) ^ n₃ := by
        exact_mod_cast Nat.one_lt_pow hn_pos.ne' (by decide)
      push_cast; linarith
    have h2K_ne : (2 : ℚ) ^ (K - 1) ≠ 0 := by positivity
    rw [hden_eq]
    have hcast :
        (∑ t₀ ∈ Finset.range n₃,
          ((if ((3 * unitThreePowOfFin (i.val % n₃) + 1) % m₃ * powModNat inv2 (K + t₀) m₃) % m₃ =
              unitThreePowOfFin (j.val % n₃) then (2 ^ (n₃ - 1 - t₀) : ℤ) else 0 : ℤ) : ℚ)) =
        ∑ t₀ ∈ Finset.range n₃,
          if ((3 * unitThreePowOfFin (i.val % n₃) + 1) % m₃ * powModNat inv2 (K + t₀) m₃) % m₃ =
              unitThreePowOfFin (j.val % n₃) then ((2 ^ (n₃ - 1 - t₀) : ℤ) : ℚ) else 0 := by
      refine Finset.sum_congr rfl fun t₀ _ => ?_; split_ifs <;> simp
    rw [hcast]
    dsimp only [w]
    change _ / (((2 ^ n₃ - 1 : ℤ) : ℚ) * ((2 : ℚ) ^ (K - 1))) = _
    field_simp [hdenn_ne, h2K_ne]
  have hindep : ∀ j j' : Fin (2 ^ (K - 1) * n₃),
      j.val % n₃ = j'.val % n₃ → jointBitModKer K M i j = jointBitModKer K M i j' := by
    intro j j' hm
    rw [hrow_eq j, hrow_eq j']
    congr 2; exact Fin.ext hm
  refine ⟨hindep, ?_⟩
  have hw_sum : ∑ k₃ : Fin n₃, w k₃ = 1 := by
    have hrow1 := jointBitModKer_rowSum hK hM i
    rw [← Fintype.sum_equiv (jointProdEquiv K M hM) _ _ (fun _ => rfl), Fintype.sum_prod_type] at hrow1
    have ht : ∀ (j₂ : Fin (2 ^ (K - 1))) (j₃ : Fin n₃),
        jointBitModKer K M i (jointProdEquiv K M hM (j₂, j₃)) = (1 / (2 : ℚ) ^ (K - 1)) * w j₃ := by
      intro j₂ j₃; rw [hrow_eq]; congr 2; apply Fin.ext
      change (j₂.val * n₃ + j₃.val) % n₃ = j₃.val
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j₃.isLt]
    rw [Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₃ _ => ht j₂ j₃] at hrow1
    have hrow_k : ∀ j₂ : Fin (2 ^ (K - 1)),
        (∑ j₃ : Fin n₃, (1 / (2 : ℚ) ^ (K - 1)) * w j₃) = (1 / (2 : ℚ) ^ (K - 1)) * ∑ j₃ : Fin n₃, w j₃ :=
      fun _ => (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl fun j₂ _ => hrow_k j₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hrow1
    have h2K_ne : (2 : ℚ) ^ (K - 1) ≠ 0 := by positivity
    have hsum_cast : ((2 ^ (K - 1) : ℕ) : ℚ) * ((1 / (2 : ℚ) ^ (K - 1)) * ∑ j₃ : Fin n₃, w j₃) =
        ∑ j₃ : Fin n₃, w j₃ := by
      push_cast; field_simp [h2K_ne]
    rw [hsum_cast] at hrow1
    exact hrow1
  have hpow_step : ∀ t : ℕ, ∀ j : Fin (2 ^ (K - 1) * n₃),
      (jointBitModKer K M ^ (t + 1)) i j =
        (1 / (2 : ℚ) ^ (K - 1)) * Matrix.vecMul w ((krasikovFwdMat M) ^ t) ⟨j.val % n₃, Nat.mod_lt _ hn_pos⟩ := by
    intro t
    induction t with
    | zero =>
        intro j; simp only [zero_add, pow_one, pow_zero, Matrix.vecMul_one]; exact hrow_eq j
    | succ t ih =>
        intro j
        rw [pow_succ, Matrix.mul_apply, ← Fintype.sum_equiv (jointProdEquiv K M hM) _ _ (fun _ => rfl),
          Fintype.sum_prod_type, Finset.sum_comm]
        have ht : ∀ (k₃ : Fin n₃) (k₂ : Fin (2 ^ (K - 1))),
            (jointBitModKer K M ^ (t + 1)) i (jointProdEquiv K M hM (k₂, k₃)) *
              jointBitModKer K M (jointProdEquiv K M hM (k₂, k₃)) j =
            ((1 / (2 : ℚ) ^ (K - 1)) * Matrix.vecMul w ((krasikovFwdMat M) ^ t) k₃) *
              jointBitModKer K M (jointProdEquiv K M hM (k₂, k₃)) j := by
          intro k₃ k₂; rw [ih]; congr 3; apply Fin.ext
          change (k₂.val * n₃ + k₃.val) % n₃ = k₃.val
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k₃.isLt]
        rw [Finset.sum_congr rfl fun k₃ _ => Finset.sum_congr rfl fun k₂ _ => ht k₃ k₂]
        have hcol : ∀ k₃ : Fin n₃,
            (∑ k₂ : Fin (2 ^ (K - 1)),
              ((1 / (2 : ℚ) ^ (K - 1)) * Matrix.vecMul w ((krasikovFwdMat M) ^ t) k₃) *
                jointBitModKer K M (jointProdEquiv K M hM (k₂, k₃)) j) =
            ((1 / (2 : ℚ) ^ (K - 1)) * Matrix.vecMul w ((krasikovFwdMat M) ^ t) k₃) *
              krasikovFwdMat M k₃ ⟨j.val % n₃, Nat.mod_lt _ hn_pos⟩ := by
          intro k₃; rw [← Finset.mul_sum, jointBitModKer_colSum_proj hK hM k₃ j]
        rw [Finset.sum_congr rfl fun k₃ _ => hcol k₃]
        have hfac :
            (∑ k₃ : Fin n₃,
              ((1 / (2 : ℚ) ^ (K - 1)) * Matrix.vecMul w ((krasikovFwdMat M) ^ t) k₃) *
                krasikovFwdMat M k₃ ⟨j.val % n₃, Nat.mod_lt _ hn_pos⟩) =
            (1 / (2 : ℚ) ^ (K - 1)) *
              (∑ k₃ : Fin n₃,
                Matrix.vecMul w ((krasikovFwdMat M) ^ t) k₃ *
                  krasikovFwdMat M k₃ ⟨j.val % n₃, Nat.mod_lt _ hn_pos⟩) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₃ _ => by ring
        rw [hfac]
        congr 1
        rw [pow_succ, ← Matrix.vecMul_vecMul]
        rfl
  intro j
  rw [hpow_step M j]
  have hpi := krasikovPi_spec hM
  rw [hpi.2.2.1]
  have hv : Matrix.vecMul w (outerOne (krasikovPi M)) ⟨j.val % n₃, Nat.mod_lt _ hn_pos⟩ =
      krasikovPi M ⟨j.val % n₃, Nat.mod_lt _ hn_pos⟩ := by
    simp only [Matrix.vecMul, dotProduct, outerOne, Matrix.of_apply, ← Finset.sum_mul, hw_sum, one_mul]
  rw [hv]
  rfl

-- Explicit `(6,3)` pre-flush core tables `C_6 = A_6*A_5*A_4*P_{3,1}` (`den=12`) and `C_7 = A_6*A_5*A_4*A_3*P_{2,1}` (`den=6`)
private def c43Table : Fin 16 → Fin 8 → ℤ := ![![2, 1, 2, 1, 2, 1, 2, 1], ![2, 1, 2, 1, 2, 1, 2, 1], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![0, 6, 0, 0, 0, 6, 0, 0], ![0, 6, 0, 0, 0, 6, 0, 0], ![0, 3, 0, 3, 0, 3, 0, 3], ![0, 3, 0, 3, 0, 3, 0, 3], ![3, 0, 3, 0, 3, 0, 3, 0], ![3, 0, 3, 0, 3, 0, 3, 0], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![0, 0, 0, 6, 0, 0, 0, 6], ![0, 0, 0, 6, 0, 0, 0, 6]]
private def c54Table : Fin 32 → Fin 8 → ℤ := ![![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![3, 0, 3, 0, 3, 0, 3, 0], ![3, 0, 3, 0, 3, 0, 3, 0], ![0, 3, 0, 3, 0, 3, 0, 3], ![0, 3, 0, 3, 0, 3, 0, 3], ![2, 1, 2, 1, 2, 1, 2, 1], ![2, 1, 2, 1, 2, 1, 2, 1], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![0, 6, 0, 0, 0, 6, 0, 0], ![0, 6, 0, 0, 0, 6, 0, 0], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![2, 1, 2, 1, 2, 1, 2, 1], ![2, 1, 2, 1, 2, 1, 2, 1], ![0, 3, 0, 3, 0, 3, 0, 3], ![0, 3, 0, 3, 0, 3, 0, 3], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![0, 0, 0, 6, 0, 0, 0, 6], ![0, 0, 0, 6, 0, 0, 0, 6]]
private def c6Table : Fin 64 → Fin 8 → ℤ := ![![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![2, 1, 2, 1, 2, 1, 2, 1], ![2, 1, 2, 1, 2, 1, 2, 1], ![2, 1, 2, 1, 2, 1, 2, 1], ![2, 1, 2, 1, 2, 1, 2, 1], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![0, 3, 0, 3, 0, 3, 0, 3], ![0, 3, 0, 3, 0, 3, 0, 3], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![0, 6, 0, 0, 0, 6, 0, 0], ![0, 6, 0, 0, 0, 6, 0, 0], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![0, 3, 0, 3, 0, 3, 0, 3], ![0, 3, 0, 3, 0, 3, 0, 3], ![0, 3, 0, 3, 0, 3, 0, 3], ![0, 3, 0, 3, 0, 3, 0, 3], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![3, 0, 3, 0, 3, 0, 3, 0], ![3, 0, 3, 0, 3, 0, 3, 0], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![2, 1, 2, 1, 2, 1, 2, 1], ![2, 1, 2, 1, 2, 1, 2, 1], ![1, 2, 1, 2, 1, 2, 1, 2], ![1, 2, 1, 2, 1, 2, 1, 2], ![0, 0, 0, 6, 0, 0, 0, 6], ![0, 0, 0, 6, 0, 0, 0, 6]]
private def c32Table : Fin 8 → Fin 4 → ℤ := ![![1, 2, 1, 2], ![1, 2, 1, 2], ![2, 1, 2, 1], ![2, 1, 2, 1], ![1, 2, 1, 2], ![1, 2, 1, 2], ![0, 3, 0, 3], ![0, 3, 0, 3]]
private def c42Table : Fin 16 → Fin 4 → ℤ := ![![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![2, 1, 2, 1], ![2, 1, 2, 1], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![0, 3, 0, 3], ![0, 3, 0, 3]]
private def c52Table : Fin 32 → Fin 4 → ℤ := ![![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![2, 1, 2, 1], ![2, 1, 2, 1], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![0, 3, 0, 3], ![0, 3, 0, 3]]
private def c7Table : Fin 64 → Fin 4 → ℤ := ![![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![2, 1, 2, 1], ![2, 1, 2, 1], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![1, 2, 1, 2], ![0, 3, 0, 3], ![0, 3, 0, 3]]

private def jointA1Num (K : ℕ) (hK : 2 ≤ K) :
    Fin (2 ^ (K - 1) * (2 * 3 ^ 0)) → Fin (2 ^ (K - 2) * (2 * 3 ^ 0)) → ℤ :=
  have hle : 2 ^ (K - 2) * (2 * 3 ^ 0) ≤ 2 ^ (K - 1) * (2 * 3 ^ 0) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  fun i z => jointBitModKerNum K 1 i ⟨z.val, lt_of_lt_of_le z.isLt hle⟩

private theorem jointA1Mat_eq_scaledZ {K : ℕ} (hK : 2 ≤ K) :
    jointA1Mat K hK = scaledZ (jointDenom (K - 1) 1 : ℚ) (jointA1Num K hK) := by
  have hK1_pos : 1 ≤ K - 1 := by omega
  have hden_eq : (jointDenom K 1 : ℚ) = 2 * (jointDenom (K - 1) 1 : ℚ) := by
    unfold jointDenom
    have h1 : 2 ^ (K - 1) = 2 * 2 ^ (K - 1 - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hK1_pos, Nat.pow_succ']
    have h2 : (2 ^ (2 * 3 ^ (1 - 1)) - 1 : ℤ) * (2 ^ (K - 1) : ℤ) =
        2 * ((2 ^ (2 * 3 ^ (1 - 1)) - 1 : ℤ) * (2 ^ (K - 1 - 1) : ℤ)) := by
      rw [show (2 ^ (K - 1) : ℤ) = 2 * (2 ^ (K - 1 - 1) : ℤ) by exact_mod_cast h1]; ring
    exact_mod_cast h2
  have hd_ne : (jointDenom (K - 1) 1 : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (jointDenom_pos (K := K - 1) (M := 1) le_rfl).ne'
  ext i z
  unfold jointA1Mat jointBitModKer scaledIntMat scaledZ jointA1Num
  simp only [Matrix.of_apply]
  rw [hden_eq]
  field_simp [hd_ne]

private def v1_63Num : Fin 192 → ℤ := fun k =>
  let k₂ := k.val / 6
  let k₃ := k.val % 6
  let v := twoValBounded 10 (3 * (2 * k₂ + 1) + 1)
  if 6 ≤ v then (![8, 128, 32768, 2, 512, 8192] : Fin 6 → ℤ) ⟨k₃, Nat.mod_lt _ (by decide)⟩
  else if (v = 2 ∧ k₃ = 0) ∨ (v = 4 ∧ k₃ = 3) then 262143
  else 0

private def v2_63Num : Fin 64 → ℤ := ![262143, 0, 0, 0, 32, 131072, 0, 0, 0, 0, 0, 0, 65536, 16, 0, 0, 0, 0, 0, 0, 9888, 2544, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 262143, 0, 64, 4096, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 8192, 0, 0, 256, 16384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def v3_63Num : Fin 32 → ℤ := ![262143, 0, 32, 2048, 16, 65536, 0, 0, 0, 0, 0, 0, 32768, 8, 0, 0, 1, 4096, 0, 0, 5072, 9464, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def v4_63Num : Fin 16 → ℤ := ![131072, 2048, 16, 1024, 2544, 37500, 0, 0, 0, 0, 0, 0, 16384, 4, 0, 0]
private def v5_63Num : Fin 8 → ℤ := ![65536, 1024, 8, 512, 9464, 18752, 0, 0]
private def v6_63Num : Fin 4 → ℤ := ![37500, 9888, 4, 256]

private theorem jointR1Mat_mulVec {K : ℕ} (hK : 2 ≤ K)
    (v : Fin (2 ^ (K - 1) * (2 * 3 ^ 0)) → ℚ) (z : Fin (2 ^ (K - 2) * (2 * 3 ^ 0))) :
    Matrix.mulVec (jointR1Mat K hK) v z =
      (v ⟨z.val, lt_trans z.isLt (Nat.mul_lt_mul_of_pos_right
          (Nat.pow_lt_pow_right (by decide) (by omega)) (by decide))⟩ +
       v ⟨z.val + 2 ^ (K - 2) * (2 * 3 ^ 0), by
          have h2sp : 2 ^ (K - 1) * (2 * 3 ^ 0) = 2 * (2 ^ (K - 2) * (2 * 3 ^ 0)) := by
            have h1 : 2 ^ (K - 1) = 2 * 2 ^ (K - 2) := by
              conv_lhs => rw [show K - 1 = (K - 2) + 1 by omega, pow_succ']
            rw [h1]; ring
          have := z.isLt; omega⟩) / 2 := by
  let H := 2 ^ (K - 2)
  let BH := H * (2 * 3 ^ 0)
  have h2sp : 2 ^ (K - 1) * (2 * 3 ^ 0) = 2 * BH := by
    have h1 : 2 ^ (K - 1) = 2 * H := by
      conv_lhs => rw [show K - 1 = (K - 2) + 1 by omega, pow_succ']
    dsimp only [BH]; rw [h1]; ring
  let j0 : Fin (2 ^ (K - 1) * (2 * 3 ^ 0)) := ⟨z.val, by rw [h2sp]; have := z.isLt; omega⟩
  let j1 : Fin (2 ^ (K - 1) * (2 * 3 ^ 0)) := ⟨z.val + BH, by rw [h2sp]; have := z.isLt; omega⟩
  have hjne : j0 ≠ j1 := fun h => by
    have := congrArg Fin.val h; dsimp only [j0, j1, BH] at this
    have : 0 < H * (2 * 3 ^ 0) := by positivity
    omega
  have hpair : ∀ j : Fin (2 ^ (K - 1) * (2 * 3 ^ 0)), j.val % BH = z.val ↔ j = j0 ∨ j = j1 := by
    intro j; constructor
    · intro hm
      have hq : j.val / BH < 2 := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (by rw [h2sp, mul_comm]))
      have hdm := Nat.div_add_mod j.val BH
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq) with hq0 | hq1
      · left; rw [hq0, mul_zero, zero_add] at hdm; exact Fin.ext (hdm.symm.trans hm)
      · right; rw [hq1, mul_one, add_comm] at hdm
        exact Fin.ext (hdm.symm.trans (congrArg (· + BH) hm))
    · rintro (rfl | rfl)
      · exact Nat.mod_eq_of_lt z.isLt
      · dsimp only [j1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]
  have ht : ∀ j : Fin (2 ^ (K - 1) * (2 * 3 ^ 0)),
      jointR1Mat K hK z j * v j =
        (if j = j0 then (1 / 2 : ℚ) * v j0 else 0) +
        (if j = j1 then (1 / 2 : ℚ) * v j1 else 0) := by
    intro j
    unfold jointR1Mat; simp only [Matrix.of_apply]
    change (if j.val % BH = z.val then (1 / 2 : ℚ) else 0) * v j = _
    rw [if_congr (hpair j) rfl rfl]
    by_cases h0 : j = j0 <;> by_cases h1 : j = j1
    · exfalso; exact hjne (h0.symm.trans h1)
    · subst h0; simp [hjne]
    · subst h1; simp [h0]
    · simp [h0, h1]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_congr rfl fun j _ => ht j, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private theorem c6_table_eq :
    scaledZ (12 : ℚ) c6Table =
      jointA1Mat 6 (by decide) * (jointA1Mat 5 (by decide) *
        (jointA1Mat 4 (by decide) * jointBitModKer 3 1)) := by
  have h43 : scaledZ (12 : ℚ) c43Table = jointA1Mat 4 (by decide) * jointBitModKer 3 1 := by
    rw [jointA1Mat_eq_scaledZ, jointBitModKer_eq_scaledZ]
    exact (scaledZ_mul_eq (by decide) (by decide) (by decide) 12 (by decide)
      (by unfold jointDenom; norm_num)
      (jointA1Num 4 (by decide)) (jointBitModKerNum 3 1) c43Table (by decide)).symm
  have h54 : scaledZ (12 : ℚ) c54Table = jointA1Mat 5 (by decide) * scaledZ (12 : ℚ) c43Table := by
    rw [jointA1Mat_eq_scaledZ]
    exact (scaledZ_mul_eq (by decide) (by decide) (by decide) 24 (by decide)
      (by unfold jointDenom; norm_num)
      (jointA1Num 5 (by decide)) c43Table c54Table (by decide)).symm
  have h65 : scaledZ (12 : ℚ) c6Table = jointA1Mat 6 (by decide) * scaledZ (12 : ℚ) c54Table := by
    rw [jointA1Mat_eq_scaledZ]
    have hm : ∀ (a : Fin 8) (b : Fin 8) (j : Fin 8),
        intMatMul (jointA1Num 6 (by decide)) c54Table ⟨a.val * 8 + b.val, by omega⟩ j =
          48 * c6Table ⟨a.val * 8 + b.val, by omega⟩ j := by
      decide
    refine (scaledZ_mul_eq (by decide) (by decide) (by decide) 48 (by decide)
      (by unfold jointDenom; norm_num)
      (jointA1Num 6 (by decide)) c54Table c6Table fun i j => ?_).symm
    have hi : (⟨(i.val / 8) * 8 + i.val % 8, by omega⟩ : Fin 64) = i := by
      apply Fin.ext; change (i.val / 8) * 8 + i.val % 8 = i.val; omega
    have hres := hm ⟨i.val / 8, Nat.div_lt_of_lt_mul i.isLt⟩ ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩ j
    rwa [hi] at hres
  rw [h65, h54, h43]

private theorem c7_table_eq :
    scaledZ (6 : ℚ) c7Table =
      jointA1Mat 6 (by decide) * (jointA1Mat 5 (by decide) *
        (jointA1Mat 4 (by decide) * (jointA1Mat 3 (by decide) * jointBitModKer 2 1))) := by
  have h32 : scaledZ (6 : ℚ) c32Table = jointA1Mat 3 (by decide) * jointBitModKer 2 1 := by
    rw [jointA1Mat_eq_scaledZ, jointBitModKer_eq_scaledZ]
    exact (scaledZ_mul_eq (by decide) (by decide) (by decide) 6 (by decide)
      (by unfold jointDenom; norm_num)
      (jointA1Num 3 (by decide)) (jointBitModKerNum 2 1) c32Table (by decide)).symm
  have h42 : scaledZ (6 : ℚ) c42Table = jointA1Mat 4 (by decide) * scaledZ (6 : ℚ) c32Table := by
    rw [jointA1Mat_eq_scaledZ]
    exact (scaledZ_mul_eq (by decide) (by decide) (by decide) 12 (by decide)
      (by unfold jointDenom; norm_num)
      (jointA1Num 4 (by decide)) c32Table c42Table (by decide)).symm
  have h52 : scaledZ (6 : ℚ) c52Table = jointA1Mat 5 (by decide) * scaledZ (6 : ℚ) c42Table := by
    rw [jointA1Mat_eq_scaledZ]
    exact (scaledZ_mul_eq (by decide) (by decide) (by decide) 24 (by decide)
      (by unfold jointDenom; norm_num)
      (jointA1Num 5 (by decide)) c42Table c52Table (by decide)).symm
  have h62 : scaledZ (6 : ℚ) c7Table = jointA1Mat 6 (by decide) * scaledZ (6 : ℚ) c52Table := by
    rw [jointA1Mat_eq_scaledZ]
    have hm : ∀ (a : Fin 8) (b : Fin 8) (j : Fin 4),
        intMatMul (jointA1Num 6 (by decide)) c52Table ⟨a.val * 8 + b.val, by omega⟩ j =
          48 * c7Table ⟨a.val * 8 + b.val, by omega⟩ j := by
      decide
    refine (scaledZ_mul_eq (by decide) (by decide) (by decide) 48 (by decide)
      (by unfold jointDenom; norm_num)
      (jointA1Num 6 (by decide)) c52Table c7Table fun i j => ?_).symm
    have hi : (⟨(i.val / 8) * 8 + i.val % 8, by omega⟩ : Fin 64) = i := by
      apply Fin.ext; change (i.val / 8) * 8 + i.val % 8 = i.val; omega
    have hres := hm ⟨i.val / 8, Nat.div_lt_of_lt_mul i.isLt⟩ ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩ j
    rwa [hi] at hres
  rw [h62, h52, h42, h32]

private def proj63 (i : Fin 576) : Fin 64 :=
  ⟨(i.val / 18) * 2 + i.val % 2, by have := i.isLt; omega⟩

private theorem u6_proj63 (i : Fin 576) (z : Fin 64) :
    (jointUMat 6 2 * jointUMat 6 1) i z = if z = proj63 i then 1 else 0 := by
  unfold jointUMat
  simp only [Matrix.mul_apply, Matrix.of_apply]
  change (∑ k : Fin 192,
      (if i.val / 18 = k.val / 6 ∧ (i.val % 18) % 6 = k.val % 6 then (1 : ℚ) else 0) *
        (if k.val / 6 = z.val / 2 ∧ (k.val % 6) % 2 = z.val % 2 then 1 else 0)) =
    if z = proj63 i then 1 else 0
  let k0 : Fin 192 := ⟨(i.val / 18) * 6 + (i.val % 18) % 6, by have := i.isLt; omega⟩
  have hiff : ∀ k : Fin 192, (i.val / 18 = k.val / 6 ∧ (i.val % 18) % 6 = k.val % 6) ↔ k = k0 := by
    intro k; constructor
    · rintro ⟨h1, h2⟩; apply Fin.ext; dsimp only [k0]; omega
    · rintro rfl; dsimp only [k0]; constructor <;> omega
  have ht : ∀ k : Fin 192,
      (if i.val / 18 = k.val / 6 ∧ (i.val % 18) % 6 = k.val % 6 then (1 : ℚ) else 0) *
        (if k.val / 6 = z.val / 2 ∧ (k.val % 6) % 2 = z.val % 2 then 1 else 0) =
      if k = k0 then
        (if k0.val / 6 = z.val / 2 ∧ (k0.val % 6) % 2 = z.val % 2 then 1 else 0) else 0 := by
    intro k; rw [if_congr (hiff k) rfl rfl]
    by_cases h : k = k0
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl fun k _ => ht k, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hzk : (k0.val / 6 = z.val / 2 ∧ (k0.val % 6) % 2 = z.val % 2) ↔ z = proj63 i := by
    have hk_val : k0.val = (i.val / 18) * 6 + (i.val % 18) % 6 := rfl
    have hp_val : (proj63 i).val = (i.val / 18) * 2 + i.val % 2 := rfl
    rw [Fin.ext_iff, hk_val, hp_val]
    constructor
    · rintro ⟨h1, h2⟩; omega
    · intro hz; rw [hz]; constructor <;> omega
  exact if_congr hzk rfl rfl

private theorem v1_63_k10 : ∀ c : Fin 6,
    (32 : ℤ) * jointVNum 6 2 (by decide) ⟨10 * 6 + c.val, by have := c.isLt; omega⟩ ⟨0, by decide⟩ =
      32 * v1_63Num ⟨10 * 6 + c.val, by have := c.isLt; omega⟩ := by
  decide

private theorem v1_63_other : ∀ (a : Fin 4) (b : Fin 8) (c : Fin 6), a.val * 8 + b.val ≠ 10 →
    (∑ j₂ : Fin 32,
      jointVNum 6 2 (by decide) ⟨(a.val * 8 + b.val) * 6 + c.val, by have := a.isLt; have := b.isLt; have := c.isLt; omega⟩
        ⟨j₂.val * 18, by have := j₂.isLt; omega⟩) =
      32 * v1_63Num ⟨(a.val * 8 + b.val) * 6 + c.val, by have := a.isLt; have := b.isLt; have := c.isLt; omega⟩ := by
  decide

private theorem jointBitModKer_63_v1_eq :
    let ej3 : Fin 576 → ℚ := fun j => if j.val % 18 = 0 then 1 else 0
    Matrix.mulVec (jointVMat 6 2 (by decide)) ej3 = fun k => (v1_63Num k : ℚ) / 262143 := by
  intro ej3
  ext k
  simp only [Matrix.mulVec, dotProduct, ej3]
  let g : Fin 32 → Fin 576 := fun j₂ => ⟨j₂.val * 18, by have := j₂.isLt; omega⟩
  have hsum_g :
      (∑ j : Fin 576, jointVMat 6 2 (by decide) k j * (if j.val % 18 = 0 then (1 : ℚ) else 0)) =
      ∑ j₂ : Fin 32, jointVMat 6 2 (by decide) k (g j₂) := by
    let S : Finset (Fin 576) := Finset.univ.filter (fun j : Fin 576 => j.val % 18 = 0)
    have hfilt :
        (∑ j : Fin 576, jointVMat 6 2 (by decide) k j * (if j.val % 18 = 0 then (1 : ℚ) else 0)) =
        ∑ j ∈ S, jointVMat 6 2 (by decide) k j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun j₂ _ => g j₂)
      (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [g]; omega⟩) ?_ ?_ ?_
    · intro a _ b _ hab; apply Fin.ext
      have := congrArg Fin.val hab; dsimp only [g] at this; omega
    · intro j hj
      have hm := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.val / 18, Nat.div_lt_of_lt_mul j.isLt⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext; dsimp only [g]; omega
    · intro _ _; rfl
  refine Eq.trans hsum_g ?_
  rw [jointVMat_eq_scaledZ]
  simp only [scaledZ, Matrix.of_apply]
  have hden : (jointDenom 6 (2 + 1) : ℚ) = 262143 * 32 := by unfold jointDenom; norm_num
  rw [hden, ← Finset.sum_div]
  have hsum_int :
      (∑ j₂ : Fin 32, jointVNum 6 2 (by decide) k (g j₂)) = 32 * v1_63Num k := by
    by_cases hk10 : k.val / 6 = 10
    · have hj_indep : ∀ j₂ : Fin 32,
          jointVNum 6 2 (by decide) k (g j₂) = jointVNum 6 2 (by decide) k ⟨0, by decide⟩ := by
        intro j₂
        unfold jointVNum jointBitModKerNum
        dsimp only [g]
        have hi2 : (k.val / 6 * 18 + k.val % 6) / 18 = k.val / 6 := by have := k.isLt; omega
        have hlt : ¬ twoValBounded 10 (3 * (2 * (k.val / 6) + 1) + 1) < 6 := by
          rw [hk10]; decide
        have hm : (j₂.val * 18) % (2 * 3 ^ (2 + 1 - 1)) = 0 % (2 * 3 ^ (2 + 1 - 1)) := by
          change (j₂.val * 18) % 18 = 0 % 18; omega
        change (if twoValBounded 10 (3 * (2 * ((k.val / 6 * 18 + k.val % 6) / 18) + 1) + 1) < 6 then _ else _) =
          (if twoValBounded 10 (3 * (2 * ((k.val / 6 * 18 + k.val % 6) / 18) + 1) + 1) < 6 then _ else _)
        rw [hi2, hm]
        simp only [hlt, ↓reduceIte]
      simp_rw [hj_indep]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hk_eq : k = ⟨10 * 6 + k.val % 6, by have := k.isLt; omega⟩ := by
        apply Fin.ext; change k.val = 10 * 6 + k.val % 6; omega
      rw [hk_eq]
      exact v1_63_k10 ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩
    · have hk_eq : k = ⟨(k.val / 48 * 8 + (k.val / 6) % 8) * 6 + k.val % 6, by have := k.isLt; omega⟩ := by
        apply Fin.ext; change k.val = ((k.val / 48) * 8 + (k.val / 6) % 8) * 6 + k.val % 6; omega
      have hne : (k.val / 48) * 8 + (k.val / 6) % 8 ≠ 10 := by omega
      rw [hk_eq]
      exact v1_63_other ⟨k.val / 48, by have := k.isLt; omega⟩
        ⟨(k.val / 6) % 8, Nat.mod_lt _ (by decide)⟩
        ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩ hne
  have hcast : ((∑ j₂ : Fin 32, jointVNum 6 2 (by decide) k (g j₂) : ℤ) : ℚ) =
      32 * (v1_63Num k : ℚ) := by
    exact_mod_cast hsum_int
  have hLHS : (∑ x : Fin 32, ((jointVNum 6 2 (by decide) k (g x) : ℤ) : ℚ)) =
      ((∑ j₂ : Fin 32, jointVNum 6 2 (by decide) k (g j₂) : ℤ) : ℚ) := by
    push_cast; rfl
  rw [hLHS, hcast]
  ring

private def v1_63Supp : List (Fin 192) :=
  [0, 15, 24, 48, 60, 61, 62, 63, 64, 65, 72, 96, 111, 120, 144, 168]

private theorem v1_63_zero_outside_supp : ∀ (a : Fin 4) (b : Fin 8) (c : Fin 6),
    (⟨(a.val * 8 + b.val) * 6 + c.val, by have := a.isLt; have := b.isLt; have := c.isLt; omega⟩ : Fin 192) ∉ v1_63Supp →
    v1_63Num ⟨(a.val * 8 + b.val) * 6 + c.val, by have := a.isLt; have := b.isLt; have := c.isLt; omega⟩ = 0 := by
  decide

private theorem v2_63_step : ∀ a b : Fin 8,
    (v1_63Supp.map fun k =>
      jointVNum 6 1 (by decide) ⟨a.val * 8 + b.val, by have := a.isLt; have := b.isLt; omega⟩ k * v1_63Num k).sum =
      2016 * v2_63Num ⟨a.val * 8 + b.val, by have := a.isLt; have := b.isLt; omega⟩ := by
  decide

private theorem jointBitModKer_63_v2_eq :
    let ej3 : Fin 576 → ℚ := fun j => if j.val % 18 = 0 then 1 else 0
    Matrix.mulVec (jointVMat 6 1 (by decide)) (Matrix.mulVec (jointVMat 6 2 (by decide)) ej3) =
      fun z => (v2_63Num z : ℚ) / 262143 := by
  intro ej3
  rw [jointBitModKer_63_v1_eq]
  ext z
  simp only [Matrix.mulVec, dotProduct]
  rw [jointVMat_eq_scaledZ]
  simp only [scaledZ, Matrix.of_apply]
  have hden : (jointDenom 6 (1 + 1) : ℚ) = 2016 := by unfold jointDenom; norm_num
  rw [hden]
  have hz : z = ⟨(z.val / 8) * 8 + z.val % 8, by have := z.isLt; omega⟩ := by
    apply Fin.ext; change z.val = (z.val / 8) * 8 + z.val % 8; omega
  have hstep_int := v2_63_step ⟨z.val / 8, by have := z.isLt; omega⟩ ⟨z.val % 8, Nat.mod_lt _ (by decide)⟩
  rw [← hz] at hstep_int
  have hzero : ∀ x : Fin 192, x ∉ v1_63Supp → v1_63Num x = 0 := fun x hx => by
    have hx_eq : x = ⟨((x.val / 48) * 8 + (x.val / 6) % 8) * 6 + x.val % 6, by have := x.isLt; omega⟩ := by
      apply Fin.ext; change x.val = ((x.val / 48) * 8 + (x.val / 6) % 8) * 6 + x.val % 6; omega
    rw [hx_eq] at hx ⊢
    exact v1_63_zero_outside_supp ⟨x.val / 48, by have := x.isLt; omega⟩
      ⟨(x.val / 6) % 8, Nat.mod_lt _ (by decide)⟩ ⟨x.val % 6, Nat.mod_lt _ (by decide)⟩ hx
  have hsum_supp :
      (∑ x : Fin 192, jointVNum 6 1 (by decide) z x * v1_63Num x) =
      (v1_63Supp.map fun x => jointVNum 6 1 (by decide) z x * v1_63Num x).sum := by
    have hsub :
        (∑ x : Fin 192, jointVNum 6 1 (by decide) z x * v1_63Num x) =
        ∑ x ∈ v1_63Supp.toFinset, jointVNum 6 1 (by decide) z x * v1_63Num x := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
      rw [List.mem_toFinset] at hx
      rw [hzero x hx, mul_zero]
    rw [hsub]
    exact List.sum_toFinset (f := fun x => jointVNum 6 1 (by decide) z x * v1_63Num x)
      (by decide : v1_63Supp.Nodup)
  have h1 :
      (∑ x : Fin 192, ((jointVNum 6 1 (by decide) z x : ℤ) : ℚ) / 2016 * ((v1_63Num x : ℚ) / 262143)) =
      ((∑ x : Fin 192, jointVNum 6 1 (by decide) z x * v1_63Num x : ℤ) : ℚ) / (2016 * 262143 : ℚ) := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast; ring
  refine Eq.trans h1 ?_
  rw [hsum_supp, hstep_int]
  push_cast
  ring

private theorem jointBitModKer_63_v3_eq :
    let ej3 : Fin 576 → ℚ := fun j => if j.val % 18 = 0 then 1 else 0
    Matrix.mulVec (jointR1Mat 6 (by decide))
      (Matrix.mulVec (jointVMat 6 1 (by decide)) (Matrix.mulVec (jointVMat 6 2 (by decide)) ej3)) =
      fun z => (v3_63Num z : ℚ) / 262143 := by
  intro ej3
  rw [jointBitModKer_63_v2_eq]
  ext z
  rw [jointR1Mat_mulVec]
  have hz : ∀ u : Fin 32,
      v2_63Num ⟨u.val, by have := u.isLt; omega⟩ + v2_63Num ⟨u.val + 32, by have := u.isLt; omega⟩ =
        2 * v3_63Num u := by
    decide
  have hc : (v2_63Num ⟨z.val, lt_trans z.isLt (by decide)⟩ : ℚ) +
      (v2_63Num ⟨z.val + 2 ^ (6 - 2) * (2 * 3 ^ 0), by have := z.isLt; omega⟩ : ℚ) =
      2 * (v3_63Num z : ℚ) := by
    exact_mod_cast (by simpa using hz z : v2_63Num ⟨z.val, lt_trans z.isLt (by decide)⟩ +
      v2_63Num ⟨z.val + 2 ^ (6 - 2) * (2 * 3 ^ 0), by have := z.isLt; omega⟩ = 2 * v3_63Num z)
  calc ((v2_63Num ⟨z.val, lt_trans z.isLt (by decide)⟩ : ℚ) / 262143 +
        (v2_63Num ⟨z.val + 2 ^ (6 - 2) * (2 * 3 ^ 0), by have := z.isLt; omega⟩ : ℚ) / 262143) / 2
      = ((v2_63Num ⟨z.val, lt_trans z.isLt (by decide)⟩ : ℚ) +
          (v2_63Num ⟨z.val + 2 ^ (6 - 2) * (2 * 3 ^ 0), by have := z.isLt; omega⟩ : ℚ)) / (2 * 262143) := by ring
    _ = (2 * (v3_63Num z : ℚ)) / (2 * 262143) := by rw [hc]
    _ = (v3_63Num z : ℚ) / 262143 := by ring

private theorem jointBitModKer_63_v4_eq :
    let ej3 : Fin 576 → ℚ := fun j => if j.val % 18 = 0 then 1 else 0
    Matrix.mulVec (jointR1Mat 5 (by decide))
      (Matrix.mulVec (jointR1Mat 6 (by decide))
        (Matrix.mulVec (jointVMat 6 1 (by decide)) (Matrix.mulVec (jointVMat 6 2 (by decide)) ej3))) =
      fun z => (v4_63Num z : ℚ) / 262143 := by
  intro ej3
  rw [jointBitModKer_63_v3_eq]
  ext z
  rw [jointR1Mat_mulVec]
  have hz : ∀ u : Fin 16,
      v3_63Num ⟨u.val, by have := u.isLt; omega⟩ + v3_63Num ⟨u.val + 16, by have := u.isLt; omega⟩ =
        2 * v4_63Num u := by
    decide
  have hc : (v3_63Num ⟨z.val, lt_trans z.isLt (by decide)⟩ : ℚ) +
      (v3_63Num ⟨z.val + 2 ^ (5 - 2) * (2 * 3 ^ 0), by have := z.isLt; omega⟩ : ℚ) =
      2 * (v4_63Num z : ℚ) := by
    exact_mod_cast (by simpa using hz z : v3_63Num ⟨z.val, lt_trans z.isLt (by decide)⟩ +
      v3_63Num ⟨z.val + 2 ^ (5 - 2) * (2 * 3 ^ 0), by have := z.isLt; omega⟩ = 2 * v4_63Num z)
  calc ((v3_63Num ⟨z.val, lt_trans z.isLt (by decide)⟩ : ℚ) / 262143 +
        (v3_63Num ⟨z.val + 2 ^ (5 - 2) * (2 * 3 ^ 0), by have := z.isLt; omega⟩ : ℚ) / 262143) / 2
      = ((v3_63Num ⟨z.val, lt_trans z.isLt (by decide)⟩ : ℚ) +
          (v3_63Num ⟨z.val + 2 ^ (5 - 2) * (2 * 3 ^ 0), by have := z.isLt; omega⟩ : ℚ)) / (2 * 262143) := by ring
    _ = (2 * (v4_63Num z : ℚ)) / (2 * 262143) := by rw [hc]
    _ = (v4_63Num z : ℚ) / 262143 := by ring

private theorem jointBitModKer_63_v5_eq :
    let ej3 : Fin 576 → ℚ := fun j => if j.val % 18 = 0 then 1 else 0
    Matrix.mulVec (jointR1Mat 4 (by decide))
      (Matrix.mulVec (jointR1Mat 5 (by decide))
        (Matrix.mulVec (jointR1Mat 6 (by decide))
          (Matrix.mulVec (jointVMat 6 1 (by decide)) (Matrix.mulVec (jointVMat 6 2 (by decide)) ej3)))) =
      fun z => (v5_63Num z : ℚ) / 262143 := by
  intro ej3
  rw [jointBitModKer_63_v4_eq]
  ext z
  rw [jointR1Mat_mulVec]
  have hz : ∀ u : Fin 8,
      v4_63Num ⟨u.val, by have := u.isLt; omega⟩ + v4_63Num ⟨u.val + 8, by have := u.isLt; omega⟩ =
        2 * v5_63Num u := by
    decide
  have hc : (v4_63Num ⟨z.val, lt_trans z.isLt (by decide)⟩ : ℚ) +
      (v4_63Num ⟨z.val + 2 ^ (4 - 2) * (2 * 3 ^ 0), by have := z.isLt; omega⟩ : ℚ) =
      2 * (v5_63Num z : ℚ) := by
    exact_mod_cast (by simpa using hz z : v4_63Num ⟨z.val, lt_trans z.isLt (by decide)⟩ +
      v4_63Num ⟨z.val + 2 ^ (4 - 2) * (2 * 3 ^ 0), by have := z.isLt; omega⟩ = 2 * v5_63Num z)
  calc ((v4_63Num ⟨z.val, lt_trans z.isLt (by decide)⟩ : ℚ) / 262143 +
        (v4_63Num ⟨z.val + 2 ^ (4 - 2) * (2 * 3 ^ 0), by have := z.isLt; omega⟩ : ℚ) / 262143) / 2
      = ((v4_63Num ⟨z.val, lt_trans z.isLt (by decide)⟩ : ℚ) +
          (v4_63Num ⟨z.val + 2 ^ (4 - 2) * (2 * 3 ^ 0), by have := z.isLt; omega⟩ : ℚ)) / (2 * 262143) := by ring
    _ = (2 * (v5_63Num z : ℚ)) / (2 * 262143) := by rw [hc]
    _ = (v5_63Num z : ℚ) / 262143 := by ring

private theorem jointBitModKer_63_v6_eq :
    let ej3 : Fin 576 → ℚ := fun j => if j.val % 18 = 0 then 1 else 0
    Matrix.mulVec (jointR1Mat 3 (by decide))
      (Matrix.mulVec (jointR1Mat 4 (by decide))
        (Matrix.mulVec (jointR1Mat 5 (by decide))
          (Matrix.mulVec (jointR1Mat 6 (by decide))
            (Matrix.mulVec (jointVMat 6 1 (by decide)) (Matrix.mulVec (jointVMat 6 2 (by decide)) ej3))))) =
      fun z => (v6_63Num z : ℚ) / 262143 := by
  intro ej3
  rw [jointBitModKer_63_v5_eq]
  ext z
  rw [jointR1Mat_mulVec]
  have hz : ∀ u : Fin 4,
      v5_63Num ⟨u.val, by have := u.isLt; omega⟩ + v5_63Num ⟨u.val + 4, by have := u.isLt; omega⟩ =
        2 * v6_63Num u := by
    decide
  have hc : (v5_63Num ⟨z.val, lt_trans z.isLt (by decide)⟩ : ℚ) +
      (v5_63Num ⟨z.val + 2 ^ (3 - 2) * (2 * 3 ^ 0), by have := z.isLt; omega⟩ : ℚ) =
      2 * (v6_63Num z : ℚ) := by
    exact_mod_cast (by simpa using hz z : v5_63Num ⟨z.val, lt_trans z.isLt (by decide)⟩ +
      v5_63Num ⟨z.val + 2 ^ (3 - 2) * (2 * 3 ^ 0), by have := z.isLt; omega⟩ = 2 * v6_63Num z)
  calc ((v5_63Num ⟨z.val, lt_trans z.isLt (by decide)⟩ : ℚ) / 262143 +
        (v5_63Num ⟨z.val + 2 ^ (3 - 2) * (2 * 3 ^ 0), by have := z.isLt; omega⟩ : ℚ) / 262143) / 2
      = ((v5_63Num ⟨z.val, lt_trans z.isLt (by decide)⟩ : ℚ) +
          (v5_63Num ⟨z.val + 2 ^ (3 - 2) * (2 * 3 ^ 0), by have := z.isLt; omega⟩ : ℚ)) / (2 * 262143) := by ring
    _ = (2 * (v6_63Num z : ℚ)) / (2 * 262143) := by rw [hc]
    _ = (v6_63Num z : ℚ) / 262143 := by ring

private def cluster6Of (k₂ : Fin 32) : Fin 6 :=
  if k₂.val = 15 then 0
  else if k₂.val = 23 then 1
  else if k₂.val = 31 then 2
  else if k₂.val = 3 ∨ k₂.val = 4 ∨ k₂.val = 29 then 3
  else if k₂.val = 13 ∨ k₂.val = 19 ∨ k₂.val = 20 then 4
  else 5

private def cluster6Row (c : Fin 6) : Fin 8 → ℤ :=
  match c with
  | 0 => ![0, 6, 0, 0, 0, 6, 0, 0]
  | 1 => ![3, 0, 3, 0, 3, 0, 3, 0]
  | 2 => ![0, 0, 0, 6, 0, 0, 0, 6]
  | 3 => ![2, 1, 2, 1, 2, 1, 2, 1]
  | 4 => ![0, 3, 0, 3, 0, 3, 0, 3]
  | 5 => ![1, 2, 1, 2, 1, 2, 1, 2]

private def cluster6Val : Fin 6 → ℤ := ![9888, 18752, 256, 14192, 5072, 9632]

private def cluster7Of (k₂ : Fin 32) : Fin 3 :=
  if k₂.val = 15 then 0
  else if k₂.val = 31 then 1
  else 2

private def cluster7Row (c : Fin 3) : Fin 4 → ℤ :=
  match c with
  | 0 => ![2, 1, 2, 1]
  | 1 => ![0, 3, 0, 3]
  | 2 => ![1, 2, 1, 2]

private def cluster7Val : Fin 3 → ℤ := ![14192, 5072, 9632]

private theorem c6_row_eq : ∀ z : Fin 64,
    c6Table z = cluster6Row (cluster6Of ⟨z.val / 2, by have := z.isLt; omega⟩) := by
  decide

private theorem c6_val_eq : ∀ c : Fin 6,
    (∑ k : Fin 8, cluster6Row c k * v5_63Num k) = 12 * cluster6Val c := by
  decide

private theorem c7_row_eq : ∀ z : Fin 64,
    c7Table z = cluster7Row (cluster7Of ⟨z.val / 2, by have := z.isLt; omega⟩) := by
  decide

private theorem c7_val_eq : ∀ c : Fin 3,
    (∑ k : Fin 4, cluster7Row c k * v6_63Num k) = 6 * cluster7Val c := by
  decide

private theorem jointBitModKer_63_pow6_fac :
    let U6 := jointUMat 6 2 * jointUMat 6 1
    let V6 := jointR1Mat 4 (by decide) * (jointR1Mat 5 (by decide) *
      (jointR1Mat 6 (by decide) * (jointVMat 6 1 (by decide) * jointVMat 6 2 (by decide))))
    (jointBitModKer 6 3) ^ 6 = U6 * scaledZ (12 : ℚ) c6Table * V6 := by
  intro U6 V6
  have h63 := jointBitModKer_uv_M (K := 6) (M := 2) (by decide) (by decide)
  have h62 := jointBitModKer_uv_M (K := 6) (M := 1) (by decide) (by decide)
  have h61_ar := jointBitModKer_uv_M1_AR (K := 6) (by decide)
  have h61 := jointBitModKer_uv_M1 (K := 6) (by decide)
  have h51_ar := jointBitModKer_uv_M1_AR (K := 5) (by decide)
  have h51 := jointBitModKer_uv_M1 (K := 5) (by decide)
  have h41_ar := jointBitModKer_uv_M1_AR (K := 4) (by decide)
  have h41 := jointBitModKer_uv_M1 (K := 4) (by decide)
  have hp63 : (jointBitModKer 6 3) ^ 6 =
      jointUMat 6 2 * (jointBitModKer 6 2) ^ 5 * jointVMat 6 2 (by decide) := by
    rw [h63.1, uv_pow_eq, h63.2]
  have hp62 : (jointBitModKer 6 2) ^ 5 =
      jointUMat 6 1 * (jointBitModKer 6 1) ^ 4 * jointVMat 6 1 (by decide) := by
    rw [h62.1, uv_pow_eq, h62.2]
  have hp61 : (jointBitModKer 6 1) ^ 4 =
      jointA1Mat 6 (by decide) * (jointBitModKer 5 1) ^ 3 * jointR1Mat 6 (by decide) := by
    rw [h61_ar, uv_pow_eq, h61.2]
  have hp51 : (jointBitModKer 5 1) ^ 3 =
      jointA1Mat 5 (by decide) * (jointBitModKer 4 1) ^ 2 * jointR1Mat 5 (by decide) := by
    rw [h51_ar, uv_pow_eq, h51.2]
  have hp41 : (jointBitModKer 4 1) ^ 2 =
      jointA1Mat 4 (by decide) * jointBitModKer 3 1 * jointR1Mat 4 (by decide) := by
    rw [h41_ar, uv_pow_eq, h41.2, pow_one]
  rw [hp63, hp62, hp61, hp51, hp41, c6_table_eq]
  dsimp only [U6, V6]
  simp only [Matrix.mul_assoc]

private theorem jointBitModKer_63_pow7_fac :
    let U6 := jointUMat 6 2 * jointUMat 6 1
    let V7 := jointR1Mat 3 (by decide) * (jointR1Mat 4 (by decide) * (jointR1Mat 5 (by decide) *
      (jointR1Mat 6 (by decide) * (jointVMat 6 1 (by decide) * jointVMat 6 2 (by decide)))))
    (jointBitModKer 6 3) ^ 7 = U6 * scaledZ (6 : ℚ) c7Table * V7 := by
  intro U6 V7
  have h63 := jointBitModKer_uv_M (K := 6) (M := 2) (by decide) (by decide)
  have h62 := jointBitModKer_uv_M (K := 6) (M := 1) (by decide) (by decide)
  have h61_ar := jointBitModKer_uv_M1_AR (K := 6) (by decide)
  have h61 := jointBitModKer_uv_M1 (K := 6) (by decide)
  have h51_ar := jointBitModKer_uv_M1_AR (K := 5) (by decide)
  have h51 := jointBitModKer_uv_M1 (K := 5) (by decide)
  have h41_ar := jointBitModKer_uv_M1_AR (K := 4) (by decide)
  have h41 := jointBitModKer_uv_M1 (K := 4) (by decide)
  have h31_ar := jointBitModKer_uv_M1_AR (K := 3) (by decide)
  have h31 := jointBitModKer_uv_M1 (K := 3) (by decide)
  have hp63 : (jointBitModKer 6 3) ^ 7 =
      jointUMat 6 2 * (jointBitModKer 6 2) ^ 6 * jointVMat 6 2 (by decide) := by
    rw [h63.1, uv_pow_eq, h63.2]
  have hp62 : (jointBitModKer 6 2) ^ 6 =
      jointUMat 6 1 * (jointBitModKer 6 1) ^ 5 * jointVMat 6 1 (by decide) := by
    rw [h62.1, uv_pow_eq, h62.2]
  have hp61 : (jointBitModKer 6 1) ^ 5 =
      jointA1Mat 6 (by decide) * (jointBitModKer 5 1) ^ 4 * jointR1Mat 6 (by decide) := by
    rw [h61_ar, uv_pow_eq, h61.2]
  have hp51 : (jointBitModKer 5 1) ^ 4 =
      jointA1Mat 5 (by decide) * (jointBitModKer 4 1) ^ 3 * jointR1Mat 5 (by decide) := by
    rw [h51_ar, uv_pow_eq, h51.2]
  have hp41 : (jointBitModKer 4 1) ^ 3 =
      jointA1Mat 4 (by decide) * (jointBitModKer 3 1) ^ 2 * jointR1Mat 4 (by decide) := by
    rw [h41_ar, uv_pow_eq, h41.2]
  have hp31 : (jointBitModKer 3 1) ^ 2 =
      jointA1Mat 3 (by decide) * jointBitModKer 2 1 * jointR1Mat 3 (by decide) := by
    have h31' : jointR1Mat 3 (by decide) * jointA1Mat 3 (by decide) = jointBitModKer 2 1 := h31.2
    rw [h31_ar, uv_pow_eq, pow_one (jointR1Mat 3 (by decide) * jointA1Mat 3 (by decide))]
    exact congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ =>
      jointA1Mat 3 (by decide) * M * jointR1Mat 3 (by decide)) h31'
  rw [hp63, hp62, hp61, hp51, hp41, hp31, c7_table_eq]
  dsimp only [U6, V7]
  simp only [Matrix.mul_assoc]

/-- **Exact `(6,3)` Flush-Horizon Cluster Theorem (`[FR1] + [FT1]`)**:
For the `(6,3)` kernel `P := jointBitModKer 6 3` (`576 × 576`):
1. At `t = 6`, rows depend only on the `6` pre-flush clusters (`23`-element `EQ-BULK`, `[7,9,59]`,
   `[27,39,41]`, `[31]`, `[47]`, `[63]`) with exact cardinalities `(1, 1, 1, 3, 3, 23)` totaling `32`,
   `(P ^ 6 *ᵥ ej₃)` attains the `6` pairwise-distinct values `{9888, 18752, 256, 14192, 5072, 9632} / 262143`
   on rows belonging to those clusters, and `(P ^ 6) i = (P ^ 6) i' ↔ cluster_6(i) = cluster_6(i')`;
2. At `t = 7`, rows collapse to `3` clusters (`30`-element `EQ-BULK`, `[31]`, `[63]`) with cardinalities
   `(1, 1, 30)`, `(P ^ 7 *ᵥ ej₃)` attains `{14192, 5072, 9632} / 262143`, and
   `(P ^ 7) i = (P ^ 7) i' ↔ cluster_7(i) = cluster_7(i')`;
3. At `t = 8 = 6 + 3 - 1`, all `32/32` odd classes collapse to `outerOne (jointPiVec 6 3)`. -/
theorem jointBitModKer_63_flush_clusters :
    let ej3 : Fin 576 → ℚ := fun j => if j.val % 18 = 0 then 1 else 0
    let c6 : Fin 576 → Fin 6 := fun i =>
      let k₂ := i.val / 18
      if k₂ = 15 then 0 else if k₂ = 23 then 1 else if k₂ = 31 then 2
      else if k₂ = 3 ∨ k₂ = 4 ∨ k₂ = 29 then 3
      else if k₂ = 13 ∨ k₂ = 19 ∨ k₂ = 20 then 4 else 5
    let c7 : Fin 576 → Fin 3 := fun i =>
      let k₂ := i.val / 18
      if k₂ = 15 then 0 else if k₂ = 31 then 1 else 2
    let w6 : Fin 6 → ℚ := ![9888 / 262143, 18752 / 262143, 256 / 262143,
        14192 / 262143, 5072 / 262143, 9632 / 262143]
    let w7 : Fin 3 → ℚ := ![14192 / 262143, 5072 / 262143, 9632 / 262143]
    ((∀ i : Fin 576, Matrix.mulVec (jointBitModKer 6 3 ^ 6) ej3 i = w6 (c6 i)) ∧
     (∀ i i' : Fin 576, (jointBitModKer 6 3 ^ 6) i = (jointBitModKer 6 3 ^ 6) i' ↔ c6 i = c6 i') ∧
     (Finset.univ.filter (fun k₂ : Fin 32 => k₂.val = 15)).card = 1 ∧
     (Finset.univ.filter (fun k₂ : Fin 32 => k₂.val = 23)).card = 1 ∧
     (Finset.univ.filter (fun k₂ : Fin 32 => k₂.val = 31)).card = 1 ∧
     (Finset.univ.filter (fun k₂ : Fin 32 => k₂.val = 3 ∨ k₂.val = 4 ∨ k₂.val = 29)).card = 3 ∧
     (Finset.univ.filter (fun k₂ : Fin 32 => k₂.val = 13 ∨ k₂.val = 19 ∨ k₂.val = 20)).card = 3 ∧
     (Finset.univ.filter (fun k₂ : Fin 32 =>
       k₂.val ≠ 15 ∧ k₂.val ≠ 23 ∧ k₂.val ≠ 31 ∧
       ¬ (k₂.val = 3 ∨ k₂.val = 4 ∨ k₂.val = 29) ∧
       ¬ (k₂.val = 13 ∨ k₂.val = 19 ∨ k₂.val = 20))).card = 23 ∧
     (∀ a b : Fin 6, a ≠ b → w6 a ≠ w6 b)) ∧
    ((∀ i : Fin 576, Matrix.mulVec (jointBitModKer 6 3 ^ 7) ej3 i = w7 (c7 i)) ∧
     (∀ i i' : Fin 576, (jointBitModKer 6 3 ^ 7) i = (jointBitModKer 6 3 ^ 7) i' ↔ c7 i = c7 i') ∧
     (Finset.univ.filter (fun k₂ : Fin 32 => k₂.val ≠ 15 ∧ k₂.val ≠ 31)).card = 30 ∧
     (∀ a b : Fin 3, a ≠ b → w7 a ≠ w7 b)) ∧
    (jointBitModKer 6 3 ^ 8 = outerOne (jointPiVec 6 3)) := by
  intro ej3 c6 c7 w6 w7
  have hc6_eq : ∀ i : Fin 576, c6 i = cluster6Of ⟨(proj63 i).val / 2, by have := (proj63 i).isLt; omega⟩ :=
    fun i => by
      dsimp only [c6, cluster6Of, proj63]
      have hdiv : ((i.val / 18) * 2 + i.val % 2) / 2 = i.val / 18 := by omega
      simp only [hdiv]
  have hc7_eq : ∀ i : Fin 576, c7 i = cluster7Of ⟨(proj63 i).val / 2, by have := (proj63 i).isLt; omega⟩ :=
    fun i => by
      dsimp only [c7, cluster7Of, proj63]
      have hdiv : ((i.val / 18) * 2 + i.val % 2) / 2 = i.val / 18 := by omega
      simp only [hdiv]
  have hfac6 := jointBitModKer_63_pow6_fac
  have hfac7 := jointBitModKer_63_pow7_fac
  let V6 := jointR1Mat 4 (by decide) * (jointR1Mat 5 (by decide) *
    (jointR1Mat 6 (by decide) * (jointVMat 6 1 (by decide) * jointVMat 6 2 (by decide))))
  let V7 := jointR1Mat 3 (by decide) * V6
  have hrow6_eq : ∀ i : Fin 576, ∀ j : Fin 576,
      (jointBitModKer 6 3 ^ 6) i j =
        ∑ k : Fin 8, ((cluster6Row (c6 i) k : ℚ) / 12) * V6 k j := by
    intro i j
    have hsum_z :
        (∑ z : Fin 64, (jointUMat 6 2 * jointUMat 6 1) i z * (scaledZ (12 : ℚ) c6Table * V6) z j) =
        ∑ z : Fin 64, if z = proj63 i then (scaledZ (12 : ℚ) c6Table * V6) (proj63 i) j else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [u6_proj63]; split_ifs with hz
      · subst hz; exact one_mul _
      · exact zero_mul _
    rw [hfac6, Matrix.mul_assoc]
    have hstep :
        ((jointUMat 6 2 * jointUMat 6 1) * (scaledZ (12 : ℚ) c6Table *
          (jointR1Mat 4 (by decide) * (jointR1Mat 5 (by decide) * (jointR1Mat 6 (by decide) *
            (jointVMat 6 1 (by decide) * jointVMat 6 2 (by decide))))))) i j =
        (scaledZ (12 : ℚ) c6Table * V6) (proj63 i) j := by
      rw [Matrix.mul_apply]
      refine Eq.trans hsum_z ?_
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hstep, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold scaledZ; simp only [Matrix.of_apply]
    rw [c6_row_eq, hc6_eq]
  have hrow7_eq : ∀ i : Fin 576, ∀ j : Fin 576,
      (jointBitModKer 6 3 ^ 7) i j =
        ∑ k : Fin 4, ((cluster7Row (c7 i) k : ℚ) / 6) * V7 k j := by
    intro i j
    have hsum_z :
        (∑ z : Fin 64, (jointUMat 6 2 * jointUMat 6 1) i z * (scaledZ (6 : ℚ) c7Table * V7) z j) =
        ∑ z : Fin 64, if z = proj63 i then (scaledZ (6 : ℚ) c7Table * V7) (proj63 i) j else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [u6_proj63]; split_ifs with hz
      · subst hz; exact one_mul _
      · exact zero_mul _
    rw [hfac7, Matrix.mul_assoc]
    have hstep :
        ((jointUMat 6 2 * jointUMat 6 1) * (scaledZ (6 : ℚ) c7Table *
          (jointR1Mat 3 (by decide) * (jointR1Mat 4 (by decide) * (jointR1Mat 5 (by decide) *
            (jointR1Mat 6 (by decide) * (jointVMat 6 1 (by decide) * jointVMat 6 2 (by decide)))))))) i j =
        (scaledZ (6 : ℚ) c7Table * V7) (proj63 i) j := by
      rw [Matrix.mul_apply]
      refine Eq.trans hsum_z ?_
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hstep, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold scaledZ; simp only [Matrix.of_apply]
    rw [c7_row_eq, hc7_eq]
  have hmv6 : ∀ i : Fin 576, Matrix.mulVec (jointBitModKer 6 3 ^ 6) ej3 i = w6 (c6 i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    have hs : (∑ x : Fin 576, (jointBitModKer 6 3 ^ 6) i x * ej3 x) =
        ∑ k : Fin 8, ((cluster6Row (c6 i) k : ℚ) / 12) * Matrix.mulVec V6 ej3 k := by
      have ht : ∀ x : Fin 576, (jointBitModKer 6 3 ^ 6) i x * ej3 x =
          ∑ k : Fin 8, ((cluster6Row (c6 i) k : ℚ) / 12) * V6 k x * ej3 x := fun x => by
        rw [hrow6_eq i x, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun x _ => ht x, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hs]
    have hV6 : Matrix.mulVec V6 ej3 = fun k => (v5_63Num k : ℚ) / 262143 := by
      dsimp only [V6]
      simp only [← Matrix.mulVec_mulVec]
      exact jointBitModKer_63_v5_eq
    rw [hV6]
    have hdiv6 : ∀ k : Fin 8, ((cluster6Row (c6 i) k : ℚ) / 12) * ((v5_63Num k : ℚ) / 262143) =
        (((cluster6Row (c6 i) k * v5_63Num k : ℤ) : ℚ)) / (12 * 262143) := fun k => by
      push_cast; ring
    have hnum' : (∑ k : Fin 8, ((cluster6Row (c6 i) k : ℚ) / 12) * ((v5_63Num k : ℚ) / 262143)) =
        (∑ k : Fin 8, (((cluster6Row (c6 i) k * v5_63Num k : ℤ) : ℚ))) / (12 * 262143) := by
      rw [Finset.sum_congr rfl fun k _ => hdiv6 k, ← Finset.sum_div]
    have hc_q : (∑ k : Fin 8, (((cluster6Row (c6 i) k * v5_63Num k : ℤ) : ℚ))) =
        12 * (cluster6Val (c6 i) : ℚ) := by
      have hi : ((∑ k : Fin 8, cluster6Row (c6 i) k * v5_63Num k : ℤ) : ℚ) = 12 * (cluster6Val (c6 i) : ℚ) := by
        exact_mod_cast c6_val_eq (c6 i)
      simpa only [Int.cast_sum] using hi
    rw [hnum', hc_q]
    have hw_eq : ∀ u : Fin 6, (12 * (cluster6Val u : ℚ)) / (12 * 262143) = w6 u := fun u => by
      fin_cases u <;> dsimp only [cluster6Val, w6] <;> norm_num
    exact hw_eq (c6 i)
  have hmv7 : ∀ i : Fin 576, Matrix.mulVec (jointBitModKer 6 3 ^ 7) ej3 i = w7 (c7 i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    have hs : (∑ x : Fin 576, (jointBitModKer 6 3 ^ 7) i x * ej3 x) =
        ∑ k : Fin 4, ((cluster7Row (c7 i) k : ℚ) / 6) * Matrix.mulVec V7 ej3 k := by
      have ht : ∀ x : Fin 576, (jointBitModKer 6 3 ^ 7) i x * ej3 x =
          ∑ k : Fin 4, ((cluster7Row (c7 i) k : ℚ) / 6) * V7 k x * ej3 x := fun x => by
        rw [hrow7_eq i x, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun x _ => ht x, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hs]
    have hV7 : Matrix.mulVec V7 ej3 = fun k => (v6_63Num k : ℚ) / 262143 := by
      dsimp only [V7, V6]
      simp only [← Matrix.mulVec_mulVec]
      exact jointBitModKer_63_v6_eq
    rw [hV7]
    have hdiv7 : ∀ k : Fin 4, ((cluster7Row (c7 i) k : ℚ) / 6) * ((v6_63Num k : ℚ) / 262143) =
        (((cluster7Row (c7 i) k * v6_63Num k : ℤ) : ℚ)) / (6 * 262143) := fun k => by
      push_cast; ring
    have hnum' : (∑ k : Fin 4, ((cluster7Row (c7 i) k : ℚ) / 6) * ((v6_63Num k : ℚ) / 262143)) =
        (∑ k : Fin 4, (((cluster7Row (c7 i) k * v6_63Num k : ℤ) : ℚ))) / (6 * 262143) := by
      rw [Finset.sum_congr rfl fun k _ => hdiv7 k, ← Finset.sum_div]
    have hc_q : (∑ k : Fin 4, (((cluster7Row (c7 i) k * v6_63Num k : ℤ) : ℚ))) =
        6 * (cluster7Val (c7 i) : ℚ) := by
      have hi : ((∑ k : Fin 4, cluster7Row (c7 i) k * v6_63Num k : ℤ) : ℚ) = 6 * (cluster7Val (c7 i) : ℚ) := by
        exact_mod_cast c7_val_eq (c7 i)
      simpa only [Int.cast_sum] using hi
    rw [hnum', hc_q]
    have hw_eq : ∀ u : Fin 3, (6 * (cluster7Val u : ℚ)) / (6 * 262143) = w7 u := fun u => by
      fin_cases u <;> dsimp only [cluster7Val, w7] <;> norm_num
    exact hw_eq (c7 i)
  have hdist6 : ∀ a b : Fin 6, a ≠ b → w6 a ≠ w6 b := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | (dsimp only [w6]; norm_num)
  have hdist7 : ∀ a b : Fin 3, a ≠ b → w7 a ≠ w7 b := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hab | (dsimp only [w7]; norm_num)
  have hiff6 : ∀ i i' : Fin 576, (jointBitModKer 6 3 ^ 6) i = (jointBitModKer 6 3 ^ 6) i' ↔ c6 i = c6 i' := by
    intro i i'; constructor
    · intro hrow; by_contra hc
      have hmv_eq : Matrix.mulVec (jointBitModKer 6 3 ^ 6) ej3 i =
          Matrix.mulVec (jointBitModKer 6 3 ^ 6) ej3 i' :=
        congrArg (fun row => dotProduct row ej3) hrow
      rw [hmv6, hmv6] at hmv_eq
      exact hdist6 (c6 i) (c6 i') hc hmv_eq
    · intro hc; funext j; rw [hrow6_eq i j, hrow6_eq i' j, hc]
  have hiff7 : ∀ i i' : Fin 576, (jointBitModKer 6 3 ^ 7) i = (jointBitModKer 6 3 ^ 7) i' ↔ c7 i = c7 i' := by
    intro i i'; constructor
    · intro hrow; by_contra hc
      have hmv_eq : Matrix.mulVec (jointBitModKer 6 3 ^ 7) ej3 i =
          Matrix.mulVec (jointBitModKer 6 3 ^ 7) ej3 i' :=
        congrArg (fun row => dotProduct row ej3) hrow
      rw [hmv7, hmv7] at hmv_eq
      exact hdist7 (c7 i) (c7 i') hc hmv_eq
    · intro hc; funext j; rw [hrow7_eq i j, hrow7_eq i' j, hc]
  have h8 : jointBitModKer 6 3 ^ 8 = outerOne (jointPiVec 6 3) :=
    (jointBitModKer_collapse_all_KM 6 3 (by decide) (by decide)).2.2.2.2.2.1
  exact ⟨⟨hmv6, hiff6, by decide, by decide, by decide, by decide, by decide, by decide, hdist6⟩,
    ⟨hmv7, hiff7, by decide, hdist7⟩, h8⟩

/-!
## §3.3 General `(2^K · 3^M · p)` Lift, Exact Marginal, Semi-Conjugacy, & Prime Obstruction
-/

theorem mul_add_lt_mul {a b c d : ℕ} (ha : a < c) (hb : b < d) : a * d + b < c * d := by
  nlinarith

private theorem sum_fin_mul {A B : ℕ} (hB : 0 < B) (f : Fin (A * B) → ℚ) :
    (∑ x : Fin (A * B), f x) =
      ∑ a : Fin A, ∑ b : Fin B, f ⟨a.val * B + b.val, mul_add_lt_mul a.isLt b.isLt⟩ := by
  let e : Fin (A * B) ≃ Fin A × Fin B :=
    { toFun := fun x =>
        (⟨x.val / B, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.isLt (mul_comm _ _))⟩,
         ⟨x.val % B, Nat.mod_lt _ hB⟩)
      invFun := fun p => ⟨p.1.val * B + p.2.val, mul_add_lt_mul p.1.isLt p.2.isLt⟩
      left_inv := fun x =>
        Fin.ext (by change (x.val / B) * B + x.val % B = x.val; rw [mul_comm, Nat.div_add_mod])
      right_inv := fun p => by
        rcases p with ⟨a, b⟩
        apply Prod.ext <;> apply Fin.ext
        · change (a.val * B + b.val) / B = a.val
          rw [mul_comm a.val B, Nat.mul_add_div hB, Nat.div_eq_of_lt b.isLt, add_zero]
        · change (a.val * B + b.val) % B = b.val
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.isLt] }
  refine (Fintype.sum_equiv e f
    (fun p => f ⟨p.1.val * B + p.2.val, mul_add_lt_mul p.1.isLt p.2.isLt⟩)
    (fun x => by
      congr 1; apply Fin.ext
      change x.val = (x.val / B) * B + x.val % B
      rw [mul_comm (x.val / B) B, Nat.div_add_mod])).trans (Fintype.sum_prod_type _)

/-- Exact integer denominator `(2 ^ lcm(2 · 3^(M-1), ord2) - 1) · 2^(K-1)` of the joint
`mod (2^K · 3^M · p)` transition kernel. -/
def jointPrimeDenom (K M ord2 : ℕ) : ℤ :=
  (2 ^ (Nat.lcm (2 * 3 ^ (M - 1)) ord2) - 1 : ℤ) * (2 ^ (K - 1) : ℤ)

/-- Integer numerator table of the joint `mod (2^K · 3^M · p)` transition matrix on
`(ℤ / 2^K ℤ)^× × (ℤ / 3^M ℤ)^× × (ℤ / p ℤ)` (with `L = lcm(2 · 3^(M-1), ord2)` geometric period). -/
def jointPrimeKerNum (K M p ord2 : ℕ) :
    Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1)) * p) →
      Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1)) * p) → ℤ :=
  let n₃ := 2 * 3 ^ (M - 1)
  let m₃ := 3 ^ M
  let inv2_3 := (m₃ + 1) / 2
  let inv2_p := (p + 1) / 2
  let L := Nat.lcm n₃ ord2
  fun i j =>
    let i₂ := (i.val / p) / n₃
    let i₃ := (i.val / p) % n₃
    let ip := i.val % p
    let j₂ := (j.val / p) / n₃
    let j₃ := (j.val / p) % n₃
    let jp := j.val % p
    let r₂ := 2 * i₂ + 1
    let r₃ := unitThreePowOfFin i₃
    let s₂ := 2 * j₂ + 1
    let s₃ := unitThreePowOfFin j₃
    let y₂ := 3 * r₂ + 1
    let y₃ := (3 * r₃ + 1) % m₃
    let yp := (3 * ip + 1) % p
    let v := twoValBounded (K + 4) y₂
    if v < K then
      let q₂ := (y₂ / 2 ^ v) % 2 ^ (K - v)
      let q₃ := (y₃ * powModNat inv2_3 v m₃) % m₃
      let qp := (yp * powModNat inv2_p v p) % p
      if s₂ % 2 ^ (K - v) = q₂ ∧ s₃ = q₃ ∧ jp = qp then
        ((2 ^ L - 1) * 2 ^ (K - 1 - v) : ℤ)
      else 0
    else
      ∑ t₀ ∈ Finset.range L,
        if (y₃ * powModNat inv2_3 (K + t₀) m₃) % m₃ = s₃ ∧
            (yp * powModNat inv2_p (K + t₀) p) % p = jp then
          (2 ^ (L - 1 - t₀) : ℤ)
        else 0

/-- Exact rational Markov transition matrix `P_{K, M, p}` on `(ℤ / 2^K ℤ)^× × (ℤ / 3^M ℤ)^× × (ℤ / p ℤ)`. -/
def jointPrimeKer (K M p ord2 : ℕ) :
    Matrix (Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1)) * p))
      (Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1)) * p)) ℚ :=
  scaledIntMat (jointPrimeDenom K M ord2) (jointPrimeKerNum K M p ord2)

/-- Left fiber-averaging lift matrix `Fin p → Fin (2^(K-1) · 2 · 3^(M-1) · p)` (at `i₃ = 0`). -/
def primeLiftLeft (K M p : ℕ) :
    Matrix (Fin p) (Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1)) * p)) ℚ :=
  Matrix.of fun ip i =>
    if i.val % p = ip.val ∧ (i.val / p) % (2 * 3 ^ (M - 1)) = 0 then
      1 / (2 : ℚ) ^ (K - 1)
    else 0

/-- Right projection matrix `Fin (2^(K-1) · 2 · 3^(M-1) · p) → Fin p` summing over `(2^K, 3^M)`. -/
def primeProjRight (K M p : ℕ) :
    Matrix (Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1)) * p)) (Fin p) ℚ :=
  Matrix.of fun j jp => if j.val % p = jp.val then 1 else 0

private theorem jointPrimeDenom_pos {K M ord2 : ℕ} (hord : 1 ≤ ord2) :
    0 < jointPrimeDenom K M ord2 := by
  have hn_pos : 0 < 2 * 3 ^ (M - 1) := by positivity
  have hL_pos : 0 < Nat.lcm (2 * 3 ^ (M - 1)) ord2 := Nat.lcm_pos hn_pos (by omega)
  have h1 : (1 : ℤ) < 2 ^ Nat.lcm (2 * 3 ^ (M - 1)) ord2 := by
    exact_mod_cast Nat.one_lt_pow hL_pos.ne' (by decide)
  have h2 : (0 : ℤ) < 2 ^ (K - 1) := by positivity
  exact mul_pos (sub_pos.mpr h1) h2

theorem jointPrimeKer_nonneg {K M p ord2 : ℕ} (_hM : 1 ≤ M) (hord : 1 ≤ ord2)
    (i j : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1)) * p)) :
    0 ≤ jointPrimeKer K M p ord2 i j := by
  unfold jointPrimeKer scaledIntMat
  simp only [Matrix.of_apply]
  refine div_nonneg ?_ (by exact_mod_cast (jointPrimeDenom_pos (K := K) (M := M) hord).le)
  unfold jointPrimeKerNum
  dsimp only
  split_ifs
  · have h1 : (1 : ℤ) ≤ 2 ^ Nat.lcm (2 * 3 ^ (M - 1)) ord2 := by
      exact_mod_cast Nat.one_le_two_pow
    exact_mod_cast mul_nonneg (sub_nonneg.mpr h1) (by positivity)
  · norm_num
  · rw [Int.cast_sum]
    exact Finset.sum_nonneg fun t₀ _ => by split_ifs <;> positivity

/-- **Exact `mod (2^K · 3^M)` Marginal**: summing `jointPrimeKer K M p ord2` over all target residues
`jp ∈ Fin p` reproduces `jointBitModKer K M` identically (independent of the starting residue `ip`). -/
theorem jointPrimeKer_marginal {K M p ord2 : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hp : 1 ≤ p) (hord : 1 ≤ ord2)
    (i : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1)) * p))
    (j₂₃ : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1)))) :
    (∑ jp : Fin p,
      jointPrimeKer K M p ord2 i
        ⟨j₂₃.val * p + jp.val, mul_add_lt_mul j₂₃.isLt jp.isLt⟩) =
      jointBitModKer K M
        ⟨i.val / p, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm _ _))⟩ j₂₃ := by
  let n₃ := 2 * 3 ^ (M - 1)
  let m₃ := 3 ^ M
  let inv2_3 := (m₃ + 1) / 2
  let inv2_p := (p + 1) / 2
  let L := Nat.lcm n₃ ord2
  have hn_pos : 0 < n₃ := by positivity
  have hL_pos : 0 < L := Nat.lcm_pos hn_pos (by omega)
  let i₂ := (i.val / p) / n₃
  let i₃ := (i.val / p) % n₃
  let ip := i.val % p
  let y₂ := 3 * (2 * i₂ + 1) + 1
  let y₃ := (3 * unitThreePowOfFin i₃ + 1) % m₃
  let yp := (3 * ip + 1) % p
  let v := twoValBounded (K + 4) y₂
  let j₂ := j₂₃.val / n₃
  let j₃ := j₂₃.val % n₃
  let s₂ := 2 * j₂ + 1
  let s₃ := unitThreePowOfFin j₃
  have hden_p : (jointPrimeDenom K M ord2 : ℚ) = ((2 ^ L - 1 : ℕ) : ℚ) * ((2 : ℚ) ^ (K - 1)) := by
    unfold jointPrimeDenom
    dsimp only [L, n₃]
    have h1 : 1 ≤ 2 ^ Nat.lcm (2 * 3 ^ (M - 1)) ord2 := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h1]; ring
  have hden_j : (jointDenom K M : ℚ) = ((2 ^ n₃ - 1 : ℕ) : ℚ) * ((2 : ℚ) ^ (K - 1)) := by
    unfold jointDenom
    have h1 : 1 ≤ 2 ^ n₃ := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h1]; rfl
  have hL_ne : ((2 ^ L - 1 : ℕ) : ℚ) ≠ 0 := by
    have : 1 < 2 ^ L := Nat.one_lt_pow hL_pos.ne' (by decide)
    exact Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : ((2 ^ n₃ - 1 : ℕ) : ℚ) ≠ 0 := by
    have : 1 < 2 ^ n₃ := Nat.one_lt_pow hn_pos.ne' (by decide)
    exact Nat.cast_ne_zero.mpr (by omega)
  have h2K_ne : (2 : ℚ) ^ (K - 1) ≠ 0 := by positivity
  have hdiv_j : ∀ jp : Fin p,
      (⟨j₂₃.val * p + jp.val, mul_add_lt_mul j₂₃.isLt jp.isLt⟩ :
        Fin (2 ^ (K - 1) * n₃ * p)).val / p = j₂₃.val := fun jp => by
    change (j₂₃.val * p + jp.val) / p = j₂₃.val
    rw [mul_comm j₂₃.val p, Nat.mul_add_div hp, Nat.div_eq_of_lt jp.isLt, add_zero]
  have hmod_j : ∀ jp : Fin p,
      (⟨j₂₃.val * p + jp.val, mul_add_lt_mul j₂₃.isLt jp.isLt⟩ :
        Fin (2 ^ (K - 1) * n₃ * p)).val % p = jp.val := fun jp => by
    change (j₂₃.val * p + jp.val) % p = jp.val
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt jp.isLt]
  have h_lhs_term : ∀ jp : Fin p,
      ((jointPrimeKerNum K M p ord2 i
          ⟨j₂₃.val * p + jp.val, mul_add_lt_mul j₂₃.isLt jp.isLt⟩ : ℤ) : ℚ) =
        if v < K then
          if s₂ % 2 ^ (K - v) = (y₂ / 2 ^ v) % 2 ^ (K - v) ∧
              s₃ = (y₃ * powModNat inv2_3 v m₃) % m₃ ∧
              jp.val = (yp * powModNat inv2_p v p) % p then
            (((2 ^ L - 1 : ℕ) * 2 ^ (K - 1 - v) : ℕ) : ℚ) else 0
        else
          ∑ t₀ ∈ Finset.range L,
            if (y₃ * powModNat inv2_3 (K + t₀) m₃) % m₃ = s₃ ∧
                (yp * powModNat inv2_p (K + t₀) p) % p = jp.val then
              ((2 ^ (L - 1 - t₀) : ℕ) : ℚ) else 0 := by
    intro jp
    unfold jointPrimeKerNum
    dsimp only
    have hdiv_raw : (j₂₃.val * p + jp.val) / p = j₂₃.val := hdiv_j jp
    have hmod_raw : (j₂₃.val * p + jp.val) % p = jp.val := hmod_j jp
    change ((if v < K then
        if (2 * ((j₂₃.val * p + jp.val) / p / n₃) + 1) % 2 ^ (K - v) = (y₂ / 2 ^ v) % 2 ^ (K - v) ∧
            unitThreePowOfFin ((j₂₃.val * p + jp.val) / p % n₃) = (y₃ * powModNat inv2_3 v m₃) % m₃ ∧
            (j₂₃.val * p + jp.val) % p = (yp * powModNat inv2_p v p) % p then
          ((2 ^ L - 1) * 2 ^ (K - 1 - v) : ℤ) else 0
      else
        ∑ t₀ ∈ Finset.range L,
          if (y₃ * powModNat inv2_3 (K + t₀) m₃) % m₃ = unitThreePowOfFin ((j₂₃.val * p + jp.val) / p % n₃) ∧
              (yp * powModNat inv2_p (K + t₀) p) % p = (j₂₃.val * p + jp.val) % p then
            (2 ^ (L - 1 - t₀) : ℤ) else 0 : ℤ) : ℚ) = _
    rw [hdiv_raw, hmod_raw]
    by_cases hv : v < K
    · rw [cond_true_eq hv, cond_true_eq hv]
      split_ifs
      · have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
        push_cast [Nat.cast_sub h1]; rfl
      · rfl
    · rw [cond_false_eq hv, cond_false_eq hv, Int.cast_sum]
      refine Finset.sum_congr rfl fun t₀ _ => ?_
      split_ifs <;> simp
  unfold jointPrimeKer jointBitModKer scaledIntMat
  simp only [Matrix.of_apply]
  rw [← Finset.sum_div, Finset.sum_congr rfl fun jp _ => h_lhs_term jp]
  have hrhs_term :
      ((jointBitModKerNum K M
          ⟨i.val / p, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm _ _))⟩ j₂₃ : ℤ) : ℚ) =
        if v < K then
          if s₂ % 2 ^ (K - v) = (y₂ / 2 ^ v) % 2 ^ (K - v) ∧
              s₃ = (y₃ * powModNat inv2_3 v m₃) % m₃ then
            (((2 ^ n₃ - 1 : ℕ) * 2 ^ (K - 1 - v) : ℕ) : ℚ) else 0
        else
          ∑ t₀ ∈ Finset.range n₃,
            if (y₃ * powModNat inv2_3 (K + t₀) m₃) % m₃ = s₃ then
              ((2 ^ (n₃ - 1 - t₀) : ℕ) : ℚ) else 0 := by
    unfold jointBitModKerNum
    dsimp only
    by_cases hv : v < K
    · rw [cond_true_eq hv, cond_true_eq hv]
      split_ifs
      · have h1 : 1 ≤ 2 ^ n₃ := Nat.one_le_two_pow
        push_cast [Nat.cast_sub h1]; rfl
      · rfl
    · rw [cond_false_eq hv, cond_false_eq hv, Int.cast_sum]
      refine Finset.sum_congr rfl fun t₀ _ => ?_
      dsimp only [n₃]
      split_ifs <;> simp
  rw [hrhs_term, hden_p, hden_j]
  by_cases hv : v < K
  · simp_rw [cond_true_eq hv]
    by_cases hc : s₂ % 2 ^ (K - v) = (y₂ / 2 ^ v) % 2 ^ (K - v) ∧
        s₃ = (y₃ * powModNat inv2_3 v m₃) % m₃
    · let qp : Fin p := ⟨(yp * powModNat inv2_p v p) % p, Nat.mod_lt _ hp⟩
      have hterm_jp : ∀ jp : Fin p,
          (if s₂ % 2 ^ (K - v) = (y₂ / 2 ^ v) % 2 ^ (K - v) ∧
              s₃ = (y₃ * powModNat inv2_3 v m₃) % m₃ ∧ jp.val = (yp * powModNat inv2_p v p) % p then
            (((2 ^ L - 1 : ℕ) * 2 ^ (K - 1 - v) : ℕ) : ℚ) else 0) =
          if jp = qp then (((2 ^ L - 1 : ℕ) * 2 ^ (K - 1 - v) : ℕ) : ℚ) else 0 := fun jp => by
        refine if_congr ⟨fun h => Fin.ext h.2.2, fun h => ⟨hc.1, hc.2, by rw [h]⟩⟩ rfl rfl
      rw [Finset.sum_congr rfl fun jp _ => hterm_jp jp, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, hc, true_and]
      push_cast; field_simp [hL_ne, hn_ne, h2K_ne]
    · have hterm_jp : ∀ jp : Fin p,
          (if s₂ % 2 ^ (K - v) = (y₂ / 2 ^ v) % 2 ^ (K - v) ∧
              s₃ = (y₃ * powModNat inv2_3 v m₃) % m₃ ∧ jp.val = (yp * powModNat inv2_p v p) % p then
            (((2 ^ L - 1 : ℕ) * 2 ^ (K - 1 - v) : ℕ) : ℚ) else 0) = 0 := fun jp => by
        exact cond_false_eq (fun h => hc ⟨h.1, h.2.1⟩) _ _
      rw [Finset.sum_congr rfl fun jp _ => hterm_jp jp, Finset.sum_const_zero, zero_div,
        cond_false_eq hc, zero_div]
  · simp_rw [cond_false_eq hv]
    rw [Finset.sum_comm]
    have hinner : ∀ t₀ ∈ Finset.range L,
        (∑ jp : Fin p,
          if (y₃ * powModNat inv2_3 (K + t₀) m₃) % m₃ = s₃ ∧
              (yp * powModNat inv2_p (K + t₀) p) % p = jp.val then
            ((2 ^ (L - 1 - t₀) : ℕ) : ℚ) else 0) =
        if (y₃ * powModNat inv2_3 (K + t₀) m₃) % m₃ = s₃ then
          ((2 ^ (L - 1 - t₀) : ℕ) : ℚ) else 0 := by
      intro t₀ _
      by_cases ht : (y₃ * powModNat inv2_3 (K + t₀) m₃) % m₃ = s₃
      · let qpt : Fin p := ⟨(yp * powModNat inv2_p (K + t₀) p) % p, Nat.mod_lt _ hp⟩
        have hjp_eq : ∀ jp : Fin p,
            (if (y₃ * powModNat inv2_3 (K + t₀) m₃) % m₃ = s₃ ∧
                (yp * powModNat inv2_p (K + t₀) p) % p = jp.val then
              ((2 ^ (L - 1 - t₀) : ℕ) : ℚ) else 0) =
            if jp = qpt then ((2 ^ (L - 1 - t₀) : ℕ) : ℚ) else 0 := fun jp =>
          if_congr ⟨fun h => Fin.ext h.2.symm, fun h => ⟨ht, by rw [h]⟩⟩ rfl rfl
        rw [Finset.sum_congr rfl fun jp _ => hjp_eq jp, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, ht]
      · have hjp0 : ∀ jp : Fin p,
            (if (y₃ * powModNat inv2_3 (K + t₀) m₃) % m₃ = s₃ ∧
                (yp * powModNat inv2_p (K + t₀) p) % p = jp.val then
              ((2 ^ (L - 1 - t₀) : ℕ) : ℚ) else 0) = 0 := fun jp =>
          cond_false_eq (fun h => ht h.1) _ _
        rw [Finset.sum_congr rfl fun jp _ => hjp0 jp, Finset.sum_const_zero, cond_false_eq ht]
    rw [Finset.sum_congr rfl hinner]
    let g : ℕ → ℚ := fun t => if (y₃ * powModNat inv2_3 (K - 1 + t) m₃) % m₃ = s₃ then 1 else 0
    have hper_g : ∀ t : ℕ, g (t + n₃) = g t := fun t => by
      dsimp only [g]
      have hm1 : 1 < m₃ := by dsimp only [m₃]; exact Nat.one_lt_pow (by omega) (by decide)
      have hpow : powModNat inv2_3 (K - 1 + (t + n₃)) m₃ = powModNat inv2_3 (K - 1 + t) m₃ := by
        rw [show K - 1 + (t + n₃) = (K - 1 + t) + n₃ by omega]
        rw [powModNat_eq, powModNat_eq, pow_add, Nat.mul_mod, inv2_pow_mod_three_pow hM,
          Nat.mod_eq_of_lt hm1, mul_one, Nat.mod_mod]
      rw [hpow]
    have hdt_L := dyadicTailPeriodicSum g n₃ L hn_pos hL_pos (Nat.dvd_lcm_left _ _) hper_g 1 le_rfl
    have hdt_n := dyadicTailPeriodicSum g n₃ n₃ hn_pos hn_pos dvd_rfl hper_g 1 le_rfl
    simp only [Nat.sub_self, pow_zero, one_mul, Finset.Ico_self, Finset.sum_empty, zero_add] at hdt_L hdt_n
    have hEq_div :
        (∑ t₀ ∈ Finset.range L, ((2 ^ (L - 1 - t₀) : ℕ) : ℚ) * g (1 + t₀)) / ((2 ^ L - 1 : ℕ) : ℚ) =
        (∑ t₀ ∈ Finset.range n₃, ((2 ^ (n₃ - 1 - t₀) : ℕ) : ℚ) * g (1 + t₀)) / ((2 ^ n₃ - 1 : ℕ) : ℚ) :=
      hdt_L.trans hdt_n.symm
    have hL_rew :
        (∑ t₀ ∈ Finset.range L,
          if (y₃ * powModNat inv2_3 (K + t₀) m₃) % m₃ = s₃ then ((2 ^ (L - 1 - t₀) : ℕ) : ℚ) else 0) =
        ∑ t₀ ∈ Finset.range L, ((2 ^ (L - 1 - t₀) : ℕ) : ℚ) * g (1 + t₀) := by
      refine Finset.sum_congr rfl fun t₀ _ => ?_
      dsimp only [g]
      rw [show K - 1 + (1 + t₀) = K + t₀ by omega]
      split_ifs <;> ring
    have hn_rew :
        (∑ t₀ ∈ Finset.range n₃,
          if (y₃ * powModNat inv2_3 (K + t₀) m₃) % m₃ = s₃ then ((2 ^ (n₃ - 1 - t₀) : ℕ) : ℚ) else 0) =
        ∑ t₀ ∈ Finset.range n₃, ((2 ^ (n₃ - 1 - t₀) : ℕ) : ℚ) * g (1 + t₀) := by
      refine Finset.sum_congr rfl fun t₀ _ => ?_
      dsimp only [g]
      rw [show K - 1 + (1 + t₀) = K + t₀ by omega]
      split_ifs <;> ring
    rw [hL_rew, hn_rew, ← div_div, ← div_div, hEq_div]

/-- `jointPrimeKer K M p ord2` is row-stochastic for all `K ≥ 1, M ≥ 1, p ≥ 1, ord2 ≥ 1`. -/
theorem jointPrimeKer_rowSum {K M p ord2 : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hp : 1 ≤ p) (hord : 1 ≤ ord2)
    (i : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1)) * p)) :
    (∑ j : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1)) * p), jointPrimeKer K M p ord2 i j) = 1 := by
  rw [sum_fin_mul hp]
  have ht : ∀ j₂₃ : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))),
      (∑ jp : Fin p, jointPrimeKer K M p ord2 i
        ⟨j₂₃.val * p + jp.val, mul_add_lt_mul j₂₃.isLt jp.isLt⟩) =
        jointBitModKer K M
          ⟨i.val / p, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (mul_comm _ _))⟩ j₂₃ :=
    fun j₂₃ => jointPrimeKer_marginal hK hM hp hord i j₂₃
  rw [Finset.sum_congr rfl fun j₂₃ _ => ht j₂₃]
  exact jointBitModKer_rowSum hK hM _

theorem primeLiftLeft_rowSum {K M p : ℕ} (_hM : 1 ≤ M) (hp : 1 ≤ p) (ip : Fin p) :
    (∑ i : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1)) * p), primeLiftLeft K M p ip i) = 1 := by
  let n₃ := 2 * 3 ^ (M - 1)
  have hn_pos : 0 < n₃ := by positivity
  change (∑ i : Fin ((2 ^ (K - 1) * n₃) * p), primeLiftLeft K M p ip i) = 1
  rw [sum_fin_mul hp, Finset.sum_comm]
  have hinner : ∀ mp : Fin p,
      (∑ i₂₃ : Fin (2 ^ (K - 1) * n₃),
        primeLiftLeft K M p ip
          ⟨i₂₃.val * p + mp.val, mul_add_lt_mul i₂₃.isLt mp.isLt⟩) =
      if mp = ip then 1 else 0 := by
    intro mp
    rw [sum_fin_mul hn_pos]
    have ht : ∀ i₂ : Fin (2 ^ (K - 1)), ∀ i₃ : Fin n₃,
        primeLiftLeft K M p ip
          ⟨(i₂.val * n₃ + i₃.val) * p + mp.val,
            mul_add_lt_mul (mul_add_lt_mul i₂.isLt i₃.isLt) mp.isLt⟩ =
          if i₃ = ⟨0, hn_pos⟩ ∧ mp = ip then 1 / (2 : ℚ) ^ (K - 1) else 0 := by
      intro i₂ i₃
      unfold primeLiftLeft; simp only [Matrix.of_apply]
      have hdiv : ((i₂.val * n₃ + i₃.val) * p + mp.val) / p = i₂.val * n₃ + i₃.val := by
        rw [mul_comm (i₂.val * n₃ + i₃.val) p, Nat.mul_add_div hp, Nat.div_eq_of_lt mp.isLt, add_zero]
      have hmodp : ((i₂.val * n₃ + i₃.val) * p + mp.val) % p = mp.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt mp.isLt]
      have hmod3 : (i₂.val * n₃ + i₃.val) % n₃ = i₃.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i₃.isLt]
      change (if ((i₂.val * n₃ + i₃.val) * p + mp.val) % p = ip.val ∧
          (((i₂.val * n₃ + i₃.val) * p + mp.val) / p) % n₃ = 0 then _ else 0) = _
      rw [hdiv, hmodp, hmod3]
      refine if_congr ⟨fun h => ⟨Fin.ext h.2, Fin.ext h.1⟩, fun h => ⟨by rw [h.2], by rw [h.1]⟩⟩ rfl rfl
    rw [Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun i₃ _ => ht i₂ i₃]
    have hsum_i₃ : ∀ i₂ : Fin (2 ^ (K - 1)),
        (∑ i₃ : Fin n₃, if i₃ = ⟨0, hn_pos⟩ ∧ mp = ip then (1 / (2 : ℚ) ^ (K - 1)) else 0) =
        if mp = ip then 1 / (2 : ℚ) ^ (K - 1) else 0 := by
      intro i₂
      by_cases hmp : mp = ip
      · have hite : ∀ i₃ : Fin n₃,
            (if i₃ = ⟨0, hn_pos⟩ ∧ mp = ip then (1 / (2 : ℚ) ^ (K - 1)) else 0) =
            if i₃ = ⟨0, hn_pos⟩ then 1 / (2 : ℚ) ^ (K - 1) else 0 := fun i₃ =>
          if_congr ⟨fun h => h.1, fun h => ⟨h, hmp⟩⟩ rfl rfl
        rw [Finset.sum_congr rfl fun i₃ _ => hite i₃, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, hmp]
      · have hzero : ∀ i₃ : Fin n₃,
            (if i₃ = ⟨0, hn_pos⟩ ∧ mp = ip then (1 / (2 : ℚ) ^ (K - 1)) else 0) = 0 := fun i₃ =>
          cond_false_eq (fun h => hmp h.2) _ _
        rw [Finset.sum_congr rfl fun i₃ _ => hzero i₃, Finset.sum_const_zero, cond_false_eq hmp]
    rw [Finset.sum_congr rfl fun i₂ _ => hsum_i₃ i₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    by_cases hmp : mp = ip
    · rw [cond_true_eq hmp, cond_true_eq hmp]
      have h2K : (2 : ℚ) ^ (K - 1) ≠ 0 := by positivity
      push_cast; field_simp [h2K]
    · rw [cond_false_eq hmp, cond_false_eq hmp, mul_zero]
  rw [Finset.sum_congr rfl fun mp _ => hinner mp, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

private theorem krasikov_unique_target {M : ℕ} (hM : 1 ≤ M) (i₃ : Fin (2 * 3 ^ (M - 1))) (t : ℕ) :
    ∃! j₃ : Fin (2 * 3 ^ (M - 1)),
      ((3 * unitThreePowOfFin i₃.val + 1) % 3 ^ M * powModNat ((3 ^ M + 1) / 2) t (3 ^ M)) % 3 ^ M =
        unitThreePowOfFin j₃.val := by
  let m := 3 ^ M
  let inv2 := (m + 1) / 2
  let y0 := (3 * unitThreePowOfFin i₃.val + 1) % m
  have hm_pos : 0 < m := by positivity
  have hm3 : 3 ∣ m := dvd_pow_self 3 (Nat.pos_iff_ne_zero.mp hM)
  have hp_mod3 : ((y0 * powModNat inv2 t m) % m) % 3 ≠ 0 := by
    have hy0_1 : (3 * unitThreePowOfFin i₃.val + 1) % 3 = 1 := by omega
    have hm' : ((y0 * powModNat inv2 t m) % m) % 3 = (y0 * powModNat inv2 t m) % 3 :=
      Nat.mod_mod_of_dvd _ hm3
    have hinv_ne : inv2 % 3 = 1 ∨ inv2 % 3 = 2 := by
      have hm_mod : 3 ^ M % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hm3
      have hm_odd : ∀ u : ℕ, 3 ^ u % 2 = 1 := fun u => by
        induction u with | zero => rfl | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
      have : 3 ^ M % 2 = 1 := hm_odd M
      dsimp only [inv2, m]; omega
    have hpow : ∀ s : ℕ, (inv2 ^ s) % 3 ≠ 0 := fun s => by
      induction s with
      | zero => norm_num
      | succ s ih =>
          rw [pow_succ, Nat.mul_mod]
          have hs : inv2 ^ s % 3 = 1 ∨ inv2 ^ s % 3 = 2 := by
            have := Nat.mod_lt (inv2 ^ s) (by decide : 0 < 3); omega
          rcases hs with a | a <;> rcases hinv_ne with b | b <;> rw [a, b] <;> norm_num
    rw [hm', powModNat_eq, Nat.mul_mod]
    have hy0m : y0 % 3 = 1 := by dsimp only [y0]; rw [Nat.mod_mod_of_dvd _ hm3, hy0_1]
    rw [hy0m, Nat.mod_mod_of_dvd _ hm3]
    have hp := hpow t
    rcases (by omega : inv2 ^ t % 3 = 1 ∨ inv2 ^ t % 3 = 2) with b | b <;> rw [b] <;> norm_num
  have hlt : (y0 * powModNat inv2 t m) % m < m := Nat.mod_lt _ hm_pos
  rcases unitThreePow_inv hM hlt hp_mod3 with ⟨j0, hj0⟩
  refine ⟨j0, hj0.symm, fun j hj => Fin.ext (unitThreePow_inj (hj.symm.trans hj0.symm))⟩

private theorem jointPrimeKer_step2p {K M p ord2 : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hp_pos : 0 < p) (hord : 1 ≤ ord2)
    (i₂ : Fin (2 ^ (K - 1))) (i₃ : Fin (2 * 3 ^ (M - 1))) (ip : Fin p)
    (j₂ : Fin (2 ^ (K - 1))) (jp : Fin p) :
    let n₃ := 2 * 3 ^ (M - 1)
    let inv2_p := (p + 1) / 2
    let yp := (3 * ip.val + 1) % p
    let y₂ := 3 * (2 * i₂.val + 1) + 1
    let v₂ := twoValBounded (K + 4) y₂
    let s₂ := 2 * j₂.val + 1
    let fp : ℕ → ℚ := fun v => if (yp * powModNat inv2_p v p) % p = jp.val then (1 / 2 : ℚ) ^ v else 0
    let L := Nat.lcm n₃ ord2
    let ftail : ℚ := ((1 / 2 : ℚ) ^ (K - 1)) * (∑ t₀ ∈ Finset.range L,
        if (yp * powModNat inv2_p (K + t₀) p) % p = jp.val then ((2 ^ (L - 1 - t₀) : ℕ) : ℚ) else 0) /
      ((2 ^ L - 1 : ℕ) : ℚ)
    (∑ j₃ : Fin n₃, jointPrimeKer K M p ord2
      ⟨(i₂.val * n₃ + i₃.val) * p + ip.val, mul_add_lt_mul (mul_add_lt_mul i₂.isLt i₃.isLt) ip.isLt⟩
      ⟨(j₂.val * n₃ + j₃.val) * p + jp.val, mul_add_lt_mul (mul_add_lt_mul j₂.isLt j₃.isLt) jp.isLt⟩) =
      if v₂ < K then
        if s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) then fp v₂ else 0
      else ftail := by
  intro n₃ inv2_p yp y₂ v₂ s₂ fp L ftail
  have hn_pos : 0 < n₃ := by positivity
  have hL_pos : 0 < L := Nat.lcm_pos hn_pos (by omega)
  let m₃ := 3 ^ M
  let inv2_3 := (m₃ + 1) / 2
  let y₃ := (3 * unitThreePowOfFin i₃.val + 1) % m₃
  have hden_p : (jointPrimeDenom K M ord2 : ℚ) = ((2 ^ L - 1 : ℕ) : ℚ) * ((2 : ℚ) ^ (K - 1)) := by
    unfold jointPrimeDenom
    dsimp only [L, n₃]
    have h1 : 1 ≤ 2 ^ Nat.lcm (2 * 3 ^ (M - 1)) ord2 := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h1]; ring
  have hL_ne : ((2 ^ L - 1 : ℕ) : ℚ) ≠ 0 := by
    have : 1 < 2 ^ L := Nat.one_lt_pow hL_pos.ne' (by decide)
    exact Nat.cast_ne_zero.mpr (by omega)
  have h2K_ne : (2 : ℚ) ^ (K - 1) ≠ 0 := by positivity
  have hdiv_i : ((i₂.val * n₃ + i₃.val) * p + ip.val) / p = i₂.val * n₃ + i₃.val := by
    rw [mul_comm (i₂.val * n₃ + i₃.val) p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt ip.isLt, add_zero]
  have hmod_ip : ((i₂.val * n₃ + i₃.val) * p + ip.val) % p = ip.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ip.isLt]
  have hdiv_i2 : (i₂.val * n₃ + i₃.val) / n₃ = i₂.val := by
    rw [mul_comm i₂.val n₃, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt i₃.isLt, add_zero]
  have hmod_i3 : (i₂.val * n₃ + i₃.val) % n₃ = i₃.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i₃.isLt]
  have hdiv_j : ∀ j₃ : Fin n₃, ((j₂.val * n₃ + j₃.val) * p + jp.val) / p = j₂.val * n₃ + j₃.val := fun j₃ => by
    rw [mul_comm (j₂.val * n₃ + j₃.val) p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt jp.isLt, add_zero]
  have hmod_jp : ∀ j₃ : Fin n₃, ((j₂.val * n₃ + j₃.val) * p + jp.val) % p = jp.val := fun j₃ => by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt jp.isLt]
  have hdiv_j2 : ∀ j₃ : Fin n₃, (j₂.val * n₃ + j₃.val) / n₃ = j₂.val := fun j₃ => by
    rw [mul_comm j₂.val n₃, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt j₃.isLt, add_zero]
  have hmod_j3 : ∀ j₃ : Fin n₃, (j₂.val * n₃ + j₃.val) % n₃ = j₃.val := fun j₃ => by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j₃.isLt]
  have hterm : ∀ j₃ : Fin n₃,
      ((jointPrimeKerNum K M p ord2
        ⟨(i₂.val * n₃ + i₃.val) * p + ip.val, mul_add_lt_mul (mul_add_lt_mul i₂.isLt i₃.isLt) ip.isLt⟩
        ⟨(j₂.val * n₃ + j₃.val) * p + jp.val, mul_add_lt_mul (mul_add_lt_mul j₂.isLt j₃.isLt) jp.isLt⟩ : ℤ) : ℚ) =
        if v₂ < K then
          if s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) ∧
              unitThreePowOfFin j₃.val = (y₃ * powModNat inv2_3 v₂ m₃) % m₃ ∧
              jp.val = (yp * powModNat inv2_p v₂ p) % p then
            (((2 ^ L - 1 : ℕ) * 2 ^ (K - 1 - v₂) : ℕ) : ℚ) else 0
        else
          ∑ t₀ ∈ Finset.range L,
            if (y₃ * powModNat inv2_3 (K + t₀) m₃) % m₃ = unitThreePowOfFin j₃.val ∧
                (yp * powModNat inv2_p (K + t₀) p) % p = jp.val then
              ((2 ^ (L - 1 - t₀) : ℕ) : ℚ) else 0 := by
    intro j₃
    unfold jointPrimeKerNum
    dsimp only
    change ((if twoValBounded (K + 4) (3 * (2 * (((i₂.val * n₃ + i₃.val) * p + ip.val) / p / n₃) + 1) + 1) < K then
        if (2 * (((j₂.val * n₃ + j₃.val) * p + jp.val) / p / n₃) + 1) %
              2 ^ (K - twoValBounded (K + 4) (3 * (2 * (((i₂.val * n₃ + i₃.val) * p + ip.val) / p / n₃) + 1) + 1)) =
            ((3 * (2 * (((i₂.val * n₃ + i₃.val) * p + ip.val) / p / n₃) + 1) + 1) /
              2 ^ twoValBounded (K + 4) (3 * (2 * (((i₂.val * n₃ + i₃.val) * p + ip.val) / p / n₃) + 1) + 1)) %
              2 ^ (K - twoValBounded (K + 4) (3 * (2 * (((i₂.val * n₃ + i₃.val) * p + ip.val) / p / n₃) + 1) + 1)) ∧
            unitThreePowOfFin (((j₂.val * n₃ + j₃.val) * p + jp.val) / p % n₃) =
              ((3 * unitThreePowOfFin (((i₂.val * n₃ + i₃.val) * p + ip.val) / p % n₃) + 1) % m₃ *
                powModNat inv2_3 (twoValBounded (K + 4) (3 * (2 * (((i₂.val * n₃ + i₃.val) * p + ip.val) / p / n₃) + 1) + 1)) m₃) % m₃ ∧
            ((j₂.val * n₃ + j₃.val) * p + jp.val) % p =
              ((3 * (((i₂.val * n₃ + i₃.val) * p + ip.val) % p) + 1) % p *
                powModNat inv2_p (twoValBounded (K + 4) (3 * (2 * (((i₂.val * n₃ + i₃.val) * p + ip.val) / p / n₃) + 1) + 1)) p) % p then
          ((2 ^ L - 1) * 2 ^ (K - 1 - twoValBounded (K + 4) (3 * (2 * (((i₂.val * n₃ + i₃.val) * p + ip.val) / p / n₃) + 1) + 1)) : ℤ)
        else 0
      else
        ∑ t₀ ∈ Finset.range L,
          if ((3 * unitThreePowOfFin (((i₂.val * n₃ + i₃.val) * p + ip.val) / p % n₃) + 1) % m₃ *
                powModNat inv2_3 (K + t₀) m₃) % m₃ =
                unitThreePowOfFin (((j₂.val * n₃ + j₃.val) * p + jp.val) / p % n₃) ∧
              ((3 * (((i₂.val * n₃ + i₃.val) * p + ip.val) % p) + 1) % p *
                powModNat inv2_p (K + t₀) p) % p =
                ((j₂.val * n₃ + j₃.val) * p + jp.val) % p then
            (2 ^ (L - 1 - t₀) : ℤ) else 0 : ℤ) : ℚ) = _
    rw [hdiv_i, hmod_ip, hdiv_i2, hmod_i3, hdiv_j j₃, hmod_jp j₃, hdiv_j2 j₃, hmod_j3 j₃]
    change ((if v₂ < K then
        if s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) ∧
            unitThreePowOfFin j₃.val = (y₃ * powModNat inv2_3 v₂ m₃) % m₃ ∧
            jp.val = (yp * powModNat inv2_p v₂ p) % p then
          ((2 ^ L - 1) * 2 ^ (K - 1 - v₂) : ℤ) else 0
      else
        ∑ t₀ ∈ Finset.range L,
          if (y₃ * powModNat inv2_3 (K + t₀) m₃) % m₃ = unitThreePowOfFin j₃.val ∧
              (yp * powModNat inv2_p (K + t₀) p) % p = jp.val then
            (2 ^ (L - 1 - t₀) : ℤ) else 0 : ℤ) : ℚ) = _
    by_cases hv : v₂ < K
    · rw [cond_true_eq hv, cond_true_eq hv]
      split_ifs
      · have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
        push_cast [Nat.cast_sub h1]; rfl
      · rfl
    · rw [cond_false_eq hv, cond_false_eq hv, Int.cast_sum]
      refine Finset.sum_congr rfl fun t₀ _ => ?_
      split_ifs <;> simp
  unfold jointPrimeKer scaledIntMat
  simp only [Matrix.of_apply]
  rw [← Finset.sum_div, Finset.sum_congr rfl fun j₃ _ => hterm j₃, hden_p]
  by_cases hv : v₂ < K
  · have hv_pos : 1 ≤ v₂ := by
      have hy₂_pos : 0 < y₂ := by positivity
      have hy₂_ev : y₂ % 2 = 0 := by dsimp only [y₂]; omega
      dsimp only [v₂]; rw [twoValBounded_three_mul_odd i₂.isLt, twoVal_even hy₂_pos.ne' hy₂_ev]; omega
    simp_rw [cond_true_eq hv]
    by_cases hc2 : s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂)
    · rw [cond_true_eq hc2]
      by_cases hcp : (yp * powModNat inv2_p v₂ p) % p = jp.val
      · rcases krasikov_unique_target hM i₃ v₂ with ⟨j0, hj0, hj0_uniq⟩
        have ht0 : ∀ j₃ : Fin n₃,
            (if s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) ∧
                unitThreePowOfFin j₃.val = (y₃ * powModNat inv2_3 v₂ m₃) % m₃ ∧
                jp.val = (yp * powModNat inv2_p v₂ p) % p then
              (((2 ^ L - 1 : ℕ) * 2 ^ (K - 1 - v₂) : ℕ) : ℚ) else 0) =
            if j₃ = j0 then (((2 ^ L - 1 : ℕ) * 2 ^ (K - 1 - v₂) : ℕ) : ℚ) else 0 := fun j₃ => by
          refine if_congr ⟨fun h => hj0_uniq j₃ h.2.1.symm, fun h => ⟨hc2, by rw [h]; exact hj0.symm, hcp.symm⟩⟩
            rfl rfl
        rw [Finset.sum_congr rfl fun j₃ _ => ht0 j₃, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        dsimp only [fp]
        rw [cond_true_eq hcp]
        push_cast
        have h2q : (2 : ℚ) ^ v₂ * (2 : ℚ) ^ (K - 1 - v₂) = (2 : ℚ) ^ (K - 1) := by
          exact_mod_cast (show 2 ^ v₂ * 2 ^ (K - 1 - v₂) = 2 ^ (K - 1) by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)])
        rw [one_div, inv_pow]; field_simp [hL_ne, h2K_ne]; rw [mul_comm, h2q]
      · have ht0 : ∀ j₃ : Fin n₃,
            (if s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) ∧
                unitThreePowOfFin j₃.val = (y₃ * powModNat inv2_3 v₂ m₃) % m₃ ∧
                jp.val = (yp * powModNat inv2_p v₂ p) % p then
              (((2 ^ L - 1 : ℕ) * 2 ^ (K - 1 - v₂) : ℕ) : ℚ) else 0) = 0 := fun j₃ =>
          cond_false_eq (fun h => hcp h.2.2.symm) _ _
        rw [Finset.sum_congr rfl fun j₃ _ => ht0 j₃, Finset.sum_const_zero, zero_div]
        dsimp only [fp]; rw [cond_false_eq hcp]
    · have ht0 : ∀ j₃ : Fin n₃,
          (if s₂ % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) ∧
              unitThreePowOfFin j₃.val = (y₃ * powModNat inv2_3 v₂ m₃) % m₃ ∧
              jp.val = (yp * powModNat inv2_p v₂ p) % p then
            (((2 ^ L - 1 : ℕ) * 2 ^ (K - 1 - v₂) : ℕ) : ℚ) else 0) = 0 := fun j₃ =>
        cond_false_eq (fun h => hc2 h.1) _ _
      rw [Finset.sum_congr rfl fun j₃ _ => ht0 j₃, Finset.sum_const_zero, zero_div, cond_false_eq hc2]
  · simp_rw [cond_false_eq hv]
    rw [Finset.sum_comm]
    have hinner : ∀ t₀ ∈ Finset.range L,
        (∑ j₃ : Fin n₃,
          if (y₃ * powModNat inv2_3 (K + t₀) m₃) % m₃ = unitThreePowOfFin j₃.val ∧
              (yp * powModNat inv2_p (K + t₀) p) % p = jp.val then
            ((2 ^ (L - 1 - t₀) : ℕ) : ℚ) else 0) =
        if (yp * powModNat inv2_p (K + t₀) p) % p = jp.val then
          ((2 ^ (L - 1 - t₀) : ℕ) : ℚ) else 0 := by
      intro t₀ _
      by_cases htp : (yp * powModNat inv2_p (K + t₀) p) % p = jp.val
      · rcases krasikov_unique_target hM i₃ (K + t₀) with ⟨j0, hj0, hj0_uniq⟩
        have ht0 : ∀ j₃ : Fin n₃,
            (if (y₃ * powModNat inv2_3 (K + t₀) m₃) % m₃ = unitThreePowOfFin j₃.val ∧
                (yp * powModNat inv2_p (K + t₀) p) % p = jp.val then
              ((2 ^ (L - 1 - t₀) : ℕ) : ℚ) else 0) =
            if j₃ = j0 then ((2 ^ (L - 1 - t₀) : ℕ) : ℚ) else 0 := fun j₃ =>
          if_congr ⟨fun h => hj0_uniq j₃ h.1, fun h => ⟨by rw [h]; exact hj0, htp⟩⟩ rfl rfl
        rw [Finset.sum_congr rfl fun j₃ _ => ht0 j₃, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, htp]
      · have ht0 : ∀ j₃ : Fin n₃,
            (if (y₃ * powModNat inv2_3 (K + t₀) m₃) % m₃ = unitThreePowOfFin j₃.val ∧
                (yp * powModNat inv2_p (K + t₀) p) % p = jp.val then
              ((2 ^ (L - 1 - t₀) : ℕ) : ℚ) else 0) = 0 := fun j₃ =>
          cond_false_eq (fun h => htp h.2) _ _
        rw [Finset.sum_congr rfl fun j₃ _ => ht0 j₃, Finset.sum_const_zero, cond_false_eq htp]
    rw [Finset.sum_congr rfl hinner]
    dsimp only [ftail]
    rw [one_div, inv_pow]; field_simp [hL_ne, h2K_ne]

private theorem syrModPrimeP_sum_eq {p ord2 : ℕ} (_hord : 1 ≤ ord2) (ip jp : Fin p) :
    let inv2 := (p + 1) / 2
    let yp := (3 * ip.val + 1) % p
    (∑ v ∈ Finset.Icc 1 ord2,
      (if (yp * powModNat inv2 v p) % p = jp.val then (1 : ℚ) else 0) * ((2 ^ (ord2 - v) : ℕ) : ℚ)) /
      ((2 ^ ord2 - 1 : ℕ) : ℚ) =
      syrModPrimeP p ord2 ip jp := by
  intro inv2 yp
  unfold syrModPrimeP scaledIntMat syrModPrimePNum
  simp only [Matrix.of_apply]
  have hcast : ((2 ^ ord2 - 1 : ℤ) : ℚ) = ((2 ^ ord2 - 1 : ℕ) : ℚ) := by
    have h1 : 1 ≤ 2 ^ ord2 := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h1]; rfl
  rw [hcast]
  congr 1
  dsimp only [yp, inv2]
  by_cases hval0 : (3 * ip.val + 1) % p = 0
  · rw [cond_true_eq hval0]
    have hzero_mul : ∀ v ∈ Finset.Icc 1 ord2,
        ((if ((3 * ip.val + 1) % p * powModNat ((p + 1) / 2) v p) % p = jp.val then (1 : ℚ) else 0) *
          ((2 ^ (ord2 - v) : ℕ) : ℚ)) =
        if jp.val = 0 then ((2 ^ (ord2 - v) : ℕ) : ℚ) else 0 := by
      intro v _
      rw [hval0, zero_mul, Nat.zero_mod]
      by_cases hj0 : jp.val = 0
      · rw [cond_true_eq hj0, cond_true_eq hj0.symm, one_mul]
      · rw [cond_false_eq hj0, cond_false_eq (fun h => hj0 h.symm), zero_mul]
    rw [Finset.sum_congr rfl hzero_mul]
    by_cases hj0 : jp.val = 0
    · rw [cond_true_eq hj0]
      simp_rw [cond_true_eq hj0]
      have hgeom : (∑ v ∈ Finset.Icc 1 ord2, ((2 ^ (ord2 - v) : ℕ) : ℚ)) = ((2 ^ ord2 - 1 : ℕ) : ℚ) := by
        have heq : (∑ v ∈ Finset.Icc 1 ord2, ((2 ^ (ord2 - v) : ℕ) : ℚ)) =
            ∑ k ∈ Finset.range ord2, (2 : ℚ) ^ k := by
          symm
          refine Finset.sum_bij' (fun k _ => ord2 - k) (fun v _ => ord2 - v) ?_ ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
          · intro v hv; simp only [Finset.mem_Icc, Finset.mem_range] at hv ⊢; omega
          · intro k hk; simp only [Finset.mem_range] at hk; omega
          · intro v hv; simp only [Finset.mem_Icc] at hv; omega
          · intro k hk; simp only [Finset.mem_range] at hk
            rw [show ord2 - (ord2 - k) = k by omega]; push_cast; rfl
        rw [heq]
        have htel : ∀ m : ℕ, ∑ t ∈ Finset.range m, (2 : ℚ) ^ t = (2 : ℚ) ^ m - 1 := fun m => by
          induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
        rw [htel ord2, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      rw [hgeom, ← hcast]
    · rw [cond_false_eq hj0]
      simp_rw [cond_false_eq hj0]
      simp
  · rw [cond_false_eq hval0, Int.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp

private theorem jointPrimeKer_colSum_proj {K M p ord2 : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hp1 : 1 < p) (hord : 1 ≤ ord2) (hord_pow : powModNat ((p + 1) / 2) ord2 p = 1)
    (i₃ : Fin (2 * 3 ^ (M - 1))) (ip : Fin p)
    (j₂ : Fin (2 ^ (K - 1))) (jp : Fin p) :
    let n₃ := 2 * 3 ^ (M - 1)
    (∑ i₂ : Fin (2 ^ (K - 1)), ∑ j₃ : Fin n₃,
      jointPrimeKer K M p ord2
        ⟨(i₂.val * n₃ + i₃.val) * p + ip.val, mul_add_lt_mul (mul_add_lt_mul i₂.isLt i₃.isLt) ip.isLt⟩
        ⟨(j₂.val * n₃ + j₃.val) * p + jp.val, mul_add_lt_mul (mul_add_lt_mul j₂.isLt j₃.isLt) jp.isLt⟩) =
      syrModPrimeP p ord2 ip jp := by
  intro n₃
  have hn_pos : 0 < n₃ := by positivity
  have hL_pos : 0 < Nat.lcm n₃ ord2 := Nat.lcm_pos hn_pos (by omega)
  have hp_pos : 0 < p := by omega
  let L := Nat.lcm n₃ ord2
  let inv2_p := (p + 1) / 2
  let yp := (3 * ip.val + 1) % p
  let f : ℕ → ℚ := fun t => if (yp * powModNat inv2_p t p) % p = jp.val then 1 else 0
  let fp : ℕ → ℚ := fun v => if (yp * powModNat inv2_p v p) % p = jp.val then (1 / 2 : ℚ) ^ v else 0
  let ftail : ℚ := ((1 / 2 : ℚ) ^ (K - 1)) * (∑ t₀ ∈ Finset.range L,
      if (yp * powModNat inv2_p (K + t₀) p) % p = jp.val then ((2 ^ (L - 1 - t₀) : ℕ) : ℚ) else 0) /
    ((2 ^ L - 1 : ℕ) : ℚ)
  have hstep : ∀ i₂ : Fin (2 ^ (K - 1)),
      (∑ j₃ : Fin n₃, jointPrimeKer K M p ord2
        ⟨(i₂.val * n₃ + i₃.val) * p + ip.val, mul_add_lt_mul (mul_add_lt_mul i₂.isLt i₃.isLt) ip.isLt⟩
        ⟨(j₂.val * n₃ + j₃.val) * p + jp.val, mul_add_lt_mul (mul_add_lt_mul j₂.isLt j₃.isLt) jp.isLt⟩) =
      (let y₂ := 3 * (2 * i₂.val + 1) + 1
       let v₂ := twoValBounded (K + 4) y₂
       if v₂ < K then
         if (2 * j₂.val + 1) % 2 ^ (K - v₂) = (y₂ / 2 ^ v₂) % 2 ^ (K - v₂) then fp v₂ else 0
       else ftail) :=
    fun i₂ => jointPrimeKer_step2p hK hM hp_pos hord i₂ i₃ ip j₂ jp
  rw [Finset.sum_congr rfl fun i₂ _ => hstep i₂, sum_twoAdicStepKer hK (by omega)]
  have hpow_ord : inv2_p ^ ord2 % p = 1 := by
    dsimp only [inv2_p]
    rw [← powModNat_eq]
    exact hord_pow
  have hper : ∀ t : ℕ, f (t + ord2) = f t := fun t => by
    dsimp only [f]
    have hpow : powModNat inv2_p (t + ord2) p = powModNat inv2_p t p := by
      rw [powModNat_eq, powModNat_eq, pow_add, Nat.mul_mod, hpow_ord, mul_one, Nat.mod_mod]
    rw [hpow]
  have hdt := dyadicTailPeriodicSum f ord2 L hord hL_pos (Nat.dvd_lcm_right _ _) hper K hK
  have hlhs : ftail + ∑ v ∈ Finset.Ico 1 K, fp v =
      (∑ v ∈ Finset.Ico 1 K, (1 / 2 : ℚ) ^ v * f v) +
        (1 / 2 : ℚ) ^ (K - 1) * (∑ t₀ ∈ Finset.range L, ((2 ^ (L - 1 - t₀) : ℕ) : ℚ) * f (K + t₀)) /
          ((2 ^ L - 1 : ℕ) : ℚ) := by
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_; dsimp only [fp, f]; split_ifs <;> ring
    · dsimp only [ftail]; congr 2; refine Finset.sum_congr rfl fun t₀ _ => ?_
      dsimp only [f]; split_ifs <;> ring
  rw [hlhs, hdt]
  have hrhs :
      (∑ v ∈ Finset.Icc 1 ord2, ((2 ^ (ord2 - v) : ℕ) : ℚ) * f v) / ((2 ^ ord2 - 1 : ℕ) : ℚ) =
      syrModPrimeP p ord2 ip jp := by
    rw [← syrModPrimeP_sum_eq hord ip jp]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [f, yp, inv2_p]; ring
  exact hrhs

/-- **Exact `mod (2^K · 3^M · p)` Semi-Conjugacy Theorem**:
For all `K ≥ 1, M ≥ 1`, odd modulus `p > 1` with `ord2 ≥ 1` and `((p + 1) / 2)^ord2 ≡ 1 [MOD p]`,
and EVERY step power `k : ℕ`:
`primeLiftLeft K M p * (jointPrimeKer K M p ord2) ^ k * primeProjRight K M p = (syrModPrimeP p ord2) ^ k`. -/
theorem jointPrimeKer_semi_conjugacy {K M p ord2 : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hp1 : 1 < p) (hord : 1 ≤ ord2) (hord_pow : powModNat ((p + 1) / 2) ord2 p = 1) :
    ∀ k : ℕ,
      primeLiftLeft K M p * (jointPrimeKer K M p ord2) ^ k * primeProjRight K M p =
        (syrModPrimeP p ord2) ^ k := by
  let n₃ := 2 * 3 ^ (M - 1)
  have hn_pos : 0 < n₃ := by positivity
  have hp_pos : 0 < p := by omega
  have hinv : ∀ k : ℕ, ∀ ip jp : Fin p, ∀ j₂ : Fin (2 ^ (K - 1)),
      (∑ j₃ : Fin n₃,
        (primeLiftLeft K M p * (jointPrimeKer K M p ord2) ^ k) ip
          ⟨(j₂.val * n₃ + j₃.val) * p + jp.val,
            mul_add_lt_mul (mul_add_lt_mul j₂.isLt j₃.isLt) jp.isLt⟩) =
        (1 / (2 : ℚ) ^ (K - 1)) * ((syrModPrimeP p ord2 ^ k) ip jp) := by
    intro k
    induction k with
    | zero =>
        intro ip jp j₂
        rw [pow_zero, Matrix.mul_one, pow_zero]
        have ht : ∀ j₃ : Fin n₃,
            primeLiftLeft K M p ip
              ⟨(j₂.val * n₃ + j₃.val) * p + jp.val,
                mul_add_lt_mul (mul_add_lt_mul j₂.isLt j₃.isLt) jp.isLt⟩ =
            if j₃ = ⟨0, hn_pos⟩ ∧ ip = jp then 1 / (2 : ℚ) ^ (K - 1) else 0 := by
          intro j₃
          unfold primeLiftLeft; simp only [Matrix.of_apply]
          have hdiv : ((j₂.val * n₃ + j₃.val) * p + jp.val) / p = j₂.val * n₃ + j₃.val := by
            rw [mul_comm (j₂.val * n₃ + j₃.val) p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt jp.isLt, add_zero]
          have hmodp : ((j₂.val * n₃ + j₃.val) * p + jp.val) % p = jp.val := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt jp.isLt]
          have hmod3 : (j₂.val * n₃ + j₃.val) % n₃ = j₃.val := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j₃.isLt]
          change (if ((j₂.val * n₃ + j₃.val) * p + jp.val) % p = ip.val ∧
              (((j₂.val * n₃ + j₃.val) * p + jp.val) / p) % n₃ = 0 then _ else 0) = _
          rw [hdiv, hmodp, hmod3]
          exact if_congr
            ⟨fun h => ⟨Fin.ext h.2, Fin.ext h.1.symm⟩, fun h => ⟨by rw [h.2], by rw [h.1]⟩⟩ rfl rfl
        rw [Finset.sum_congr rfl fun j₃ _ => ht j₃]
        by_cases hij : ip = jp
        · have ht0 : ∀ j₃ : Fin n₃,
              (if j₃ = ⟨0, hn_pos⟩ ∧ ip = jp then (1 / (2 : ℚ) ^ (K - 1)) else 0) =
              if j₃ = ⟨0, hn_pos⟩ then 1 / (2 : ℚ) ^ (K - 1) else 0 := fun j₃ =>
            if_congr ⟨fun h => h.1, fun h => ⟨h, hij⟩⟩ rfl rfl
          rw [Finset.sum_congr rfl fun j₃ _ => ht0 j₃, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte, Matrix.one_apply, hij, mul_one]
        · have ht0 : ∀ j₃ : Fin n₃,
              (if j₃ = ⟨0, hn_pos⟩ ∧ ip = jp then (1 / (2 : ℚ) ^ (K - 1)) else 0) = 0 := fun j₃ =>
            cond_false_eq (fun h => hij h.2) _ _
          rw [Finset.sum_congr rfl fun j₃ _ => ht0 j₃, Finset.sum_const_zero]
          simp [hij]
    | succ k ih =>
        intro ip jp j₂
        rw [pow_succ, ← Matrix.mul_assoc]
        have hmul_sum : ∀ j₃ : Fin n₃,
            ((primeLiftLeft K M p * jointPrimeKer K M p ord2 ^ k) * jointPrimeKer K M p ord2) ip
              ⟨(j₂.val * n₃ + j₃.val) * p + jp.val,
                mul_add_lt_mul (mul_add_lt_mul j₂.isLt j₃.isLt) jp.isLt⟩ =
            ∑ mp : Fin p, ∑ m₂ : Fin (2 ^ (K - 1)), ∑ m₃ : Fin n₃,
              (primeLiftLeft K M p * jointPrimeKer K M p ord2 ^ k) ip
                ⟨(m₂.val * n₃ + m₃.val) * p + mp.val,
                  mul_add_lt_mul (mul_add_lt_mul m₂.isLt m₃.isLt) mp.isLt⟩ *
              jointPrimeKer K M p ord2
                ⟨(m₂.val * n₃ + m₃.val) * p + mp.val,
                  mul_add_lt_mul (mul_add_lt_mul m₂.isLt m₃.isLt) mp.isLt⟩
                ⟨(j₂.val * n₃ + j₃.val) * p + jp.val,
                  mul_add_lt_mul (mul_add_lt_mul j₂.isLt j₃.isLt) jp.isLt⟩ := by
          intro j₃
          rw [Matrix.mul_apply, sum_fin_mul hp_pos, Finset.sum_comm]
          refine Finset.sum_congr rfl fun mp _ => ?_
          rw [sum_fin_mul hn_pos]
        rw [Finset.sum_congr rfl fun j₃ _ => hmul_sum j₃, Finset.sum_comm]
        have hmp : ∀ mp : Fin p,
            (∑ j₃ : Fin n₃, ∑ m₂ : Fin (2 ^ (K - 1)), ∑ m₃ : Fin n₃,
              (primeLiftLeft K M p * jointPrimeKer K M p ord2 ^ k) ip
                ⟨(m₂.val * n₃ + m₃.val) * p + mp.val,
                  mul_add_lt_mul (mul_add_lt_mul m₂.isLt m₃.isLt) mp.isLt⟩ *
              jointPrimeKer K M p ord2
                ⟨(m₂.val * n₃ + m₃.val) * p + mp.val,
                  mul_add_lt_mul (mul_add_lt_mul m₂.isLt m₃.isLt) mp.isLt⟩
                ⟨(j₂.val * n₃ + j₃.val) * p + jp.val,
                  mul_add_lt_mul (mul_add_lt_mul j₂.isLt j₃.isLt) jp.isLt⟩) =
            (1 / (2 : ℚ) ^ (K - 1)) * (syrModPrimeP p ord2 ^ k) ip mp * syrModPrimeP p ord2 mp jp := by
          intro mp
          rw [Finset.sum_comm]
          have hm2 : ∀ m₂ : Fin (2 ^ (K - 1)),
              (∑ j₃ : Fin n₃, ∑ m₃ : Fin n₃,
                (primeLiftLeft K M p * jointPrimeKer K M p ord2 ^ k) ip
                  ⟨(m₂.val * n₃ + m₃.val) * p + mp.val,
                    mul_add_lt_mul (mul_add_lt_mul m₂.isLt m₃.isLt) mp.isLt⟩ *
                jointPrimeKer K M p ord2
                  ⟨(m₂.val * n₃ + m₃.val) * p + mp.val,
                    mul_add_lt_mul (mul_add_lt_mul m₂.isLt m₃.isLt) mp.isLt⟩
                  ⟨(j₂.val * n₃ + j₃.val) * p + jp.val,
                    mul_add_lt_mul (mul_add_lt_mul j₂.isLt j₃.isLt) jp.isLt⟩) =
              ((1 / (2 : ℚ) ^ (K - 1)) * (syrModPrimeP p ord2 ^ k) ip mp) *
                (∑ j₃ : Fin n₃,
                  jointPrimeKer K M p ord2
                    ⟨(m₂.val * n₃ + 0) * p + mp.val,
                      mul_add_lt_mul (mul_add_lt_mul m₂.isLt hn_pos) mp.isLt⟩
                    ⟨(j₂.val * n₃ + j₃.val) * p + jp.val,
                      mul_add_lt_mul (mul_add_lt_mul j₂.isLt j₃.isLt) jp.isLt⟩) := by
            intro m₂
            rw [Finset.sum_comm]
            have hm3 : ∀ m₃ : Fin n₃,
                (∑ j₃ : Fin n₃,
                  (primeLiftLeft K M p * jointPrimeKer K M p ord2 ^ k) ip
                    ⟨(m₂.val * n₃ + m₃.val) * p + mp.val,
                      mul_add_lt_mul (mul_add_lt_mul m₂.isLt m₃.isLt) mp.isLt⟩ *
                  jointPrimeKer K M p ord2
                    ⟨(m₂.val * n₃ + m₃.val) * p + mp.val,
                      mul_add_lt_mul (mul_add_lt_mul m₂.isLt m₃.isLt) mp.isLt⟩
                    ⟨(j₂.val * n₃ + j₃.val) * p + jp.val,
                      mul_add_lt_mul (mul_add_lt_mul j₂.isLt j₃.isLt) jp.isLt⟩) =
                (primeLiftLeft K M p * jointPrimeKer K M p ord2 ^ k) ip
                  ⟨(m₂.val * n₃ + m₃.val) * p + mp.val,
                    mul_add_lt_mul (mul_add_lt_mul m₂.isLt m₃.isLt) mp.isLt⟩ *
                  (∑ j₃ : Fin n₃,
                    jointPrimeKer K M p ord2
                      ⟨(m₂.val * n₃ + 0) * p + mp.val,
                        mul_add_lt_mul (mul_add_lt_mul m₂.isLt hn_pos) mp.isLt⟩
                      ⟨(j₂.val * n₃ + j₃.val) * p + jp.val,
                        mul_add_lt_mul (mul_add_lt_mul j₂.isLt j₃.isLt) jp.isLt⟩) := by
              intro m₃
              rw [← Finset.mul_sum]
              congr 1
              have h1 := jointPrimeKer_step2p hK hM hp_pos hord m₂ m₃ mp j₂ jp
              have h2 := jointPrimeKer_step2p hK hM hp_pos hord m₂ ⟨0, hn_pos⟩ mp j₂ jp
              exact h1.trans h2.symm
            rw [Finset.sum_congr rfl fun m₃ _ => hm3 m₃, ← Finset.sum_mul, ih ip mp m₂]
          rw [Finset.sum_congr rfl fun m₂ _ => hm2 m₂, ← Finset.mul_sum]
          congr 1
          have hcol := jointPrimeKer_colSum_proj hK hM hp1 hord hord_pow ⟨0, hn_pos⟩ mp j₂ jp
          exact hcol
        rw [Finset.sum_congr rfl fun mp _ => hmp mp]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [pow_succ, Matrix.mul_apply]
  intro k
  ext ip jp
  rw [Matrix.mul_apply]
  change (∑ j : Fin ((2 ^ (K - 1) * n₃) * p),
      (primeLiftLeft K M p * jointPrimeKer K M p ord2 ^ k) ip j * primeProjRight K M p j jp) =
    (syrModPrimeP p ord2 ^ k) ip jp
  rw [sum_fin_mul hp_pos, Finset.sum_comm]
  have hmp : ∀ mp : Fin p,
      (∑ j₂₃ : Fin (2 ^ (K - 1) * n₃),
        (primeLiftLeft K M p * jointPrimeKer K M p ord2 ^ k) ip
          ⟨j₂₃.val * p + mp.val, mul_add_lt_mul j₂₃.isLt mp.isLt⟩ *
          primeProjRight K M p ⟨j₂₃.val * p + mp.val, mul_add_lt_mul j₂₃.isLt mp.isLt⟩ jp) =
      if mp = jp then (syrModPrimeP p ord2 ^ k) ip jp else 0 := by
    intro mp
    have hr : ∀ j₂₃ : Fin (2 ^ (K - 1) * n₃),
        primeProjRight K M p ⟨j₂₃.val * p + mp.val, mul_add_lt_mul j₂₃.isLt mp.isLt⟩ jp =
          if mp = jp then 1 else 0 := fun j₂₃ => by
      unfold primeProjRight; simp only [Matrix.of_apply]
      have hmod : (j₂₃.val * p + mp.val) % p = mp.val := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt mp.isLt]
      change (if (j₂₃.val * p + mp.val) % p = jp.val then 1 else 0) = _
      rw [hmod]
      exact if_congr ⟨fun h => Fin.ext h, fun h => by rw [h]⟩ rfl rfl
    simp_rw [hr]
    by_cases hmj : mp = jp
    · subst hmj
      simp only [↓reduceIte, mul_one]
      rw [sum_fin_mul hn_pos]
      have hj2 : ∀ j₂ : Fin (2 ^ (K - 1)),
          (∑ j₃ : Fin n₃,
            (primeLiftLeft K M p * jointPrimeKer K M p ord2 ^ k) ip
              ⟨(j₂.val * n₃ + j₃.val) * p + mp.val,
                mul_add_lt_mul (mul_add_lt_mul j₂.isLt j₃.isLt) mp.isLt⟩) =
          (1 / (2 : ℚ) ^ (K - 1)) * (syrModPrimeP p ord2 ^ k) ip mp :=
        fun j₂ => hinv k ip mp j₂
      rw [Finset.sum_congr rfl fun j₂ _ => hj2 j₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have h2K : (2 : ℚ) ^ (K - 1) ≠ 0 := by positivity
      push_cast; field_simp [h2K]
    · simp only [cond_false_eq hmj, mul_zero, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun mp _ => hmp mp, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]

private theorem rowStoch_pow_sub_outerOne_eq {N : ℕ} {P : Matrix (Fin N) (Fin N) ℚ}
    (hrow : ∀ i, ∑ j, P i j = 1) (π : Fin N → ℚ) :
    ∀ k : ℕ, ∃ u : Fin N → ℚ, P ^ k - (P - outerOne π) ^ k = outerOne u := by
  intro k
  induction k with
  | zero =>
      refine ⟨0, ?_⟩
      simp only [pow_zero, sub_self]
      ext i j; simp [outerOne]
  | succ k ih =>
      rcases ih with ⟨u, hu⟩
      have hPE : ∀ w : Fin N → ℚ, P * outerOne w = outerOne w := fun w => by
        ext i j
        simp only [Matrix.mul_apply, outerOne, Matrix.of_apply, ← Finset.sum_mul, hrow i, one_mul]
      have hsplit : P ^ (k + 1) - (P - outerOne π) ^ (k + 1) =
          P * (P ^ k - (P - outerOne π) ^ k) + outerOne π * (P - outerOne π) ^ k := by
        rw [pow_succ', pow_succ']
        have : P * (P ^ k - (P - outerOne π) ^ k) + outerOne π * (P - outerOne π) ^ k =
            P * P ^ k - (P - outerOne π) * (P - outerOne π) ^ k := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
          abel
        exact this.symm
      rw [hsplit, hu, hPE u, outerOne_mul_eq]
      refine ⟨u + Matrix.vecMul π ((P - outerOne π) ^ k), ?_⟩
      ext i j; simp [outerOne]

private theorem non_nilpotent_of_semi_conj {N p : ℕ} (hp1 : 1 < p)
    {P : Matrix (Fin N) (Fin N) ℚ} {Q Inv : Matrix (Fin p) (Fin p) ℚ}
    {L : Matrix (Fin p) (Fin N) ℚ} {R : Matrix (Fin N) (Fin p) ℚ}
    (hrowP : ∀ i, ∑ j, P i j = 1) (hrowL : ∀ ip, ∑ i, L ip i = 1)
    (hsemi : ∀ k : ℕ, L * P ^ k * R = Q ^ k) (hInv : Q * Inv = 1) :
    (∀ k : ℕ, ∀ π : Fin N → ℚ, P ^ k ≠ outerOne π) ∧
    (∀ k : ℕ, ∀ π : Fin N → ℚ, (P - outerOne π) ^ k ≠ 0) := by
  have hno_outer : ∀ k : ℕ, ∀ u : Fin N → ℚ, P ^ k ≠ outerOne u := by
    intro k u hEq
    have hQk : Q ^ k = L * outerOne u * R := by rw [← hsemi k, hEq]
    have hInvk : Q ^ k * Inv ^ k = 1 := by
      clear hEq hQk
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, pow_succ', ← Matrix.mul_assoc, Matrix.mul_assoc (Q ^ k) Q Inv,
            hInv, Matrix.mul_one, ih]
    have hLUR : L * outerOne u * R = outerOne (Matrix.vecMul u R) := by
      ext ip jp
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      have h1 : ∀ x : Fin N, (outerOne u * R) x jp = Matrix.vecMul u R jp := fun x => by
        rw [Matrix.mul_apply]; rfl
      simp_rw [h1, ← Finset.sum_mul, hrowL ip, one_mul]
      rfl
    rw [hQk, hLUR] at hInvk
    have hId : (1 : Matrix (Fin p) (Fin p) ℚ) =
        outerOne (Matrix.vecMul (Matrix.vecMul u R) (Inv ^ k)) := by
      rw [← hInvk, outerOne_mul_eq]; rfl
    have h00 := congrArg (fun M => M ⟨0, by omega⟩ ⟨0, by omega⟩) hId
    have h10 := congrArg (fun M => M ⟨1, hp1⟩ ⟨0, by omega⟩) hId
    simp only [outerOne, Matrix.of_apply, Matrix.one_apply] at h00 h10
    have hne : (⟨1, hp1⟩ : Fin p) ≠ ⟨0, by omega⟩ := by intro h; cases h
    simp only [↓reduceIte, hne] at h00 h10
    linarith
  refine ⟨hno_outer, fun k π h0 => ?_⟩
  rcases rowStoch_pow_sub_outerOne_eq hrowP π k with ⟨u, hu⟩
  rw [h0, sub_zero] at hu
  exact hno_outer k u hu

private def inv5Num : Fin 5 → Fin 5 → ℤ :=
  ![![0, 0, 0, 1, 0], ![-1, 0, 2, 0, 0], ![0, 2, -1, 0, 0], ![2, 0, 0, 0, -1], ![0, -1, 0, 0, 2]]

private def inv7Num : Fin 7 → Fin 7 → ℤ :=
  ![![0, 0, 1, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 2, 0], ![0, 2, 0, 0, 0, -1, 0],
    ![0, 0, 0, -1, 2, 0, 0], ![2, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0, -1], ![0, 0, 0, 0, -1, 0, 2]]

private theorem syrModPrimeP_5_inv :
    syrModPrimeP 5 4 * scaledIntMat 1 inv5Num = 1 := by
  have hint : ∀ i j : Fin 5, (∑ k : Fin 5, syrModPrimePNum 5 4 i k * inv5Num k j) =
      if i = j then (15 : ℤ) else 0 := by decide
  ext i j
  unfold syrModPrimeP scaledIntMat
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Int.cast_one, div_one]
  have hden15 : ((2 ^ 4 - 1 : ℤ) : ℚ) = 15 := by norm_num
  rw [hden15]
  have h1 : (∑ k : Fin 5, ((syrModPrimePNum 5 4 i k : ℤ) : ℚ) / 15 * ((inv5Num k j : ℤ) : ℚ)) =
      ((∑ k : Fin 5, syrModPrimePNum 5 4 i k * inv5Num k j : ℤ) : ℚ) / 15 := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  rw [h1, hint i j]
  split_ifs <;> norm_num

private theorem syrModPrimeP_7_inv :
    syrModPrimeP 7 3 * scaledIntMat 1 inv7Num = 1 := by
  have hint : ∀ i j : Fin 7, (∑ k : Fin 7, syrModPrimePNum 7 3 i k * inv7Num k j) =
      if i = j then (7 : ℤ) else 0 := by decide
  ext i j
  unfold syrModPrimeP scaledIntMat
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Int.cast_one, div_one]
  have hden7 : ((2 ^ 3 - 1 : ℤ) : ℚ) = 7 := by norm_num
  rw [hden7]
  have h1 : (∑ k : Fin 7, ((syrModPrimePNum 7 3 i k : ℤ) : ℚ) / 7 * ((inv7Num k j : ℤ) : ℚ)) =
      ((∑ k : Fin 7, syrModPrimePNum 7 3 i k * inv7Num k j : ℤ) : ℚ) / 7 := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  rw [h1, hint i j]
  split_ifs <;> norm_num

/-- **Infinite-Order Prime Obstruction (`p = 5`, `ord2 = 4`)**:
For every `K ≥ 1, M ≥ 1` and every `k : ℕ, π`, `jointPrimeKer K M 5 4 ^ k ≠ outerOne π` and
`(jointPrimeKer K M 5 4 - outerOne π) ^ k ≠ 0` (witnessing an infinite-order Jordan/unitary obstruction). -/
theorem jointPrimeKer_non_nilpotent_5 {K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) :
    (∀ k : ℕ, ∀ π, jointPrimeKer K M 5 4 ^ k ≠ outerOne π) ∧
    (∀ k : ℕ, ∀ π, (jointPrimeKer K M 5 4 - outerOne π) ^ k ≠ 0) :=
  non_nilpotent_of_semi_conj (by decide : 1 < 5)
    (jointPrimeKer_rowSum hK hM (by decide) (by decide))
    (primeLiftLeft_rowSum hM (by decide))
    (jointPrimeKer_semi_conjugacy hK hM (by decide) (by decide) (by decide))
    syrModPrimeP_5_inv

/-- **Infinite-Order Prime Obstruction (`p = 7`, `ord2 = 3`)**:
For every `K ≥ 1, M ≥ 1` and every `k : ℕ, π`, `jointPrimeKer K M 7 3 ^ k ≠ outerOne π` and
`(jointPrimeKer K M 7 3 - outerOne π) ^ k ≠ 0`. -/
theorem jointPrimeKer_non_nilpotent_7 {K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) :
    (∀ k : ℕ, ∀ π, jointPrimeKer K M 7 3 ^ k ≠ outerOne π) ∧
    (∀ k : ℕ, ∀ π, (jointPrimeKer K M 7 3 - outerOne π) ^ k ≠ 0) :=
  non_nilpotent_of_semi_conj (by decide : 1 < 7)
    (jointPrimeKer_rowSum hK hM (by decide) (by decide))
    (primeLiftLeft_rowSum hM (by decide))
    (jointPrimeKer_semi_conjugacy hK hM (by decide) (by decide) (by decide))
    syrModPrimeP_7_inv

/-!
## §4 Master Capstone
-/

/-- **Master Capstone (`Phase 20` Two-Point Coalescence Tube & Joint `(2^K · 3^M · p)` Jordan Collapse)**:
Bundles:
1. Unconditional `D_t = 0` coalescence tube & `2^t > 3^o Δ` (`compIter_tube_of_oddCount_eq`,
   `compIter_log_crossing_threshold`, `compIter_nonZero_D_gap_dichotomy`);
2. All-`K` `2`-adic (`terrasMatQ_collapse_all_K`, `dyadicBitKer_collapse_all_K`), all-`M` `3`-adic
   (`krasikovFwdMat_collapse_all_M`), and general ALL-`K,M` joint `(K+M-1)` collapse
   (`jointBitModKer_collapse_all_KM`);
3. Exact strict Jordan nilpotent index `K + M - 1 > max K M` for `(2,2), (3,2), (2,3), (4,2), (3,3)`;
4. General one-step `v ≥ K` flush collapse (`jointBitModKer_one_step_flush_collapse`) and exact `(6,3)`
   pre-flush cluster partitions (`6 → 3 → 1` across `t = 6, 7, 8`);
5. Prime-to-`6` `mod (2^K · 3^M · p)` lift: exact `(2^K · 3^M)` marginal (`jointPrimeKer_marginal`),
   all-step semi-conjugacy to `syrModPrimeP` (`jointPrimeKer_semi_conjugacy`), infinite-order
   non-nilpotent obstruction for `(5, 4)` and `(7, 3)`, and exact Frobenius trace-squared identities
   `244 / 225` and `16 / 49`. -/
theorem two_point_coalescence_tube_and_joint_adic_jordan_master :
    (∀ t a b : ℕ, compOddCount t a = compOddCount t b →
      ((2 : ℤ) ^ t * ((compIter t a : ℤ) - (compIter t b : ℤ)) =
        (3 : ℤ) ^ compOddCount t a * ((a : ℤ) - (b : ℤ)) + ((compConst t a : ℤ) - (compConst t b : ℤ))) ∧
      ((3 : ℤ) ^ compOddCount t a * |(a : ℤ) - (b : ℤ)| < (2 : ℤ) ^ t →
        compConst t a = compConst t b → a = b)) ∧
    (∀ o t L : ℕ, ∀ Δ : ℝ, 0 < Δ →
      ((3 : ℝ) ^ o * Δ < (2 : ℝ) ^ t ↔ (o : ℝ) * Real.log 3 + Real.log Δ < (t : ℝ) * Real.log 2) ∧
      ((3 : ℝ) ^ o * (2 : ℝ) ^ L < (2 : ℝ) ^ (2 * o) ↔ (L : ℝ) * Real.log 2 / Real.log (4 / 3 : ℝ) < (o : ℝ))) ∧
    (∀ t a b : ℕ, compOddCount t a ≠ compOddCount t b → 2 ^ t + max a b ≤ 3 * min a b →
      compIter t a ≠ compIter t b) ∧
    (∀ K : ℕ, 1 ≤ K →
      ((terrasMatQ K) ^ K = unifRankOneMat (2 ^ K)) ∧
      ((terrasMatQ K - unifRankOneMat (2 ^ K)) ^ K = 0) ∧
      (∀ k : ℕ, k ≤ K → ((terrasMatQ K) ^ k).rank = 2 ^ (K - k))) ∧
    (∀ K : ℕ, 1 ≤ K →
      ((dyadicBitKer 3 K) ^ (K - 1) = unifRankOneMat (2 ^ (K - 1))) ∧
      ((dyadicBitKer 3 K - unifRankOneMat (2 ^ (K - 1))) ^ (max 1 (K - 1)) = 0)) ∧
    (∀ M : ℕ, 1 ≤ M → ∃ π : Fin (2 * 3 ^ (M - 1)) → ℚ,
      ((krasikovFwdMat M) ^ M = outerOne π) ∧
      ((krasikovFwdMat M - outerOne π) ^ M = 0)) ∧
    (∀ K M : ℕ, 1 ≤ K → 1 ≤ M →
      jointBitModKer K M ^ (K + M - 1) = outerOne (jointPiVec K M) ∧
      (jointBitModKer K M - outerOne (jointPiVec K M)) ^ (K + M - 1) = 0) ∧
    ((∀ t < 3, (jointBitModKer 2 2 - outerOne (jointPiVec 2 2)) ^ t ≠ 0) ∧
      (jointBitModKer 2 2 - outerOne (jointPiVec 2 2)) ^ 3 = 0) ∧
    ((∀ t < 4, (jointBitModKer 3 2 - outerOne (jointPiVec 3 2)) ^ t ≠ 0) ∧
      (jointBitModKer 3 2 - outerOne (jointPiVec 3 2)) ^ 4 = 0) ∧
    ((∀ t < 4, (jointBitModKer 2 3 - outerOne (jointPiVec 2 3)) ^ t ≠ 0) ∧
      (jointBitModKer 2 3 - outerOne (jointPiVec 2 3)) ^ 4 = 0) ∧
    ((∀ t < 5, (jointBitModKer 4 2 - outerOne (jointPiVec 4 2)) ^ t ≠ 0) ∧
      (jointBitModKer 4 2 - outerOne (jointPiVec 4 2)) ^ 5 = 0) ∧
    ((∀ t < 5, (jointBitModKer 3 3 - outerOne (jointPiVec 3 3)) ^ t ≠ 0) ∧
      (jointBitModKer 3 3 - outerOne (jointPiVec 3 3)) ^ 5 = 0) ∧
    (∀ K M : ℕ, 1 ≤ K → 1 ≤ M →
      (∃! i₂ : Fin (2 ^ (K - 1)), 2 ^ K ∣ 3 * (2 * i₂.val + 1) + 1) ∧
      (∀ i : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))),
        2 ^ K ∣ 3 * (2 * (i.val / (2 * 3 ^ (M - 1))) + 1) + 1 →
        (∀ j j' : Fin (2 ^ (K - 1) * (2 * 3 ^ (M - 1))),
          j.val % (2 * 3 ^ (M - 1)) = j'.val % (2 * 3 ^ (M - 1)) →
          jointBitModKer K M i j = jointBitModKer K M i j') ∧
        (∀ j, (jointBitModKer K M ^ (M + 1)) i j = jointPiVec K M j))) ∧
    (jointBitModKer 6 3 ^ 8 = outerOne (jointPiVec 6 3)) ∧
    (∀ K M p ord2 : ℕ, 1 ≤ K → 1 ≤ M → 1 < p → 1 ≤ ord2 →
      powModNat ((p + 1) / 2) ord2 p = 1 →
      ∀ k : ℕ,
        primeLiftLeft K M p * (jointPrimeKer K M p ord2) ^ k * primeProjRight K M p =
          (syrModPrimeP p ord2) ^ k) ∧
    (∀ K M : ℕ, 1 ≤ K → 1 ≤ M →
      (∀ k : ℕ, ∀ π, jointPrimeKer K M 5 4 ^ k ≠ outerOne π) ∧
      (∀ k : ℕ, ∀ π, (jointPrimeKer K M 5 4 - outerOne π) ^ k ≠ 0) ∧
      (∀ k : ℕ, ∀ π, jointPrimeKer K M 7 3 ^ k ≠ outerOne π) ∧
      (∀ k : ℕ, ∀ π, (jointPrimeKer K M 7 3 - outerOne π) ^ k ≠ 0)) ∧
    ((∑ i : Fin 5, ((syrModPrimeP 5 4 - unifRankOneMat 5) ^ 2) i i) = 244 / 225 ∧
      (∑ i : Fin 7, ((syrModPrimeP 7 3 - unifRankOneMat 7) ^ 2) i i) = 16 / 49) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    jointBitModKer_one_step_flush_collapse, jointBitModKer_63_flush_clusters.2.2,
    fun K M p ord2 hK hM hp1 hord hord_pow =>
      jointPrimeKer_semi_conjugacy hK hM hp1 hord hord_pow, ?_,
    ⟨syrModPrimeP_trace_center_sq_5.2.2, syrModPrimeP_trace_center_sq_7.2.2⟩⟩
  · intro t a b hD
    have ht := compIter_tube_of_oddCount_eq hD
    exact ⟨ht.1, fun hlt hc => (ht.2.2 hlt).2.2.2 hc⟩
  · intro o t L Δ hΔ; exact compIter_log_crossing_threshold o t L hΔ
  · intro t a b hne hgap; exact ((compIter_nonZero_D_gap_dichotomy t a b).2.2 hne hgap).1
  · intro K hK; rcases terrasMatQ_collapse_all_K hK with ⟨_, _, hp, hn, _, hr⟩; exact ⟨hp, hn, hr⟩
  · intro K hK; rcases dyadicBitKer_collapse_all_K K hK with ⟨_, _, hp, _, hm⟩; exact ⟨hp, hm⟩
  · intro M hM; rcases krasikovFwdMat_collapse_all_M.1 M hM with ⟨π, _, _, _, _, hp, hn, _⟩; exact ⟨π, hp, hn⟩
  · intro K M hK hM; rcases jointBitModKer_collapse_all_KM K M hK hM with ⟨_, _, _, _, _, hpow, hnil⟩; exact ⟨hpow, hnil⟩
  · rcases jointBitModKer_22_strict_nilpotent with ⟨_, _, _, _, hne, hnil⟩; exact ⟨fun t ht => hne t (by omega), hnil⟩
  · rcases jointBitModKer_32_strict_nilpotent with ⟨_, _, _, _, _, hne, hnil⟩; exact ⟨fun t ht => hne t (by omega), hnil⟩
  · rcases jointBitModKer_23_strict_nilpotent with ⟨_, _, _, _, _, hne, hnil⟩; exact ⟨fun t ht => hne t (by omega), hnil⟩
  · rcases jointBitModKer_42_strict_nilpotent with ⟨_, _, _, _, _, _, hne, hnil⟩; exact ⟨fun t ht => hne t (by omega), hnil⟩
  · rcases jointBitModKer_33_strict_nilpotent with ⟨_, _, _, _, _, _, hne, hnil⟩; exact ⟨fun t ht => hne t (by omega), hnil⟩
  · intro K M hK hM
    exact ⟨(jointPrimeKer_non_nilpotent_5 hK hM).1, (jointPrimeKer_non_nilpotent_5 hK hM).2,
      (jointPrimeKer_non_nilpotent_7 hK hM).1, (jointPrimeKer_non_nilpotent_7 hK hM).2⟩

end TwoPointCoalescenceTubeAndJointAdicJordanCollapse

end Collatz

end



